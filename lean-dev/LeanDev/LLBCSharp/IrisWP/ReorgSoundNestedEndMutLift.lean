import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Stage 1b Nested Lifting of `ReorgITreeM.endMutBorrow` (`ReorgSoundNestedEndMutLift`)

Companion module to `ReorgSoundNestedLift` proving soundness of `ReorgITreeM.endMutBorrow`
directly over `OwnStateNestedBaseFrameAt` / `NestedReorgBaseWF`:
- `reorg_endMutBorrow_env_nested_sound` (`h_loan.insideAbs = false`)
- `reorg_endMutBorrow_abs_nested_sound` (`h_loan.insideAbs = true`, with temporary
  `hnoTail : A.waitsOn = [] ∧ A.pendingProjLoansData = []` for `SemanticsITree.lean`'s
  `wrapBack` at L1169 until Batch 2 Fix #10, and standard `hloanChild` on `ctx`)
- `reorg_endMutBorrow_nested_sound` (unified wrapper)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section NestedEndMutHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem absMutLoanInputsNested_split {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      absMutLoanInputsNested (GF := GF) γt L (L₁ ++ L₂) (hvs₁ ++ hvs₂) nestedIns ⊢
        ∃ nested₁ nested₂, ⌜nestedIns = nested₁ ++ nested₂ ∧
            nested₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length⌝ ∗
          absMutLoanInputsNested γt L L₁ hvs₁ nested₁ ∗
          absMutLoanInputsNested γt L L₂ hvs₂ nested₂
  | [], L₂, [], hvs₂, nestedIns, _ => by
    dsimp only [List.nil_append, absMutLoanInputsNested]
    iintro H
    iexists [], nestedIns
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · dsimp only [absMutLoanInputsNested]; exact .rfl
    · iexact H
  | [], _, _ :: _, _, _, hlen => by cases hlen
  | _ :: _, _, [], _, _, hlen => by cases hlen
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
        icases absMutLoanInputsNested_split (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
          ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
        iexists ((v_gb, shr_gb) :: n₁), n₂
        isplitl []; · ipureintro; exact ⟨congrArg ((v_gb, shr_gb) :: ·) hn_eq, by simp [hnest, hn_len]⟩
        isplitl [Hhead H₁]
        · dsimp only; isplitl [Hhead]; · iexact Hhead
          · iexact H₁
        · iexact H₂
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
        ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
      iexists n₁, n₂
      isplitl []; · ipureintro; exact ⟨hn_eq, by simp [hnf, hn_len]⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]; · iexact Hhead
        · iexact H₁
      · iexact H₂

private theorem absMutLoanInputsNested_insert_plain {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ℓ : Loan} {τ : Ty} {hv_v : DataVal} (hnon : isNestedMutSlot τ = Bool.false) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L L₁ hvs₁ n₁ -∗
      (∃ v_in_llbc : LLBC.Val, (L ℓ ↦mut[γt] v_in_llbc) ∗ ⌜OwnPlainValTy τ v_in_llbc hv_v⌝) -∗
      absMutLoanInputsNested γt L L₂ hvs₂ n₂ -∗
        absMutLoanInputsNested γt L (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ n₂)
  | [], L₂, [], hvs₂, [], n₂ => by
    simp only [List.nil_append, List.singleton_append, absMutLoanInputsNested, hnon, Bool.false_eq_true, ↓reduceIte]
    iintro _ Hmid H₂
    isplitl [Hmid]; · iexact Hmid
    · iexact H₂
  | [], _, [], _, _ :: _, _ => by
    dsimp only [absMutLoanInputsNested]; iintro Hfalse _ _; iexfalso; iexact Hfalse
  | [], _, _ :: _, _, _, _ | _ :: _, _, [], _, _, _ => by
    dsimp only [absMutLoanInputsNested]; iintro Hfalse _ _; iexfalso; iexact Hfalse
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂ => by
    dsimp only [List.cons_append, List.append_assoc, absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases n₁ with
      | nil => iintro Hfalse _ _; iexfalso; iexact Hfalse
      | cons nr n₁' =>
        rcases nr with ⟨v_gb, shr_gb⟩
        dsimp only [List.cons_append]
        iintro ⟨Hhead, H₁⟩ Hmid H₂
        isplitl [Hhead]; · iexact Hhead
        iapply (absMutLoanInputsNested_insert_plain (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnon)
          $$ H₁ Hmid H₂
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, H₁⟩ Hmid H₂
      isplitl [Hhead]; · iexact Hhead
      iapply (absMutLoanInputsNested_insert_plain (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnon)
        $$ H₁ Hmid H₂

private theorem absNestedLoanResiduals_remove_plain {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ : Ty} {hv_v : DataVal} (hnon : isNestedMutSlot τ = Bool.false) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      n₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length →
      absNestedLoanResiduals ctx (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ n₂) ⊢
        absNestedLoanResiduals ctx (L₁ ++ L₂) (hvs₁ ++ hvs₂) (n₁ ++ n₂)
  | [], L₂, [], hvs₂, [], n₂, _, _ => by
    simp only [List.nil_append, List.singleton_append, absNestedLoanResiduals, hnon, Bool.false_eq_true, ↓reduceIte]
    exact .rfl
  | [], _, [], _, _ :: _, _, _, hnl => by simp at hnl
  | [], _, _ :: _, _, _, _, hl, _ => by cases hl
  | _ :: _, _, [], _, _, _, hl, _ => by cases hl
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂, hl, hnl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    dsimp only [List.cons_append, List.append_assoc, absNestedLoanResiduals]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases n₁ with
      | nil => simp [hnest] at hnl
      | cons nr n₁' =>
        rcases nr with ⟨v_gb, shr_gb⟩
        simp only [List.filter_cons, hnest, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hnl
        dsimp only [List.cons_append]
        exact BI.sep_mono_right (absNestedLoanResiduals_remove_plain hnon hl hnl)
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hnl
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_remove_plain hnon hl hnl

private theorem State.abs_map_projs_update'' {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem ExtSymCtxPin.of_update₂' {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω₁ Ω₂ : State}
    {h₁ h₂ : Hole} {w₁ w₂ : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁) (hupd₂ : Ω₁.update h₂ w₂ = some Ω₂)
    (hw₁ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₁.containsSym σ = Bool.false)
    (hw₂ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₂.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω₂ := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs₁ := State.abs_map_projs_update'' hupd₁
  have hprojs₂ := State.abs_map_projs_update'' hupd₂
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs₂ ▸ hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs₁.symm ▸ hprojs₂.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd₂ hc with hw₂c | hΩ₁c
    · rw [hw₂ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₂c; cases hw₂c
    · rcases EnvStateITree.containsValsSym_of_update hupd₁ hΩ₁c with hw₁c | hΩc
      · rw [hw₁ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₁c; cases hw₁c
      · exact hnv hΩc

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

private theorem OwnValLoanFrac.sizeof_eq_keep {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : Val} {f fl : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f fl v v_llbc hv S_sym ⊢
        ⌜v_llbc.sizeof = v.sizeof⌝ ∗ OwnValLoanFrac (GF := GF) γt L S ρ f fl v v_llbc hv S_sym := by
  intro v f fl v_llbc hv
  iintro Hvf
  icases OwnValLoanFrac.sizeof_eq $$ Hvf with %hsz
  isplitl []; · ipureintro; exact hsz
  · iexact Hvf

private theorem EvalValData.congr_findSharedLoanVal?_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : DataEnv}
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

private theorem canEndMutBor_noLoanShr {v : Val} (hv : v.canEndMutBor = Bool.true) :
    valHasNoLoanShr v = Bool.true ∧ ∀ ℓ', v.containsLoanShr ℓ' = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    simp [valHasNoLoanShr, Val.containsLoanShr]
  | loanMut _ _ | loanShr _ _ | ignored _ => simp [Val.canEndMutBor] at hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    obtain ⟨h0, h0c⟩ := ih₀ hv.1; obtain ⟨h1, h1c⟩ := ih₁ hv.2
    exact ⟨by simp [valHasNoLoanShr, h0, h1], fun ℓ' => by simp [Val.containsLoanShr, h0c ℓ', h1c ℓ']⟩
  | left v₀ _ ih | right v₀ _ ih =>
    obtain ⟨h0, h0c⟩ := ih hv
    exact ⟨by simpa [valHasNoLoanShr] using h0, fun ℓ' => by simpa [Val.containsLoanShr] using h0c ℓ'⟩
  | borrowMut _ v₀ ih =>
    obtain ⟨h0, h0c⟩ := ih hv
    exact ⟨by simpa [valHasNoLoanShr] using h0, fun ℓ' => by simpa [Val.containsLoanShr] using h0c ℓ'⟩

private theorem hasPlainTy_props {v : Val} {τ : Ty} (hp : v.hasPlainTy τ = Bool.true) :
    v.ty = τ ∧ activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
    v.activeBorrowsMut = [] ∧
    (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.false) ∧
    (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp_all [Val.hasPlainTy, Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | rawPtr bi off τ' =>
    cases τ <;> simp_all [Val.hasPlainTy, Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | sym σ τ' =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    simp [Val.ty, activeLoanMutTys, activeBorrowMutTys,
      Val.activeBorrowsMutI, Val.containsBorrowShrRes, Val.containsLoanShr]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih₀ hp.1; obtain ⟨t1, b1, b2, b4, b5, b6⟩ := ih₁ hp.2
    refine ⟨by simp [Val.ty, t0, t1], by simp [activeLoanMutTys, a1, b1], by simp [activeBorrowMutTys, a2, b2],
      by simp [Val.activeBorrowsMutI, a4, b4],
      fun ℓ' => by simp [Val.containsBorrowShrRes, a5 ℓ', b5 ℓ'], fun ℓ' => by simp [Val.containsLoanShr, a6 ℓ', b6 ℓ']⟩
  | left v₀ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeBorrowsMutI] using a4, a5, a6⟩
  | right v₀ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    obtain ⟨t0, a1, a2, a4, a5, a6⟩ := ih hp.2
    exact ⟨by simp [Val.ty, t0, hp.1], by simpa [activeLoanMutTys] using a1, by simpa [activeBorrowMutTys] using a2,
      by simpa [Val.activeBorrowsMutI] using a4, a5, a6⟩
  | _ => simp [Val.hasPlainTy] at hp

private theorem Val.endMutBorrow_abs_split {v_rl v v_rl' : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook : v_rl.lookup vh = some (.loanMut ℓ τ)) (hupd : v_rl.update vh v = some v_rl')
    (hp : v.hasPlainTy τ = Bool.true) :
    v_rl'.ty = v_rl.ty ∧
    activeBorrowMutTys v_rl' = activeBorrowMutTys v_rl ∧
    v_rl'.activeBorrowsMut.length = v_rl.activeBorrowsMut.length ∧
    (∀ ℓ', v_rl'.containsTopBorrowShrRes ℓ' = v_rl.containsTopBorrowShrRes ℓ') ∧
    (∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ') ∧
    ∃ l₁ l₂, activeLoanMutTys v_rl = l₁ ++ [(ℓ, τ)] ++ l₂ ∧ activeLoanMutTys v_rl' = l₁ ++ l₂ := by
  obtain ⟨hty, hp1, hp2, hp4, hp5, hp6⟩ := hasPlainTy_props hp
  induction v_rl generalizing vh v_rl' with
  | loanMut ℓ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      exact ⟨by simp [Val.ty, hty], by simp [activeBorrowMutTys, hp2],
        by simp [Val.activeBorrowsMutI, hp4],
        fun ℓ' => by simp [Val.containsTopBorrowShrRes, Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hp5 ℓ')],
        fun ℓ' => by simp [Val.containsLoanShr, hp6 ℓ'], [], [], by simp [activeLoanMutTys], by simp [hp1]⟩
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨v₀', h0, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih₀ hlook h0
        exact ⟨by simp [Val.ty, qt], by simp [activeBorrowMutTys, q1],
          by simp [Val.activeBorrowsMutI, q2],
          fun ℓ' => by simp [Val.containsTopBorrowShrRes, q3 ℓ'],
          fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'],
          l₁, l₂ ++ activeLoanMutTys v₁, by simp [activeLoanMutTys, hl1, List.append_assoc],
          by simp [activeLoanMutTys, hl2, List.append_assoc]⟩
      · obtain ⟨v₁', h1, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih₁ hlook h1
        exact ⟨by simp [Val.ty, qt], by simp [activeBorrowMutTys, q1],
          by simp [Val.activeBorrowsMutI, q2],
          fun ℓ' => by simp [Val.containsTopBorrowShrRes, q3 ℓ'],
          fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'],
          activeLoanMutTys v₀ ++ l₁, l₂, by simp [activeLoanMutTys, hl1, List.append_assoc],
          by simp [activeLoanMutTys, hl2, List.append_assoc]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨v₀', h0, rfl⟩ := hupd; obtain ⟨qt, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := ih hlook h0
      refine ⟨?_, ?_, ?_,
        fun ℓ' => by simp [Val.containsTopBorrowShrRes, q3 ℓ'],
        fun ℓ' => by simp [Val.containsLoanShr, q4 ℓ'], l₁, l₂,
        by simpa [activeLoanMutTys] using hl1, by simpa [activeLoanMutTys] using hl2⟩
      · first | exact qt | simp [Val.ty, qt]
      · first | exact q1 | simp [activeBorrowMutTys, qt]
      · first | exact q2 | simp [Val.activeBorrowsMutI]
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem OwnIdEntry.mk_some_loc {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {loc : LLBC.Iris.RtLoc} (hloc : some loc = idRtLoc? uMap bMap id)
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
      rw [hu]; iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

private theorem Val.containsLoanShr_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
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

private theorem endMutBorrow_containsBorrowShrRes_fwd {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hbr : Ω.containsBorrowShrRes ℓ') : Ω'.containsBorrowShrRes ℓ' := by
  by_cases hv_br : v.containsBorrowShrRes ℓ' = Bool.true
  · obtain ⟨_, hlook'_l⟩ := State.update_lookup_self hlook₁ v
    rw [hupd₂] at hlook'_l
    rw [State.containsBorrowShrRes_iff_anyValTree]
    exact State.AnyValTree.of_lookup (Option.some.inj hlook'_l.1 ▸ hlook'_l.2) (by
      exact Nat.pos_of_ne_zero fun hz => by
        rw [← valContainsBorrowShrRes_eq, (Val.treeSum_fBorShrRes_zero_iff ℓ' v).mp hz] at hv_br
        cases hv_br)
  · have hv_br_f : v.containsBorrowShrRes ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_br
    obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
    have hstep₁ : Ω.containsBorrowShrRes ℓ' → (Ω.set id_b v_rb₁).containsBorrowShrRes ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₁, State.set_self ..,
            containsBorrowShrRes_of_val_lookup_update_false hvl_b hvu_b
              (by simpa [Val.containsBorrowShrRes] using hv_br_f) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, hvl_l, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid : id' = id_l
        · subst hid; rw [hget_l] at hg; cases hg
          exact .inl ⟨id', v_rl', State.set_self ..,
            containsBorrowShrRes_of_val_lookup_update_false hvl_l hvu_l rfl hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id', u', hg, hc⟩
      · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_rl' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid]
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc ⊢
          obtain ⟨z, hz, hcz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj
            have hzr : z = v_rl := by
              have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
              rw [hidx] at h₁; exact (Option.some.inj h₁).symm
            subst hzr
            exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
              containsBorrowShrRes_of_val_lookup_update_false hvl_l hvu_l rfl hcz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
        · simp [beq_false_of_ne hBid, hc]

private theorem endMutBorrow_hasLoanMut {Ω : State} {h_loan : Hole} {ℓ : Loan} {τ : Ty}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ)) : Ω.containsLoanMut ℓ := by
  have hvl : ∀ {v : Val} {vh : ValHole}, v.lookup vh = some (.loanMut ℓ τ) → v.containsLoanMut ℓ = Bool.true := by
    intro v; induction v with
    | loanMut ℓ' _ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanMut.injEq] at hlk; simp [Val.containsLoanMut, hlk.1]
      · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
    | pair _ _ ih₀ ih₁ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
        · simp [Val.containsLoanMut, ih₀ hlk]
        · simp [Val.containsLoanMut, ih₁ hlk]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
        exact ih hlk
    | _ =>
      intro vh hlk; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp [Val.lookup] at hlk
      · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  rw [State.lookup_eq_root_valLookup] at hloan
  cases hr : h_loan.root with
  | id id₀ =>
    rw [hr] at hloan; dsimp only [Hole.ofRoot, State.lookup] at hloan
    cases hg : Ω.get? id₀ with
    | none => simp [hg] at hloan
    | some v_r => simp only [hg, Option.bind_some] at hloan; exact .inl ⟨id₀, v_r, hg, hvl hloan⟩
  | abs absId idx =>
    rw [hr] at hloan; dsimp only [Hole.ofRoot, State.lookup] at hloan
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hloan
    | some A =>
      simp only [hf] at hloan
      cases hi : A.vals[idx]? with
      | none => simp [hi] at hloan
      | some v_r =>
        simp only [hi, Option.bind_some] at hloan
        exact .inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hi, hvl hloan⟩⟩

private theorem endMutBorrow_containsLoan_fwd {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hne : ℓ' ≠ ℓ) (hcl : Ω.containsLoan ℓ') : Ω'.containsLoan ℓ' := by
  by_cases hv_cl : v.containsLoan ℓ' = Bool.true
  · obtain ⟨_, hlook'_l⟩ := State.update_lookup_self hlook₁ v
    rw [hupd₂] at hlook'_l
    exact State.containsLoan_of_lookup (Option.some.inj hlook'_l.1 ▸ hlook'_l.2) hv_cl
  · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
    obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
    have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₁).containsLoan ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₁, State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_b hvu_b (by simp [Val.containsLoan, hne, hv_cl_f]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, hvl_l, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid : id' = id_l
        · subst hid; rw [hget_l] at hg; cases hg
          exact .inl ⟨id', v_rl', State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
      · exact .inl ⟨id', u', hg, hc⟩
      · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_rl' } else B₀,
          List.mem_map_of_mem hB₀, ?_⟩
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid]
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            Bool.or_eq_true, List.any_eq_true] at hc ⊢
          rcases hc with ⟨z, hz, hcz⟩ | hprojs
          · refine Or.inl ?_
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj
              have hzr : z = v_rl := by
                have h₁ : A.vals[j]? = some z := by rw [← hj_eq]; exact getElem?_pos A.vals j hj_lt
                rw [hidx] at h₁; exact (Option.some.inj h₁).symm
              subst hzr
              exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
                containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne]) hcz⟩
            · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
          · exact Or.inr hprojs
        · simp [beq_false_of_ne hBid, hc]

private theorem stateValSymBs_update_env_diff' {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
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

private theorem canEndMutBor_noLoanMut :
    ∀ {v : Val}, v.canEndMutBor = Bool.true → ∀ ℓ', v.containsLoanMut ℓ' = Bool.false
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
  | .bot _, _, _ | .borrowShr _ _, _, _ => rfl
  | .left _ v₀, h, ℓ' | .right _ v₀, h, ℓ' | .borrowMut _ v₀, h, ℓ' => by
    simp only [Val.canEndMutBor] at h
    simpa [Val.containsLoanMut] using canEndMutBor_noLoanMut h ℓ'
  | .pair v₀ v₁, h, ℓ' => by
    simp only [Val.canEndMutBor, Bool.and_eq_true] at h
    simp [Val.containsLoanMut, canEndMutBor_noLoanMut h.1 ℓ', canEndMutBor_noLoanMut h.2 ℓ']
  | .loanMut _ _, h, _ | .loanShr _ _, h, _ | .borrowRes _ _, h, _ | .ignored _, h, _ => by
    simp [Val.canEndMutBor] at h

private theorem endMutBorrow_containsLoanMut_back {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (hall : Ω.AllUniqueAbs)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v)) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hcm : Ω'.containsLoanMut ℓ') : Ω.containsLoanMut ℓ' := by
  have hv_nm := canEndMutBor_noLoanMut hvalid ℓ'
  obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, _, hvu_b, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  have hstep₂ : Ω'.containsLoanMut ℓ' → (Ω.set id_b v_rb₁).containsLoanMut ℓ' := by
    cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_l, v_rl, v_rl', _, hget_l, _, hvu_l, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hia hlook₁ hupd₂
      rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_l
        · subst hid; rw [State.set_self] at hg'; cases hg'
          rcases containsLoanMut_of_val_update hvu_l hc with h0 | hv'
          · exact .inl ⟨id', v_rl, hget_l, h0⟩
          · rw [hv_nm] at hv'; cases hv'
        · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    | true =>
      obtain ⟨absId, idx, A, v_rl, v_rl', _, hfind_A₁, hidx, _, _, hvu_l, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook₁ hupd₂
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some (by simpa [State.set, State.findAbs?] using hfind_A₁)
      have hAid : A.absId = absId := by simpa [State.set, State.findAbs?] using List.find?_some hfind_A₁
      rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', w', hg', hc⟩
      · dsimp only [State.updateAbsVals, State.set] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = absId
        · have hBA : B₀ = A := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm)
          subst B₀; simp only [beq_self_eq_true, ↓reduceIte, hBid] at hc
          simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
          obtain ⟨z, hz, hcz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          simp only [List.length_set] at hj_lt
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            rcases containsLoanMut_of_val_update hvu_l hcz with h0 | hv'
            · exact .inr ⟨A, hB₀, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, h0⟩⟩
            · rw [hv_nm] at hv'; cases hv'
          · simp only [List.getElem_set_ne (Ne.symm hj)] at hj_eq; subst hj_eq
            exact .inr ⟨A, hB₀, List.any_eq_true.mpr ⟨_, List.getElem_mem hj_lt, hcz⟩⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, hc⟩
  rcases hstep₂ hcm with ⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩
  · by_cases hid : id' = id_b
    · subst hid; rw [State.set_self] at hg'; cases hg'
      rcases containsLoanMut_of_val_update hvu_b hc with h0 | hbot
      · exact .inl ⟨id', v_rb, hget_b, h0⟩
      · cases hbot
    · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
  · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem env_delete_insert_self {env : Env} {k : Ident} {w : Val} :
    Iris.Std.delete (Iris.Std.insert env k w) k = Iris.Std.delete env k :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k w) k, []⟩)
    (Ω₂ := ⟨Iris.Std.delete env k, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h : k = k' <;> simp [h]) rfl)

private theorem env_delete_insert_ne {env : Env} {k₁ k₂ : Ident} {w : Val} (hne : k₁ ≠ k₂) :
    Iris.Std.delete (Iris.Std.insert env k₁ w) k₂ = Iris.Std.insert (Iris.Std.delete env k₂) k₁ w :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k₁ w) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.insert (Iris.Std.delete env k₂) k₁ w, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h₂ : k₂ = k' <;> by_cases h₁ : k₁ = k' <;> simp [h₁, h₂]
      exact False.elim (hne (h₁.trans h₂.symm))) rfl)

private theorem env_delete_comm {env : Env} {k₁ k₂ : Ident} :
    Iris.Std.delete (Iris.Std.delete env k₁) k₂ = Iris.Std.delete (Iris.Std.delete env k₂) k₁ :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.delete env k₁) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.delete (Iris.Std.delete env k₂) k₁, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h1 : k₁ = k' <;> by_cases h2 : k₂ = k' <;> simp [h1, h2]) rfl)

private theorem foldEnvFrac_congr_env {env : Env} {f₁ f₂ : Ident → FracMap}
    (h : ∀ id w, Iris.Std.get? env id = some w → f₁ id = f₂ id) :
    foldEnvFrac env f₁ = foldEnvFrac env f₂ := by
  dsimp only [foldEnvFrac]
  have hm : ∀ p ∈ Iris.Std.FiniteMap.toList env, f₁ p.1 = f₂ p.1 := fun ⟨id, w⟩ hmem =>
    h id w (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF).mp hmem)
  suffices ∀ ps : List (Ident × Val), (∀ p ∈ ps, f₁ p.1 = f₂ p.1) →
      List.foldr (fun p acc => (f₁ p.1).add acc) FracMap.empty ps =
      List.foldr (fun p acc => (f₂ p.1).add acc) FracMap.empty ps from this _ hm
  intro ps hps; induction ps with
  | nil => rfl
  | cons p _ ih => simp only [List.foldr_cons, hps p List.mem_cons_self, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]

private theorem foldEnvFrac_set2_eq {env : Env} (fracs fracs' : Ident → FracMap)
    {id₁ id₂ : Ident} {v₁ v₂ w₁ w₂ : Val} {ℓ' : Loan}
    (hne : id₁ ≠ id₂) (hg₁ : env.get? id₁ = some v₁) (hg₂ : env.get? id₂ = some v₂)
    (hother : ∀ id', id' ≠ id₁ → id' ≠ id₂ → fracs' id' = fracs id')
    (hsum : FracMap.add (fracs' id₂) (fracs' id₁) ℓ' = FracMap.add (fracs id₂) (fracs id₁) ℓ') :
    foldEnvFrac (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) fracs' ℓ' =
      foldEnvFrac env fracs ℓ' := by
  have hg₂' : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) id₂ = some w₂ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁' : Iris.Std.get? (Iris.Std.insert (Iris.Std.delete env id₂) id₁ w₁) id₁ = some w₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁_del : Iris.Std.get? (Iris.Std.delete env id₂) id₁ = some v₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp only [hne.symm, ↓reduceIte]; exact hg₁
  rw [foldEnvFrac_delete fracs' hg₂', env_delete_insert_self, env_delete_insert_ne hne,
      foldEnvFrac_delete fracs' hg₁', env_delete_insert_self]
  rw [foldEnvFrac_delete fracs hg₂, foldEnvFrac_delete fracs hg₁_del]
  have hcongr : foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs' =
      foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs :=
    foldEnvFrac_congr_env fun id' _ hg => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      exact hother id' (Ne.symm ‹_›) (Ne.symm ‹_›)
  rw [hcongr]
  change (FracMap.add (fracs' id₂) (FracMap.add (fracs' id₁) _)) ℓ' =
    (FracMap.add (fracs id₂) (FracMap.add (fracs id₁) _)) ℓ'
  rw [← FracMap.add_assoc, ← FracMap.add_assoc]
  exact congrArg (fun x : Option ShrFrac => optQpAdd x _) hsum

private theorem bigSepM_insert2_delete2 (P : Ident → Val → IProp GF)
    {env : Env} {id₁ id₂ : Ident} {w₁ w₂ : Val} (hne : id₂ ≠ id₁) :
    P id₂ w₂ ∗ P id₁ w₁ ∗ ([∗map] id' ↦ u' ∈ Iris.Std.delete (Iris.Std.delete env id₁) id₂, P id' u') ⊢
      [∗map] id' ↦ u' ∈ Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂, P id' u' := by
  iintro ⟨H₂, H₁, Hrest⟩
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₂]; · iexact H₂
  rw [env_delete_insert_ne hne.symm]
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₁]; · iexact H₁
  rw [env_delete_comm]; iexact Hrest

private theorem fracMap_add_empty_left (f : FracMap) : FracMap.add FracMap.empty f = f :=
  funext fun ℓ => by simp only [FracMap.add, FracMap.empty, optQpAdd]

private theorem endMutBorrow_nonAbs_same_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hr_eq : h_loan.root = h_borrow.root) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · rw [State.lookup_append hbor, Val.lookup_prepend] at hloan
        cases δ <;> try (simp [Val.lookup] at hloan)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hloan)
        simp [Val.canEndMutBor] at hc
    · exact hd
  obtain ⟨hlook₁, _, _, _, _, hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_loan : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniq (by simp [Val.badInShared])
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_loan
  obtain ⟨id₀, v_rb, v_rb₁, hr_b, hget, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  have hr_l : h_loan.root = HoleRoot.id id₀ := hr_eq.trans hr_b
  obtain ⟨id₁, v_r₁, v_r', _, hget₁, hvl_l₁, hvu_l, rfl⟩ := id_lookup_update_of_insideAbs_false hna_loan hlook₁ hupd₂
  have hid_eq : id₁ = id₀ := by rw [hr_l] at *; cases ‹HoleRoot.id id₀ = HoleRoot.id id₁›; rfl
  subst id₁
  have hv₁_eq : v_r₁ = v_rb₁ := by rw [State.set_self] at hget₁; cases hget₁; rfl
  subst v_r₁
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hdisj_llbc := toLLBCValHole_disjoint_of_same_root hr_eq hdisj
  have hcs_r_eq : ∀ ℓ', v_r'.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' := fun ℓ' =>
    (Val.containsLoanShr_update_self_eq hvl_l₁ hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs ℓ').trans
      (Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
        (fun _ => by simp [Val.containsLoanShr]) ℓ')
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env,
        %hshr_abs, %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id₀ v_rb₁) ++ valAllSymBs (.borrowMut ℓ v)).Perm
        (stateValSymBs Ω ++ valAllSymBs (.bot (.refMut 0 v.ty))) :=
      stateValSymBs_update_env_diff' hnotInAbs hbor hupd₁
    have h2 : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r') ++ valAllSymBs (.loanMut ℓ τ)).Perm
        (stateValSymBs (Ω.set id₀ v_rb₁) ++ valAllSymBs v) :=
      stateValSymBs_update_env_diff' hna_loan hlook₁ hupd₂
    simp only [valAllSymBs, List.append_nil] at h1 h2
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs ((Ω.set id₀ v_rb₁).set id₀ v_r')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, _, %hρ_r, %hno_r⟩, Hpt, Hvf, _⟩
  cases loc? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_r rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc =>
    ihave Hpt₀ : (loc ↦llbc[γt] v_llbc) $$ [Hpt]
    · dsimp only [optPointsToLoc]; iexact Hpt
    have hρ_rb : ρ.vars.lookup? (identKey id₀) = some hv_r := by
      refine hρ_r ?_
      cases hv_eq : v_rb <;> simp [Val.isBot]
      rcases Hole.ValHole.cases_head (holeToValHole h_borrow) with he | ⟨δ, _, he⟩ <;>
        rw [hv_eq, he] at hvl_b
      · cases hvl_b
      · rw [Val.lookup_prepend] at hvl_b; cases δ <;> cases hvl_b
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf with
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx₁, %fl_bor, %fl_ctx₁, ⟨%hll_b, %hhv_b, %hf₁, %hfl₁⟩, Hvf_bor, Hclose_vf₁⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗
        OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
    subst hfl_bor_emp
    icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with ⟨%hfv_ret, Hvf_v⟩
    icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
    icases Hclose_vf₁ $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_llbc₁, %hv_r₁, ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf₁⟩
    have hhv_r₁_eq : hv_r₁ = hv_r := by rw [dataValUpdate?_self hv_r (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_r₁
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_l₁ hns_vl) $$ Hvf₁ with
      ⟨%u_l_llbc, %hv_l_old, %f_l, %f_ctx₂, %fl_l, %fl_ctx₂, ⟨%hll_l₁, %hhv_l, %hf₂, %hfl₂⟩, Hvf_l, Hclose_vf₂⟩
    ihave Hvf_l_u : (∃ τ_l : LLBC.Ty, ⌜u_l_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof ∧ f_l = FracMap.empty ∧ fl_l = FracMap.empty⌝) $$ [Hvf_l]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_l
    icases Hvf_l_u with ⟨%τ_l, %hu_l_eq, %hτ_l, %hf_l, %hfl_l⟩; subst hu_l_eq
    icases Hclose_vf₂ $$ %v %v_in_llbc %hv_v %f_bor %FracMap.empty %v_r' %hvu_l Hvf_v with
      ⟨%v_llbc', %hv_upd, ⟨%hvu_l_llbc, %hvu_l_hv⟩, Hvf_out⟩
    have hfrac_id : f_bor.add f_ctx₂ = fracsEnv id₀ := by
      have hf₁₂ : f_ctx₁ = f_ctx₂ := by
        rw [← fracMap_add_empty_left f_ctx₁, hf₂, hf_l, fracMap_add_empty_left]
      rw [hf₁, hf₁₂]
    have hlfrac_id : FracMap.empty.add fl_ctx₂ = loanFracsEnv id₀ := by
      rw [← hfl_l, ← hfl₂, ← hfl₁]
    have hll_l : v_llbc.lookup (toLLBCValHole (holeToValHole h_loan)) = some (.loanMut (L ℓ) τ_l) := by
      rw [← LLBC.Val.lookup_of_update_disjoint hdisj_llbc.symm hvu_b_llbc]; exact hll_l₁
    have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_loan
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    have hsz_llbc : v_in_llbc.sizeof = τ_l.sizeof := hsz_v.trans (hsize.trans hτ_l.symm)
    ihave Hpt' : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀]
    · iapply (LLBC.Iris.reorg_endMutBorrow_same hdisj_llbc hll_l hll_b hvu_b_llbc hvu_l_llbc
        hsz_llbc hsz_bot hns_l hns_b) $$ Hpt₀
    let ρ' := ρ.setVar (identKey id₀) hv_upd
    have hupd_val : holeUpdateData? ρ.vars h_loan hv_v = some (id₀, hv_upd) := holeUpdateData?_eq_dataValUpdate? hr_l hρ_rb hhv_l hvu_l_hv
    have hwp_eq : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      exact wpWithFail_applyReorgEndMutITree_env _ M Φ_fail Ω h_loan h_borrow k ρ hna_loan hf_v hfv_ret hupd_val Φ
    have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun σ => by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, (identKey_ne_sym id₀ σ).symm]
    have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun h => by rw [hna_loan] at h; cases h) huniq hty hnoPending
      (fun h => by rw [hna_loan] at h; cases h) (Hole.insideStaticAbs_of_insideAbs_false hna_loan)
      (fun σ => (hsym_ρ σ).symm)
    have hid_ρ : ∀ (id' : Ident), id' ≠ id₀ → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') :=
      fun id' hne => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_inj, hne]
    have hback_ρ : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
    ihave Hvf' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc' hv_upd S_sym $$ [Hvf_out]
    · rw [← hfrac_id, ← hlfrac_id]; iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_out
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id₀, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel =>
        OwnIdEntry.congr_env (fun _ => hid_ρ id' (fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel))
          (fun σ _ => hsym_ρ σ)) $$ Hrest
    ihave Habs' : OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
    · iapply (OwnAbsListNested.congr_env hback_ρ) $$ Habs
    rw [hwp_eq]
    imod Hpt' with Hpt'
    ihave Hid' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt' Hvf']
    · iapply (OwnIdEntry.mk_some_loc hloc (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ Hpt' Hvf'
    ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id₀ v_rb₁).set id₀ v_r').env,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid' Hrest']
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      rw [env_delete_insert_self]; iframe Hid' Hrest'
    iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateNestedBaseFrameAt OwnStateNested
      iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id₀ v_rb₁).set id₀ v_r') :=
        ExtSymCtxPin.of_update₂' hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
          (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
            hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
          (fun _ _ _ _ _ => rfl)
      have hfold_eq : foldEnvFrac ((Ω.set id₀ v_rb₁).set id₀ v_r').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
        have hget_fin : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert Ω.env id₀ v_rb₁) id₀ v_r') id₀ = some v_r' :=
          State.set_self (Ω.set id₀ v_rb₁) id₀ v_r'
        dsimp only [State.set]
        rw [foldEnvFrac_delete fracsEnv hget_fin, env_delete_insert_self, env_delete_insert_self,
          ← foldEnvFrac_delete fracsEnv hget]
      have hfold_l_eq : foldEnvFrac ((Ω.set id₀ v_rb₁).set id₀ v_r').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        have hget_fin : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert Ω.env id₀ v_rb₁) id₀ v_r') id₀ = some v_r' :=
          State.set_self (Ω.set id₀ v_rb₁) id₀ v_r'
        dsimp only [State.set]
        rw [foldEnvFrac_delete loanFracsEnv hget_fin, env_delete_insert_self, env_delete_insert_self,
          ← foldEnvFrac_delete loanFracsEnv hget]
      have hcls_back : ∀ ℓ', ((Ω.set id₀ v_rb₁).set id₀ v_r').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
        rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hcs_r_eq] at hcs
            exact .inl ⟨id', v_rb, hget, hcs⟩
          · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hg'
            exact .inl ⟨id', u', hg', hcs⟩
        · exact .inr ⟨B, hB, hcs⟩
      isplitl []; · ipureintro; exact hExt'
      iexists edges
      isplitl []
      · ipureintro
        refine ⟨⟨habs_nodup, hsb_nd', hsb_dom', hproj_dom, hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, hdag⟩, hedges⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; dsimp only [State.set] at hfold_eq hfold_l_eq ⊢; rw [hfold_eq, hfold_l_eq]
          by_cases hid' : id' = id₀
          · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hcs_r_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget, hcs⟩
          · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hshr_abs ℓ' B hB hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
            fun hc' => hnoc (hcls_back ℓ' hc'), by dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hft⟩
        · intro ℓ' hs; dsimp only [State.set] at hfold_eq hs; rw [hfold_eq] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'
          rw [hfind₂, hfind₁] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id₀ v_rb₁).set id₀ v_r').findSharedLoanVal? ℓ' = some w := by rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
      dsimp only [State.set]; iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

private theorem endMutBorrow_nonAbs_diff_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hr_neq : h_loan.root ≠ h_borrow.root) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  obtain ⟨hlook₁, _, _, _, _, hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_loan : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniq (by simp [Val.badInShared])
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_loan
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  obtain ⟨id_l, v_rl, v_rl', hr_l, hget_l₁, hvl_l, hvu_l, rfl⟩ := id_lookup_update_of_insideAbs_false hna_loan hlook₁ hupd₂
  have hne : id_l ≠ id_b := fun h => hr_neq (by rw [hr_l, hr_b, h])
  have hget_l : Ω.get? id_l = some v_rl := by rw [← State.set_ne Ω v_rb₁ hne]; exact hget_l₁
  have hget_l_del : Iris.Std.get? (Iris.Std.delete Ω.env id_b) id_l = some v_rl := by
    rw [Iris.Std.get?_delete_ne hne.symm]; exact hget_l
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  have ⟨hv_no_shr, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
  have hcs_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
      (fun _ => by simp [Val.containsLoanShr])
  have hcs_l_eq : ∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ' :=
    Val.containsLoanShr_update_self_eq hvl_l hvu_l (fun _ => by simp [Val.containsLoanShr]) hv_no_cs
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env,
        %hshr_abs, %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs (.borrowMut ℓ v)).Perm
        (stateValSymBs Ω ++ valAllSymBs (.bot (.refMut 0 v.ty))) :=
      stateValSymBs_update_env_diff' hnotInAbs hbor hupd₁
    have h2 : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl') ++ valAllSymBs (.loanMut ℓ τ)).Perm
        (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v) :=
      stateValSymBs_update_env_diff' hna_loan hlook₁ hupd₂
    simp only [valAllSymBs, List.append_nil] at h1 h2
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs ((Ω.set id_b v_rb₁).set id_l v_rl')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_l_del).1 $$ Hrest with ⟨Hid_l, Hrest₂⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  icases OwnIdEntry.open_raw $$ Hid_l with ⟨%v_l_llbc, %hv_rl, %loc_l?, ⟨%hloc_l, _, %hρ_l, %hno_l⟩, Hpt_l, Hvf_l, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b => cases loc_l? with
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_l rfl) hvl_l; simp [valHasNoBorrowMutAndLoans] at this
    | some loc_l =>
      ihave Hpt_b₀ : (loc_b ↦llbc[γt] v_b_llbc) $$ [Hpt_b]
      · dsimp only [optPointsToLoc]; iexact Hpt_b
      ihave Hpt_l₀ : (loc_l ↦llbc[γt] v_l_llbc) $$ [Hpt_l]
      · dsimp only [optPointsToLoc]; iexact Hpt_l
      have hnotBot : ∀ {z : Val} {vh : ValHole} {w : Val}, z.lookup vh = some w →
          (∀ τ, w ≠ .bot τ) → z.isBot = Bool.false := fun {z vh w} hlk hne => by
        cases hvz : z <;> simp [Val.isBot]
        rcases Hole.ValHole.cases_head vh with he | ⟨δ, _, he⟩ <;> rw [hvz, he] at hlk
        · exact hne _ (Option.some.inj hlk).symm
        · rw [Val.lookup_prepend] at hlk; cases δ <;> cases hlk
      have hρ_rb : ρ.vars.lookup? (identKey id_b) = some hv_rb :=
        hρ_b (hnotBot hvl_b (fun _ h => by cases h))
      have hρ_rl : ρ.vars.lookup? (identKey id_l) = some hv_rl :=
        hρ_l (hnotBot hvl_l (fun _ h => by cases h))
      icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
        ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
      ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗
          OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
      · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
      icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
      icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_no_shr) $$ Hvf_v with %hfl_bor_emp
      subst hfl_bor_emp
      icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with ⟨%hfv_ret, Hvf_v⟩
      icases OwnValLoanFrac.sizeof_eq_keep $$ Hvf_v with ⟨%hsz_v, Hvf_v⟩
      ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
      icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
        ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
      have hhv_rb'_eq : hv_rb' = hv_rb := by rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
      subst hv_rb'
      icases (OwnValLoanFrac.lookup_update_acc_same hvl_l hns_vl) $$ Hvf_l with
        ⟨%u_l_llbc, %hv_l_old, %f_l, %f_ctx_l, %fl_l, %fl_ctx_l, ⟨%hll_l, %hhv_l, %hf_l, %hfl_l⟩, Hvf_l_in, Hclose_vf_l⟩
      ihave Hvf_l_u : (∃ τ_l : LLBC.Ty, ⌜u_l_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof ∧ f_l = FracMap.empty ∧ fl_l = FracMap.empty⌝) $$ [Hvf_l_in]
      · dsimp only [OwnValLoanFrac]; iexact Hvf_l_in
      icases Hvf_l_u with ⟨%τ_l, %hu_l_eq, %hτ_l, %hf_l_emp, %hfl_l_emp⟩; subst hu_l_eq; subst hfl_l_emp
      icases Hclose_vf_l $$ %v %v_in_llbc %hv_v %f_bor %FracMap.empty %v_rl' %hvu_l Hvf_v with
        ⟨%v_l_llbc', %hv_upd, ⟨%hvu_l_llbc, %hvu_l_hv⟩, Hvf_l'⟩
      have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
        rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_loan
      have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
        rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
      have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
      have hsz_llbc : v_in_llbc.sizeof = τ_l.sizeof := hsz_v.trans (hsize.trans hτ_l.symm)
      ihave Hpts' : LLBC.Iris.LUpd γt M iprop(loc_l ↦llbc[γt] v_l_llbc' ∗ loc_b ↦llbc[γt] v_b_llbc') $$ [Hpt_l₀ Hpt_b₀]
      · iapply (LLBC.Iris.reorg_endMutBorrow hll_l hll_b hvu_l_llbc hvu_b_llbc hsz_llbc hsz_bot hns_l hns_b) $$ Hpt_l₀ Hpt_b₀
      let ρ' := ρ.setVar (identKey id_l) hv_upd
      let fracsEnv' : Ident → FracMap := fun id' =>
        if (id' == id_l) = Bool.true then f_bor.add f_ctx_l else if (id' == id_b) = Bool.true then FracMap.empty.add f_ctx_b else fracsEnv id'
      have hupd_val : holeUpdateData? ρ.vars h_loan hv_v = some (id_l, hv_upd) := holeUpdateData?_eq_dataValUpdate? hr_l hρ_rl hhv_l hvu_l_hv
      have hwp_eq : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
        dsimp only [LeanDev.ITree.Iris.wpMWithFail]
        exact wpWithFail_applyReorgEndMutITree_env _ M Φ_fail Ω h_loan h_borrow k ρ hna_loan hf_v hfv_ret hupd_val Φ
      have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun σ => by
        simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, (identKey_ne_sym id_l σ).symm]
      have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
        (fun h => by rw [hna_loan] at h; cases h) huniq hty hnoPending
        (fun h => by rw [hna_loan] at h; cases h) (Hole.insideStaticAbs_of_insideAbs_false hna_loan)
        (fun σ => (hsym_ρ σ).symm)
      have hid_ρ : ∀ (id' : Ident), id' ≠ id_l → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') :=
        fun id' hne' => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_inj, hne']
      have hback_ρ : ∀ B ∈ Ω.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun _ _ => rfl
      ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
      · simp only [fracsEnv', beq_self_eq_true, beq_false_of_ne hne.symm, ↓reduceIte, Bool.false_eq_true, hfl_b]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_b'
      ihave Hvf_l'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_l) (loanFracsEnv id_l) v_rl' v_l_llbc' hv_upd S_sym $$ [Hvf_l']
      · simp only [fracsEnv', beq_self_eq_true, ↓reduceIte, hfl_l]
        iapply (OwnValLoanFrac.congr_env (fun σ _ => hsym_ρ σ)); iexact Hvf_l'
      ihave Hrest₂' : ([∗map] k ↦ w ∈ Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l,
          OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hrest₂]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => by
          have hnl : id' ≠ id_l := fun h => by subst h; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          have hnb : id' ≠ id_b := fun h => by subst h; rw [env_delete_comm] at hdel; simp [Iris.Std.get?, Iris.Std.delete] at hdel
          refine OwnIdEntry.congr_env (fun _ => hid_ρ id' hnl) (fun σ _ => hsym_ρ σ) |>.trans ?_
          exact OwnIdEntry.congr_frac (by simp [fracsEnv', hnl, hnb]) rfl) $$ Hrest₂
      ihave Habs' : OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut Ω.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
      · iapply (OwnAbsListNested.congr_env hback_ρ) $$ Habs
      rw [hwp_eq]
      imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
      ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
      · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => (hid_ρ id_b hne.symm).trans hρ_rb)) $$ Hpt_b' Hvf_b''
      ihave Hid_l' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_l v_rl' $$ [Hpt_l' Hvf_l'']
      · iapply (OwnIdEntry.mk_some_loc hloc_l (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ Hpt_l' Hvf_l''
      ihave Henv' : ([∗map] k ↦ w ∈ ((Ω.set id_b v_rb₁).set id_l v_rl').env,
          OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hid_l' Hid_b' Hrest₂']
      · dsimp only [State.set]
        iapply (bigSepM_insert2_delete2 (OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv) hne)
        iframe Hid_l' Hid_b' Hrest₂'
      iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · unfold OwnStateNestedBaseFrameAt OwnStateNested
        iexists L, S, S_sym, uMap, fracsEnv', loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
        have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id_b v_rb₁).set id_l v_rl') :=
          ExtSymCtxPin.of_update₂' hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
            (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
              hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
            (fun _ _ _ _ _ => rfl)
        have hfold_eq : foldEnvFrac ((Ω.set id_b v_rb₁).set id_l v_rl').env fracsEnv' = foldEnvFrac Ω.env fracsEnv :=
          funext fun ℓ' => by
            dsimp only [State.set]
            refine foldEnvFrac_set2_eq fracsEnv fracsEnv' hne.symm hget_b hget_l
              (fun id' hb hl => by simp [fracsEnv', hl, hb]) ?_
            simp only [fracsEnv', beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne.symm, Bool.false_eq_true]
            rw [fracMap_add_empty_left, hf_l, hf_l_emp, fracMap_add_empty_left, hf_b]
            change (FracMap.add (FracMap.add f_bor f_ctx_l) f_ctx_b) ℓ' =
              (FracMap.add f_ctx_l (FracMap.add f_bor f_ctx_b)) ℓ'
            rw [← FracMap.add_assoc, FracMap.add_comm f_bor f_ctx_l, FracMap.add_assoc]
        have hfold_l_eq : foldEnvFrac ((Ω.set id_b v_rb₁).set id_l v_rl').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv :=
          funext fun ℓ' => by
            dsimp only [State.set]
            exact foldEnvFrac_set2_eq loanFracsEnv loanFracsEnv hne.symm hget_b hget_l (fun _ _ _ => rfl) rfl
        have hcls_back : ∀ ℓ', ((Ω.set id_b v_rb₁).set id_l v_rl').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
          rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
          · by_cases hidl : id' = id_l
            · subst hidl; rw [State.set_self] at hg'; cases hg'; rw [hcs_l_eq] at hcs
              exact .inl ⟨id', v_rl, hget_l, hcs⟩
            · rw [State.set_ne _ _ hidl] at hg'
              by_cases hidb : id' = id_b
              · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs
                exact .inl ⟨id', v_rb, hget_b, hcs⟩
              · rw [State.set_ne _ _ hidb] at hg'; exact .inl ⟨id', u', hg', hcs⟩
          · exact .inr ⟨B, hB, hcs⟩
        isplitl []; · ipureintro; exact hExt'
        iexists edges
        isplitl []
        · ipureintro
          refine ⟨⟨habs_nodup, hsb_nd', hsb_dom', hproj_dom, hls_nodup, hpool_mem,
            fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, hdag⟩, hedges⟩
          · intro ℓ' ⟨id', u', hg', hcs⟩; dsimp only [State.set] at hfold_eq hfold_l_eq ⊢; rw [hfold_eq, hfold_l_eq]
            by_cases hidl : id' = id_l
            · subst hidl; rw [State.set_self] at hg'; cases hg'; rw [hcs_l_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rl, hget_l, hcs⟩
            · rw [State.set_ne _ _ hidl] at hg'
              by_cases hidb : id' = id_b
              · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
              · rw [State.set_ne _ _ hidb] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
          · intro ℓ' B hB hcs; dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hshr_abs ℓ' B hB hcs
          · intro ℓ' q hqf
            obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
            exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
              fun hc' => hnoc (hcls_back ℓ' hc'), by dsimp only [State.set] at hfold_eq ⊢; rw [hfold_eq]; exact hft⟩
          · intro ℓ' hs; dsimp only [State.set] at hfold_eq hs; rw [hfold_eq] at hs; exact hS ℓ' hs
          · intro ℓ' v_shr hf'
            rw [hfind₂, hfind₁] at hf'
            obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
            exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
          · intro ℓ' u_pl hv_s hq' hS'
            obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
            have hfw' : ((Ω.set id_b v_rb₁).set id_l v_rl').findSharedLoanVal? ℓ' = some w := by
              rw [hfind₂, hfind₁]; exact hfw
            exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
              (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
          · intro ℓ' ℓ_pl hLe
            obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
            have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
            exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
              fun hc' => hnshr (hcls_back ℓ' hc'),
              fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
              hLeq⟩
        dsimp only [State.set]; iframe Henv' Habs' Hpool Hsb'
      · iexact Hwp

theorem reorg_endMutBorrow_env_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hna_loan : h_loan.insideAbs = Bool.false) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact endMutBorrow_nonAbs_same_nested_sound hwf hloan hbor hnotInBor hnotInAbs hna_loan
      hvalid hupd₁ hupd₂ hsize huniq hty hnoPending hr_eq
  · exact endMutBorrow_nonAbs_diff_nested_sound hwf hloan hbor hnotInBor hnotInAbs hna_loan
      hvalid hupd₁ hupd₂ hsize huniq hty hnoPending hr_eq

private theorem val_activeLoansMutData_eq (v : Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun p => (p.1, eraseTyData p.2)) := by
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, List.map_append] <;> simp [*]

private theorem val_countLoanMut_eq (ℓ : Loan) (v : Val) :
    v.countLoanMut ℓ = ((activeLoanMutTys v).map Prod.fst).count ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    by_cases h : ℓ' = ℓ
    · subst h; simp [Val.countLoanMut, activeLoanMutTys]
    · simp [Val.countLoanMut, activeLoanMutTys, h, Ne.symm h]
  | pair _ _ ih₀ ih₁ => simp [Val.countLoanMut, activeLoanMutTys, ih₀, ih₁, List.map_append, List.count_append]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.countLoanMut, activeLoanMutTys] using ih
  | _ => simp [Val.countLoanMut, activeLoanMutTys]

private theorem RegionAbs.loansMut_nodup_of_uniqueLoanMut {Ω : State} (hu : Ω.UniqueLoanMut)
    {A : RegionAbs} (hA : A ∈ Ω.abs) : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
  have hle_sum : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.sum := by
    intro x xs h; induction xs with
    | nil => cases h
    | cons _ _ ih => rcases List.mem_cons.mp h with rfl | h'; exact Nat.le_add_right _ _; exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
  have hcnt : ∀ ℓ', ((regionAbsLoanMutTys A).map Prod.fst).count ℓ' ≤ 1 := fun ℓ' => by
    have hsum := (hu ℓ').2.2.1
    dsimp only [State.absCountLoanMut] at hsum
    have hA_le := hle_sum (List.mem_map_of_mem hA (f := RegionAbs.countLoanMut ℓ'))
    have hce : A.countLoanMut ℓ' = ((regionAbsLoanMutTys A).map Prod.fst).count ℓ' := by
      dsimp only [RegionAbs.countLoanMut, regionAbsLoanMutTys]
      induction A.vals with
      | nil => simp
      | cons v vs ih => simp [val_countLoanMut_eq, List.map_append, List.count_append, ih]
    omega
  have hnodup_of_cnt : ∀ l : List Loan, (∀ y, l.count y ≤ 1) → l.Nodup := fun l => by
    induction l with
    | nil => intro _; exact .nil
    | cons x xs ih =>
      intro hc; rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun y => ?_⟩
      · have hcx := hc x; have hp := List.count_pos_iff.mpr hm; simp at hcx; omega
      · have hcy := hc y; simp only [List.count_cons] at hcy; split at hcy <;> omega
  exact hnodup_of_cnt _ hcnt

private theorem RegionAbs.endMutBorrow_split {A : RegionAbs} {idx : Nat} {v_rl v v_rl' : Val}
    {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hidx : A.vals[idx]? = some v_rl) (hvl : v_rl.lookup vh = some (.loanMut ℓ τ))
    (hvu : v_rl.update vh v = some v_rl') (hp : v.hasPlainTy τ = Bool.true) :
    let A' : RegionAbs := { A with vals := A.vals.set idx v_rl' }
    regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A ∧
    A'.numBorrowsMut = A.numBorrowsMut ∧
    (∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ') ∧
    (∀ ℓ', A'.containsLoanShr ℓ' = A.containsLoanShr ℓ') ∧
    ∃ L₁ L₂, regionAbsLoanMutTys A = L₁ ++ [(ℓ, τ)] ++ L₂ ∧ regionAbsLoanMutTys A' = L₁ ++ L₂ := by
  obtain ⟨_, q1, q2, q3, q4, l₁, l₂, hl1, hl2⟩ := Val.endMutBorrow_abs_split hvl hvu hp
  have hflat : ∀ {α : Type} (f : Val → List α) (vs : List Val) (i : Nat),
      vs[i]? = some v_rl → f v_rl' = f v_rl → (vs.set i v_rl').flatMap f = vs.flatMap f := by
    intro α f vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hany : ∀ (p : Val → Bool) (vs : List Val) (i : Nat),
      vs[i]? = some v_rl → p v_rl' = p v_rl → (vs.set i v_rl').any p = vs.any p := by
    intro p vs i; induction vs generalizing i <;> cases i <;> simp_all
  have hnb : (List.flatMap Val.activeBorrowsMut (A.vals.set idx v_rl')).length =
      (List.flatMap Val.activeBorrowsMut A.vals).length := by
    have hlen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
        (List.flatMap Val.activeBorrowsMut (vs.set i v_rl')).length =
          (List.flatMap Val.activeBorrowsMut vs).length := by
      intro vs i; induction vs generalizing i with
      | nil => intro h; cases h
      | cons _ _ ih => cases i with | zero => intro h; cases h; simp [List.length_append, q2] | succ j => intro h; simp [List.set, List.length_append, ih j h]
    exact hlen A.vals idx hidx
  have hls : ∃ L₁ L₂, List.flatMap activeLoanMutTys A.vals = L₁ ++ [(ℓ, τ)] ++ L₂ ∧
      List.flatMap activeLoanMutTys (A.vals.set idx v_rl') = L₁ ++ L₂ := by
    have hgen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
        ∃ L₁ L₂, List.flatMap activeLoanMutTys vs = L₁ ++ [(ℓ, τ)] ++ L₂ ∧
          List.flatMap activeLoanMutTys (vs.set i v_rl') = L₁ ++ L₂ := by
      intro vs i; induction vs generalizing i with
      | nil => intro h; cases h
      | cons x xs ih =>
        cases i with
        | zero => intro h; cases h; exact ⟨l₁, l₂ ++ List.flatMap activeLoanMutTys xs, by simp [hl1, List.append_assoc], by simp [hl2, List.append_assoc]⟩
        | succ j => intro h; obtain ⟨L₁, L₂, h₁, h₂⟩ := ih j h; exact ⟨activeLoanMutTys x ++ L₁, L₂, by simp [h₁, List.append_assoc], by simp [List.set, h₂, List.append_assoc]⟩
    exact hgen A.vals idx hidx
  exact ⟨hflat _ A.vals idx hidx q1, hnb, fun ℓ' => hany _ A.vals idx hidx (q3 ℓ'),
    fun ℓ' => hany _ A.vals idx hidx (q4 ℓ'), hls⟩

private theorem RegionAbs.loansMutData_eq (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with | nil => simp | cons _ _ ih => simp [val_activeLoansMutData_eq, List.map_append, ih]

private theorem RegionAbs.borrowsMutData_eq_map' (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]

private theorem RegionAbs.numLoansMut_eq (A : RegionAbs) :
    A.numLoansMut = (regionAbsLoanMutTys A).length := (regionAbsLoanMutTys_length A).symm

private theorem map_lookupLoanDataVal_cons
    {pre : List ((Loan × DataTy) × DataVal)} {xs : List (Loan × DataTy)} {ys : List DataVal}
    (hl : xs.length = ys.length) (hnd : (xs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ xs, ∀ q ∈ pre, q.1.1 ≠ p.1) :
    xs.map (lookupLoanDataVal (pre ++ xs.zip ys)) = ys := by
  induction xs generalizing pre ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases hl
  | cons p xs' ih =>
    cases ys with
    | nil => cases hl
    | cons y ys' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hhd : lookupLoanDataVal (pre ++ (p, y) :: xs'.zip ys') p = y := by
        have hpre : ∀ q ∈ pre, (if (q.1 == p) = Bool.true then some q.2 else none) = none := fun q hq => by
          have hne := hdisj p List.mem_cons_self q hq
          simp [beq_false_of_ne (fun he => hne (congrArg Prod.fst he))]
        have hfs : List.findSome? (fun (x : (Loan × DataTy) × DataVal) =>
            if (x.1 == p) = Bool.true then some x.2 else none) (pre ++ (p, y) :: xs'.zip ys') = some y := by
          clear ih hl hnd hdisj
          induction pre with
          | nil => simp
          | cons q _ ihp =>
            simp only [List.cons_append, List.findSome?]; rw [hpre q List.mem_cons_self]
            exact ihp fun q' hq' => hpre q' (List.mem_cons_of_mem _ hq')
        simp only [lookupLoanDataVal, hfs]
      have htl := @ih (pre ++ [(p, y)]) ys' hl hnd.2 fun p' hp' q hq => by
        rcases List.mem_append.mp hq with hqp | hqp
        · exact hdisj p' (List.mem_cons_of_mem _ hp') q hqp
        · simp only [List.mem_singleton] at hqp; subst hqp
          exact fun he => hnd.1 ⟨p', hp', he.symm⟩
      simp only [List.append_assoc, List.singleton_append] at htl
      simp only [List.zip_cons_cons] at hhd htl ⊢; simp only [List.map_cons, hhd, htl]

private theorem valAllSymBs_eq_nil_of_hasPlainTy {v : Val} {τ : Ty}
    (hp : v.hasPlainTy τ = Bool.true) : valAllSymBs v = [] := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    simpa [valAllSymBs] using ih hp.2
  | pair _ _ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    simp [valAllSymBs, ih₀ hp.1, ih₁ hp.2]
  | _ => simp [Val.hasPlainTy] at hp

theorem reorg_endMutBorrow_abs_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {A : RegionAbs} {absId : AbsId} {idx : Nat}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hia_loan : h_loan.insideAbs = Bool.true) (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain : v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hnonNestedSlot : isNestedMutSlot τ = Bool.false)
    (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false)
    (hroot : h_loan.root = .abs absId idx) (hfindA : Ω.findAbs? absId = some A)
    (hloanChild : ∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  obtain ⟨hlook₁, _, _, _, _, hfind₁, hfind₂⟩ := reorg_endMutBorrow_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have hns_bor : h_borrow.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hbor hupd₁
  obtain ⟨absId₀, idx₀, A₀, v_rl, v_rl', hr_l, hfind_A₁, hidx, _, hvl_l, hvu_l, rfl⟩ :=
    abs_lookup_update_of_insideAbs_true hia_loan hlook₁ hupd₂
  have hfind_A₀ : Ω.findAbs? absId₀ = some A₀ := by simpa [State.set, State.findAbs?] using hfind_A₁
  have hA₀_eq : absId₀ = absId ∧ idx₀ = idx ∧ A₀ = A := by
    rw [hroot] at hr_l; cases hr_l; rw [hfindA] at hfind_A₀; cases hfind_A₀; exact ⟨rfl, rfl, rfl⟩
  rcases hA₀_eq with ⟨h_id_eq, h_idx_eq, h_A_eq⟩
  subst absId₀; subst idx₀; subst A₀
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfindA
  have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfindA
  let A' : RegionAbs := { A with vals := A.vals.set idx v_rl' }
  have hfind_A' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findAbs? absId = some A' := by
    have hmap : ∀ {abs : List RegionAbs}, abs.find? (fun B => B.absId == absId) = some A →
        (abs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A.vals.set idx v_rl' } else B).find?
          (fun B => B.absId == absId) = some A' := by
      intro abs; induction abs with
      | nil => intro h; cases h
      | cons B _ ih =>
        intro h; simp only [List.find?_cons] at h
        cases hb : (B.absId == absId) with
        | true => rw [hb] at h; cases h; simp only [List.map_cons, List.find?_cons, hb, ↓reduceIte, A']
        | false => rw [hb] at h; simp only [List.map_cons, List.find?_cons, hb, Bool.false_eq_true, ↓reduceIte]; exact ih h
    exact hmap hfindA
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env,
        %hshr_abs, %hq, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hv_sb_nil : valAllSymBs v = [] := valAllSymBs_eq_nil_of_hasPlainTy hplain
  have hsb_perm : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Perm (stateValSymBs Ω) := by
    have h1 : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs (.borrowMut ℓ v)).Perm
        (stateValSymBs Ω ++ valAllSymBs (.bot (.refMut 0 v.ty))) :=
      stateValSymBs_update_env_diff' hnotInAbs hbor hupd₁
    simp only [valAllSymBs, hv_sb_nil, List.append_nil] at h1
    have hvl_perm : (valAllSymBs v_rl').Perm (valAllSymBs v_rl) := by
      simpa [valAllSymBs, hv_sb_nil] using valAllSymBs_update_perm hvl_l hvu_l
    have h2 : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Perm
        (stateValSymBs (Ω.set id_b v_rb₁)) := by
      dsimp only [stateValSymBs, State.updateAbsVals, State.set]
      refine List.Perm.append_left _ ?_
      have hflat : ∀ (xs : List RegionAbs),
          (xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A.vals.set idx v_rl' } else B).flatMap
            (fun B => B.vals.flatMap valAllSymBs) =
          (xs.flatMap fun B => if (B.absId == absId) = Bool.true then (A.vals.set idx v_rl').flatMap valAllSymBs
            else B.vals.flatMap valAllSymBs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons X _ ih =>
          simp only [List.map_cons, List.flatMap_cons]
          by_cases hX : X.absId = absId
          · simp only [beq_iff_eq.mpr hX, ↓reduceIte, ih]
          · simp only [beq_false_of_ne hX, Bool.false_eq_true, ↓reduceIte, ih]
      have hA_vals_perm : ((A.vals.set idx v_rl').flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) := by
        clear h1 hflat
        have hgen : ∀ (vs : List Val) (i : Nat), vs[i]? = some v_rl →
            ((vs.set i v_rl').flatMap valAllSymBs).Perm (vs.flatMap valAllSymBs) := by
          intro vs; induction vs with
          | nil => intro i hi; cases hi
          | cons _ _ ih => intro i hi; cases i with | zero => simp at hi; subst hi; exact hvl_perm.append_right _ | succ j => exact List.Perm.append_left _ (ih j hi)
        exact hgen A.vals idx hidx
      have hper_list : ∀ {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup → A ∈ xs →
          (xs.flatMap (fun B => if (B.absId == absId) = Bool.true then (A.vals.set idx v_rl').flatMap valAllSymBs
            else B.vals.flatMap valAllSymBs)).Perm (xs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
        intro xs hnd hm; induction xs with
        | nil => cases hm
        | cons X xs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [hAid, beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
            refine List.Perm.append hA_vals_perm ?_
            have hmap_ne : ∀ (l : List RegionAbs), (∀ B ∈ l, B.absId ≠ absId) →
                (l.flatMap fun B => if (B.absId == absId) = Bool.true then (A.vals.set idx v_rl').flatMap valAllSymBs
                  else B.vals.flatMap valAllSymBs) = l.flatMap fun B => B.vals.flatMap valAllSymBs := by
              intro l hl; induction l with
              | nil => rfl
              | cons Y _ ihy =>
                simp only [List.flatMap_cons, beq_false_of_ne (hl Y List.mem_cons_self),
                  Bool.false_eq_true, ↓reduceIte, ihy (fun Z hZ => hl Z (List.mem_cons_of_mem _ hZ))]
            rw [hmap_ne xs fun Z hZ he => hnd.1 (hAid ▸ he ▸ List.mem_map_of_mem hZ)]
          · have hX_ne : (X.absId == absId) = Bool.false :=
              beq_false_of_ne (fun he => hnd.1 (by rw [he, ← hAid]; exact List.mem_map_of_mem hm'))
            simp only [List.flatMap_cons, hX_ne, Bool.false_eq_true, ↓reduceIte]
            exact List.Perm.append_left _ (ih hnd.2 hm')
      rw [hflat]; exact hper_list habs_nodup hA
    exact h2.trans h1
  have hsb_nd' : (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))).Nodup :=
    hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')),
      (S_sym σ).isSome = Bool.true := fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym
      (stateValSymBs ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl'))) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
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
      ⟨%u_b_llbc, %hv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
    ihave Hvf_bor_u : (∃ v_in_llbc, ⌜u_b_llbc = .borrowMut (L ℓ) v_in_llbc⌝ ∗
        OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v v_in_llbc hv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_in_llbc, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases holeToITreeState_borrowMut_keep hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with ⟨%hfv_ret, Hvf_v⟩
    icases OwnValLoanFrac.ownPlainValTy_of_hasPlainTy hplain $$ Hvf_v with ⟨%hp_v, %hf_bor_emp, %hfl_bor_emp⟩
    have hf_b_ctx : fracsEnv id_b = FracMap.empty.add f_ctx_b := by rw [hf_b, hf_bor_emp]
    have hfl_b_ctx : loanFracsEnv id_b = FracMap.empty.add fl_ctx_b := by rw [hfl_b, hfl_bor_emp]
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars) (.refMut 0 v.ty) hv_v
    icases Hclose_vf_b $$ %(.bot (.refMut 0 v.ty)) %(.bot (toLLBCTy (.refMut 0 v.ty))) %hv_v %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
    have hhv_rb'_eq : hv_rb' = hv_rb := by rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_rb'
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    ihave Hmove : LLBC.Iris.LUpd γt M iprop((loc_b ↦llbc[γt] v_b_llbc') ∗ ((L ℓ) ↦mut[γt] v_in_llbc)) $$ [Hpt_b₀]
    · iapply (LLBC.Iris.reorg_detachMutBorrow hll_b hvu_b_llbc hsz_bot hns_b) $$ Hpt_b₀
    imod Hmove with ⟨Hpt_b', Hmut⟩
    have hA'_props := RegionAbs.endMutBorrow_split hidx hvl_l hvu_l hplain
    obtain ⟨hA'_bm, hA'_nb, hA'_br, hA'_ls, L₁, L₂, hL_A, hL_A'⟩ := hA'_props
    have hnd_A := RegionAbs.loansMut_nodup_of_uniqueLoanMut hwf.wf.uniqueLoanMut hA
    have hA_notStatic : A.isStatic = Bool.false := by
      have habsId : ∀ h : Hole, h.root = .abs absId idx → h.absId? = some absId := fun h hr => by
        induction h with
        | id _ => cases hr
        | abs _ _ => injection hr with h1 _; subst h1; rfl
        | step _ _ ih => exact ih hr
      simpa [Hole.insideStaticAbs, habsId h_loan hroot, hfindA] using hnotStatic
    have hA'_notStatic : A'.isStatic = Bool.false := hA_notStatic
    icases (OwnAbsListNested.focus_abs habs_nodup hA).1 $$ Habs with ⟨HabsA, HabsRest⟩
    irevert HabsA; dsimp only [OwnAbsEntryNested]; rw [hA_notStatic]; simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#HagA, %oldBack, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh_own, Hpmh_own, Hres_own, Hinterp⟩
    irevert Hinterp; dsimp only [InterpAbsNested]; iintro ⟨%hbr_old, Hinterp_both⟩
    have hbmd_eq : A'.borrowsMutData = A.borrowsMutData := by
      rw [RegionAbs.borrowsMutData_eq_map' A', RegionAbs.borrowsMutData_eq_map' A, hA'_bm]
    have hallOut_A' : A'.allOutSlotData = A.allOutSlotData := by
      simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.projBorrowsData,
        RegionAbs.pendingProjBorrowsData, hbmd_eq, A']
    let newBack : BackClosure Eff := fun remVals =>
      oldBack (A.inSlotData.map (lookupSlotDataVal (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip remVals)) ++
        remVals.drop A'.inSlotData.length)
    let ρ' := ρ.setBack absId newBack
    have hback_abs : ρ.getBack absId = some oldBack := hAid ▸ hv_back
    have hwp_eq : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      exact wpWithFail_applyReorgEndMutITree_abs _ M Φ_fail k ρ hf_v hfv_ret hr_l hfindA hloan hbor hupd₁ hupd₂ hfind_A' hback_abs Φ
    have hsym_ρ : ∀ σ, ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) := fun _ => rfl
    have hwf' := hwf.preserves_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
      (fun _ => hplain) huniq hty hnoPending (fun _ => hnonNestedSlot) hnotStatic (fun σ => (hsym_ρ σ).symm)
    have hback_ne : ∀ B : RegionAbs, B ∈ Ω.abs.filter (fun B => B.absId != A.absId) →
        ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hB
      simp [ρ', SemEnv.getBack_setBack, hAid ▸ hB.2]
    ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv id_b) (loanFracsEnv id_b) v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
    · dsimp only [ρ', SemEnv.setBack]; rw [hf_b_ctx, hfl_b_ctx]; iexact Hvf_b'
    have hρ_rb' : ρ'.vars.lookup? (identKey id_b) = some hv_rb := hρ_rb
    ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
    · iapply (OwnIdEntry.mk_some_loc hloc_b (fun _ => hρ_rb')) $$ Hpt_b' Hvf_b''
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hrest]
    · dsimp only [ρ', SemEnv.setBack]; iexact Hrest
    ihave Henv' : ([∗map] k ↦ w ∈ (Ω.set id_b v_rb₁).env, OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv k w) $$ [Hid_b' Hrest']
    · dsimp only [State.set]; iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2; iframe Hid_b' Hrest'
    ihave HabsRest' : OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut
        (Ω.abs.filter (fun B => B.absId != A.absId)) (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [HabsRest]
    · iapply (OwnAbsListNested.congr_env hback_ne) $$ HabsRest
    ihave HabsA' : OwnAbsEntryNested γt M L S S_sym ρ' ctx (fracsReq A.absId) (fracsOut A.absId)
        A' (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) $$ [Hraw Hpsh_own Hpmh_own Hres_own Hmut Hinterp_both]
    · dsimp only [OwnAbsEntryNested]; rw [hA'_notStatic]; simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl []
      · iapply (TriplesAddrAgree.mono (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl_l hvu_l
          (ShrSkelLe.of_noLoanShr (valHasNoLoanShr_of_canEndMutBor hvalid))))) $$ HagA
      iexists newBack, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
      isplitl []
      · ipureintro; refine ⟨by simp [ρ', A', hAid, SemEnv.getBack_setBack],
          fun ℓ' h => by rw [hA'_ls]; exact hq_req ℓ' h,
          fun e he aid haid i => happlied_no e he aid haid i,
          fun p hp => hexIn_mem p hp⟩
      iframe Hraw Hpsh_own Hpmh_own Hres_own; dsimp only [InterpAbsNested]
      isplitl []
      · ipureintro; intro ℓ'; rw [hA'_br]; exact hbr_old ℓ'
      isplit
      · iapply BI.and_elim_l $$ Hinterp_both
      icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
      iintro %remHVs %nestedIns %Φp %Ψ %ls_in ⟨%hrem, %hls_in⟩ Hwp_new Hinputs Hpmut Hpending_in Hchild_in
        Hch_s Hpm Hres_in HexIn_eval HexShr_in Hbag Hraw_in Hpsh Hpsi
      have hA'_in_len : A'.inSlotData.length = A'.numInSlots :=
        (RegionAbs.inSlotData_length A').trans (RegionAbs.numInSlots_eq A').symm
      have hA_in_len : A.inSlotData.length = A.numInSlots :=
        (RegionAbs.inSlotData_length A).trans (RegionAbs.numInSlots_eq A).symm
      have hrem_ge_in : A'.numInSlots ≤ remHVs.length := by
        rw [hrem]; simp only [RegionAbs.allInSlotData, List.length_append, hA'_in_len]; omega
      let inRem := remHVs.take A'.numInSlots
      let tail := remHVs.drop A'.numInSlots
      have hinRem_len : inRem.length = A'.numInSlots := List.length_take_of_le hrem_ge_in
      have hrem_split_in : remHVs = inRem ++ tail := (List.take_append_drop A'.numInSlots remHVs).symm
      let M₁ := L₁.map (fun p => (p.1, eraseTyData p.2))
      let M₂ := L₂.map (fun p => (p.1, eraseTyData p.2))
      let loanRem := inRem.take A'.numLoansMut
      let projRem := inRem.drop A'.numLoansMut
      let hvs₁ := loanRem.take M₁.length
      let hvs₂ := loanRem.drop M₁.length
      have hlen_A' : A'.numLoansMut = M₁.length + M₂.length := by
        rw [RegionAbs.numLoansMut_eq A', hL_A']; simp [M₁, M₂]
      have hnumIn_split : A'.numInSlots = A'.numLoansMut + (A.projs.filterMap AbsProj.projLoansSlotData?).length := by
        simp [RegionAbs.numInSlots_eq, A']
      have hrem_ge : A'.numLoansMut ≤ inRem.length := by rw [hinRem_len, hnumIn_split]; omega
      have hloanRem_len : loanRem.length = A'.numLoansMut := List.length_take_of_le hrem_ge
      have hrem_sum : loanRem.length = M₁.length + M₂.length := hloanRem_len.trans hlen_A'
      have hlen_hvs₁ : hvs₁.length = M₁.length := by simp [hvs₁, hrem_sum]
      have hlen_hvs₂ : hvs₂.length = M₂.length := by simp [hvs₂, hrem_sum]
      have hrem_split : loanRem = hvs₁ ++ hvs₂ := (List.take_append_drop M₁.length loanRem).symm
      have hM_A : A.loansMutData = M₁ ++ [(ℓ, eraseTyData τ)] ++ M₂ := by
        rw [RegionAbs.loansMutData_eq A, hL_A]; simp [M₁, M₂]
      have hM_A' : A'.loansMutData = M₁ ++ M₂ := by
        rw [RegionAbs.loansMutData_eq A', hL_A']; simp [M₁, M₂]
      let fullTable := ((ℓ, eraseTyData τ), hv_v) :: A'.loansMutData.zip loanRem
      let fullHVs := List.map (lookupLoanDataVal fullTable) A.loansMutData
      have hfull_len : fullHVs.length = A.numLoansMut := by
        simp [fullHVs, RegionAbs.numLoansMut_eq A, RegionAbs.loansMutData_eq A]
      have hfull_eq : fullHVs = hvs₁ ++ [hv_v] ++ hvs₂ := by
        have hnodup_swap : ∀ {α : Type} {xs₁ xs₂ : List α} {a : α},
            (xs₁ ++ a :: xs₂).Nodup → (a :: (xs₁ ++ xs₂)).Nodup := by
          intro α xs₁ xs₂ a; induction xs₁ with
          | nil => intro h; exact h
          | cons x xs ih =>
            intro h; rw [List.cons_append, List.nodup_cons] at h
            have hn₁ : ¬ x ∈ xs := fun hm => h.1 (List.mem_append_left _ hm)
            have hxa : x ≠ a := fun he => h.1 (List.mem_append_right _ (he ▸ List.mem_cons_self))
            have hn₂ : ¬ x ∈ xs₂ := fun hm => h.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
            obtain ⟨ha_n, hrest_n⟩ := List.nodup_cons.mp (ih h.2)
            refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hrest_n⟩⟩
            · rcases List.mem_cons.mp hm with rfl | hm'; exact hxa rfl; exact ha_n hm'
            · rcases List.mem_append.mp hm with hm' | hm'; exact hn₁ hm'; exact hn₂ hm'
        have hnd' : (ℓ :: ((M₁ ++ M₂).map Prod.fst)).Nodup := by
          have hnd_L : (L₁.map Prod.fst ++ ℓ :: L₂.map Prod.fst).Nodup := by simpa [hL_A, List.map_append] using hnd_A
          have hnd_sw := hnodup_swap hnd_L
          have hm1 : M₁.map Prod.fst = L₁.map Prod.fst := by simp [M₁, List.map_map, Function.comp]
          have hm2 : M₂.map Prod.fst = L₂.map Prod.fst := by simp [M₂, List.map_map, Function.comp]
          simpa [List.map_append, hm1, hm2] using hnd_sw
        have h12_eq := map_lookupLoanDataVal_cons (pre := [((ℓ, eraseTyData τ), hv_v)])
          (xs := M₁ ++ M₂) (ys := hvs₁ ++ hvs₂) (by simp [hlen_hvs₁, hlen_hvs₂])
          (List.nodup_cons.mp hnd').2 fun p hp q hq => by
            simp only [List.mem_singleton] at hq; subst hq
            exact fun he => (List.nodup_cons.mp hnd').1 (List.mem_map.mpr ⟨p, hp, he.symm⟩)
        have htable_eq : [((ℓ, eraseTyData τ), hv_v)] ++ (M₁ ++ M₂).zip (hvs₁ ++ hvs₂) = fullTable := by
          simp [fullTable, hM_A', hrem_split]
        rw [htable_eq, List.map_append] at h12_eq
        obtain ⟨hm1, hm2⟩ := List.append_inj h12_eq (by simp [hlen_hvs₁])
        have hhead : lookupLoanDataVal fullTable (ℓ, eraseTyData τ) = hv_v := by simp [lookupLoanDataVal, fullTable]
        simp only [fullHVs, hM_A, List.map_append, List.map_cons, List.map_nil, hm1, hm2, hhead]
      have hzip_inRem : A'.inSlotData.zip remHVs = A'.inSlotData.zip inRem := by
        have hz := @List.zip_append _ _ A'.inSlotData [] inRem tail (hA'_in_len.trans hinRem_len.symm)
        rw [List.append_nil, ← hrem_split_in, List.zip_nil_left, List.append_nil] at hz
        exact hz
      let allInsA := (fullHVs ++ projRem) ++ tail
      have hnew_back : newBack remHVs = oldBack allInsA := by
        dsimp only [newBack, allInsA]; congr 1
        rw [hA'_in_len]
        congr 1
        rw [hzip_inRem]
        have htable_slot : ((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip inRem =
            ([((SlotKey.loan ℓ, eraseTyData τ), hv_v)] ++
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem) ++
              A.projLoansData.zip projRem := by
          have hzip_sp : A'.inSlotData.zip inRem =
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem ++
              A.projLoansData.zip projRem := by
            have hrem_ap : inRem = loanRem ++ projRem := (List.take_append_drop A'.numLoansMut inRem).symm
            have hlen_l : (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).length = loanRem.length := by
              rw [List.length_map, RegionAbs.loansMutData_eq A', List.length_map, ← RegionAbs.numLoansMut_eq A']
              exact hloanRem_len.symm
            rw [RegionAbs.inSlotData, hrem_ap, List.zip_append hlen_l]; rfl
          simp [hzip_sp]
        have hin_nd := hwf.projWF.inSlotNodup A hA
        have hproj_nd : A.projLoansData.Nodup :=
          (List.nodup_append.mp (by simpa [RegionAbs.inSlotData] using hin_nd)).2.1
        have hdisj_proj : ∀ x ∈ A.projLoansData,
            ∀ q ∈ ([((SlotKey.loan ℓ, eraseTyData τ), hv_v)] ++
              (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem), q.1 ≠ x := by
          intro x hx q hq heq
          have hx_sp : ∃ σ t, x.1 = .symProj σ t := by
            simp only [RegionAbs.projLoansData, List.mem_filterMap] at hx
            obtain ⟨p, _, hp⟩ := hx; cases p <;> simp [AbsProj.projLoansSlotData?] at hp
            obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
          have hq_l : ∃ ℓ', q.1.1 = .loan ℓ' := by
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with rfl | hq'
            · exact ⟨ℓ, rfl⟩
            · have hq1 := List.of_mem_zip hq'; rw [List.mem_map] at hq1
              rcases hq1.1 with ⟨p, _, hp1⟩; exact ⟨p.1, by simp [← hp1]⟩
          rcases hx_sp with ⟨_, _, h1⟩; rcases hq_l with ⟨_, h2⟩; rw [← heq, h2] at h1; cases h1
        have hmap_proj : A.projLoansData.map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip inRem)) = projRem := by
          rw [htable_slot]
          simpa [List.append_nil] using map_lookupSlotDataVal_pfx_zip_append _ A.projLoansData projRem [] hdisj_proj hproj_nd (by
            have h1 := RegionAbs.numInSlots_eq A'
            simp only [List.length_drop, projRem, hinRem_len, h1, RegionAbs.projLoansData, A']; omega)
        have hmap_zip_loan : (A'.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).zip loanRem =
            (A'.loansMutData.zip loanRem).map (fun p => ((SlotKey.loan p.1.1, p.1.2), p.2)) := by
          clear hmap_proj htable_slot hdisj_proj
          generalize A'.loansMutData = ms; generalize loanRem = vs
          induction ms generalizing vs with | nil => simp | cons _ _ ih => cases vs with | nil => simp | cons _ _ => simp [ih]
        have hlookup_loan : ∀ (tbl_l : List ((Loan × DataTy) × DataVal)) (tbl_p : List ((SlotKey × DataTy) × DataVal)),
            (∀ q ∈ tbl_p, ∃ σ t, q.1.1 = .symProj σ t) → ∀ (p : Loan × DataTy),
              lookupSlotDataVal (tbl_l.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++ tbl_p)
                (SlotKey.loan p.1, p.2) = lookupLoanDataVal tbl_l p := by
          intro tbl_l tbl_p hp_sp p; induction tbl_l with
          | nil =>
            simp only [List.map_nil, List.nil_append, lookupSlotDataVal, lookupLoanDataVal]
            have hnone : tbl_p.findSome? (fun (x : (SlotKey × DataTy) × DataVal) =>
                if (x.1 == (SlotKey.loan p.1, p.2)) = Bool.true then some x.2 else none) = none := by
              clear hmap_proj htable_slot hdisj_proj hmap_zip_loan
              induction tbl_p with
              | nil => rfl
              | cons q _ ihq =>
                simp only [List.findSome?_cons]; obtain ⟨_, _, hqsp⟩ := hp_sp q List.mem_cons_self
                have hne : (q.1 == (SlotKey.loan p.1, p.2)) = Bool.false :=
                  beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hqsp] at this; cases this)
                rw [hne]; exact ihq (fun q' hq' => hp_sp q' (List.mem_cons_of_mem _ hq'))
            rw [hnone]; rfl
          | cons e _ ihe =>
            simp only [List.map_cons, List.cons_append, lookupSlotDataVal, lookupLoanDataVal, List.findSome?_cons]
            by_cases heq : e.1 = p
            · simp [heq]
            · have hf1 : (((SlotKey.loan e.1.1, e.1.2) == (SlotKey.loan p.1, p.2)) = Bool.false) :=
                beq_false_of_ne (fun h => by
                  rcases e with ⟨⟨_, _⟩, _⟩; rcases p with ⟨_, _⟩
                  injection h with h1 h2; cases SlotKey.loan.inj h1; cases h2; exact heq rfl)
              have hf2 : (e.1 == p) = Bool.false := beq_false_of_ne heq
              simpa [hf1, hf2, lookupSlotDataVal, lookupLoanDataVal] using ihe
        have hp_sp : ∀ q ∈ A.projLoansData.zip projRem, ∃ σ t, q.1.1 = .symProj σ t := by
          intro q hq; have hq1 := (List.of_mem_zip hq).1
          simp only [RegionAbs.projLoansData, List.mem_filterMap] at hq1
          obtain ⟨p, _, hp⟩ := hq1; cases p <;> simp [AbsProj.projLoansSlotData?] at hp
          obtain ⟨_, _, hp_eq⟩ := hp; exact ⟨_, _, by rw [← hp_eq]⟩
        have hmap_loans : (A.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), hv_v) :: A'.inSlotData.zip inRem)) = fullHVs := by
          rw [htable_slot, List.cons_append, hmap_zip_loan]
          change ((A.loansMutData.map (fun p => (SlotKey.loan p.1, p.2))).map
            (lookupSlotDataVal (fullTable.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++
              A.projLoansData.zip projRem))) = fullHVs
          rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
          exact hlookup_loan fullTable (A.projLoansData.zip projRem) hp_sp p
        simp only [RegionAbs.inSlotData, List.map_append, hmap_loans, hmap_proj]
      irevert Hwp_new; rw [hnew_back]; iintro Hwp_old
      have hlen_L₁_hvs₁ : L₁.length = hvs₁.length := by simp [M₁] at hlen_hvs₁; exact hlen_hvs₁.symm
      irevert Hinputs
      have hloan_rem_eq : remHVs.take A'.numLoansMut = hvs₁ ++ hvs₂ := by
        rw [hrem_split_in, List.take_append_of_le_length (by rw [hinRem_len, hnumIn_split]; omega)]
        exact hrem_split
      rw [hL_A', hloan_rem_eq]
      iintro Hinputs
      icases (absMutLoanInputsNested_split hlen_L₁_hvs₁) $$ Hinputs with ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, Hinp1, Hinp2⟩
      have hnon_τ : isNestedMutSlot τ = Bool.false := hnonNestedSlot
      ihave Hinputs_full : absMutLoanInputsNested γt L (regionAbsLoanMutTys A) fullHVs (n₁ ++ n₂) $$ [Hinp1 Hinp2 Hmut]
      · rw [hL_A, hfull_eq]
        iapply (absMutLoanInputsNested_insert_plain hnon_τ) $$ Hinp1 [Hmut] Hinp2
        iexists v_in_llbc; iframe Hmut; ipureintro; exact hp_v
      have hfull_proj_len : (fullHVs ++ projRem).length = A.numInSlots := by
        have hp_len : projRem.length = A.projLoansData.length := by
          simp only [projRem, List.length_drop, hinRem_len, hnumIn_split, RegionAbs.projLoansData]
          omega
        rw [List.length_append, hfull_len, hp_len]; exact (RegionAbs.numInSlots_eq A).symm
      have hfull_in_len : allInsA.length = (A.allInSlotData ctx.edgeChildTys).length := by
        have htail_len : tail.length = (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).length := by
          simp only [tail, List.length_drop, hrem, RegionAbs.allInSlotData, List.length_append, hA'_in_len]
          have hp_eq : A'.pendingProjLoansData = A.pendingProjLoansData := rfl
          have hc_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
          rw [hp_eq, hc_eq]; omega
        dsimp only [allInsA]
        simp only [RegionAbs.allInSlotData, List.length_append, hA_in_len]
        simp only [List.length_append] at hfull_proj_len htail_len
        omega
      have htake_full : allInsA.take A.numLoansMut = fullHVs := by
        dsimp only [allInsA]; rw [List.append_assoc, List.take_left' hfull_len]
      have hdrop_full : (allInsA.drop A.numLoansMut).take A.projLoansData.length = projRem := by
        dsimp only [allInsA]; rw [List.append_assoc, List.drop_left' hfull_len]
        exact List.take_left' (by
          simp only [projRem, List.length_drop, hinRem_len, hnumIn_split, RegionAbs.projLoansData]; omega)
      have hpend_drop_A : (allInsA.drop A.numInSlots).take A.pendingProjLoansData.length =
          (remHVs.drop A'.numInSlots).take A'.pendingProjLoansData.length := by
        dsimp only [allInsA]; rw [List.drop_left' hfull_proj_len]; rfl
      have hchild_drop_A : allInsA.drop (A.numInSlots + A.pendingProjLoansData.length) =
          remHVs.drop (A'.numInSlots + A'.pendingProjLoansData.length) := by
        dsimp only [allInsA]
        rw [← List.drop_drop, List.drop_left' hfull_proj_len]
        rw [← List.drop_drop]; rfl
      have hproj_drop_A' : (remHVs.drop A'.numLoansMut).take A'.projLoansData.length = projRem := by
        rw [hrem_split_in, List.drop_append_of_le_length (by rw [hinRem_len, hnumIn_split]; omega)]
        exact List.take_left' (by
          simp only [List.length_drop, hinRem_len, hnumIn_split, RegionAbs.projLoansData, A']; omega)
      have hchildOut_eq : ∀ pid cid j_slot t,
          lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allInsA)
            (SlotKey.childOut pid cid j_slot, t) =
          lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remHVs)
            (SlotKey.childOut pid cid j_slot, t) := fun pid cid j_slot t => by
        have hno_in : ∀ (X : RegionAbs) (vs : List DataVal),
            ∀ e ∈ X.inSlotData.zip vs, e.1.1 ≠ SlotKey.childOut pid cid j_slot := by
          intro X vs e he
          have he1 := (List.of_mem_zip he).1
          simp only [RegionAbs.inSlotData, List.mem_append, List.mem_map] at he1
          rcases he1 with ⟨p, _, hp_eq⟩ | hp_mem
          · rw [← hp_eq]; intro h; cases h
          · simp only [RegionAbs.projLoansData, List.mem_filterMap] at hp_mem
            obtain ⟨p, _, hp_p⟩ := hp_mem; cases p <;> simp [AbsProj.projLoansSlotData?] at hp_p
            obtain ⟨_, _, hp_eq⟩ := hp_p; rw [← hp_eq]; intro h; cases h
        have hzipA : (A.allInSlotData ctx.edgeChildTys).zip allInsA =
            A.inSlotData.zip (fullHVs ++ projRem) ++
              (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tail := by
          dsimp only [allInsA]
          rw [RegionAbs.allInSlotData, List.append_assoc]
          exact @List.zip_append _ _ A.inSlotData (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys)
            (fullHVs ++ projRem) tail (hA_in_len.trans hfull_proj_len.symm)
        have hzipA' : (A'.allInSlotData ctx.edgeChildTys).zip remHVs =
            A'.inSlotData.zip inRem ++
              (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tail := by
          rw [hrem_split_in, RegionAbs.allInSlotData, List.append_assoc]
          exact @List.zip_append _ _ A'.inSlotData (A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys)
            inRem tail (hA'_in_len.trans hinRem_len.symm)
        have hdrop_pfx : ∀ (pfx suf : List ((SlotKey × DataTy) × DataVal)),
            (∀ e ∈ pfx, e.1.1 ≠ SlotKey.childOut pid cid j_slot) →
            lookupSlotDataVal (appliedTable ++ (pfx ++ suf)) (SlotKey.childOut pid cid j_slot, t) =
            lookupSlotDataVal (appliedTable ++ suf) (SlotKey.childOut pid cid j_slot, t) := by
          intro pfx suf hno
          dsimp only [lookupSlotDataVal]
          have hpfx_none : pfx.findSome? (fun x =>
              if (x.1 == (SlotKey.childOut pid cid j_slot, t)) = true then some x.2 else none) = none := by
            induction pfx with
            | nil => rfl
            | cons e es ih =>
              simp only [List.findSome?_cons]
              have hne : (e.1 == (SlotKey.childOut pid cid j_slot, t)) = Bool.false :=
                beq_false_of_ne (fun he => hno e List.mem_cons_self (congrArg Prod.fst he))
              simp only [hne]; exact ih (fun e' he' => hno e' (List.mem_cons_of_mem _ he'))
          rw [List.findSome?_append, List.findSome?_append, List.findSome?_append, hpfx_none, Option.none_or]
        rw [hzipA, hzipA', hdrop_pfx _ _ (hno_in A _), hdrop_pfx _ _ (hno_in A' _)]
      ihave Hinputs_full' : absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allInsA.take A.numLoansMut) (n₁ ++ n₂) $$ [Hinputs_full]
      · rw [htake_full]; iexact Hinputs_full
      ihave Hpmut' : absProjMutInputs γt S_sym A.projs
          ((allInsA.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmut]
      · rw [hdrop_full, ← hproj_drop_A']; iexact Hpmut
      ihave Hpending_in' : absPendingProjInputs γt ctx A.projs
          ((allInsA.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpending_in]
      · rw [hpend_drop_A]; iexact Hpending_in
      ihave Hchild_in' : absChildOutInputs ctx A.absId A.waitsOn
          (allInsA.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hchild_in]
      · rw [hchild_drop_A]; iexact Hchild_in
      ihave HexIn_eval' : extraInsEval ctx A.absId (edgesExtraIns edges A.absId)
          (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allInsA) $$ [HexIn_eval]
      · rw [extraInsEval_congr_table ctx A.absId (t₀ := appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remHVs)
          (t₁ := appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allInsA) fun p _ => by
            dsimp only [extractChildVals]
            apply List.map_congr_left
            intro ⟨sk, t_c⟩ hsk
            obtain ⟨idx_c, _, heq⟩ := List.mem_mapIdx.mp hsk
            injection heq with hsk_eq _
            rw [← hsk_eq]
            exact (hchildOut_eq p.1 A.absId idx_c _).symm]
        iexact HexIn_eval
      ihave Hres_vs : (|={M}=> ∃ allOuts ls_out,
          ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
            ls_out.Nodup ∧ (∀ ℓ', (fracsOut A.absId ℓ').isSome = Bool.true → ℓ' ∈ ls_out)⌝ ∗
          Ψ allOuts ∗
          absMutBorrowOutputsNested γt L ctx (regionAbsBorrowMutTys A)
            ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
          absProjMutOutputs γt S_sym A.projs
            (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
          absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allInsA)
            A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
          absNestedLoanResiduals ctx (regionAbsLoanMutTys A)
            (allInsA.take A.numLoansMut) (n₁ ++ n₂) ∗
          absChildOutOutputs ctx A.absId (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
          absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
          shrTokBag γt L S (fracsOut A.absId) ls_out ∗
          absProjShrOutputs γt S_sym A.projs ∗
          extraOutsEval ctx A.absId (edgesExtraOuts edges A.absId) (allOuts.drop A.allOutSlotData.length) ∗
          extraShrEval (edgesExtraShrOuts edges A.absId)) $$
          [Hinterp_fn Hwp_old Hinputs_full' Hpmut' Hpending_in' Hchild_in' Hch_s Hpm Hres_in HexIn_eval' HexShr_in Hbag Hraw_in Hpsh Hpsi]
      · iapply Hinterp_fn $$ %allInsA %(n₁ ++ n₂) %Φp %Ψ %ls_in %⟨hfull_in_len, hls_in⟩
          Hwp_old Hinputs_full' Hpmut' Hpending_in' Hchild_in' Hch_s Hpm Hres_in HexIn_eval' HexShr_in Hbag Hraw_in Hpsh Hpsi
      imod Hres_vs with ⟨%allOuts, %ls_out, ⟨%hout_len, %hls_out⟩,
        HΨ, Hkp, Hpout, Hpend_out, Hres_out, Hrem_abs, Hch_so, Hbag_out, Hpso, HexOut_eval, HexShr_out⟩
      have hpend_out_congr : absPendingProjOutputs (GF := GF) γt M ctx
          (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allInsA) A.projs
          ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
          absPendingProjOutputs γt M ctx
          (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remHVs) A.projs
          ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
        refine absPendingProjOutputs_congr_inTable fun _ τ_p _ k_slot _ hk => ?_
        obtain ⟨pid, cid, j_slot, rfl⟩ := hloanChild _ _ hk
        exact (hchildOut_eq pid cid j_slot (eraseTyData τ_p)).symm
      have hA'_nout : A'.numOutSlots = A.numOutSlots := by simp [RegionAbs.numOutSlots_eq, hA'_nb, A']
      have hchild_A' : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
      imodintro; iexists allOuts, ls_out
      isplitl []; · ipureintro; exact ⟨hout_len.trans (by rw [hallOut_A', hchild_A']), hls_out⟩
      rw [hallOut_A', hA'_bm, hA'_nb, hA'_nout]
      iframe HΨ Hkp Hpout Hrem_abs Hch_so Hbag_out Hpso HexOut_eval HexShr_out
      isplitl [Hpend_out]
      · rw [← hpend_out_congr]; iexact Hpend_out
      · irevert Hres_out
        rw [htake_full, hL_A, hfull_eq]
        iintro Hres_out
        rw [hn_eq]
        iapply (absNestedLoanResiduals_remove_plain hnon_τ hlen_L₁_hvs₁ hn_len)
        iexact Hres_out
    ihave Habs' : OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut
        ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [HabsA' HabsRest']
    · dsimp only [State.updateAbsVals, State.set]; rw [← hAid]
      iapply (OwnAbsListNested.updateAbsVals habs_nodup hA).2; iframe HabsA' HabsRest'
    rw [hwp_eq]; iapply LLBC.Iris.LUpd_intro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · unfold OwnStateNestedBaseFrameAt OwnStateNested
      iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      have hExt' : ExtSymCtxPin S_sym_ext S_sym ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')) :=
        ExtSymCtxPin.of_update₂' hExt hupd₁ hupd₂ (fun _ _ _ => rfl)
          (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
            hnv (EnvStateITree.containsValsSym_of_lookup hbor (by simp [Val.containsSym, hvc])))
          (fun _ _ _ _ _ => rfl)
      have hfold_env : foldEnvFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).env fracsEnv =
          foldEnvFrac Ω.env fracsEnv := by
        have hfeq : (fun id' => if (id' == id_b) = Bool.true then fracsEnv id_b else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases h : id' = id_b <;> simp [h]
        have hstep := foldEnvFrac_set_of_some (w := v_rb₁) fracsEnv (fracsEnv id_b) hget_b
        rw [hfeq] at hstep; dsimp only [State.updateAbsVals, State.set]; rw [hstep, ← foldEnvFrac_delete fracsEnv hget_b]
      have hfold_l_env : foldEnvFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).env loanFracsEnv =
          foldEnvFrac Ω.env loanFracsEnv := by
        have hfeq : (fun id' => if (id' == id_b) = Bool.true then loanFracsEnv id_b else loanFracsEnv id') = loanFracsEnv :=
          funext fun id' => by by_cases h : id' = id_b <;> simp [h]
        have hstep := foldEnvFrac_set_of_some (w := v_rb₁) loanFracsEnv (loanFracsEnv id_b) hget_b
        rw [hfeq] at hstep; dsimp only [State.updateAbsVals, State.set]; rw [hstep, ← foldEnvFrac_delete loanFracsEnv hget_b]
      have hfold_abs : foldAbsFrac ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs fracsOut =
          foldAbsFrac Ω.abs fracsOut := by
        dsimp only [State.updateAbsVals, State.set]; exact foldAbsFrac_updateAbsVals fracsOut absId _
      have habs_nodup' : (List.map RegionAbs.absId
          ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs).Nodup := by
        have hmap : List.map RegionAbs.absId ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs =
            List.map RegionAbs.absId Ω.abs := by
          dsimp only [State.updateAbsVals, State.set]; rw [List.map_map]; congr 1; funext B
          dsimp only [Function.comp]; cases (B.absId == absId) <;> rfl
        rw [hmap]; exact habs_nodup
      have ⟨_, hv_no_cs⟩ := canEndMutBor_noLoanShr hvalid
      have hcs_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
        Val.containsLoanShr_update_self_eq hvl_b hvu_b (fun ℓ'' => by simp [Val.containsLoanShr, hv_no_cs ℓ''])
          (fun _ => by simp [Val.containsLoanShr])
      have hcls_back : ∀ ℓ', ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).containsLoanShr ℓ' →
          Ω.containsLoanShr ℓ' := by
        rintro ℓ' (⟨id', u', hg', hcs⟩ | ⟨B, hB, hcs⟩)
        · change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hidb : id' = id_b
          · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs; exact .inl ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hidb] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · dsimp only [State.updateAbsVals, State.set] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA (hBid.trans hAid.symm)
            rw [hBA] at hcs; simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcs
            have hcs' : A'.containsLoanShr ℓ' = Bool.true := hcs
            rw [hA'_ls] at hcs'; exact .inr ⟨A, hA, hcs'⟩
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs; exact .inr ⟨B₀, hB₀, hcs⟩
      have hproj_dom' : ∀ B ∈ ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).abs,
          ∀ p ∈ B.projs, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
        intro B hB p hp hnp
        dsimp only [State.updateAbsVals, State.set] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId == absId
        · simp only [hBeq, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp hnp
        · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_dom B₀ hB₀ p hp hnp
      have hedges' : HandoffEdgesWF ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')) edges := by
        intro e he; obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hedges e he
        dsimp only [State.updateAbsVals, State.set]
        refine ⟨⟨_, List.mem_map_of_mem hP, by split <;> simp [hPid]⟩,
          ⟨_, List.mem_map_of_mem hC, by split <;> simp [hCid], by split <;> exact hmem⟩⟩
      isplitl []; · ipureintro; exact hExt'
      iexists edges
      isplitl []
      · ipureintro
        refine ⟨⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' (hcls_back ℓ' hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, ?_⟩, hedges'⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; rw [hfold_env, hfold_l_env, hfold_abs]
          change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hidb : id' = id_b
          · subst hidb; rw [State.set_self] at hg'; cases hg'; rw [hcs_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hidb] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; rw [hfold_env, hfold_abs]
          dsimp only [State.updateAbsVals, State.set] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA (hBid.trans hAid.symm)
            rw [hBA] at hcs ⊢; simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcs ⊢
            have hcs' : A'.containsLoanShr ℓ' = Bool.true := hcs
            rw [hA'_ls] at hcs'; rw [← hAid]; exact hshr_abs ℓ' A hA hcs'
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hcs ⊢; exact hshr_abs ℓ' B₀ hB₀ hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨endMutBorrow_containsBorrowShrRes_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hbr_q,
            fun hc' => hnoc (hcls_back ℓ' hc'), by rw [hfold_env, hfold_abs]; exact hft⟩
        · intro ℓ' hs; rw [hfold_env, hfold_abs] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'
          rw [hfind₂, hfind₁] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun σ _ => hsym_ρ σ) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          have hfw' : ((Ω.set id_b v_rb₁).updateAbsVals absId (A.vals.set idx v_rl')).findSharedLoanVal? ℓ' = some w := by
            rw [hfind₂, hfind₁]; exact hfw
          exact ⟨w, hfw', EvalValData.congr_findSharedLoanVal?_sym
            (fun ℓ'' => (hfind₂ ℓ'').trans (hfind₁ ℓ'')) (fun σ => (hsym_ρ σ).symm) hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnmut (heq ▸ endMutBorrow_hasLoanMut hloan)
          exact ⟨endMutBorrow_containsLoan_fwd hwf.wf.allUniqueAbs hbor hnotInAbs hlook₁ hupd₁ hupd₂ hne_ℓ hcl,
            fun hc' => hnshr (hcls_back ℓ' hc'),
            fun hcm' => hnmut (endMutBorrow_containsLoanMut_back hwf.wf.allUniqueAbs hbor hnotInAbs hvalid hlook₁ hupd₁ hupd₂ hcm'),
            hLeq⟩
        · intro P hP
          dsimp only [State.updateAbsVals, State.set] at hP
          obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
          have hP_id : (if (P₀.absId == absId) = Bool.true then { P₀ with vals := A.vals.set idx v_rl' } else P₀).absId = P₀.absId := by
            split <;> rfl
          have hP_eo : (if (P₀.absId == absId) = Bool.true then { P₀ with vals := A.vals.set idx v_rl' } else P₀).edgeOutTys = P₀.edgeOutTys := by
            split <;> rfl
          have hP_eof : ∀ cid, (if (P₀.absId == absId) = Bool.true then { P₀ with vals := A.vals.set idx v_rl' } else P₀).edgeOutTysFor cid =
              P₀.edgeOutTysFor cid := fun cid => by
            dsimp only [RegionAbs.edgeOutTysFor]; rw [hP_eo]
          have hP_cons : (if (P₀.absId == absId) = Bool.true then { P₀ with vals := A.vals.set idx v_rl' } else P₀).consumers = P₀.consumers := by
            dsimp only [RegionAbs.consumers]; rw [hP_eo]
          obtain ⟨hnd_p, hiff_p, hct_p, hc_p⟩ := hdag P₀ hP₀
          refine ⟨by rwa [hP_id], fun cid => ?_, fun cid => by rw [hP_id, hP_eof]; exact hct_p cid,
            by rw [hP_id, hP_cons]; exact hc_p⟩
          rw [hP_id, hiff_p cid]
          constructor
          · rintro ⟨C₀, hC₀, rfl, hw₀⟩
            refine ⟨if (C₀.absId == absId) = Bool.true then { C₀ with vals := A.vals.set idx v_rl' } else C₀,
              List.mem_map_of_mem hC₀, ?_, ?_⟩
            · split <;> rfl
            · split <;> exact hw₀
          · rintro ⟨C, hC, rfl, hw⟩
            obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
            refine ⟨C₀, hC₀, ?_, ?_⟩
            · split <;> rfl
            · split at hw <;> exact hw
      dsimp only [State.set, State.updateAbsVals]; iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

theorem reorg_endMutBorrow_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω₁ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false) (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁) (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω) (hty : EqUpToRegions (stateValTy Ω v) τ)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hnonNestedSlot : h_loan.insideAbs = Bool.true → isNestedMutSlot τ = Bool.false)
    (hnotStatic : h_loan.insideStaticAbs Ω = Bool.false)
    (hctx : UniversalNestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  cases hia : h_loan.insideAbs with
  | false =>
    exact reorg_endMutBorrow_env_nested_sound hwf hloan hbor hnotInBor hnotInAbs hia
      hvalid hupd₁ hupd₂ hsize huniq hty hnoPending
  | true =>
    have hlo := hloan
    rw [State.lookup_eq_root_valLookup] at hlo
    cases hr : h_loan.root with
    | id id₀ =>
      have hinside : ∀ h : Hole, h.root = .id id₀ → h.insideAbs = Bool.false := fun h => by
        induction h with
        | id _ => intro; rfl
        | abs _ _ => intro he; cases he
        | step h _ ih => intro he; exact ih (by simpa [Hole.root] using he)
      have : h_loan.insideAbs = Bool.false := hinside h_loan hr
      rw [hia] at this; cases this
    | abs absId idx =>
      rw [hr] at hlo; dsimp only [Hole.ofRoot, State.lookup] at hlo
      cases hf : Ω.findAbs? absId with
      | none => simp [hf] at hlo
      | some A =>
        exact reorg_endMutBorrow_abs_nested_sound hwf hloan hbor hnotInBor hnotInAbs hia
          hvalid hupd₁ hupd₂ hsize (hplain_abs hia) huniq hty hnoPending (hnonNestedSlot hia) hnotStatic hr hf
          hctx.loanChildSlot_isChildOut

end NestedEndMutHelpers

end LeanDev.LLBCSharp.IrisWP