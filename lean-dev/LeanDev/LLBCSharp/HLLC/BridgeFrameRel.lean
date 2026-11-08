import LeanDev.LLBCSharp.HLLC.BridgeRefinement
import LeanDev.LLBCSharp.SubstAndFrame.Frame
import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation

/-!
# Call-Frame Lifting of HLLC Expression, Refinement, and Reorganization Judgments

Lifts `TranslateValHLLC`, `HoleOrValToExprHLLC`, `BindShrReleasesHLLC`, `ContWellTyped`,
`StateRelHLLC` (atomic + full + `eval_hllc_of_callFrame`), and `ReorgHLLCM` (atomic + full +
step combinators) onto `Ω_f.union (Ω.applySubst sub)` under `CallFrameSubst sub Ω_init Ω_f`.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `IdSubst.OrderPreserving` Helpers -/

abbrev StrictMono {α β : Type} [LT α] [LT β] (f : α → β) : Prop :=
  ∀ ⦃a b⦄, a < b → f a < f b

theorem IdSubst.OrderPreserving.of_var_id_strictMono {sub : IdSubst}
    (hvar : sub.var = id) (hmono : StrictMono sub.unnamed) : sub.OrderPreserving := by
  refine IdSubst.OrderPreserving.ofMonotoneUnnamed (fun x y => by simp [hvar]) (fun (u₁ u₂ : Nat) => ?_)
  change compareOfLessAndEq (sub.unnamed u₁) (sub.unnamed u₂) = compareOfLessAndEq u₁ u₂
  unfold compareOfLessAndEq
  by_cases hlt : u₁ < u₂
  · simp [hlt, hmono hlt]
  · by_cases heq : u₁ = u₂
    · subst heq; simp
    · have hgt : u₂ < u₁ := by omega
      have hgt' : sub.unnamed u₂ < sub.unnamed u₁ := hmono hgt
      have hlt' : ¬ sub.unnamed u₁ < sub.unnamed u₂ := Nat.lt_asymm hgt'
      have heq' : sub.unnamed u₁ ≠ sub.unnamed u₂ := Nat.ne_of_gt hgt'
      simp [hlt, heq, hlt', heq']

/-- Gives `(IdSubst.callFrame B).OrderPreserving` as
    `IdSubst.OrderPreserving.of_var_id_two_mul_add B rfl rfl` without importing `CallSymbolic`. -/
theorem IdSubst.OrderPreserving.of_var_id_two_mul_add {sub : IdSubst} (B : Nat)
    (hvar : sub.var = id) (hunn : sub.unnamed = fun u => 2 * u + B) : sub.OrderPreserving :=
  IdSubst.OrderPreserving.of_var_id_strictMono hvar (fun _ _ h => by simp [hunn]; omega)

theorem IdSubst.OrderPreserving.withAbsId_loan {sub : IdSubst}
    (h : sub.OrderPreserving) (f_abs : AbsId → AbsId) (f_loan : Loan → Loan) :
    ({ sub with absId := f_abs, loan := f_loan } : IdSubst).OrderPreserving := by
  intro i₁ i₂
  have eq₁ : ({ sub with absId := f_abs, loan := f_loan } : IdSubst).applyIdent i₁ = sub.applyIdent i₁ := by
    cases i₁ <;> rfl
  have eq₂ : ({ sub with absId := f_abs, loan := f_loan } : IdSubst).applyIdent i₂ = sub.applyIdent i₂ := by
    cases i₂ <;> rfl
  rw [eq₁, eq₂]
  exact h i₁ i₂

/-! ## 2. Framing `TranslateValHLLC`, `HoleOrValToExprHLLC`, and `BindShrReleasesHLLC` -/

theorem AtMostOneOf.of_union_right {cnt : Val → Nat} {Ω₁ Ω₂ : State}
    (hamo : AtMostOneOf cnt (Ω₁.union Ω₂)) : AtMostOneOf cnt Ω₂ := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_le : absSumCnt cnt Ω₂.abs ≤ absSumCnt cnt (Ω₁.union Ω₂).abs := by
    simp [State.union_abs, absSumCnt_append]
  refine ⟨fun id v hg => hcnt id v (State.union_apply_of_right_some hg),
    fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp =>
      hpair id₁ id₂ v₁ v₂ hne (State.union_apply_of_right_some hg₁)
        (State.union_apply_of_right_some hg₂) hp,
    by omega, fun ⟨⟨id, v, hg, hp⟩, ha⟩ =>
      hcross ⟨⟨id, v, State.union_apply_of_right_some hg, hp⟩, by omega⟩⟩

theorem AtMostOneOf.of_applySubst_countLoanShr {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr (sub.loan ℓ)) (Ω.applySubst sub)) :
    AtMostOneOf (Val.countLoanShr ℓ) Ω := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt (Val.countLoanShr (sub.loan ℓ)) (Ω.applySubst sub).abs =
      absSumCnt (Val.countLoanShr ℓ) Ω.abs := by
    simp only [absSumCnt, listSumCnt, State.applySubst_abs, List.map_map]
    congr 2; funext A
    simp only [Function.comp_apply, RegionAbs.applySubst, List.map_map]
    congr 2; funext v; exact Val.countLoanShr_applySubst hinj.loan ℓ v
  refine ⟨?_, ?_, by omega, ?_⟩
  · intro id v hg
    have hg' : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
      rw [State.applySubst_apply hinj, hg]; rfl
    simpa [Val.countLoanShr_applySubst hinj.loan] using hcnt _ _ hg'
  · intro id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp
    have hg₁' : (Ω.applySubst sub) (sub.applyIdent id₁) = some (v₁.applySubst sub) := by
      rw [State.applySubst_apply hinj, hg₁]; rfl
    have hg₂' : (Ω.applySubst sub) (sub.applyIdent id₂) = some (v₂.applySubst sub) := by
      rw [State.applySubst_apply hinj, hg₂]; rfl
    have hne' : sub.applyIdent id₁ ≠ sub.applyIdent id₂ := fun h => hne (hinj.applyIdent h)
    rw [← Val.countLoanShr_applySubst hinj.loan ℓ v₁] at hp
    simpa [Val.countLoanShr_applySubst hinj.loan] using hpair _ _ _ _ hne' hg₁' hg₂' hp
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    have hg' : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
      rw [State.applySubst_apply hinj, hg]; rfl
    rw [← Val.countLoanShr_applySubst hinj.loan ℓ v] at hp
    exact hcross ⟨⟨_, _, hg', hp⟩, by omega⟩

theorem State.UniqueLoanShr.of_union_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_f Ω : State} (huniq_fr : (Ω_f.union (Ω.applySubst sub)).UniqueLoanShr) :
    Ω.UniqueLoanShr :=
  fun ℓ => AtMostOneOf.of_applySubst_countLoanShr hinj
    (AtMostOneOf.of_union_right (huniq_fr (sub.loan ℓ)))

theorem TranslateValHLLC.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    (huniq_fr : (Ω_f.union (Ω.applySubst sub)).UniqueLoanShr)
    {v : Val} {e : HLLC.Expr} (htr : TranslateValHLLC Ω v e) :
    TranslateValHLLC (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (e.applySubst sub) := by
  have hinj := hcall.inj
  have huniq : Ω.UniqueLoanShr := State.UniqueLoanShr.of_union_applySubst hinj huniq_fr
  exact (htr.applySubst (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq)).union_right
    (fun _ _ hf => hcall.findSharedLoanVal?_union_right hinv huniq hf)

theorem HoleOrValToExprHLLC.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hdom : ∀ x, Ω (.var x) = none ↔ Ω_init (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    (huniq_fr : (Ω_f.union (Ω.applySubst sub)).UniqueLoanShr)
    {h : Hole} {v : Val} {e : HLLC.Expr}
    (hlook_some : ∃ w, Ω.lookup h = some w)
    (htr : HoleOrValToExprHLLC Ω h v e) :
    HoleOrValToExprHLLC (Ω_f.union (Ω.applySubst sub))
      (h.applySubst sub) (v.applySubst sub) (e.applySubst sub) := by
  have hinj := hcall.inj
  have huniq : Ω.UniqueLoanShr := State.UniqueLoanShr.of_union_applySubst hinj huniq_fr
  obtain ⟨w, hlook⟩ := hlook_some
  have hlook_eq : (Ω_f.union (Ω.applySubst sub)).lookup (h.applySubst sub) =
      (Ω.applySubst sub).lookup (h.applySubst sub) := by
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    rw [State.lookup_union_right (hcall.disjoint hdom) hlook_sub, hlook_sub]
  exact (htr.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq)).union_right
    hlook_eq (fun _ _ hf => hcall.findSharedLoanVal?_union_right hinv huniq hf)

theorem BindShrReleasesHLLC.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    (huniq_fr : (Ω_f.union (Ω.applySubst sub)).UniqueLoanShr)
    {absId : AbsId} {shrPairs : List (Unnamed × Loan × Ty)} {k k_out : HLLC.Expr}
    (hb : BindShrReleasesHLLC (Ω.removeAbs absId) shrPairs k k_out) :
    BindShrReleasesHLLC ((Ω_f.union (Ω.applySubst sub)).removeAbs (sub.absId absId))
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ)))
      (k.applySubst sub) (k_out.applySubst sub) := by
  have hinj := hcall.inj
  have huniq : Ω.UniqueLoanShr := State.UniqueLoanShr.of_union_applySubst hinj huniq_fr
  have huniq_rem : (Ω.removeAbs absId).UniqueLoanShr := fun ℓ => (huniq ℓ).of_removeAbs absId
  rw [State.union_removeAbs_right (hcall.freshAbsId absId), ← State.applySubst_removeAbs hinj.absId]
  induction hb with
  | nil k₀ => exact .nil (k₀.applySubst sub)
  | cons he _ ih =>
    have he_sub := he.applySubst (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq_rem)
    have he_u := he_sub.union_right (Ω₁ := Ω_f) (fun ℓ' w hf => by
      obtain ⟨ℓ₀, rfl, hls_rem⟩ := State.containsLoanShr_of_applySubst hinj
        (State.containsLoanShr_of_findSharedLoanVal? hf)
      have hls : Ω.containsLoanShr ℓ₀ :=
        hls_rem.imp_right (fun ⟨B, hB, hb⟩ => ⟨B, (List.mem_filter.mp hB).1, hb⟩)
      rw [State.findSharedLoanVal?_union_right
        (hcall.not_containsLoanShr_f_of_loanShr hinv (by simp [hls]))
        ((huniq_rem ℓ₀).applySubst_countLoanShr hinj)]
      exact hf)
    simpa [HLLC.Expr.applySubst_letIn] using BindShrReleasesHLLC.cons he_u ih

/-! ## 3. `ContWellTyped` Framing & `StateRelHLLC` Call-Frame Lifting -/

private theorem tyEnv_cons_renameVars {f : Var → Var} (hinj : Function.Injective f)
    {Γ Γ' : HLLC.TyEnv} (hΓ : ∀ x τ, Γ.lookup? x = some τ → Γ'.lookup? (f x) = some τ)
    (y : Var) (τ_y : HLLC.Ty) :
    ∀ x τ, HLLC.TyEnv.lookup? ((y, τ_y) :: Γ) x = some τ →
      HLLC.TyEnv.lookup? ((f y, τ_y) :: Γ') (f x) = some τ := by
  intro x τ hlook
  by_cases hyx : y = x
  · subst hyx
    rw [HLLC.TyEnv.lookup?_cons_self] at hlook ⊢
    exact hlook
  · rw [HLLC.TyEnv.lookup?_cons_ne hyx] at hlook
    rw [HLLC.TyEnv.lookup?_cons_ne (fun h => hyx (hinj h))]
    exact hΓ x τ hlook

mutual
theorem HLLC.HasType.renameVars_of_injective {prog : HLLC.Prog} {f : Var → Var}
    (hinj : Function.Injective f) {Γ Γ' : HLLC.TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hΓ : ∀ x τ₀, Γ.lookup? x = some τ₀ → Γ'.lookup? (f x) = some τ₀)
    (he : HLLC.HasType prog Γ e τ) :
    HLLC.HasType prog Γ' (e.renameVars f) τ := by
  match he with
  | .val hv => exact .val (HLLC.ValHasType.renameVars_of_injective hinj hv)
  | .var hlook => exact .var (hΓ _ _ hlook)
  | .unop he hop => exact .unop (HLLC.HasType.renameVars_of_injective hinj hΓ he) hop
  | .binop he₀ he₁ hop =>
    exact .binop (HLLC.HasType.renameVars_of_injective hinj hΓ he₀)
      (HLLC.HasType.renameVars_of_injective hinj hΓ he₁) hop
  | .pair he₀ he₁ =>
    exact .pair (HLLC.HasType.renameVars_of_injective hinj hΓ he₀)
      (HLLC.HasType.renameVars_of_injective hinj hΓ he₁)
  | .fst he => exact .fst (HLLC.HasType.renameVars_of_injective hinj hΓ he)
  | .snd he => exact .snd (HLLC.HasType.renameVars_of_injective hinj hΓ he)
  | .inl he => exact .inl (HLLC.HasType.renameVars_of_injective hinj hΓ he)
  | .inr he => exact .inr (HLLC.HasType.renameVars_of_injective hinj hΓ he)
  | .matchSum he he₀ he₁ =>
    exact .matchSum (HLLC.HasType.renameVars_of_injective hinj hΓ he)
      (HLLC.HasType.renameVars_of_injective hinj (tyEnv_cons_renameVars hinj hΓ _ _) he₀)
      (HLLC.HasType.renameVars_of_injective hinj (tyEnv_cons_renameVars hinj hΓ _ _) he₁)
  | .ite hc ht he =>
    exact .ite (HLLC.HasType.renameVars_of_injective hinj hΓ hc)
      (HLLC.HasType.renameVars_of_injective hinj hΓ ht)
      (HLLC.HasType.renameVars_of_injective hinj hΓ he)
  | .letIn he₁ he₂ =>
    exact .letIn (HLLC.HasType.renameVars_of_injective hinj hΓ he₁)
      (HLLC.HasType.renameVars_of_injective hinj (tyEnv_cons_renameVars hinj hΓ _ _) he₂)
  | .lam hbody =>
    exact .lam (HLLC.HasType.renameVars_of_injective hinj (tyEnv_cons_renameVars hinj hΓ _ _) hbody)
  | .app hef hea =>
    exact .app (HLLC.HasType.renameVars_of_injective hinj hΓ hef)
      (HLLC.HasType.renameVars_of_injective hinj hΓ hea)
  | .call hfind hargs =>
    exact .call hfind (HLLC.ArgsHaveType.renameVars_of_injective hinj hΓ hargs)
  | .loop hinit hbody =>
    exact .loop (HLLC.HasType.renameVars_of_injective hinj hΓ hinit)
      (HLLC.HasType.renameVars_of_injective hinj (tyEnv_cons_renameVars hinj hΓ _ _) hbody)
  | .panic => exact .panic

theorem HLLC.ValHasType.renameVars_of_injective {prog : HLLC.Prog} {f : Var → Var}
    (hinj : Function.Injective f) {v : HLLC.Val} {τ : HLLC.Ty}
    (hv : HLLC.ValHasType prog v τ) :
    HLLC.ValHasType prog (v.renameVars f) τ := by
  match hv with
  | .litBool b => exact .litBool b
  | .litInt n => exact .litInt n
  | .litUnit => exact .litUnit
  | .pair hv₀ hv₁ =>
    exact .pair (HLLC.ValHasType.renameVars_of_injective hinj hv₀)
      (HLLC.ValHasType.renameVars_of_injective hinj hv₁)
  | .inl hv => exact .inl (HLLC.ValHasType.renameVars_of_injective hinj hv)
  | .inr hv => exact .inr (HLLC.ValHasType.renameVars_of_injective hinj hv)
  | .lam hbody =>
    exact .lam (HLLC.HasType.renameVars_of_injective hinj
      (tyEnv_cons_renameVars hinj (fun _ _ h => by cases h) _ _) hbody)

theorem HLLC.ArgsHaveType.renameVars_of_injective {prog : HLLC.Prog} {f : Var → Var}
    (hinj : Function.Injective f) {Γ Γ' : HLLC.TyEnv} {es : List HLLC.Expr} {τs : List HLLC.Ty}
    (hΓ : ∀ x τ₀, Γ.lookup? x = some τ₀ → Γ'.lookup? (f x) = some τ₀)
    (hes : HLLC.ArgsHaveType prog Γ es τs) :
    HLLC.ArgsHaveType prog Γ' (HLLC.Expr.renameVarsList f es) τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    exact .cons (HLLC.HasType.renameVars_of_injective hinj hΓ he)
      (HLLC.ArgsHaveType.renameVars_of_injective hinj hΓ hes)
end

private def mkFilterEnv (xs : List Var) (f : Var → Option HLLC.Ty) : HLLC.TyEnv :=
  xs.filterMap (fun x => (f x).map (fun τ => (x, τ)))

private theorem mkFilterEnv_lookup?_imp {xs : List Var} {f : Var → Option HLLC.Ty} {x : Var} {τ : HLLC.Ty}
    (h : HLLC.TyEnv.lookup? (mkFilterEnv xs f) x = some τ) : f x = some τ := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    cases hfz : f z with
    | none =>
      simp only [mkFilterEnv, List.filterMap_cons, hfz, Option.map_none] at h
      exact ih h
    | some τ_z =>
      simp only [mkFilterEnv, List.filterMap_cons, hfz, Option.map_some] at h
      by_cases hzx : z = x
      · subst hzx
        rw [HLLC.TyEnv.lookup?_cons_self] at h
        injection h with hτ; subst hτ; exact hfz
      · rw [HLLC.TyEnv.lookup?_cons_ne hzx] at h
        exact ih h

private theorem mkFilterEnv_lookup?_ne_none {xs : List Var} {f : Var → Option HLLC.Ty} {x : Var} {τ : HLLC.Ty}
    (hmem : x ∈ xs) (hfx : f x = some τ) : HLLC.TyEnv.lookup? (mkFilterEnv xs f) x ≠ none := by
  induction xs with
  | nil => cases hmem
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      simp [mkFilterEnv, hfx]
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact False.elim (hzx rfl)
      · cases hfz : f z with
        | none =>
          simpa [mkFilterEnv, hfz] using ih hmem'
        | some τ_z =>
          simp only [mkFilterEnv, List.filterMap_cons, hfz, Option.map_some, HLLC.TyEnv.lookup?_cons_ne hzx]
          exact ih hmem'

private theorem mkFilterEnv_lookup?_of_mem {xs : List Var} {f : Var → Option HLLC.Ty} {x : Var} {τ : HLLC.Ty}
    (hmem : x ∈ xs) (hfx : f x = some τ) : HLLC.TyEnv.lookup? (mkFilterEnv xs f) x = some τ := by
  cases hl : HLLC.TyEnv.lookup? (mkFilterEnv xs f) x with
  | none => exact False.elim (mkFilterEnv_lookup?_ne_none hmem hfx hl)
  | some τ' =>
    have hf' := mkFilterEnv_lookup?_imp hl
    rw [hfx] at hf'; exact hf'.symm

private theorem val_containsSymWithTy_applySubst_self (sub : IdSubst) {v : Val} {σ : SymId} {τ : Ty}
    (h : v.containsSymWithTy σ τ = Bool.true) :
    (v.applySubst sub).containsSymWithTy (sub.sym σ) τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.applySubst, Val.containsSymWithTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsSymWithTy, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSymWithTy] at h

private theorem val_mem_allSyms_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) : σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, beq_iff_eq] at h; subst h; simp [Val.allSyms]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at h
    simp only [Val.allSyms, List.mem_append]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at h

private theorem val_containsLoanShrWithVal_applySubst_self (sub : IdSubst) {v w : Val} {ℓ : Loan}
    (h : v.containsLoanShrWithVal ℓ w = Bool.true) :
    (v.applySubst sub).containsLoanShrWithVal (sub.loan ℓ) (w.applySubst sub) = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Val.applySubst, Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases h with ⟨rfl, rfl⟩ | hu
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (ih hu)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsLoanShrWithVal, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShrWithVal] at h

private theorem val_containsBorrowShrResWithTy_applySubst_self (sub : IdSubst) {v : Val} {ℓ : Loan} {τ : Ty}
    (h : v.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    (v.applySubst sub).containsBorrowShrResWithTy (sub.loan ℓ) τ = Bool.true := by
  induction v with
  | borrowShr ℓ' τ' | borrowRes ℓ' τ' =>
    simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.applySubst, Val.containsBorrowShrResWithTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsBorrowShrResWithTy, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrResWithTy] at h

@[simp]
theorem RegionAbs.backFnTy_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).backFnTy = A.backFnTy := by
  simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.borrowMutTys,
    RegionAbs.loansMutTyped_applySubst, RegionAbs.borrowsMutTyped_applySubst, List.map_map, Function.comp_def]

theorem ContWellTyped.frame_applySubst {prog_hllc : HLLC.Prog} {sub : IdSubst}
    (hinj : sub.Injective) (Ω_f : State) {Ω : State} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hk : ContWellTyped prog_hllc Ω k τ_out) :
    ContWellTyped prog_hllc (Ω_f.union (Ω.applySubst sub)) (k.applySubst sub) τ_out := by
  intro Γ_fr ⟨L_fr, rank_fr, hw_fr⟩
  let dom : List Var :=
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map (fun p => identToHLLC p.1)) ++
      (Ω.allSyms.map symVar) ++ (Ω.abs.map (fun A => backVar A.absId))
  let f : Var → Option HLLC.Ty := fun x => Γ_fr.lookup? (sub.applyHLLCVar x)
  let Γ : HLLC.TyEnv := mkFilterEnv dom f
  let L : Loan → HLLC.Ty := fun ℓ => L_fr (sub.loan ℓ)
  let rank : Loan → Nat := fun ℓ => rank_fr (sub.loan ℓ)
  have hw : EnvWellTypedWith Ω Γ L rank := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro id v hget hbot
      have hmem_env := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
      have hdom : identToHLLC id ∈ dom :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun p => identToHLLC p.1) hmem_env))
      have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
        rw [State.applySubst_apply hinj, hget]; rfl
      have hfr := hw_fr.env_wt _ _ (State.union_apply_of_right_some hget_sub) (by simpa using hbot)
      rw [← IdSubst.applyHLLCVar_identToHLLC, valHLLCTy_eq_eraseTySharp_ty, Val.applySubst_ty,
        ← valHLLCTy_eq_eraseTySharp_ty L v] at hfr
      exact mkFilterEnv_lookup?_of_mem hdom hfr
    · intro σ τ hsym
      have hmem_sym : σ ∈ Ω.allSyms := by
        rcases hsym with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
        · have hm := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(id, v), hm, val_mem_allSyms_of_containsSym (Val.containsSym_of_containsSymWithTy hcon)⟩)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨v, hv, val_mem_allSyms_of_containsSym (Val.containsSym_of_containsSymWithTy hcon)⟩⟩)
      have hdom : symVar σ ∈ dom :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hmem_sym))
      have hsym_fr : (Ω_f.union (Ω.applySubst sub)).containsSymWithTy (sub.sym σ) τ := by
        rcases hsym with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
        · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
            rw [State.applySubst_apply hinj, hget]; rfl
          exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, val_containsSymWithTy_applySubst_self sub hcon⟩
        · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
            v.applySubst sub, List.mem_map_of_mem hv, val_containsSymWithTy_applySubst_self sub hcon⟩
      have hfr := hw_fr.sym_wt _ _ hsym_fr
      exact mkFilterEnv_lookup?_of_mem hdom (by simpa [f] using hfr)
    · intro A hA
      have hdom : backVar A.absId ∈ dom :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun B => backVar B.absId) hA)
      have hA_fr : A.applySubst sub ∈ (Ω_f.union (Ω.applySubst sub)).abs :=
        List.mem_append_right _ (List.mem_map_of_mem hA)
      have hfr := hw_fr.abs_wt _ hA_fr
      rw [RegionAbs.applySubst_absId, RegionAbs.backFnTy_applySubst] at hfr
      exact mkFilterEnv_lookup?_of_mem hdom (by simpa [f] using hfr)
    · intro ℓ w hshr
      have hshr_fr : (Ω_f.union (Ω.applySubst sub)).containsLoanShrWithVal (sub.loan ℓ) (w.applySubst sub) := by
        rcases hshr with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
        · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
            rw [State.applySubst_apply hinj, hget]; rfl
          exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, val_containsLoanShrWithVal_applySubst_self sub hcon⟩
        · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
            v.applySubst sub, List.mem_map_of_mem hv, val_containsLoanShrWithVal_applySubst_self sub hcon⟩
      simpa [L, valHLLCTy_eq_eraseTySharp_ty, Val.applySubst_ty] using hw_fr.shr_wt _ _ hshr_fr
    · intro ℓ τ hbor
      have hbor_fr : (Ω_f.union (Ω.applySubst sub)).containsBorrowShrResWithTy (sub.loan ℓ) τ := by
        rcases hbor with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
        · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
            rw [State.applySubst_apply hinj, hget]; rfl
          exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, val_containsBorrowShrResWithTy_applySubst_self sub hcon⟩
        · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
            v.applySubst sub, List.mem_map_of_mem hv, val_containsBorrowShrResWithTy_applySubst_self sub hcon⟩
      exact hw_fr.bor_wt _ _ hbor_fr
  exact HLLC.HasType.renameVars_of_injective hinj.applyHLLCVar
    (fun _ _ hl => by simpa [f] using mkFilterEnv_lookup?_imp (xs := dom) (f := f) hl) (hk Γ ⟨L, rank, hw⟩)

theorem StateRelHLLC.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) (_hord : sub.OrderPreserving)
    {Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hall_fr : (Ω_f.union (Ω₁.applySubst sub)).AllUniqueAbs)
    (huniq_fr : (Ω_f.union (Ω₁.applySubst sub)).UniqueLoanShr) :
    StateRelHLLC (Ω_f.union (Ω₁.applySubst sub)) (Ω_f.union (Ω₂.applySubst sub))
      (k₂.applySubst sub) (k₁.applySubst sub) := by
  have hinj := havoid.inj
  induction hrel with
  | refl _ _ => exact .refl _ _
  | @trans Ω_a Ω_mid Ω_b k_a k_mid k_b h₁ _ ih₁ ih₂ =>
    have h₁_fr := ih₁ hdom hinv hall_fr huniq_fr
    exact .trans h₁_fr (ih₂
      (fun x => (h₁.var_eq_none_iff x).symm.trans (hdom x))
      (fun ℓ hnot => ExtBorrowInv.of_stateRelHLLC h₁ (hinv ℓ hnot))
      (h₁_fr.preserves_allUniqueAbs hall_fr)
      (h₁_fr.preserves_uniqueLoanShr hall_fr huniq_fr))
  | @toSymbolic Ω_a Ω_b h v σ τ k_r e_v hlook hplain hfresh hupd he hsize hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfresh_u := State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj)
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨v, hlook⟩
    simpa using StateRelHLLC.toSymbolic (k_r := k_r.applySubst sub) hlook_u (by simpa using hplain)
      hfresh_u hupd_u he_u (by simpa using hsize) (by simp [hty])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @moveValue Ω_a Ω_mid h v u τ k_r e_v hlook hnoOuter hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfresh_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨v, hlook⟩
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    simpa using StateRelHLLC.moveValue (k_r := k_r.applySubst sub) hlook_u (by simpa using hnoOuter)
      (by simpa using hnotInBor) (by simpa using hnotInAbs) hupd_u hfresh_u he_u
      (by simpa using hsize) (by simpa using hnotBot) (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @toAbs Ω_a u v As k_r k_l hlook htoAbs _ hfresh =>
    have hlook_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [IdSubst.applyIdent, hlook] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hlook_u := State.union_apply_of_right_some (Ω₁ := Ω_f) hlook_sub
    have htoAbs_u : ToAbsHLLC (.var (anonVar (sub.unnamed u))) (v.applySubst sub)
        (As.map (RegionAbs.applySubst sub)) (k_r.applySubst sub) 0 (k_l.applySubst sub) := by
      simpa using htoAbs.applySubst hinj
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj, IdSubst.applyIdent,
      State.union_pushAbsList_right, State.union_erase_right (havoid.freshUnnamed u)]
    refine StateRelHLLC.toAbs hlook_u htoAbs_u htoAbs_u.nodup_absId ?_
    intro A' hA'
    rw [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    exact State.FreshAbsId.union (havoid.freshAbsId A.absId) ((hfresh A hA).applySubst hinj)
  | @mergeAbs Ω_a A₀ A₁ A k_r k_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₀.absId),
        State.findAbs?_applySubst hinj.absId, hA₀]; rfl
    have hA₁_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₁.absId),
        State.findAbs?_applySubst hinj.absId, hA₁]; rfl
    have huniq₀_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₀.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₀.absId).mpr huniq₀
    have huniq₁_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₁.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₁.absId).mpr huniq₁
    have hrem_eq :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId) =
          Ω_f.union (((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).applySubst sub) := by
      rw [RegionAbs.applySubst_absId, RegionAbs.applySubst_absId,
        State.union_removeAbs_right (havoid.freshAbsId A₀.absId),
        State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
        State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId]
    have hfreshAbs_u :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      rw [hrem_eq, RegionAbs.applySubst_absId]
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) (hfreshAbs.applySubst hinj)
    have hnoDupShr_u : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      rw [hrem_eq]
      have hA₀_ls : A₀.containsLoanShr ℓ = true := MergeAbs.containsLoanShr_of_cancelled_shared hmerge.toMergeAbs hb₁ h₂
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ) := CallFrameSubst.freshLoan_of_abs_loanShr havoid hinv hA₀ hA₀_ls
      exact State.not_containsLoanShr_union
        (State.not_containsLoanShr_of_freshLoan hfresh_l)
        (State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂))
    have hnoDupMut_u : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      rw [hrem_eq]
      exact ⟨State.FreshLoan.union (by solve_borrow_f) (hf.applySubst hinj),
        by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId,
      State.union_pushAbs_right,
      ← State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
      ← State.union_removeAbs_right (havoid.freshAbsId A₀.absId)]
    exact StateRelHLLC.mergeAbs hA₀_u hA₁_u (fun h => hne (hinj.absId h)) (hmerge.applySubst hinj)
      huniq₀_u huniq₁_u hfreshAbs_u hnoDupShr_u hnoDupMut_u
  | @clearAbs Ω_a A k_r hA hempty huniq =>
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)]
    exact StateRelHLLC.clearAbs hA_u (by simp [RegionAbs.applySubst, hempty]) huniq_u
  | @freshMutLoan Ω_a Ω_mid h v ℓ τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨v, hlook⟩
    have hstep := StateRelHLLC.freshMutLoan (k_r := k_r.applySubst sub) hlook_u hfreshLoan_u hupd_u
      hfreshAnon_u he_u (by simpa using hsize) (by simpa using hnotInShr) (by simpa using hnotInAbs)
      (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
    cases h with
    | id id_root =>
      by_cases hb : v.isBot = true <;>
        simpa [hb, Hole.applySubst, Val.isBot_applySubst, Val.applySubst,
          State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right] using hstep
    | abs _ _ | step _ _ =>
      simpa [Hole.applySubst, Val.applySubst,
        State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right] using hstep
  | @freshSharedLoan Ω_a Ω_b h v ℓ k_r hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hnotLoanShr_u : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr_u : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq
      cases h with
      | id _ | abs _ _ => simp [Hole.applySubst] at heq
      | step h₀ δ =>
        simp only [Hole.applySubst, Hole.step.injEq] at heq
        exact hnotStepShr h₀ (heq.2 ▸ rfl)
    exact StateRelHLLC.freshSharedLoan hlook_u hfreshLoan_u hupd_u hnotLoanShr_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq) hnotStepShr_u (by simpa using hcan)
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨_, hlook⟩
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    simpa [Val.applySubst] using StateRelHLLC.reborrowMutBorrow (k_r := k_r.applySubst sub)
      hlook_u hfreshLoan_u hupd_u hfreshAnon_u he_u (by simpa using hsize)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @freshSharedBorrow Ω_a h ℓ v u τ k_r e_v hlook hfreshAnon he hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_u := State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook)
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨_, hlook⟩
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    simpa [Val.applySubst] using StateRelHLLC.freshSharedBorrow (k_r := k_r.applySubst sub)
      hlook_u hfreshAnon_u he_u (by simpa [Val.applySubst_ty] using hty)
  | @reborrowSharedLoan Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hnoLoanShr_u := State.not_containsLoanShr_union
      (State.not_containsLoanShr_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨_, hlook⟩
    have hnoMut_u : Ω_f.union (Ω_mid.applySubst sub) = Ω_f.union (Ω₂.applySubst sub) ∨
        (¬ (Ω_f.union (Ω₂.applySubst sub)).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω_f.union (Ω₂.applySubst sub)).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right; intro hnoBor_u
        have hnoBor_end : ¬ Ω₂.containsBorrowShrRes ℓ₀ := fun hb => hnoBor_u (by
          rcases (Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb with ⟨id, w, hid, hw⟩ | ⟨B, hB, hBw⟩
          · exact Or.inl ⟨id, w, State.union_apply_of_right_some hid, hw⟩
          · exact Or.inr ⟨B, List.mem_append_right _ hB, hBw⟩)
        exact State.FreshLoan.union (by solve_borrow_f) ((hfn hnoBor_end).applySubst hinj)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_u := State.update_union_right hdisj hlook_sub (by simpa [Val.applySubst] using State.update_applySubst hinj hupd_c)
      rw [hupd_c_u] at hupd_c'; injection hupd_c' with hEq; subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp [Val.containsLoanShr, (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in]
      have hfresh_l := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hlook h_contains
      exact ⟨State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh_l) (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh_l) (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh_l) (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact State.FreshLoan.union (by solve_borrow_f) ((hfreshSplits p₀ hp₀).applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]; exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right, bindValSyms_applySubst]
    have hstep := StateRelHLLC.reborrowSharedLoan (absId := sub.absId absId) (regions := regions)
      (k_r := k_r.applySubst sub) hlook_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hnoLoanShr_u hrew_u he_u hnoMut_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absEndSharedLoan Ω_a Ω_b h ℓ v k_r hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    exact StateRelHLLC.absEndSharedLoan (by simp [hinAbs]) hlook_u hnoBor_u hupd_u hfreshLoan_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @absEndDupSharedBorrow Ω_a A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    have hdisj := havoid.disjoint hdom
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan_u : ∃ h_l' v_l', (Ω_f.union (Ω_a.applySubst sub)).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook_l)⟩
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRelHLLC.absEndDupSharedBorrow (k_r := k_r.applySubst sub) hA_u hvals' hloan_u huniq_u
    simpa [RegionAbs.applySubst, Val.applySubst, List.map_append] using hstep
  | @reborrowSharedBorrow Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hloan_u := State.lookup_union_right hdisj hloan_sub
    have hupd_u := State.update_union_right hdisj hloan_sub (State.update_applySubst hinj hupd)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hloan hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have he_u := he.frame_applySubst_of_callFrame havoid hdom hinv huniq_fr ⟨_, hloan⟩
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_u := State.update_union_right hdisj hloan_sub (by simpa [Val.applySubst] using State.update_applySubst hinj hupd_c)
      rw [hupd_c_u] at hupd_c'; injection hupd_c' with hEq; subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp [Val.containsLoanShr, (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in]
      have hfresh_l := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hloan h_contains
      exact ⟨State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh_l) (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh_l) (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh_l) (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact State.FreshLoan.union (by solve_borrow_f) ((hfreshSplits p₀ hp₀).applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]; exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right, bindValSyms_applySubst]
    have hstep := StateRelHLLC.reborrowSharedBorrow (absId := sub.absId absId) (regions := regions)
      (k_r := k_r.applySubst sub) hloan_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hrew_u he_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absClearValue Ω_a A v pre suf k_r hA hplain hvals huniq =>
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRelHLLC.absClearValue (k_r := k_r.applySubst sub) hA_u (by simp [hplain]) hvals' huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRelHLLC.absDeconstructPair (k_r := k_r.applySubst sub) hA_u hvals'
      (by simp [hplain₀]) (by simp [hplain₁]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructSum Ω_a A w v τ pre suf k_r hA hw hvals hplain huniq =>
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRelHLLC.absDeconstructSum (k_r := k_r.applySubst sub) hA_u hw' hvals' (by simp [hplain]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @anonValue Ω_a u v k_r e_v hfreshAnon hclear he =>
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have he_u := he.frame_applySubst_of_callFrame havoid hinv huniq_fr
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    simpa using StateRelHLLC.anonValue (k_r := k_r.applySubst sub) hfreshAnon_u (by simp [hclear]) he_u
  | @absPerm Ω_a A vals' k_r hA hperm huniq =>
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [synthesizeAbsPermCont_applySubst hinj, State.applySubst_updateAbsVals hinj.absId,
      ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    simpa [RegionAbs.applySubst_absId] using
      StateRelHLLC.absPerm (k_r := k_r.applySubst sub) hA_u (hperm.map (Val.applySubst sub)) huniq_u
  | @substLoan Ω_a ℓ_new ℓ_old k_r hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj, ← State.union_substLoan_right (by solve_borrow_f)]
    exact StateRelHLLC.substLoan
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst hinj))
      ((hvalid.applySubst hinj).union_of_freshLoan (by solve_borrow_f))
  | @botCongr Ω_a Ω_b h τ₁ τ₂ k_r hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    exact StateRelHLLC.botCongr (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)) hty
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @borrowCongr Ω_a Ω_b h ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact StateRelHLLC.borrowCongr hv' (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)) hty
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

theorem StateRelHLLC.eval_hllc_of_callFrame_framed
    {prog_hllc : HLLC.Prog} {sub : IdSubst} {Ω_init Ω_f Ω₁ Ω₂ : State}
    {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_init (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S_fr.SemWF prog_hllc)
    (hk₂_fr : ContWellTyped prog_hllc (Ω_f.union (Ω₂.applySubst sub)) (k₂.applySubst sub) τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₂.applySubst sub) ∧ S'_fr.SemWF prog_hllc ∧
      StateRelEnv S_fr S'_fr ∧
      EvalEquiv prog_hllc ((k₂.applySubst sub).substMany S'_fr.ρ)
        ((k₁.applySubst sub).substMany S_fr.ρ) := by
  have hrel_fr : StateRelHLLC S_fr.Ω (Ω_f.union (Ω₂.applySubst sub))
      (k₂.applySubst sub) (k₁.applySubst sub) :=
    hΩ ▸ hrel.frame_applySubst_of_callFrame hcall hord hdom hinv
      (hΩ ▸ hsem.wf.wf_Ω.allUniqueAbs) (hΩ ▸ hsem.wf.uniqueLoanShr)
  exact StateRelHLLC.eval_hllc hsem hrel_fr hk₂_fr

theorem StateRelHLLC.eval_hllc_of_callFrame
    {prog_hllc : HLLC.Prog} {sub : IdSubst} {Ω_init Ω_f Ω₁ Ω₂ : State}
    {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_init (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S_fr.SemWF prog_hllc)
    (hk₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₂.applySubst sub) ∧ S'_fr.SemWF prog_hllc ∧
      StateRelEnv S_fr S'_fr ∧
      EvalEquiv prog_hllc ((k₂.applySubst sub).substMany S'_fr.ρ)
        ((k₁.applySubst sub).substMany S_fr.ρ) :=
  StateRelHLLC.eval_hllc_of_callFrame_framed hcall hord hrel hdom hinv hΩ hsem
    (hk₂.frame_applySubst hcall.inj Ω_f)

/-! ## 4. `ReorgHLLCM` Call-Frame Lifting (Atomic & Full) -/

private theorem hole_abs_of_applySubst_root {sub : IdSubst} {h : Hole} {absId' : AbsId} {idx : Nat}
    (hr : (h.applySubst sub).root = .abs absId' idx) : ∃ a, sub.absId a = absId' := by
  induction h with
  | id _ => simp [Hole.applySubst, Hole.root] at hr
  | abs a _ => simp only [Hole.applySubst, Hole.root, HoleRoot.abs.injEq] at hr; exact ⟨a, hr.1⟩
  | step _ _ ih => exact ih hr

theorem applyReorgEndMut_union_right {Ω_f Ω₂ Ω_m Ω₂' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} (k : HLLC.Expr)
    (hdisj : Ω_f.Disjoint Ω₂)
    (hfreshAbs : ∀ absId idx, h_loan.root = .abs absId idx → Ω_f.FreshAbsId absId)
    (hloan : Ω₂.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω₂.lookup h_borrow = some (.borrowMut ℓ v))
    (hupd₁ : Ω₂.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω_m)
    (hupd₂ : Ω_m.update h_loan v = some Ω₂') :
    applyReorgEndMut (Ω_f.union Ω₂) h_loan h_borrow k =
      applyReorgEndMut Ω₂ h_loan h_borrow k := by
  have hlook_bor : (Ω_f.union Ω₂).lookup h_borrow = Ω₂.lookup h_borrow :=
    (State.lookup_union_right hdisj hbor).trans hbor.symm
  unfold applyReorgEndMut
  rw [holeToExprStateHLLC_union_right hlook_bor]
  cases holeToExprStateHLLC Ω₂ h_borrow with
  | none => rfl
  | some e_v =>
    cases hr : h_loan.root with
    | id _ => rfl
    | abs absId idx =>
      have hfa := hfreshAbs absId idx hr
      have hloan_u := State.lookup_union_right hdisj hloan
      have hbor_u := State.lookup_union_right hdisj hbor
      have hupd₁_u := State.update_union_right hdisj hbor hupd₁
      have hupd₂_u := State.update_union_right_of_disjointFrom
        (Hole.DisjointFrom.of_lookup_right hdisj hloan) hupd₂
      simp only [State.findAbs?_union_right hfa, hloan_u, hbor_u, hloan, hbor]
      cases Ω₂.findAbs? absId with
      | none => rfl
      | some A =>
        simp only [hupd₁_u, hupd₁, hupd₂_u, hupd₂, State.findAbs?_union_right hfa]

theorem applyReorgExpandPair_union_right {Ω_f Ω₂ : State} {h : Hole}
    (hlook : (Ω_f.union Ω₂).lookup h = Ω₂.lookup h) (σ₀ σ₁ : SymId) (k : HLLC.Expr) :
    applyReorgExpandPair (Ω_f.union Ω₂) h σ₀ σ₁ k = applyReorgExpandPair Ω₂ h σ₀ σ₁ k := by
  unfold applyReorgExpandPair; rw [holeToExprStateHLLC_union_right hlook]

/-- Single non-`seq` step of `ReorgHLLCM`, for step-by-step induction with custom invariants. -/
inductive ReorgHLLCMAtomic (m : SymMode) : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
      (huniq : h_loan.UniqueAbsIn Ω)
      (hty : EqUpToRegions (stateValTy Ω v) τ) :
      ReorgHLLCMAtomic m Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k)
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgHLLCMAtomic m Ω Ω' k k
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω) :
      ReorgHLLCMAtomic m Ω Ω' k (applyReorgEndShrLoan Ω h k)
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof)
      (hty : EqUpToRegions (stateValTy Ω v) τ) :
      ReorgHLLCMAtomic m Ω Ω' k k
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω) :
      ReorgHLLCMAtomic m Ω Ω' k (applyReorgExpandPair Ω h σ₀ σ₁ k)
  | endAbstraction {Ω Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {k k_shr : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (hshr : BindShrReleasesHLLC (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId) :
      ReorgHLLCMAtomic m Ω Ω' k (applyReorgEndAbs A pairs k_shr)
  | none {Ω : State} {k : HLLC.Expr} :
      ReorgHLLCMAtomic m Ω Ω k k

theorem ReorgHLLCMAtomic.toReorgHLLCM {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hatom : ReorgHLLCMAtomic m Ω₀ Ω₁ k e) : ReorgHLLCM m Ω₀ Ω₁ k e := by
  cases hatom with
  | endMutBorrow a b c d e f g h i j l => exact .endMutBorrow a b c d e f g h i j l
  | endSharedReservedBorrow a b c d e f => exact .endSharedReservedBorrow a b c d e f
  | endSharedLoan a b c d e => exact .endSharedLoan a b c d e
  | activateReserved a b c d e f g h i j l o p => exact .activateReserved a b c d e f g h i j l o p
  | expandPair a b c d e f g => exact .expandPair a b c d e f g
  | endAbstraction a b c d e => exact .endAbstraction a b c d e
  | none => exact .none

theorem ReorgHLLCM.induct_atomic {m : SymMode} {P : State → State → HLLC.Expr → HLLC.Expr → Prop}
    (hatom : ∀ {Ω₀ Ω₁ k e}, ReorgHLLCMAtomic m Ω₀ Ω₁ k e → P Ω₀ Ω₁ k e)
    (hseq : ∀ {Ω₀ Ω₁ Ω₂ k e₁ e₂},
      ReorgHLLCM m Ω₀ Ω₁ e₁ e₂ → ReorgHLLCM m Ω₁ Ω₂ k e₁ →
      P Ω₀ Ω₁ e₁ e₂ → P Ω₁ Ω₂ k e₁ → P Ω₀ Ω₂ k e₂)
    {Ω₀ Ω₁ : State} {k e : HLLC.Expr} (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e) :
    P Ω₀ Ω₁ k e := by
  induction hreorg with
  | endMutBorrow a b c d e f g h i j l => exact hatom (.endMutBorrow a b c d e f g h i j l)
  | endSharedReservedBorrow a b c d e f => exact hatom (.endSharedReservedBorrow a b c d e f)
  | endSharedLoan a b c d e => exact hatom (.endSharedLoan a b c d e)
  | activateReserved a b c d e f g h i j l o p => exact hatom (.activateReserved a b c d e f g h i j l o p)
  | expandPair a b c d e f g => exact hatom (.expandPair a b c d e f g)
  | endAbstraction a b c d e => exact hatom (.endAbstraction a b c d e)
  | seq h₁ h₂ ih₁ ih₂ => exact hseq h₁ h₂ ih₁ ih₂
  | none => exact hatom .none

theorem ReorgHLLCMAtomic.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) (_hord : sub.OrderPreserving)
    {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hatom : ReorgHLLCMAtomic m Ω₀ Ω₁ k e)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    (huniq_fr : (Ω_f.union (Ω₀.applySubst sub)).UniqueLoanShr) :
    ReorgHLLCM m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub))
      (k.applySubst sub) (e.applySubst sub) := by
  have hinj := havoid.inj
  induction hatom with
  | @endMutBorrow Ω_m Ω' h_loan h_borrow ℓ τ v k₀ hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hupd₁_sub : (Ω₀.applySubst sub).update (h_borrow.applySubst sub) (.bot (.refMut 0 (v.applySubst sub).ty)) =
        some (Ω_m.applySubst sub) := by
      simpa [Val.applySubst, Val.applySubst_ty] using State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    rw [applyReorgEndMut_applySubst_of_steps hinj k₀ hloan hbor hupd₁ hupd₂,
      ← applyReorgEndMut_union_right (k₀.applySubst sub) hdisj
        (fun a' _ hr => by obtain ⟨a, rfl⟩ := hole_abs_of_applySubst_root hr; exact havoid.freshAbsId a)
        hloan_sub hbor_sub hupd₁_sub hupd₂_sub]
    exact ReorgHLLCM.endMutBorrow (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (by simpa using hvalid) (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hloan_sub) hupd₂_sub)
      (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @endSharedReservedBorrow Ω' h h_loan ℓ v v' k₀ hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, .inl rfl⟩
      · exact ⟨τ_b, .inr rfl⟩
    exact ReorgHLLCM.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hloan))
      (by simpa [Val.applySubst, Val.applySubst_ty] using
        State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
  | @endSharedLoan Ω' h ℓ v k₀ hlook hnoBor hupd hfres_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan
        (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact ReorgHLLCM.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (fun hin => State.FreshLoan.union (by solve_borrow_f) ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @activateReserved Ω_c₁ Ω_c₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k₀
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact ReorgHLLCM.activateReserved (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hloanNotAbs) (by simpa using hborNotAbs)
      (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hclear₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hclear₂))
      (State.FreshLoan.union (by solve_borrow_f) (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hupd₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hupd₂))
      (by simpa using hsize) (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @expandPair Ω' h σ σ₀ σ₁ τ₀ τ₁ k₀ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    rw [applyReorgExpandPair_applySubst hinj,
      ← applyReorgExpandPair_union_right (hlook_u.trans hlook_sub.symm)]
    exact ReorgHLLCM.expandPair hm hlook_u
      (State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj))
      (State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj))
      (fun heq => hne (hinj.sym heq))
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @endAbstraction Ω' A pairs shrPairs k₀ k_shr hm hA hrel hshr huniq =>
    have hA_u : (Ω_f.union (Ω₀.applySubst sub)).findAbs? (A.applySubst sub).absId =
        some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId),
        State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hrel_u := hrel.frame_applySubst_of_callFrame havoid
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)] at hrel_u
    have hshr_u := hshr.frame_applySubst_of_callFrame havoid hinv huniq_fr
    have huniq_u : (Ω_f.union (Ω₀.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω₀ A.absId).mpr huniq
    rw [applyReorgEndAbs_applySubst]
    simpa [RegionAbs.applySubst_absId] using ReorgHLLCM.endAbstraction hm hA_u hrel_u hshr_u huniq_u
  | none => exact ReorgHLLCM.none

theorem ReorgHLLCM.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) (hord : sub.OrderPreserving)
    {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    (hall_fr : (Ω_f.union (Ω₀.applySubst sub)).AllUniqueAbs)
    (huniq_fr : (Ω_f.union (Ω₀.applySubst sub)).UniqueLoanShr)
    (hclean_fr : (Ω_f.union (Ω₀.applySubst sub)).LoanShrClean) :
    ReorgHLLCM m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub))
      (k.applySubst sub) (e.applySubst sub) := by
  refine ReorgHLLCM.induct_atomic
    (P := fun Ω₀ Ω₁ k e =>
      (∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none) →
      (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) →
      (Ω_f.union (Ω₀.applySubst sub)).AllUniqueAbs →
      (Ω_f.union (Ω₀.applySubst sub)).UniqueLoanShr →
      (Ω_f.union (Ω₀.applySubst sub)).LoanShrClean →
      ReorgHLLCM m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub))
        (k.applySubst sub) (e.applySubst sub))
    (fun ha hd hi _ hu _ => ha.frame_applySubst_of_callFrame havoid hord hd hi hu)
    (fun h₁ _ ih₁ ih₂ hd hi hall hu hcl => ?_) hreorg hdom hinv hall_fr huniq_fr hclean_fr
  have h₁_fr := ih₁ hd hi hall hu hcl
  obtain ⟨hall_m, hu_m, hcl_m⟩ := h₁_fr.preserves_loanShr hall hu hcl
  exact .seq h₁_fr (ih₂
    (fun x => (h₁.var_none_iff x).trans (hd x))
    (fun ℓ hnot => ExtBorrowInv.of_reorgHLLCM h₁ (hi ℓ hnot))
    hall_m hu_m hcl_m)

theorem ReorgHLLCM.frame_applySubst_of_callFrame_wf {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) (hord : sub.OrderPreserving)
    {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr} {S_fr : EnvState}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub))
    (hS_fr : S_fr.WF) :
    ReorgHLLCM m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub))
      (k.applySubst sub) (e.applySubst sub) :=
  hreorg.frame_applySubst_of_callFrame havoid hord hdom hinv
    (hΩ ▸ hS_fr.wf_Ω.allUniqueAbs) (hΩ ▸ hS_fr.uniqueLoanShr) (hΩ ▸ hS_fr.loanShrClean)

abbrev ReorgHLLCM.frame_atomic_of_callFrame := @ReorgHLLCMAtomic.frame_applySubst_of_callFrame

end LeanDev.LLBCSharp
