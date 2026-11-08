/-
  Layer A Horizontal Refinement Bridges:
  1. Canonical `EnvWellTyped` construction from `State.WF` and dead-variable absence (`ContWellTyped`).
  2. `RefreshIdentEnv` & `RefreshHoleRootEnv` lookup identity on `ValCoherent` states.
  3. Forward `EnvState.SemWF` preservation across all 22 constructors of `StateRelEnv`.
  4. Single-transition horizontal evaluation bridge `StateRelHLLC.eval_hllc` across all 21 constructors.
-/
import LeanDev.LLBCSharp.HLLC.SemWF
import LeanDev.LLBCSharp.StateWF.Refinement

namespace LeanDev.LLBCSharp

/-! ## 1. Canonical `EnvWellTyped` from `State.WF` & Dead-Variable Absence -/

/-- Continuation well-typedness under all `EnvWellTyped` typing contexts for `Ω`. -/
def ContWellTyped (prog_hllc : HLLC.Prog) (Ω : State) (k : HLLC.Expr) (τ_out : HLLC.Ty) : Prop :=
  ∀ Γ : HLLC.TyEnv, EnvWellTyped Ω Γ → HLLC.HasType prog_hllc Γ k τ_out

private theorem nat_le_list_sum {n : Nat} {ns : List Nat} (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons m ms ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

theorem Val.containsSymWithTy_unique_of_countSym_le_one {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hcnt : v.countSym σ ≤ 1)
    (h₁ : v.containsSymWithTy σ τ₁ = Bool.true)
    (h₂ : v.containsSymWithTy σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | pair a b iha ihb =>
    simp only [Val.countSym] at hcnt
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at h₁ h₂
    rcases h₁ with ha₁ | hb₁ <;> rcases h₂ with ha₂ | hb₂
    · exact iha (by omega) ha₁ ha₂
    · have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy ha₁)
      have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy hb₂)
      omega
    · have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy hb₁)
      have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy ha₂)
      omega
    · exact ihb (by omega) hb₁ hb₂
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih hcnt h₁ h₂
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSymWithTy] at h₁

private theorem list_containsSymWithTy_unique {vs : List Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hcnt : (vs.map (Val.countSym σ)).sum ≤ 1)
    {v₁ v₂ : Val} (hv₁ : v₁ ∈ vs) (hv₂ : v₂ ∈ vs)
    (h₁ : v₁.containsSymWithTy σ τ₁ = Bool.true)
    (h₂ : v₂.containsSymWithTy σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction vs with
  | nil => cases hv₁
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at hcnt
    rcases List.mem_cons.mp hv₁ with rfl | hw₁ <;> rcases List.mem_cons.mp hv₂ with rfl | hw₂
    · exact Val.containsSymWithTy_unique_of_countSym_le_one (by omega) h₁ h₂
    · have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy h₁)
      have : v₂.countSym σ ≤ (ws.map (Val.countSym σ)).sum :=
        nat_le_list_sum (List.mem_map_of_mem hw₂)
      have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy h₂)
      omega
    · have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy h₂)
      have : v₁.countSym σ ≤ (ws.map (Val.countSym σ)).sum :=
        nat_le_list_sum (List.mem_map_of_mem hw₁)
      have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy h₁)
      omega
    · exact ih (by omega) hw₁ hw₂

theorem State.WF.containsSymWithTy_unique {Ω : State} (hΩ : Ω.WF) {σ : SymId} {τ₁ τ₂ : Ty}
    (h₁ : Ω.containsSymWithTy σ τ₁) (h₂ : Ω.containsSymWithTy σ τ₂) : τ₁ = τ₂ := by
  obtain ⟨hc_env, hdisj_env, hc_abs, hno_both⟩ := hΩ.uniqueSym σ
  rcases h₁ with ⟨id₁, v₁, hg₁, hs₁⟩ | ⟨A₁, hA₁, v₁, hv₁, hs₁⟩ <;>
  rcases h₂ with ⟨id₂, v₂, hg₂, hs₂⟩ | ⟨A₂, hA₂, v₂, hv₂, hs₂⟩
  · by_cases he : id₁ = id₂
    · subst he; rw [hg₁] at hg₂; injection hg₂ with hv; subst hv
      exact Val.containsSymWithTy_unique_of_countSym_le_one (hc_env _ _ hg₁) hs₁ hs₂
    · have hfalse := hdisj_env _ _ _ _ he hg₁ hg₂ (Val.containsSym_of_containsSymWithTy hs₁)
      rw [Val.containsSym_of_containsSymWithTy hs₂] at hfalse; cases hfalse
  · exfalso; refine hno_both ⟨⟨id₁, v₁, hg₁, Val.containsSym_of_containsSymWithTy hs₁⟩, ?_⟩
    have hp₁ := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy hs₂)
    have hp₂ : v₂.countSym σ ≤ A₂.countSym σ := nat_le_list_sum (List.mem_map_of_mem hv₂)
    have hp₃ : A₂.countSym σ ≤ Ω.absCountSym σ := nat_le_list_sum (List.mem_map_of_mem hA₂)
    omega
  · exfalso; refine hno_both ⟨⟨id₂, v₂, hg₂, Val.containsSym_of_containsSymWithTy hs₂⟩, ?_⟩
    have hp₁ := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy hs₁)
    have hp₂ : v₁.countSym σ ≤ A₁.countSym σ := nat_le_list_sum (List.mem_map_of_mem hv₁)
    have hp₃ : A₁.countSym σ ≤ Ω.absCountSym σ := nat_le_list_sum (List.mem_map_of_mem hA₁)
    omega
  · have hflat : ((Ω.abs.flatMap RegionAbs.vals).map (Val.countSym σ)).sum = Ω.absCountSym σ := by
      unfold State.absCountSym RegionAbs.countSym
      generalize Ω.abs = As; induction As with
      | nil => rfl
      | cons B Bs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    exact list_containsSymWithTy_unique (hflat ▸ hc_abs)
      (List.mem_flatMap.mpr ⟨A₁, hA₁, hv₁⟩) (List.mem_flatMap.mpr ⟨A₂, hA₂, hv₂⟩) hs₁ hs₂

private theorem eqUpToRegions_of_badLoanShrTy_zero {v w : Val} {ℓ : Loan} {τ_ref : Ty}
    (hc : v.containsLoanShrWithVal ℓ w = Bool.true) (hz : v.badLoanShrTy ℓ τ_ref = 0) :
    EqUpToRegions w.ty τ_ref := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Val.badLoanShrTy, Nat.add_eq_zero_iff] at hz
    rcases hc with ⟨hℓ, hw⟩ | hu
    · subst hℓ hw
      by_cases heq : EqUpToRegions u.ty τ_ref
      · exact heq
      · have h0 := hz.1; simp [heq] at h0
    · exact ih hu hz.2
  | pair a b iha ihb =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hc
    simp only [Val.badLoanShrTy, Nat.add_eq_zero_iff] at hz
    exact hc.elim (fun h => iha h hz.1) (fun h => ihb h hz.2)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hc hz
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShrWithVal] at hc

def Val.collectSyms : Val → List (SymId × Ty)
  | .sym σ τ => [(σ, τ)]
  | .pair a b => a.collectSyms ++ b.collectSyms
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.collectSyms
  | _ => []

theorem Val.mem_collectSyms_iff {v : Val} {σ : SymId} {τ : Ty} :
    (σ, τ) ∈ v.collectSyms ↔ v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.collectSyms, List.mem_singleton, Prod.mk.injEq,
      Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | pair a b iha ihb =>
    simp [Val.collectSyms, Val.containsSymWithTy, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.collectSyms, Val.containsSymWithTy] using ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.collectSyms, Val.containsSymWithTy]

def canonicalTyEnv (Ω : State) : HLLC.TyEnv :=
  let envPart : HLLC.TyEnv := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
    if v.isBot then none else some (identToHLLC id, eraseTySharp v.ty)
  let allVals := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map Prod.snd ++
    Ω.abs.flatMap RegionAbs.vals
  let symPart : HLLC.TyEnv := (allVals.flatMap Val.collectSyms).map fun (σ, τ) => (symVar σ, eraseTySharp τ)
  let absPart : HLLC.TyEnv := Ω.abs.map fun A => (backVar A.absId, A.backFnTy)
  envPart ++ symPart ++ absPart

private theorem tyEnv_mem_of_lookup?_some {Γ : HLLC.TyEnv} {x : Var} {τ : HLLC.Ty}
    (h : HLLC.TyEnv.lookup? Γ x = some τ) : (x, τ) ∈ Γ := by
  induction Γ with
  | nil => simp [HLLC.TyEnv.lookup?] at h
  | cons hd tl ih =>
    obtain ⟨y, τ_y⟩ := hd
    simp only [HLLC.TyEnv.lookup?] at h
    split at h
    · rename_i heq; injection h with hτ; subst hτ
      cases eq_of_beq heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem tyEnv_lookup?_some_of_mem_consistent {Γ : HLLC.TyEnv} {x : Var} {τ : HLLC.Ty}
    (hmem : (x, τ) ∈ Γ) (hcons : ∀ y τ', (y, τ') ∈ Γ → y = x → τ' = τ) :
    HLLC.TyEnv.lookup? Γ x = some τ := by
  induction Γ with
  | nil => cases hmem
  | cons hd tl ih =>
    obtain ⟨y, τ_y⟩ := hd
    simp only [HLLC.TyEnv.lookup?]
    split
    · rename_i heq
      exact congrArg some (hcons y τ_y List.mem_cons_self (eq_of_beq heq))
    · rename_i hne
      rcases List.mem_cons.mp hmem with h_eq | htl
      · injection h_eq with hy _; subst hy; simp at hne
      · exact ih htl fun z τ' hz => hcons z τ' (List.mem_cons_of_mem _ hz)

private theorem canonicalTyEnv_mem_iff {Ω : State} {x : Var} {τ : HLLC.Ty} :
    (x, τ) ∈ canonicalTyEnv Ω ↔
      (∃ id v, Ω id = some v ∧ v.isBot = Bool.false ∧ x = identToHLLC id ∧ τ = eraseTySharp v.ty) ∨
      (∃ σ τ_s, Ω.containsSymWithTy σ τ_s ∧ x = symVar σ ∧ τ = eraseTySharp τ_s) ∨
      (∃ A ∈ Ω.abs, x = backVar A.absId ∧ τ = A.backFnTy) := by
  unfold canonicalTyEnv
  simp only [List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ((⟨id, v, hmem, hif⟩ | ⟨σ, τ_s, ⟨w, hw, hcol⟩, hmk⟩) | ⟨A, hA, hmk⟩)
    · cases hb : v.isBot <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hif
      exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem, hb, hif.1.symm, hif.2.symm⟩
    · injection hmk with hx hτ
      have hcon : Ω.containsSymWithTy σ τ_s := by
        rcases hw with ⟨id, v, hmem, rfl⟩ | ⟨A, hA, hv⟩
        · exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem, Val.mem_collectSyms_iff.mp hcol⟩
        · exact .inr ⟨A, hA, w, hv, Val.mem_collectSyms_iff.mp hcol⟩
      exact .inr (.inl ⟨σ, τ_s, hcon, hx.symm, hτ.symm⟩)
    · injection hmk with hx hτ; exact .inr (.inr ⟨A, hA, hx.symm, hτ.symm⟩)
  · rintro (⟨id, v, hg, hb, rfl, rfl⟩ | ⟨σ, τ_s, hcon, rfl, rfl⟩ | ⟨A, hA, rfl, rfl⟩)
    · exact .inl (.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hg, by simp [hb]⟩)
    · refine .inl (.inr ⟨σ, τ_s, ?_, rfl⟩)
      rcases hcon with ⟨id, v, hg, hs⟩ | ⟨A, hA, v, hv, hs⟩
      · exact ⟨v, .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hg, rfl⟩, Val.mem_collectSyms_iff.mpr hs⟩
      · exact ⟨v, .inr ⟨A, hA, hv⟩, Val.mem_collectSyms_iff.mpr hs⟩
    · exact .inr ⟨A, hA, rfl⟩

private theorem abs_eq_of_nodup_absId {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (heid : A₁.absId = A₂.absId) : A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnodup.1 ⟨A₂, h₂', heid.symm⟩)
    · exact False.elim (hnodup.1 ⟨A₁, h₁', heid⟩)
    · exact ih hnodup.2 h₁' h₂'

private theorem canonicalTyEnv_consistent {Ω : State} (hΩ : Ω.WF) {x : Var} {τ₁ τ₂ : HLLC.Ty}
    (h₁ : (x, τ₁) ∈ canonicalTyEnv Ω) (h₂ : (x, τ₂) ∈ canonicalTyEnv Ω) : τ₁ = τ₂ := by
  rcases canonicalTyEnv_mem_iff.mp h₁ with ⟨id₁, v₁, hg₁, _, rfl, rfl⟩ | ⟨σ₁, τs₁, hc₁, rfl, rfl⟩ | ⟨A₁, hA₁, rfl, rfl⟩ <;>
  rcases canonicalTyEnv_mem_iff.mp h₂ with ⟨id₂, v₂, hg₂, _, he, rfl⟩ | ⟨σ₂, τs₂, hc₂, he, rfl⟩ | ⟨A₂, hA₂, he, rfl⟩
  · cases identToHLLC_inj.mp he; rw [hg₁] at hg₂; injection hg₂ with hv; subst hv; rfl
  · exact False.elim (identToHLLC_ne_symVar id₁ σ₂ he)
  · exact False.elim (identToHLLC_ne_backVar id₁ A₂.absId he)
  · exact False.elim (identToHLLC_ne_symVar id₂ σ₁ he.symm)
  · cases symVar_inj.mp he; rw [hΩ.containsSymWithTy_unique hc₁ hc₂]
  · exact False.elim (symVar_ne_backVar σ₁ A₂.absId he)
  · exact False.elim (identToHLLC_ne_backVar id₂ A₁.absId he.symm)
  · exact False.elim (symVar_ne_backVar σ₂ A₁.absId he.symm)
  · rw [abs_eq_of_nodup_absId hΩ.allUniqueAbs hA₁ hA₂ (backVar_inj.mp he)]

theorem State.WF.canonicalEnvWellTyped {Ω : State} (hΩ : Ω.WF) :
    EnvWellTyped Ω (canonicalTyEnv Ω) := by
  let L : Loan → HLLC.Ty := fun ℓ => eraseTySharp (Classical.choose (hΩ.sharedLoansTyped ℓ))
  refine ⟨L, fun _ => 0, {
    env_wt := fun id v hg hb => by
      rw [valHLLCTy_eq_eraseTySharp_ty]
      exact tyEnv_lookup?_some_of_mem_consistent
        (canonicalTyEnv_mem_iff.mpr (.inl ⟨id, v, hg, hb, rfl, rfl⟩))
        (fun _ _ hm he => canonicalTyEnv_consistent hΩ (he ▸ hm)
          (canonicalTyEnv_mem_iff.mpr (.inl ⟨id, v, hg, hb, rfl, rfl⟩)))
    sym_wt := fun σ τ hc =>
      tyEnv_lookup?_some_of_mem_consistent
        (canonicalTyEnv_mem_iff.mpr (.inr (.inl ⟨σ, τ, hc, rfl, rfl⟩)))
        (fun _ _ hm he => canonicalTyEnv_consistent hΩ (he ▸ hm)
          (canonicalTyEnv_mem_iff.mpr (.inr (.inl ⟨σ, τ, hc, rfl, rfl⟩))))
    abs_wt := fun A hA =>
      tyEnv_lookup?_some_of_mem_consistent
        (canonicalTyEnv_mem_iff.mpr (.inr (.inr ⟨A, hA, rfl, rfl⟩)))
        (fun _ _ hm he => canonicalTyEnv_consistent hΩ (he ▸ hm)
          (canonicalTyEnv_mem_iff.mpr (.inr (.inr ⟨A, hA, rfl, rfl⟩))))
    shr_wt := fun ℓ w hc => by
      let τ_ref := Classical.choose (hΩ.sharedLoansTyped ℓ)
      rw [valHLLCTy_eq_eraseTySharp_ty]
      have hz : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω := (Classical.choose_spec (hΩ.sharedLoansTyped ℓ)).1
      have heq : EqUpToRegions w.ty τ_ref := by
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨A, hA, v, hv, hcv⟩
        · exact eqUpToRegions_of_badLoanShrTy_zero hcv (hz.1 id v hg)
        · have hA0 : (A.vals.map (Val.badLoanShrTy ℓ τ_ref)).sum = 0 :=
            (list_sum_eq_zero_iff.mp hz.2) _ (List.mem_map.mpr ⟨A, hA, rfl⟩)
          have hv0 : v.badLoanShrTy ℓ τ_ref ≤ (A.vals.map (Val.badLoanShrTy ℓ τ_ref)).sum :=
            nat_le_list_sum (List.mem_map_of_mem hv)
          exact eqUpToRegions_of_badLoanShrTy_zero hcv (by omega)
      exact (eraseTySharp_eq_of_eqUpToRegions heq).symm
    bor_wt := fun ℓ τ hc => by
      let τ_ref := Classical.choose (hΩ.sharedLoansTyped ℓ)
      have hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω := (Classical.choose_spec (hΩ.sharedLoansTyped ℓ)).2
      have heq : EqUpToRegions τ τ_ref := by
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨A, hA, v, hv, hcv⟩
        · exact eqUpToRegions_of_badBorrowShrResTy_zero (hz.1 id v hg) hcv
        · have hA0 : (A.vals.map (Val.badBorrowShrResTy ℓ τ_ref)).sum = 0 :=
            (list_sum_eq_zero_iff.mp hz.2) _ (List.mem_map.mpr ⟨A, hA, rfl⟩)
          have hv0 : v.badBorrowShrResTy ℓ τ_ref ≤ (A.vals.map (Val.badBorrowShrResTy ℓ τ_ref)).sum :=
            nat_le_list_sum (List.mem_map_of_mem hv)
          exact eqUpToRegions_of_badBorrowShrResTy_zero (by omega) hcv
      exact (eraseTySharp_eq_of_eqUpToRegions heq).symm
  }⟩

theorem ContWellTyped.hasVar_imp_live {prog_hllc : HLLC.Prog} {Ω : State} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hΩ : Ω.WF) (hk : ContWellTyped prog_hllc Ω k τ_out) {x : Var}
    (hx : k.hasVar x = Bool.true) :
    (∃ id v, Ω id = some v ∧ v.isBot = Bool.false ∧ x = identToHLLC id) ∨
    (∃ σ, ¬ Ω.FreshSym σ ∧ x = symVar σ) ∨
    (∃ A ∈ Ω.abs, x = backVar A.absId) := by
  have hty := hk (canonicalTyEnv Ω) hΩ.canonicalEnvWellTyped
  cases hlk : HLLC.TyEnv.lookup? (canonicalTyEnv Ω) x with
  | none =>
    rw [HasType.hasVar_false_of_lookup?_none hty hlk] at hx; cases hx
  | some τ =>
    rcases canonicalTyEnv_mem_iff.mp (tyEnv_mem_of_lookup?_some hlk) with
      ⟨id, v, hg, hb, rfl, _⟩ | ⟨σ, τ_s, hcon, rfl, _⟩ | ⟨A, hA, rfl, _⟩
    · exact .inl ⟨id, v, hg, hb, rfl⟩
    · refine .inr (.inl ⟨σ, fun hf => ?_, rfl⟩)
      rcases hcon with ⟨id, v, hg, hs⟩ | ⟨A, hA, v, hv, hs⟩
      · exact hf (.inl ⟨id, v, hg, Val.containsSym_of_containsSymWithTy hs⟩)
      · exact hf (.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, Val.containsSym_of_containsSymWithTy hs⟩⟩)
    · exact .inr (.inr ⟨A, hA, rfl⟩)

theorem ContWellTyped.substMany_eq_of_live_eq {prog_hllc : HLLC.Prog} {Ω : State} {k : HLLC.Expr}
    {τ_out : HLLC.Ty} (hΩ : Ω.WF) (hk : ContWellTyped prog_hllc Ω k τ_out) {ρ₁ ρ₂ : HLLCEnv}
    (henv : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ₁.lookup? (identToHLLC id) = ρ₂.lookup? (identToHLLC id))
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ))
    (habs : ∀ A ∈ Ω.abs, ρ₁.lookup? (backVar A.absId) = ρ₂.lookup? (backVar A.absId)) :
    k.substMany ρ₁ = k.substMany ρ₂ := by
  refine Expr.substMany_congr_lookup fun x hx => ?_
  rcases hk.hasVar_imp_live hΩ hx with ⟨id, v, hg, hb, rfl⟩ | ⟨σ, hn, rfl⟩ | ⟨A, hA, rfl⟩
  · exact henv id v hg hb
  · exact hsym σ hn
  · exact habs A hA

/-! ## 2. `RefreshIdentEnv` & `RefreshHoleRootEnv` Lookup Identity on `ValCoherent` -/

theorem RefreshIdentEnv.lookup?_eq_of_valCoherent {Ω : State} {id₀ : Ident} {ρ ρ' : HLLCEnv}
    (hvc : EnvState.ValCoherent { Ω := Ω, ρ := ρ })
    (href : RefreshIdentEnv Ω id₀ ρ ρ') (x : Var) :
    ρ'.lookup? x = ρ.lookup? x := by
  cases href with
  | inactive _ => rfl
  | active hlook hnotBot heval =>
    obtain ⟨hv₀, hlk₀, heval₀⟩ := hvc id₀ _ hlook hnotBot
    change EvalValWithPrev Ω ρ _ (some hv₀) (some hv₀) at heval₀
    rw [hlk₀] at heval
    cases heval.det heval₀
    dsimp [HLLCEnv.setOpt]
    rw [HLLCEnv.lookup?_set]
    split
    · rename_i heq; subst heq; exact hlk₀.symm
    · rfl

theorem RefreshHoleRootEnv.lookup?_eq_of_valCoherent {Ω : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (hvc : EnvState.ValCoherent { Ω := Ω, ρ := ρ })
    (href : RefreshHoleRootEnv Ω h ρ ρ') (x : Var) :
    ρ'.lookup? x = ρ.lookup? x := by
  cases href with
  | noneRoot _ => rfl
  | someRoot _ href_id => exact href_id.lookup?_eq_of_valCoherent hvc x

theorem RefreshHoleRootEnv.lookup?_sym_back_eq {Ω : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω h ρ ρ') :
    (∀ σ, ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
    (∀ a, ρ'.lookup? (backVar a) = ρ.lookup? (backVar a)) := by
  cases href with
  | noneRoot _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @someRoot id₀ _ _ hr =>
    cases hr with
    | inactive _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | active _ _ _ =>
      exact ⟨fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_symVar id₀ σ).symm _,
             fun a => HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_backVar id₀ a).symm _⟩

private theorem toAbs_containsSymWithTy_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    {A : RegionAbs} (hA : A ∈ As) {w : Val} (hw : w ∈ A.vals) {σ : SymId} {τ : Ty}
    (hsym : w.containsSymWithTy σ τ = Bool.true) :
    v.containsSymWithTy σ τ = Bool.true := by
  induction h generalizing A w with
  | empty _ => cases hA
  | plain _ _ _ => simp only [List.mem_singleton] at hA; subst hA; simp only [List.mem_singleton] at hw; subst hw; exact hsym
  | sumLeft _ ih | sumRight _ ih => exact ih hA hw hsym
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsSymWithTy, ihl hl hw hsym]
    · simp [Val.containsSymWithTy, ihr hr hw hsym]
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA; simp only [List.mem_singleton] at hw; subst hw
    simp [Val.containsSymWithTy] at hsym
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA; simp only [List.mem_singleton] at hw; subst hw
    simpa [Val.containsSymWithTy] using hsym
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hw with rfl | hrest
    · simp [Val.containsSymWithTy] at hsym
    · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hrest
      exact ih hB hwB hsym

private theorem toAbsEnv_empty_of_isBot {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (hto : ToAbsEnv e_u v As ρ idx ρ_out) (hbot : v.isBot = Bool.true) :
    As = [] ∧ ρ_out = ρ := by
  cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hbot
  cases hto with
  | empty _ => exact ⟨rfl, rfl⟩
  | plain _ _ hp => simp [Val.isPlainVal] at hp

private theorem MergeAbs.vals_mem_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A)
    {w : Val} (hw : w ∈ A.vals) : w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union _ _ _ => exact List.mem_append.mp hw
  | mutCancel hv₀ hv₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · left; rw [hv₀]; simp only [List.mem_append] at h₀ ⊢; exact h₀.imp Or.inl id
    · right; rw [hv₁]; simp only [List.mem_append] at h₁ ⊢; exact h₁.imp Or.inl id
  | sharedCancel _ hv₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · exact .inl h₀
    · right; rw [hv₁]; simp only [List.mem_append] at h₁ ⊢; exact h₁.imp Or.inl id

private theorem SharedReborrowVal.no_mut_loans_borrows {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v.activeLoansMutTyped = [] ∧ v.activeBorrowsMutTyped = [] ∧
    v_k.activeLoansMutTyped = [] ∧ v_k.activeBorrowsMutTyped = [] ∧
    v_f.activeLoansMutTyped = [] ∧ v_f.activeBorrowsMutTyped = [] := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sym hp _ _ _ =>
    obtain ⟨hl, hb⟩ := activeLoansBorrows_eq_nil_of_isPlainVal hp
    exact ⟨hl, hb, hl, hb, rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, iha.1, iha.2.1, iha.2.2.1,
      iha.2.2.2.1, iha.2.2.2.2.1, iha.2.2.2.2.2, ihb.1, ihb.2.1, ihb.2.2.1,
      ihb.2.2.2.1, ihb.2.2.2.2.1, ihb.2.2.2.2.2]

private theorem containsBorrowShrResWithTy_false_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) (τ : Ty) :
    v.containsBorrowShrResWithTy ℓ τ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrResWithTy]

/-! ## 3. Forward `EnvState.SemWF` Preservation Across `StateRelEnv` -/

theorem lookup?_bindValSymsEnv_of_ne_sym (w : Val) (hv : HLLC.Val) (ρ : HLLCEnv) {x : Var}
    (hx : ∀ σ, w.containsSym σ = Bool.true → x ≠ symVar σ) :
    (bindValSymsEnv w hv ρ).lookup? x = ρ.lookup? x := by
  induction w generalizing hv ρ with
  | sym σ _ =>
    simp only [bindValSymsEnv, HLLCEnv.lookup?_set]
    split
    · rename_i heq; exact False.elim (hx σ (by simp [Val.containsSym]) heq)
    · rfl
  | pair a b iha ihb =>
    have ha : ∀ σ, a.containsSym σ = Bool.true → x ≠ symVar σ :=
      fun σ hs => hx σ (by simp [Val.containsSym, hs])
    have hb : ∀ σ, b.containsSym σ = Bool.true → x ≠ symVar σ :=
      fun σ hs => hx σ (by simp [Val.containsSym, hs])
    cases hv with
    | pair hva hvb => exact (ihb hvb _ hb).trans (iha hva ρ ha)
    | _ => exact (ihb _ _ hb).trans (iha _ ρ ha)
  | left v _ ih =>
    have hv' : ∀ σ, v.containsSym σ = Bool.true → x ≠ symVar σ :=
      fun σ hs => hx σ (by simpa [Val.containsSym] using hs)
    cases hv with
    | inl hvl => exact ih hvl ρ hv'
    | _ => exact ih _ ρ hv'
  | right v _ ih =>
    have hv' : ∀ σ, v.containsSym σ = Bool.true → x ≠ symVar σ :=
      fun σ hs => hx σ (by simpa [Val.containsSym] using hs)
    cases hv with
    | inr hvr => exact ih hvr ρ hv'
    | _ => exact ih _ ρ hv'
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hv ρ fun σ hs => hx σ (by simpa [Val.containsSym] using hs)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem bindValSymsEnv_sym_hasType {prog_hllc : HLLC.Prog} (w : Val) (hv : HLLC.Val) (ρ : HLLCEnv)
    (hhv : HLLC.ValHasType prog_hllc hv (eraseTySharp w.ty))
    (hcnt : ∀ σ, w.countSym σ ≤ 1)
    {σ : SymId} {τ : Ty} (hcon : w.containsSymWithTy σ τ = Bool.true) :
    ∃ u, (bindValSymsEnv w hv ρ).lookup? (symVar σ) = some u ∧
      HLLC.ValHasType prog_hllc u (eraseTySharp τ) := by
  induction w generalizing hv ρ with
  | sym σ' τ' =>
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcon
    rcases hcon with ⟨rfl, rfl⟩
    exact ⟨hv, by simp [bindValSymsEnv], hhv⟩
  | pair a b iha ihb =>
    have hca : ∀ σ', a.countSym σ' ≤ 1 := fun σ' => by have := hcnt σ'; simp [Val.countSym] at this; omega
    have hcb : ∀ σ', b.countSym σ' ≤ 1 := fun σ' => by have := hcnt σ'; simp [Val.countSym] at this; omega
    have ⟨hva, hvb, hta, htb, heq_pair⟩ : ∃ hva hvb,
        HLLC.ValHasType prog_hllc hva (eraseTySharp a.ty) ∧
        HLLC.ValHasType prog_hllc hvb (eraseTySharp b.ty) ∧
        bindValSymsEnv (.pair a b) hv ρ = bindValSymsEnv b hvb (bindValSymsEnv a hva ρ) := by
      cases hv with
      | pair hva hvb => cases hhv with | pair ha hb => exact ⟨hva, hvb, ha, hb, rfl⟩
      | _ => exact ⟨_, _, defaultHLLCVal_hasType prog_hllc a.ty, defaultHLLCVal_hasType prog_hllc b.ty, rfl⟩
    rw [heq_pair]
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at hcon
    rcases hcon with ha | hb
    · have hnb : b.containsSym σ = Bool.false := by
        cases hsb : b.containsSym σ
        · rfl
        · have := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_of_containsSymWithTy ha)
          have := Val.containsSym_iff_countSym_pos.mp hsb
          have := hcnt σ; simp [Val.countSym] at this; omega
      rw [lookup?_bindValSymsEnv_of_ne_sym b hvb _ fun σ' hs he => by
        cases symVar_inj.mp he; rw [hnb] at hs; cases hs]
      exact iha hva ρ hta hca ha
    · exact ihb hvb _ htb hcb hb
  | left v τ₁ ih =>
    have ⟨hvl, htl, heq_l⟩ : ∃ hvl, HLLC.ValHasType prog_hllc hvl (eraseTySharp v.ty) ∧
        bindValSymsEnv (.left v τ₁) hv ρ = bindValSymsEnv v hvl ρ := by
      cases hv with
      | inl hvl => cases hhv with | inl hl => exact ⟨hvl, hl, rfl⟩
      | _ => exact ⟨_, defaultHLLCVal_hasType prog_hllc v.ty, rfl⟩
    rw [heq_l]; exact ih hvl ρ htl hcnt hcon
  | right v τ₀ ih =>
    have ⟨hvr, htr, heq_r⟩ : ∃ hvr, HLLC.ValHasType prog_hllc hvr (eraseTySharp v.ty) ∧
        bindValSymsEnv (.right v τ₀) hv ρ = bindValSymsEnv v hvr ρ := by
      cases hv with
      | inr hvr => cases hhv with | inr hr => exact ⟨hvr, hr, rfl⟩
      | _ => exact ⟨_, defaultHLLCVal_hasType prog_hllc v.ty, rfl⟩
    rw [heq_r]; exact ih hvr ρ htr hcnt hcon
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ hhv hcnt hcon
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSymWithTy] at hcon

theorem State.containsSymWithTy_of_update {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω')
    {σ : SymId} {τ : Ty} (hc : Ω'.containsSymWithTy σ τ) :
    Ω.containsSymWithTy σ τ ∨ w_new.containsSymWithTy σ τ = Bool.true := by
  rcases State.update_decomp hlook hupd with
    ⟨_, id, ro, rn, hget, rfl, hr, _⟩ | ⟨_, absId, A, idx, ro, rn, _, hfind, _, hidx, rfl, hr⟩
  · rcases hc with ⟨id', v', hg', hs'⟩ | ⟨B, hB, v', hv', hs'⟩
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg'; injection hg' with hv; subst hv
        exact (hr.containsSymWithTy hs').imp (fun h => .inl ⟨id', ro, hget, h⟩) id
      · rw [State.set_ne _ _ he] at hg'; exact .inl (.inl ⟨id', v', hg', hs'⟩)
    · exact .inl (.inr ⟨B, hB, v', hv', hs'⟩)
  · rcases hc with ⟨id', v', hg', hs'⟩ | ⟨B', hB', v', hv', hs'⟩
    · exact .inl (.inl ⟨id', v', hg', hs'⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB_eq⟩ := hB'
      by_cases he : B.absId == absId
      · simp only [he, ↓reduceIte] at hB_eq; subst hB_eq
        rcases List.mem_set_cases hv' with rfl | hv_old
        · exact (hr.containsSymWithTy hs').imp
            (fun h => .inr ⟨A, List.mem_of_find?_eq_some hfind, ro, List.mem_of_getElem? hidx, h⟩) id
        · exact .inl (.inr ⟨A, List.mem_of_find?_eq_some hfind, v', hv_old, hs'⟩)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hB_eq; subst hB_eq
        exact .inl (.inr ⟨B, hB, v', hv', hs'⟩)

theorem State.abs_backFnTy_of_update {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω')
    (hty : eraseTySharp w_new.ty = eraseTySharp v_old.ty)
    (hloans : w_new.activeLoansMutTyped = v_old.activeLoansMutTyped)
    (hbors : w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd)
    {B' : RegionAbs} (hB' : B' ∈ Ω'.abs) :
    ∃ B ∈ Ω.abs, B'.absId = B.absId ∧ B'.backFnTy = B.backFnTy := by
  rcases State.update_decomp hlook hupd with
    ⟨_, id, _, _, _, rfl, _, _⟩ | ⟨_, absId, A, idx, ro, rn, _, hfind, _, hidx, rfl, hr⟩
  · exact ⟨B', hB', rfl, rfl⟩
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB_eq⟩ := hB'
    by_cases he : B.absId == absId
    · simp only [he, ↓reduceIte] at hB_eq; subst hB_eq
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)
      have hBA : B = A := abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hfind)
        ((eq_of_beq he).trans hA_id.symm)
      subst hBA
      exact ⟨B, hB, rfl, RegionAbs.backFnTy_set_eq hidx (hr.activeLoansMutTyped_eq hloans)
        (hr.activeBorrowsMutTyped_snd_eq hty hbors)⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hB_eq; subst hB_eq
      exact ⟨B, hB, rfl, rfl⟩

theorem ClosureSemWF.of_backFnTy_eq {A B : RegionAbs} {f : HLLC.Val}
    (hEq : B.backFnTy = A.backFnTy)
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f) :
    ClosureSemWF (mkTupleTy B.loanMutTys) (mkTupleTy B.borrowMutTys) f := by
  injection hEq with hl hb; rwa [hl, hb]

private theorem rewriteBorrowShrRes_preserves_sym_abs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hall₁ : Ω₁.AllUniqueAbs) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.AllUniqueAbs ∧
    (∀ σ τ, Ω₂.containsSymWithTy σ τ → Ω₁.containsSymWithTy σ τ) ∧
    (∀ B' ∈ Ω₂.abs, ∃ B ∈ Ω₁.abs, B'.absId = B.absId ∧ B'.backFnTy = B.backFnTy) := by
  induction hrew with
  | refl => exact ⟨hall₁, fun _ _ h => h, fun B hB => ⟨B, hB, rfl, rfl⟩⟩
  | stepShr _ hlook hupd _ ih =>
    obtain ⟨ha, hs, hb⟩ := ih
    have hid := State.abs_map_absId_of_update hlook hupd
    refine ⟨by unfold State.AllUniqueAbs; rwa [hid], fun σ τ hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h | h
      · exact hs σ τ h
      · simp [Val.containsSymWithTy] at h
    · obtain ⟨B₁, hB₁, hid₁, hty₁⟩ := State.abs_backFnTy_of_update ha hlook hupd rfl rfl rfl hB'
      obtain ⟨B₀, hB₀, hid₀, hty₀⟩ := hb B₁ hB₁
      exact ⟨B₀, hB₀, hid₁.trans hid₀, hty₁.trans hty₀⟩
  | stepRes _ hlook hupd _ ih =>
    obtain ⟨ha, hs, hb⟩ := ih
    have hid := State.abs_map_absId_of_update hlook hupd
    refine ⟨by unfold State.AllUniqueAbs; rwa [hid], fun σ τ hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h | h
      · exact hs σ τ h
      · simp [Val.containsSymWithTy] at h
    · obtain ⟨B₁, hB₁, hid₁, hty₁⟩ := State.abs_backFnTy_of_update ha hlook hupd rfl rfl rfl hB'
      obtain ⟨B₀, hB₀, hid₀, hty₀⟩ := hb B₁ hB₁
      exact ⟨B₀, hB₀, hid₁.trans hid₀, hty₁.trans hty₀⟩

private theorem rewriteBorrowShr_preserves_sym_abs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hall₁ : Ω₁.AllUniqueAbs) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.AllUniqueAbs ∧
    (∀ σ τ, Ω₂.containsSymWithTy σ τ → Ω₁.containsSymWithTy σ τ) ∧
    (∀ B' ∈ Ω₂.abs, ∃ B ∈ Ω₁.abs, B'.absId = B.absId ∧ B'.backFnTy = B.backFnTy) := by
  induction hrew with
  | refl => exact ⟨hall₁, fun _ _ h => h, fun B hB => ⟨B, hB, rfl, rfl⟩⟩
  | step _ hlook hupd _ ih =>
    obtain ⟨ha, hs, hb⟩ := ih
    have hid := State.abs_map_absId_of_update hlook hupd
    refine ⟨by unfold State.AllUniqueAbs; rwa [hid], fun σ τ hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h | h
      · exact hs σ τ h
      · simp [Val.containsSymWithTy] at h
    · obtain ⟨B₁, hB₁, hid₁, hty₁⟩ := State.abs_backFnTy_of_update ha hlook hupd rfl rfl rfl hB'
      obtain ⟨B₀, hB₀, hid₀, hty₀⟩ := hb B₁ hB₁
      exact ⟨B₀, hB₀, hid₁.trans hid₀, hty₁.trans hty₀⟩

private theorem rewriteBorrowShrList_preserves_sym_abs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hall₁ : Ω₁.AllUniqueAbs) (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) :
    Ω₂.AllUniqueAbs ∧
    (∀ σ τ, Ω₂.containsSymWithTy σ τ → Ω₁.containsSymWithTy σ τ) ∧
    (∀ B' ∈ Ω₂.abs, ∃ B ∈ Ω₁.abs, B'.absId = B.absId ∧ B'.backFnTy = B.backFnTy) := by
  induction hrew with
  | nil _ => exact ⟨hall₁, fun _ _ h => h, fun B hB => ⟨B, hB, rfl, rfl⟩⟩
  | cons hstep _ ih =>
    obtain ⟨ha₁, hs₁, hb₁⟩ := rewriteBorrowShr_preserves_sym_abs hall₁ hstep
    obtain ⟨ha₂, hs₂, hb₂⟩ := ih ha₁
    refine ⟨ha₂, fun σ τ h => hs₁ σ τ (hs₂ σ τ h), fun B' hB' => ?_⟩
    obtain ⟨B₁, hB₁, hid₁, hty₁⟩ := hb₂ B' hB'
    obtain ⟨B₀, hB₀, hid₀, hty₀⟩ := hb₁ B₁ hB₁
    exact ⟨B₀, hB₀, hid₁.trans hid₀, hty₁.trans hty₀⟩

private theorem val_substLoan_sym_loans_bors (ℓ_new ℓ_old : Loan) (u : Val) :
    (∀ σ τ, (u.substLoan ℓ_new ℓ_old).containsSymWithTy σ τ = u.containsSymWithTy σ τ) ∧
    (u.substLoan ℓ_new ℓ_old).activeLoansMutTyped.map Prod.snd = u.activeLoansMutTyped.map Prod.snd ∧
    (u.substLoan ℓ_new ℓ_old).activeBorrowsMutTyped.map Prod.snd = u.activeBorrowsMutTyped.map Prod.snd ∧
    (u.substLoan ℓ_new ℓ_old).ty = u.ty := by
  induction u with
  | lit _ | bot _ | sym _ _ | ignored _ | borrowShr _ _ | borrowRes _ _ =>
    exact ⟨fun _ _ => rfl, rfl, rfl, by simp [Val.substLoan, Val.ty]⟩
  | loanMut ℓ τ =>
    exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  | borrowMut ℓ v ih =>
    exact ⟨ih.1, ih.2.1, by simp [Val.substLoan, Val.activeBorrowsMutTyped, ih.2.2.2], by simp [Val.substLoan, Val.ty, ih.2.2.2]⟩
  | loanShr ℓ v ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, by simp [Val.substLoan, Val.ty, ih.2.2.2]⟩
  | left v τ ih | right v τ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, by simp [Val.substLoan, Val.ty, ih.2.2.2]⟩
  | pair a b iha ihb =>
    exact ⟨fun σ τ => by simp [Val.substLoan, Val.containsSymWithTy, iha.1, ihb.1],
      by simp [Val.substLoan, Val.activeLoansMutTyped, List.map_append, iha.2.1, ihb.2.1],
      by simp [Val.substLoan, Val.activeBorrowsMutTyped, List.map_append, iha.2.2.1, ihb.2.2.1],
      by simp [Val.substLoan, Val.ty, iha.2.2.2, ihb.2.2.2]⟩

private theorem sharedReborrowVal_sym_props {Ω : State} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_keep v_fresh splits) :
    (∀ σ τ, v_keep.containsSymWithTy σ τ = Bool.true → v.containsSymWithTy σ τ = Bool.true) ∧
    (∀ σ, v_fresh.countSym σ ≤ 1) ∧
    (∀ σ, v_fresh.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨fun _ _ h => h, fun _ => Nat.zero_le _, fun _ hs => by simp [Val.containsSym] at hs⟩
  | @sym w σ₀ τ hplain hfresh _ _ =>
    refine ⟨fun _ _ h => h, fun σ => by by_cases hEq : (σ == σ₀) = Bool.true <;> simp [Val.countSym, hEq],
      fun σ hs => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hs; subst hs; exact hfresh
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    obtain ⟨hka, hcfa, hfa⟩ := iha
    obtain ⟨hkb, hcfb, hfb⟩ := ihb
    refine ⟨fun σ τ hs => by
        simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs ⊢
        exact hs.imp (hka σ τ) (hkb σ τ),
      fun σ => ?_,
      fun σ hs => by
        simp only [Val.containsSym, Bool.or_eq_true] at hs
        exact hs.elim (hfa σ) (hfb σ)⟩
    simp only [Val.countSym]
    rcases hdisj σ with hna | hnb
    · have : a_f.countSym σ = 0 := by
        cases hc : a_f.countSym σ
        · rfl
        · rw [Val.containsSym_iff_countSym_pos.mpr (by omega)] at hna; cases hna
      have := hcfb σ; omega
    · have : b_f.countSym σ = 0 := by
        cases hc : b_f.countSym σ
        · rfl
        · rw [Val.containsSym_iff_countSym_pos.mpr (by omega)] at hnb; cases hnb
      have := hcfa σ; omega

private theorem update_preserves_abs_wt {prog_hllc : HLLC.Prog} {S_l : EnvState} {Ω_r : State} {ρ_r : HLLCEnv}
    {h : Hole} {v_old w_new : Val}
    (hS : S_l.SemWF prog_hllc) (hlook : S_l.Ω.lookup h = some v_old) (hupd : S_l.Ω.update h w_new = some Ω_r)
    (hty : eraseTySharp w_new.ty = eraseTySharp v_old.ty)
    (hloans : w_new.activeLoansMutTyped = v_old.activeLoansMutTyped)
    (hbors : w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd)
    (hback_eq : ∀ a, ρ_r.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    {B' : RegionAbs} (hB' : B' ∈ Ω_r.abs) :
    ∃ f, ρ_r.lookup? (backVar B'.absId) = some f ∧
      ClosureSemWF (mkTupleTy B'.loanMutTys) (mkTupleTy B'.borrowMutTys) f := by
  obtain ⟨B, hB, hid, hbfn⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd hty hloans hbors hB'
  obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
  exact ⟨f, by rw [hid, hback_eq]; exact hlk, ClosureSemWF.of_backFnTy_eq hbfn hf⟩

private theorem updateAbsVals_preserves_semWF {prog_hllc : HLLC.Prog} {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hrel : StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId vals') S_l.ρ))
    (hS : S_l.SemWF prog_hllc) (hA : S_l.findAbs? A.absId = some A)
    (hsym_sub : ∀ σ τ, (∃ v ∈ vals', v.containsSymWithTy σ τ = Bool.true) → ∃ v ∈ A.vals, v.containsSymWithTy σ τ = Bool.true)
    (hbfn : ({ A with vals := vals' } : RegionAbs).backFnTy = A.backFnTy) :
    (S_l.stepTo (S_l.Ω.updateAbsVals A.absId vals') S_l.ρ).SemWF prog_hllc where
  wf := hrel.preserves_wf hS.wf
  sym_wt σ τ hc := by
    rcases hc with ⟨id, v, hg, hs⟩ | ⟨B', hB', v, hv, hs⟩
    · exact hS.sym_wt σ τ (.inl ⟨id, v, hg, hs⟩)
    · simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hBeq⟩ := hB'
      by_cases he : B.absId == A.absId
      · simp only [he, ↓reduceIte] at hBeq; subst hBeq
        obtain ⟨u, hu, hsu⟩ := hsym_sub σ τ ⟨v, hv, hs⟩
        exact hS.sym_wt σ τ (.inr ⟨A, List.mem_of_find?_eq_some hA, u, hu, hsu⟩)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hBeq; subst hBeq
        exact hS.sym_wt σ τ (.inr ⟨B, hB, v, hv, hs⟩)
  abs_wt B' hB' := by
    simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hBeq⟩ := hB'
    by_cases he : B.absId == A.absId
    · simp only [he, ↓reduceIte] at hBeq; subst hBeq
      have hBA : B = A := abs_eq_of_nodup_absId hS.wf.wf_Ω.allUniqueAbs hB (List.mem_of_find?_eq_some hA) (eq_of_beq he)
      subst hBA; obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
      exact ⟨f, hlk, ClosureSemWF.of_backFnTy_eq hbfn hf⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hBeq; subst hBeq
      exact hS.abs_wt B hB

private theorem countSym_le_one_of_lookup {Ω : State} (hΩ : Ω.WF) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (σ : SymId) : v.countSym σ ≤ 1 := by
  induction h generalizing v with
  | id id => exact (hΩ.uniqueSym σ).1 id v hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      rw [hA] at hlook
      have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := RegionAbs.countSym σ) (List.mem_of_find?_eq_some hA))
      have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countSym σ) (List.mem_of_getElem? hlook))
      have htot := (hΩ.uniqueSym σ).2.2.1
      dsimp [State.absCountSym, RegionAbs.countSym] at h1 h2 htot; omega
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> (split at hlook <;> try contradiction) <;> cases hlook
    · have := ih ‹_›; simp [Val.countSym] at this; omega
    · have := ih ‹_›; simp [Val.countSym] at this; omega
    · have := ih ‹_›; simpa [Val.countSym] using this
    · have := ih ‹_›; simpa [Val.countSym] using this
    · have := ih ‹_›; simpa [Val.countSym] using this
    · have := ih ‹_›; simpa [Val.countSym] using this

private theorem reborrow_preserves_semWF_aux {prog_hllc : HLLC.Prog} {S_l : EnvState}
    {Ω₁ Ω₃ : State} {h_loan : Hole} {ℓ₀ : Loan} {v v_keep v_fresh w_hole : Val}
    {splits : List (Loan × Loan)} {A_new : RegionAbs} {hv? : Option HLLC.Val}
    (hS : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l (S_l.stepTo (Ω₃.pushAbs A_new)
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar A_new.absId) (.lam (tmpVar 0) (.val (.lit .unit))))))
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshAbs : S_l.FreshAbsId A_new.absId)
    (hupd : S_l.Ω.update h_loan w_hole = some Ω₁)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hrew₃ : (∀ σ τ, Ω₃.containsSymWithTy σ τ → Ω₁.containsSymWithTy σ τ) ∧
             (∀ B' ∈ Ω₃.abs, ∃ B ∈ Ω₁.abs, B'.absId = B.absId ∧ B'.backFnTy = B.backFnTy))
    (hw_hole : w_hole = .loanShr ℓ₀ v_keep ∨ ∃ ℓ₁, w_hole = .loanShr ℓ₁ v_fresh)
    (hA_vals : (∃ ℓ₁, A_new.vals = [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep]) ∨
               (∃ ℓ₁, A_new.vals = [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh])) :
    (S_l.stepTo (Ω₃.pushAbs A_new)
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar A_new.absId) (.lam (tmpVar 0) (.val (.lit .unit))))).SemWF prog_hllc := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS.wf.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS.wf.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  have hcon_v := State.findSharedLoanVal?_some_implies hf₀
  have hv_wt : HLLC.ValHasType [] hv_v (eraseTySharp v_fresh.ty) := hpart.ty_eq.2 ▸
    hS.valHasType_of_evalVal hev_v rfl
      (fun σ' τ' hs => by
        rcases hcon_v with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
        · exact .inl ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩
        · exact .inr ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
        (by rcases hcon_v with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
            · exact .inl ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩
            · exact .inr ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩) hf')
  obtain ⟨hkeep_sym, hfresh_cnt, hfresh_only⟩ := sharedReborrowVal_sym_props hpart
  have hnlb := hpart.no_mut_loans_borrows
  have hsym_of : ∀ σ τ_s, S_l.Ω.containsSymWithTy σ τ_s ∨ v_fresh.containsSymWithTy σ τ_s = Bool.true →
      ∃ hv_s, ((bindValSymsEnv v_fresh hv_v S_l.ρ).set (backVar A_new.absId) (.lam (tmpVar 0) (.val (.lit .unit)))).lookup? (symVar σ) = some hv_s ∧
        HLLC.ValHasType [] hv_s (eraseTySharp τ_s) := fun σ τ_s hor => by
    rw [HLLCEnv.lookup?_set]; simp only [symVar_ne_backVar σ A_new.absId, ↓reduceIte]
    rcases hor with hold | hfr
    · by_cases hcf : v_fresh.containsSym σ = Bool.true
      · exact False.elim (hfresh_only σ hcf (State.containsSym_of_containsSymWithTy hold))
      · simp only [Bool.not_eq_true] at hcf
        rw [lookup?_bindValSymsEnv_of_ne_sym v_fresh hv_v S_l.ρ (fun σ' hs he => by cases symVar_inj.mp he; rw [hcf] at hs; cases hs)]
        exact hS.sym_wt σ τ_s hold
    · exact bindValSymsEnv_sym_hasType v_fresh hv_v S_l.ρ hv_wt hfresh_cnt hfr
  have hc₁_to_or : ∀ {σ τ_s}, Ω₁.containsSymWithTy σ τ_s → S_l.Ω.containsSymWithTy σ τ_s ∨ v_fresh.containsSymWithTy σ τ_s = Bool.true := fun hc₁ => by
    rcases State.containsSymWithTy_of_update hlook hupd hc₁ with hold | hnew
    · exact .inl hold
    · rcases hw_hole with rfl | ⟨_, rfl⟩
      · exact .inl (State.containsSymWithTy_of_lookup hlook (hkeep_sym _ _ hnew))
      · exact .inr hnew
  refine ⟨hrel.preserves_wf hS.wf, fun σ τ_s hc => hsym_of σ τ_s ?_, fun B' hB' => ?_⟩
  · rcases hc with ⟨id, w, hg, hs⟩ | ⟨B', hB', w, hw, hs⟩
    · exact hc₁_to_or (hrew₃.1 σ τ_s (.inl ⟨id, w, hg, hs⟩))
    · rcases List.mem_append.mp hB' with hB₃ | hBA
      · exact hc₁_to_or (hrew₃.1 σ τ_s (.inr ⟨B', hB₃, w, hw, hs⟩))
      · simp only [List.mem_singleton] at hBA; subst hBA
        rcases hA_vals with ⟨_, hAv⟩ | ⟨_, hAv⟩ <;> rw [hAv] at hw <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        · rcases hw with rfl | rfl
          · simp [Val.containsSymWithTy] at hs
          · exact .inl (State.containsSymWithTy_of_lookup hlook (hkeep_sym _ _ hs))
        · rcases hw with rfl | rfl
          · simp [Val.containsSymWithTy] at hs
          · exact .inr hs
  · rcases List.mem_append.mp hB' with hB₃ | hBA
    · obtain ⟨B₁, hB₁, hid₁, hty₁⟩ := hrew₃.2 B' hB₃
      have hw_ty : eraseTySharp w_hole.ty = eraseTySharp (Val.loanShr ℓ₀ v).ty := by
        rcases hw_hole with rfl | ⟨_, rfl⟩ <;> simp [Val.ty, hpart.ty_eq.1, hpart.ty_eq.2]
      have hw_l : w_hole.activeLoansMutTyped = (Val.loanShr ℓ₀ v).activeLoansMutTyped := by
        rcases hw_hole with rfl | ⟨_, rfl⟩ <;> simp [Val.activeLoansMutTyped, hnlb.1, hnlb.2.2.1, hnlb.2.2.2.2.1]
      have hw_b : w_hole.activeBorrowsMutTyped.map Prod.snd = (Val.loanShr ℓ₀ v).activeBorrowsMutTyped.map Prod.snd := by
        rcases hw_hole with rfl | ⟨_, rfl⟩ <;> simp [Val.activeBorrowsMutTyped, hnlb.2.1, hnlb.2.2.2.1, hnlb.2.2.2.2.2]
      obtain ⟨B₀, hB₀, hid₀, hty₀⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd hw_ty hw_l hw_b hB₁
      obtain ⟨f, hlk, hf⟩ := hS.abs_wt B₀ hB₀
      have hne_id : backVar B'.absId ≠ backVar A_new.absId := fun he =>
        hfreshAbs ⟨B₀, hB₀, by rw [← hid₀, ← hid₁, backVar_inj.mp he]⟩
      refine ⟨f, ?_, ClosureSemWF.of_backFnTy_eq (hty₁.trans hty₀) hf⟩
      rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_set]; simp only [hne_id, ↓reduceIte]
      dsimp only [bindValSymsOptEnv, Option.getD]
      rw [lookup?_bindValSymsEnv_of_ne_sym v_fresh hv_v S_l.ρ (fun σ' _ => (symVar_ne_backVar σ' B'.absId).symm), hid₁, hid₀]
      exact hlk
    · simp only [List.mem_singleton] at hBA; subst hBA
      refine ⟨_, by rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_set]; simp; rfl, ?_⟩
      rcases hA_vals with ⟨_, hAv⟩ | ⟨_, hAv⟩ <;>
        simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
          hAv, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, hnlb.2.2.1, hnlb.2.2.2.1, hnlb.2.2.2.2.1, hnlb.2.2.2.2.2] <;>
        exact ClosureSemWF.unit_lam_any .unit _

theorem StateRelEnv.preserves_semWF {prog_hllc : HLLC.Prog} {S₁ S₂ : EnvState}
    (hrel : StateRelEnv S₁ S₂) (hS₁ : S₁.SemWF prog_hllc) : S₂.SemWF prog_hllc := by
  induction hrel with
  | refl _ => exact hS₁
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS₁)
  | envEquiv hsym habs _ _ =>
    refine ⟨(StateRelEnv.envEquiv hsym habs ‹_› ‹_›).preserves_wf hS₁.wf, fun σ τ hc => ?_, fun A hA => ?_⟩
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ (fun hf => hf (State.containsSym_of_containsSymWithTy hc))
      obtain ⟨hv', h₀', hwt⟩ := hS₁.sym_wt σ τ hc
      rw [h₀] at h₀'; injection h₀' with he; subst he; exact ⟨hv, h₁, hwt⟩
    · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hceq⟩ := habs A hA
      obtain ⟨f₀, h₀', hf₀⟩ := hS₁.abs_wt A hA
      rw [h₀] at h₀'; injection h₀' with he; subst he
      exact ⟨.lam x₁ b₁, h₁, hf₀.of_closureEquiv ⟨x₁, b₁, rfl⟩ hceq⟩
  | @toSymbolic S_l Ω_r h v σ₀ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have hwf_r := (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).preserves_wf hS₁.wf
    obtain ⟨hl_nil, hb_nil⟩ := activeLoansBorrows_eq_nil_of_isPlainVal hplain
    refine ⟨hwf_r, fun σ τ_s hc => ?_, fun B' hB' =>
      update_preserves_abs_wt hS₁ hlook hupd (by simp [Val.ty, hty])
        (by simp [Val.activeLoansMutTyped, hl_nil]) (by simp [Val.activeBorrowsMutTyped, hb_nil])
        (fun a => by simp [HLLCEnv.lookup?_set, (symVar_ne_backVar σ₀ a).symm]) hB'⟩
    rcases State.containsSymWithTy_of_update hlook hupd hc with h_old | h_new
    · have hne : symVar σ ≠ symVar σ₀ := fun he => by
        cases symVar_inj.mp he; exact hfresh (State.containsSym_of_containsSymWithTy h_old)
      rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_set]; simp only [hne, ↓reduceIte]
      exact hS₁.sym_wt σ τ_s h_old
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h_new
      rcases h_new with ⟨rfl, rfl⟩
      have hvt := hS₁.valHasType_of_evalVal heval rfl
        (fun σ' τ' hs => State.containsSymWithTy_of_lookup hlook hs)
        (fun ℓ τ_b hb => by rw [containsBorrowShrResWithTy_false_of_isPlainVal hplain ℓ τ_b] at hb; cases hb)
      rw [valHasType_prog_iff_empty_of_hasNoLam (valHasType_hasNoLam_of_hasNoFn hvt (eraseTySharp_hasNoFn _))] at hvt
      exact ⟨hv, by simp, hty ▸ hvt⟩
  | @moveValue S_l Ω₁ h v u τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hwf_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS₁.wf
    obtain ⟨href_sym, href_back⟩ := href.lookup?_sym_back_eq
    refine ⟨hwf_r, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, href_sym σ, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
      · dsimp only [EnvState.stepTo] at hg'
        by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hg'; injection hg' with hw; subst hw
          exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook hs')
        · rw [State.set_ne _ _ he] at hg'
          rcases State.containsSymWithTy_of_update hlook hupd (.inl ⟨id', w', hg', hs'⟩) with h | h
          · exact hS₁.sym_wt σ τ_s h
          · simp [Val.containsSymWithTy] at h
      · rcases State.containsSymWithTy_of_update hlook hupd (.inr ⟨B, hB, w', hw', hs'⟩) with h | h
        · exact hS₁.sym_wt σ τ_s h
        · simp [Val.containsSymWithTy] at h
    · rcases State.update_decomp hlook hupd with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨hia, _⟩
      · obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B' hB'
        exact ⟨f, by rw [EnvState.ρ_stepTo, href_back, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u _).symm]; exact hlk, hf⟩
      · rw [hnotInAbs] at hia; cases hia
  | @clearAbs S_l A hA hempty huniq =>
    refine ⟨(StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS₁.wf, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo]; simp only [HLLCEnv.lookup?_erase, (symVar_ne_backVar σ A.absId), ↓reduceIte]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
      · exact hS₁.sym_wt σ τ_s (.inl ⟨id', w', hg', hs'⟩)
      · simp only [EnvState.stepTo, State.removeAbs, List.mem_filter] at hB
        exact hS₁.sym_wt σ τ_s (.inr ⟨B, hB.1, w', hw', hs'⟩)
    · simp only [EnvState.stepTo, State.removeAbs, List.mem_filter, bne_iff_ne] at hB'
      rw [EnvState.ρ_stepTo]; simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp hB'.2, ↓reduceIte]
      exact hS₁.abs_wt B' hB'.1
  | @freshMutLoan S_l Ω₁ h v ℓ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hwf_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS₁.wf
    obtain ⟨href_sym, href_back⟩ := href.lookup?_sym_back_eq
    have hinit_back : ∀ a (ρ₀ : HLLCEnv), (initFreshMutLoanRootEnv h v τ ρ₀).lookup? (backVar a) = ρ₀.lookup? (backVar a) := by
      intro a ρ₀; cases h <;> simp only [initFreshMutLoanRootEnv]
      split
      · simp [HLLCEnv.lookup?_set, (identToHLLC_ne_backVar _ a).symm]
      · rfl
    refine ⟨hwf_r, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, href_sym σ, initFreshMutLoanRootEnv_lookup?_symVar,
        HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
      · dsimp only [EnvState.stepTo] at hg'
        by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hg'; injection hg' with hw; subst hw
          exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook hs')
        · rw [State.set_ne _ _ he] at hg'
          rcases State.containsSymWithTy_of_update hlook hupd (.inl ⟨id', w', hg', hs'⟩) with h | h
          · exact hS₁.sym_wt σ τ_s h
          · simp [Val.containsSymWithTy] at h
      · rcases State.containsSymWithTy_of_update hlook hupd (.inr ⟨B, hB, w', hw', hs'⟩) with h | h
        · exact hS₁.sym_wt σ τ_s h
        · simp [Val.containsSymWithTy] at h
    · rcases State.update_decomp hlook hupd with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨hia, _⟩
      · obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B' hB'
        exact ⟨f, by rw [EnvState.ρ_stepTo, href_back, hinit_back, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u _).symm]; exact hlk, hf⟩
      · rw [hnotInAbs] at hia; cases hia
  | @freshSharedLoan S_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    refine ⟨(StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS₁.wf,
      fun σ τ_s hc => ?_, fun B' hB' =>
        update_preserves_abs_wt hS₁ hlook hupd rfl rfl rfl (fun _ => rfl) hB'⟩
    rcases State.containsSymWithTy_of_update hlook hupd hc with h_old | h_new
    · exact hS₁.sym_wt σ τ_s h_old
    · exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook h_new)
  | @reborrowMutBorrow S_l Ω₁ h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    refine ⟨(StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS₁.wf,
      fun σ τ_s hc => ?_, fun B' hB' =>
        update_preserves_abs_wt hS₁ hlook hupd rfl rfl rfl
          (fun a => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?) hB'⟩
    rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?]
    rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
    · dsimp only [EnvState.stepTo] at hg'
      by_cases he : id' = .unnamed u
      · subst he; rw [State.set_self] at hg'; injection hg' with hw; subst hw; simp [Val.containsSymWithTy] at hs'
      · rw [State.set_ne _ _ he] at hg'
        rcases State.containsSymWithTy_of_update hlook hupd (.inl ⟨id', w', hg', hs'⟩) with h | h
        · exact hS₁.sym_wt σ τ_s h
        · exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook h)
    · rcases State.containsSymWithTy_of_update hlook hupd (.inr ⟨B, hB, w', hw', hs'⟩) with h | h
      · exact hS₁.sym_wt σ τ_s h
      · exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook h)
  | @freshSharedBorrow S_l h ℓ v u τ hv? hlook hfreshAnon heval hty =>
    refine ⟨(StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS₁.wf,
      fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
      · dsimp only [EnvState.stepTo] at hg'
        by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hg'; injection hg' with hw; subst hw; simp [Val.containsSymWithTy] at hs'
        · rw [State.set_ne _ _ he] at hg'; exact hS₁.sym_wt σ τ_s (.inl ⟨id', w', hg', hs'⟩)
      · exact hS₁.sym_wt σ τ_s (.inr ⟨B, hB, w', hw', hs'⟩)
    · obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B' hB'
      exact ⟨f, by rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u _).symm]; exact hlk, hf⟩
  | @absEndSharedLoan S_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine ⟨(StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS₁.wf,
      fun σ τ_s hc => ?_, fun B' hB' =>
        update_preserves_abs_wt hS₁ hlook hupd rfl rfl rfl (fun _ => rfl) hB'⟩
    rcases State.containsSymWithTy_of_update hlook hupd hc with h_old | h_new
    · exact hS₁.sym_wt σ τ_s h_old
    · exact hS₁.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook h_new)
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    refine updateAbsVals_preserves_semWF (StateRelEnv.absEndDupSharedBorrow hA hvals hloan huniq) hS₁ hA
      (fun σ τ ⟨w, hw, hs⟩ => ⟨w, by
        rw [hvals]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with (hp | rfl) | hsuf <;> simp [*], hs⟩) ?_
    simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    have hnlb : v.activeLoansMutTyped = [] ∧ v.activeBorrowsMutTyped = [] := by
      clear hA hvals huniq; induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]
    refine updateAbsVals_preserves_semWF (StateRelEnv.absClearValue hA hplain hvals huniq) hS₁ hA
      (fun σ τ ⟨w, hw, hs⟩ => ⟨w, by rw [hvals]; simp only [List.mem_append] at hw ⊢; exact hw.imp (fun h => .inl h) id, hs⟩) ?_
    simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals, hnlb.1, hnlb.2]
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine updateAbsVals_preserves_semWF (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq) hS₁ hA
      (fun σ τ ⟨w, hw, hs⟩ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (hp | h₀ | h₁) | hsuf
        · exact ⟨w, by rw [hvals]; simp [hp], hs⟩
        · subst h₀; exact ⟨.pair w v₁, by rw [hvals]; simp, by simp [Val.containsSymWithTy, hs]⟩
        · subst h₁; exact ⟨.pair v₀ w, by rw [hvals]; simp, by simp [Val.containsSymWithTy, hs]⟩
        · exact ⟨w, by rw [hvals]; simp [hsuf], hs⟩) ?_
    simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
      RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, List.append_assoc]
  | @absDeconstructSum S_l A w v τ pre suf hA hw hvals hplain huniq =>
    refine updateAbsVals_preserves_semWF (StateRelEnv.absDeconstructSum hA hw hvals hplain huniq) hS₁ hA
      (fun σ τ_s ⟨u, hu, hs⟩ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (hp | h₀) | hsuf
        · exact ⟨u, by rw [hvals]; simp [hp], hs⟩
        · subst h₀; exact ⟨w, by rw [hvals]; simp, by rcases hw with rfl | rfl <;> exact hs⟩
        · exact ⟨u, by rw [hvals]; simp [hsuf], hs⟩) ?_
    rcases hw with rfl | rfl <;>
      simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]
  | @anonValue S_l u v hv? hfreshAnon hclear heval =>
    refine ⟨(StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS₁.wf, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B, hB, w', hw', hs'⟩
      · dsimp only [EnvState.stepTo] at hg'
        by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hg'; injection hg' with hw; subst hw
          rw [Val.containsSymWithTy_false_of_isAnonClearable hclear] at hs'; cases hs'
        · rw [State.set_ne _ _ he] at hg'; exact hS₁.sym_wt σ τ_s (.inl ⟨id', w', hg', hs'⟩)
      · exact hS₁.sym_wt σ τ_s (.inr ⟨B, hB, w', hw', hs'⟩)
    · obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B' hB'
      exact ⟨f, by rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u _).symm]; exact hlk, hf⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    refine ⟨(StateRelEnv.absPerm hA hperm huniq).preserves_wf hS₁.wf, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · dsimp only [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      rw [HLLCEnv.lookup?_set]; simp only [symVar_ne_backVar σ A.absId, ↓reduceIte]
      rcases hc with ⟨id', w', hg', hs'⟩ | ⟨B', hB', w', hw', hs'⟩
      · exact hS₁.sym_wt σ τ_s (.inl ⟨id', w', hg', hs'⟩)
      · simp only [EnvState.permAbsVals, EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, hBeq⟩ := hB'
        by_cases he : B.absId == A.absId
        · simp only [he, ↓reduceIte] at hBeq; subst hBeq
          exact hS₁.sym_wt σ τ_s (.inr ⟨A, List.mem_of_find?_eq_some hA, w', hperm.mem_iff.mpr hw', hs'⟩)
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hBeq; subst hBeq
          exact hS₁.sym_wt σ τ_s (.inr ⟨B, hB, w', hw', hs'⟩)
    · dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hB' ⊢
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hBeq⟩ := hB'
      by_cases he : B.absId == A.absId
      · simp only [he, ↓reduceIte] at hBeq; subst hBeq
        have hBA : B = A := abs_eq_of_nodup_absId hS₁.wf.wf_Ω.allUniqueAbs hB (List.mem_of_find?_eq_some hA) (eq_of_beq he)
        subst hBA
        obtain ⟨f_A, hlk_A, hf_A⟩ := hS₁.abs_wt B hB
        exact applyAbsPermHLLC_closureSemWF hS₁.wf.no_tmp hlk_A hf_A
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hBeq; subst hBeq
        have hne : backVar B.absId ≠ backVar A.absId := fun hEq => he (beq_iff_eq.mpr (backVar_inj.mp hEq))
        obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B hB
        exact ⟨f, by dsimp [applyAbsPermHLLC]; rw [HLLCEnv.lookup?_set]; simp [hne, hlk], hf⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    refine ⟨(StateRelEnv.substLoan hfresh hvalid).preserves_wf hS₁.wf, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases hc with ⟨id, w, hg, hs⟩ | ⟨B', hB', w, hw, hs⟩
      · dsimp only [EnvState.stepTo] at hg; rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        exact hS₁.sym_wt σ τ_s (.inl ⟨id, u, hu, ((val_substLoan_sym_loans_bors ℓ_new ℓ_old u).1 σ τ_s).symm.trans hs⟩)
      · simp only [EnvState.stepTo, State.substLoan, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact hS₁.sym_wt σ τ_s (.inr ⟨B, hB, u, hu, ((val_substLoan_sym_loans_bors ℓ_new ℓ_old u).1 σ τ_s).symm.trans hs⟩)
    · simp only [EnvState.stepTo, State.substLoan, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
      obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt B hB
      refine ⟨f, hlk, ClosureSemWF.of_backFnTy_eq ?_ hf⟩
      have hl : ((B.vals.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.activeLoansMutTyped).map Prod.snd =
          (B.vals.flatMap Val.activeLoansMutTyped).map Prod.snd := by
        induction B.vals with
        | nil => rfl
        | cons u us ih => simp [List.map_append, (val_substLoan_sym_loans_bors ℓ_new ℓ_old u).2.1, ih]
      have hb : ((B.vals.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
          (B.vals.flatMap Val.activeBorrowsMutTyped).map Prod.snd := by
        induction B.vals with
        | nil => rfl
        | cons u us ih => simp [List.map_append, (val_substLoan_sym_loans_bors ℓ_new ℓ_old u).2.2.1, ih]
      simp [RegionAbs.substLoan, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hl, hb]
  | @botCongr S_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    refine ⟨(StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hS₁.wf, fun σ τ_s hc => ?_,
      fun B' hB' => update_preserves_abs_wt hS₁ hlook hupd (eraseTySharp_eq_of_eqUpToRegions hty.symm) rfl rfl (fun _ => rfl) hB'⟩
    rcases State.containsSymWithTy_of_update hlook hupd hc with hold | hnew
    · exact hS₁.sym_wt σ τ_s hold
    · simp [Val.containsSymWithTy] at hnew
  | @borrowCongr S_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hvt : eraseTySharp v₂.ty = eraseTySharp v₁.ty := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.ty, eraseTySharp_eq_of_eqUpToRegions hty.symm]
    have hvl : v₂.activeLoansMutTyped = v₁.activeLoansMutTyped := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hvb : v₂.activeBorrowsMutTyped.map Prod.snd = v₁.activeBorrowsMutTyped.map Prod.snd := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    refine ⟨(StateRelEnv.borrowCongr hv hlook hupd hty huniq).preserves_wf hS₁.wf, fun σ τ_s hc => ?_,
      fun B' hB' => update_preserves_abs_wt hS₁ hlook hupd hvt hvl hvb (fun _ => rfl) hB'⟩
    rcases State.containsSymWithTy_of_update hlook hupd hc with hold | hnew
    · exact hS₁.sym_wt σ τ_s hold
    · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsSymWithTy] at hnew
  | @toAbs S_l u v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    refine ⟨(StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS₁.wf, fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · have hsym_eq : ρ_out.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := by
        have h1 : ∀ {e_s v' As' ρ₀ idx ρ_o}, ToAbsEnv e_s v' As' ρ₀ idx ρ_o → ρ_o.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := by
          intro _ _ _ _ _ _ ht; induction ht with
          | empty _ => rfl
          | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ => simp [symVar_ne_backVar σ a]
          | sharedLoan a _ _ _ => dsimp [applyToAbsSharedLoanEnv]; simp [symVar_ne_backVar σ a]
          | mutBorrow a _ _ _ _ _ _ => dsimp [applyToAbsMutBorrowEnv]; simp [symVar_ne_backVar σ a]
          | sumLeft _ ih | sumRight _ ih => exact ih
          | pair _ _ _ ihl ihr => exact ihr.trans ihl
        exact (h1 htoAbs).trans (by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_symVar u σ).symm])
      rw [EnvState.ρ_stepTo, hsym_eq]
      rcases hc with ⟨id, w, hg, hs⟩ | ⟨B', hB', w, hw, hs⟩
      · dsimp only [EnvState.stepTo] at hg; rw [State.pushAbsList_apply] at hg
        by_cases he : id = .unnamed u
        · subst he; rw [State.erase_self] at hg; cases hg
        · rw [State.erase_ne _ he] at hg; exact hS₁.sym_wt σ τ_s (.inl ⟨id, w, hg, hs⟩)
      · rcases List.mem_append.mp hB' with hB₀ | hBAs
        · exact hS₁.sym_wt σ τ_s (.inr ⟨B', hB₀, w, hw, hs⟩)
        · exact hS₁.sym_wt σ τ_s (.inl ⟨.unnamed u, v, hlook, toAbs_containsSymWithTy_imp htoAbs.toToAbs hBAs hw hs⟩)
    · cases hbot : v.isBot
      · cases hsrc with
        | unbound hb _ => rw [hbot] at hb; cases hb
        | bound hlk_u =>
          obtain ⟨hv₀, hlk₀, hevp⟩ := hS₁.wf.val_coherent (.unnamed u) v hlook hbot
          dsimp only [identToHLLC] at hlk₀; rw [hlk_u] at hlk₀; injection hlk₀ with hEq; subst hEq
          obtain ⟨hfr_back, hcl_As⟩ := htoAbs.preserves_closureSemWF hS₁ rfl hevp rfl
            (hS₁.wf.loanShrClean.1 (.unnamed u) v hlook)
            (fun σ' τ' hs => .inl ⟨.unnamed u, v, hlook, hs⟩)
            (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hS₁.wf.wf_Ω (.inl ⟨.unnamed u, v, hlook, hb⟩) hf')
          rcases List.mem_append.mp hB' with hB₀ | hBAs
          · obtain ⟨f, hlk_f, hf⟩ := hS₁.abs_wt B' hB₀
            have hne_As : ∀ a ∈ As.map RegionAbs.absId, backVar B'.absId ≠ backVar a := fun a ha he => by
              obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ha
              exact hfresh C hC ⟨B', hB₀, backVar_inj.mp he⟩
            refine ⟨f, ?_, hf⟩
            rw [EnvState.ρ_stepTo, hfr_back _ hne_As, HLLCEnv.lookup?_erase]
            simp [(anonVar_ne_backVar u B'.absId).symm, hlk_f]
          · exact hcl_As B' hBAs
      · obtain ⟨rfl, rfl⟩ := toAbsEnv_empty_of_isBot htoAbs hbot
        simp only [EnvState.stepTo, State.pushAbsList, State.erase, List.append_nil] at hB'
        obtain ⟨f, hlk_f, hf⟩ := hS₁.abs_wt B' hB'
        exact ⟨f, by rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_erase]; simp [(anonVar_ne_backVar u B'.absId).symm, hlk_f], hf⟩
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hmerge with | mk hm =>
    refine ⟨(StateRelEnv.mergeAbs hA₀ hA₁ hne (.mk hm) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS₁.wf,
      fun σ τ_s hc => ?_, fun B' hB' => ?_⟩
    · dsimp [EnvState.stepTo, applyMergeAbsHLLC]
      rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      simp only [symVar_ne_backVar σ _, ↓reduceIte]
      rcases hc with ⟨id, w, hg, hs⟩ | ⟨B', hB', w, hw, hs⟩
      · exact hS₁.sym_wt σ τ_s (.inl ⟨id, w, hg, hs⟩)
      · rcases List.mem_append.mp hB' with hB_rem | hBA
        · simp only [State.removeAbs, List.mem_filter] at hB_rem
          exact hS₁.sym_wt σ τ_s (.inr ⟨B', hB_rem.1.1, w, hw, hs⟩)
        · simp only [List.mem_singleton] at hBA; subst hBA
          rcases hm.vals_mem_imp hw with hw₀ | hw₁
          · exact hS₁.sym_wt σ τ_s (.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, w, hw₀, hs⟩)
          · exact hS₁.sym_wt σ τ_s (.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, w, hw₁, hs⟩)
    · rcases List.mem_append.mp hB' with hB_rem | hBA
      · simp only [State.removeAbs, List.mem_filter] at hB_rem
        have hne₀ : backVar B'.absId ≠ backVar A₀.absId := mt backVar_inj.mp (bne_iff_ne.mp hB_rem.1.2)
        have hne₁ : backVar B'.absId ≠ backVar A₁.absId := mt backVar_inj.mp (bne_iff_ne.mp hB_rem.2)
        have hneA : backVar B'.absId ≠ backVar A.absId := fun he =>
          hfreshAbs ⟨B', by simp [State.removeAbs, hB_rem.1.1, hB_rem.1.2, hB_rem.2], backVar_inj.mp he⟩
        obtain ⟨f, hlk_f, hf⟩ := hS₁.abs_wt B' hB_rem.1.1
        refine ⟨f, ?_, hf⟩
        dsimp [EnvState.stepTo, applyMergeAbsHLLC]
        rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
        simp [hneA, hne₁, hne₀, hlk_f]
      · simp only [List.mem_singleton] at hBA; subst hBA
        obtain ⟨f₀, hlk₀, hf₀⟩ := hS₁.abs_wt A₀ (List.mem_of_find?_eq_some hA₀)
        obtain ⟨f₁, hlk₁, hf₁⟩ := hS₁.abs_wt A₁ (List.mem_of_find?_eq_some hA₁)
        exact applyMergeAbsHLLC_closureSemWF hS₁.wf.no_tmp hlk₀ hlk₁ hf₀ hf₁
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [State.abs_map_absId_of_update hlook hupd]; exact hS₁.wf.wf_Ω.allUniqueAbs
    obtain ⟨hall₂, hs₂, hb₂⟩ := rewriteBorrowShrRes_preserves_sym_abs hall₁ hrew
    obtain ⟨_, hs₃, hb₃⟩ := rewriteBorrowShrList_preserves_sym_abs hall₂ hrewSplits
    refine reborrow_preserves_semWF_aux hS₁
      (.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hlook hpart hfreshAbs hupd heval huniq ⟨fun σ τ h => hs₂ σ τ (hs₃ σ τ h), fun B' hB' => by
        obtain ⟨B₂, hB₂, i₂, t₂⟩ := hb₃ B' hB'; obtain ⟨B₁, hB₁, i₁, t₁⟩ := hb₂ B₂ hB₂; exact ⟨B₁, hB₁, i₂.trans i₁, t₂.trans t₁⟩⟩
      (.inr ⟨ℓ₁, rfl⟩) (.inl ⟨ℓ₁, rfl⟩)
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [State.abs_map_absId_of_update hloan hupd]; exact hS₁.wf.wf_Ω.allUniqueAbs
    obtain ⟨hall₂, hs₂, hb₂⟩ := rewriteBorrowShr_preserves_sym_abs hall₁ hrew
    obtain ⟨_, hs₃, hb₃⟩ := rewriteBorrowShrList_preserves_sym_abs hall₂ hrewSplits
    refine reborrow_preserves_semWF_aux hS₁
      (.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hloan hpart hfreshAbs hupd heval huniq ⟨fun σ τ h => hs₂ σ τ (hs₃ σ τ h), fun B' hB' => by
        obtain ⟨B₂, hB₂, i₂, t₂⟩ := hb₃ B' hB'; obtain ⟨B₁, hB₁, i₁, t₁⟩ := hb₂ B₂ hB₂; exact ⟨B₁, hB₁, i₂.trans i₁, t₂.trans t₁⟩⟩
      (.inl rfl) (.inr ⟨ℓ₁, rfl⟩)

theorem StateRelMEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : Nat} {S₁ S₂ : EnvState}
    (hrel : StateRelMEnv m S₁ S₂) (hS₁ : S₁.SemWF prog_hllc) : S₂.SemWF prog_hllc :=
  hrel.to_stateRelEnv.preserves_semWF hS₁

/-! ## 4. Horizontal Evaluation Bridge (`StateRelHLLC.eval_hllc`) -/

theorem EnvState.WF.exists_evalHoleOrVal {S : EnvState} (hS : S.WF) (h : Hole) {v : Val}
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalHoleOrVal S.Ω S.ρ h v hv? :=
  EvalHoleOrVal.exists S.ρ h v fun ℓ hc => by
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
    obtain ⟨hv_w, hev_w⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨w, some hv_w, some hv_w, hf, hev_w, EvalValDefault.of_evalVal_some hev_w⟩

private theorem lookup?_symVar_of_evalVal_stripLoans {Ω : State} {ρ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} {σ : SymId} {τ : Ty} (hev : EvalVal Ω ρ v hv?)
    (hstrip : v.stripLoans = .sym σ τ ∨ ∃ ℓ, v.stripLoans = .borrowMut ℓ (.sym σ τ)) :
    ρ.lookup? (symVar σ) = hv? := by
  induction v generalizing hv? with
  | sym σ' τ' =>
    rcases hstrip with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.sym.injEq] at hs; rcases hs with ⟨rfl, rfl⟩; cases hev; rfl
    · simp [Val.stripLoans] at hs
  | borrowMut ℓ' u _ =>
    rcases hstrip with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
      cases hev with | borrowMut _ g => cases g; rfl
  | loanShr _ _ ih => cases hev with | loanShr _ g => exact ih g (by simpa [Val.stripLoans] using hstrip)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
    rcases hstrip with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut_any (prog : HLLC.Prog) {S : EnvState}
    (hS : S.WF) {h : Hole} {ℓ₀ : Loan} {v : Val} {e : HLLC.Expr} {hv? : Option HLLC.Val}
    (hlook : S.Ω.lookup h = some (.borrowMut ℓ₀ v))
    (htr : HoleOrValToExprHLLC S.Ω h v e)
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv ∧ HLLC.StepEval prog 1 (e.substMany S.ρ) (.val hv) := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hv, hhv, hs, _, _⟩ := htr.stepEval_of_lookup_borrowMut prog hS hin hlook heval
    exact ⟨hv, hhv, hs⟩
  | true =>
    obtain ⟨hv, hhv⟩ := hS.evalHoleOrVal_borrowMut_some hlook heval
    have hn_h := holeToExprHLLC_eq_none_of_insideAbs hin
    cases htr with
    | noneHole hnone htr_v =>
      cases heval with
      | someHole hs _ => rw [hs] at hnone; cases hnone
      | noneHole _ hevd => exact ⟨hv, hhv, (htr_v.stepEval_of_evalValDefault prog hevd hhv).1⟩
    | someHole hsome =>
      cases heval with
      | noneHole hn _ => rw [hsome] at hn; cases hn
      | someHole _ hevp =>
        dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
        cases v with
        | sym σ τ =>
          injection hsome with he; subst he; cases hevp
          exact ⟨hv, hhv, by rw [Expr.substMany_var, hhv]; exact .val 0 _⟩
        | _ => simp [Val.stripLoans, hn_h] at hsome

theorem HoleOrValToExprHLLC.stepEval_of_evalVal (prog : HLLC.Prog) {S : EnvState}
    (hS : S.WF) {h : Hole} {w v : Val} {e : HLLC.Expr} {hv : HLLC.Val}
    (hlook : S.Ω.lookup h = some w) (hw : w = v ∨ ∃ ℓ₀, w = .loanShr ℓ₀ v)
    (hev : EvalVal S.Ω S.ρ v (some hv)) (htr : HoleOrValToExprHLLC S.Ω h v e) :
    HLLC.StepEval prog 1 (e.substMany S.ρ) (.val hv) := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hv?, heval⟩ := hS.exists_evalHoleOrVal h (v := v) (fun ℓ hb => by
      rcases hw with rfl | ⟨ℓ₀, rfl⟩
      · exact containsBorrowShrRes_of_lookup hlook hb
      · exact containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    cases EvalHoleOrVal.of_evalVal_some hev heval
    rcases hw with rfl | ⟨ℓ₀, rfl⟩
    · obtain ⟨hv', hEq, hs, _, _⟩ := htr.stepEval_of_lookup prog hS hin hlook
        (fun _ _ => by cases w <;> first | rfl | cases hev) heval
      cases hEq; exact hs
    · have hse_eq : holeToExprStateHLLC S.Ω (.step h .loanShr) = holeToExprStateHLLC S.Ω h := by
        simp [holeToExprStateHLLC, State.lookup, hlook, Val.stripLoans, holeToExprHLLC]
      have htr' : HoleOrValToExprHLLC S.Ω (.step h .loanShr) v e := by
        cases htr with
        | someHole hs => exact .someHole (hse_eq.trans hs)
        | noneHole hn ht => exact .noneHole (hse_eq.trans hn) ht
      have heval' : EvalHoleOrVal S.Ω S.ρ (.step h .loanShr) v (some hv) := by
        cases heval with
        | someHole hs hv_p => exact .someHole (hse_eq.trans hs) hv_p
        | noneHole hn hd => exact .noneHole (hse_eq.trans hn) hd
      obtain ⟨hv', hEq, hs, _, _⟩ := HoleOrValToExprHLLC.stepEval_of_lookup (h := .step h .loanShr) prog hS hin
        (by dsimp [State.lookup]; rw [hlook]) (fun _ hc => by cases hc) htr' heval'
      cases hEq; exact hs
  | true =>
    cases htr with
    | noneHole _ htr_v =>
      exact (htr_v.stepEval_of_evalValDefault prog (EvalValDefault.of_evalVal_some hev) rfl).1
    | someHole hsome =>
      have hn_h := holeToExprHLLC_eq_none_of_insideAbs hin
      have hstrip_eq : w.stripLoans = v.stripLoans := by
        rcases hw with rfl | ⟨_, rfl⟩ <;> rfl
      dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some, hstrip_eq] at hsome
      generalize hst : v.stripLoans = u at hsome
      cases u with
      | sym σ τ =>
        injection hsome with he; subst he
        rw [Expr.substMany_var, lookup?_symVar_of_evalVal_stripLoans hev (.inl hst)]
        exact .val 0 _
      | borrowMut ℓ' z =>
        cases z with
        | sym σ τ =>
          injection hsome with he; subst he
          rw [Expr.substMany_var, lookup?_symVar_of_evalVal_stripLoans hev (.inr ⟨ℓ', hst⟩)]
          exact .val 0 _
        | _ => simp [hn_h] at hsome
      | bot _ | loanMut _ _ => cases hsome
      | _ => simp [hn_h] at hsome

private theorem holeToExprHLLC_hasVar_symVar {h : Hole} {e : HLLC.Expr} (he : holeToExprHLLC h = some e)
    (σ : SymId) : e.hasVar (symVar σ) = Bool.false := by
  induction h generalizing e with
  | id x =>
    simp only [holeToExprHLLC, Option.some.injEq] at he; subst he
    exact beq_false_of_ne (identToHLLC_ne_symVar x σ)
  | abs _ _ => cases he
  | step h' δ ih =>
    cases δ <;> simp only [holeToExprHLLC, Option.map_eq_some_iff] at he
    · obtain ⟨e', he', rfl⟩ := he; simpa [HLLC.Expr.hasVar] using ih he'
    · obtain ⟨e', he', rfl⟩ := he; simpa [HLLC.Expr.hasVar] using ih he'
    · obtain ⟨e', he', rfl⟩ := he
      simp [HLLC.Expr.hasVar, ih he', bne, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
    · obtain ⟨e', he', rfl⟩ := he
      simp [HLLC.Expr.hasVar, ih he', bne, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
    · exact ih he
    · exact ih he

private theorem TranslateValHLLC.hasVar_freshSym {Ω : State} {u : Val} {e : HLLC.Expr} {σ : SymId}
    (htr : TranslateValHLLC Ω u e) (hfresh : Ω.FreshSym σ)
    (hsym : ∀ σ', u.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    e.hasVar (symVar σ) = Bool.false := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ' _ =>
    have hne : σ' ≠ σ := fun h => by subst h; exact hsym σ' (by simp [Val.containsSym]) hfresh
    exact beq_false_of_ne (mt symVar_inj.mp hne)
  | pair _ _ ih₀ ih₁ =>
    simp [HLLC.Expr.hasVar, ih₀ (fun s h => hsym s (by simp [Val.containsSym, h])),
      ih₁ (fun s h => hsym s (by simp [Val.containsSym, h]))]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [HLLC.Expr.hasVar] using ih (fun s h => hsym s (by simpa [Val.containsSym] using h))
  | borrowShr _ hf _ ih | borrowRes _ hf _ ih =>
    exact ih (fun s h hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf h))

private theorem containsSym_of_stripLoans {w : Val} {σ : SymId} {τ : Ty}
    (h : w.stripLoans = .sym σ τ ∨ ∃ ℓ, w.stripLoans = .borrowMut ℓ (.sym σ τ)) :
    w.containsSym σ = Bool.true := by
  induction w with
  | sym σ' _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.sym.injEq] at hs; simp [Val.containsSym, hs.1]
    · simp [Val.stripLoans] at hs
  | borrowMut _ u _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; simp [Val.containsSym, hs.2]
  | loanShr _ u ih => simpa [Val.containsSym] using ih (by simpa [Val.stripLoans] using h)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
    rcases h with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem HoleOrValToExprHLLC.hasVar_freshSym {Ω : State} {h : Hole} {w v : Val} {e : HLLC.Expr} {σ : SymId}
    (hlook : Ω.lookup h = some w) (htr : HoleOrValToExprHLLC Ω h v e) (hfresh : Ω.FreshSym σ)
    (hsym : ∀ σ', v.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ') :
    e.hasVar (symVar σ) = Bool.false := by
  cases htr with
  | noneHole _ htr_v => exact htr_v.hasVar_freshSym hfresh hsym
  | someHole hsome =>
    dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
    generalize hst : w.stripLoans = u at hsome
    cases u with
    | sym σ' τ' =>
      injection hsome with he; subst he
      have hne : σ' ≠ σ := fun hc => by
        subst hc; exact hfresh (EnvState.containsSym_of_lookup hlook (containsSym_of_stripLoans (.inl hst)))
      exact beq_false_of_ne (mt symVar_inj.mp hne)
    | borrowMut ℓ' z =>
      cases z with
      | sym σ' τ' =>
        injection hsome with he; subst he
        have hne : σ' ≠ σ := fun hc => by
          subst hc; exact hfresh (EnvState.containsSym_of_lookup hlook (containsSym_of_stripLoans (.inr ⟨ℓ', hst⟩)))
        exact beq_false_of_ne (mt symVar_inj.mp hne)
      | _ => exact holeToExprHLLC_hasVar_symVar hsome σ
    | bot _ | loanMut _ _ => cases hsome
    | _ => exact holeToExprHLLC_hasVar_symVar hsome σ

theorem SharedReborrowVal.valLiveAgree_fresh {Ω : State} {ρ : HLLCEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {hv : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hev : EvalVal Ω ρ v (some hv)) :
    ValLiveAgree v_f hv hv := by
  induction hpart generalizing hv with
  | lit l => cases hev; exact .lit l _
  | borrowShr ℓ τ => exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .pair (ih₀ g₀) (ih₁ g₁)
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .left τ (ih g₀)
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .right τ (ih g₀)
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ g₀ => exact ih g₀
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ g₀ => exact .loanShr _ (ih g₀)

private theorem substMany_letTuple_congr :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) (ρ : HLLCEnv),
      ∃ ρ_b : HLLCEnv,
        (letTuple xs e_tup body tmpBase).substMany ρ =
          letTuple xs (e_tup.substMany ρ) (body.substMany ρ_b) tmpBase ∧
        (∀ y, ρ.lookup? y = none → ρ_b.lookup? y = none) ∧
        (∀ x ∈ xs, ρ_b.lookup? x = none) ∧
        (∀ y, y ∉ xs → (∀ k, tmpBase ≤ k → y ≠ tmpVar k) → ρ_b.lookup? y = ρ.lookup? y)
  | [], e_tup, body, tmpBase, ρ =>
    ⟨ρ.erase (tmpVar tmpBase), by simp [letTuple, Expr.substMany_letIn],
      fun y hy => by rw [HLLCEnv.lookup?_erase]; split <;> first | rfl | exact hy,
      (fun _ h => nomatch h),
      fun y _ hk => by rw [HLLCEnv.lookup?_erase]; simp [hk tmpBase (Nat.le_refl _)]⟩
  | [x], e_tup, body, _, ρ =>
    ⟨ρ.erase x, by simp [letTuple, Expr.substMany_letIn],
      fun y hy => by rw [HLLCEnv.lookup?_erase]; split <;> first | rfl | exact hy,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [HLLCEnv.lookup?_erase],
      fun y hy _ => by rw [HLLCEnv.lookup?_erase]; simp [show y ≠ x from fun h => hy (by simp [h])]⟩
  | x :: x₁ :: rx, e_tup, body, tmpBase, ρ => by
    let t := tmpVar tmpBase
    let ρ₁ := (ρ.erase t).erase x
    have ht₁ : (ρ.erase t).lookup? t = none := by simp [HLLCEnv.lookup?_erase]
    have ht₂ : ρ₁.lookup? t = none := by dsimp [ρ₁]; rw [HLLCEnv.lookup?_erase]; split <;> first | rfl | exact ht₁
    obtain ⟨ρ_b, hsub, hnone, hmem, hkeep⟩ :=
      substMany_letTuple_congr (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1) ρ₁
    have hsnd : (HLLC.Expr.snd (.var t)).substMany ρ₁ = .snd (.var t) := by
      rw [Expr.substMany_snd, Expr.substMany_var, ht₂]
    rw [hsnd] at hsub
    refine ⟨ρ_b, ?_, ?_, ?_, ?_⟩
    · dsimp [letTuple, t]
      rw [Expr.substMany_letIn, Expr.substMany_letIn, Expr.substMany_fst, Expr.substMany_var, ht₁, hsub]
    · intro y hy
      refine hnone y ?_
      dsimp [ρ₁]; rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      split
      · rfl
      · split <;> first | rfl | exact hy
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact hnone z (by simp [ρ₁, HLLCEnv.lookup?_erase])
      · exact hmem z htl
    · intro y hy hk
      rw [List.mem_cons, not_or] at hy
      rw [hkeep y hy.2 (fun k hk' => hk k (by omega))]
      dsimp [ρ₁, t]; rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
      simp [hy.1, hk tmpBase (Nat.le_refl _)]

private theorem substMany_reconstructBorrowedVal_eq {table : List ((Loan × HLLC.Ty) × Var)} {ρ : HLLCEnv}
    (ht : ∀ q x, (q, x) ∈ table → ρ.lookup? x = none) :
    ∀ (v : Val) (e_u : HLLC.Expr),
      (reconstructBorrowedVal v e_u table).substMany ρ = reconstructBorrowedVal v (e_u.substMany ρ) table
  | .loanMut ℓ τ, _ =>
    substMany_lookupLoanExpr_eq (fun q e hm => by
      obtain ⟨⟨q', x⟩, hxz, hEq⟩ := List.mem_map.mp hm; injection hEq with _ he; subst he
      rw [Expr.substMany_var, ht q' x hxz]) (ℓ, eraseTySharp τ)
  | .pair v₀ v₁, e_u => by
    unfold reconstructBorrowedVal; split
    · rfl
    · rw [Expr.substMany_pair, substMany_reconstructBorrowedVal_eq ht v₀ (.fst e_u),
          substMany_reconstructBorrowedVal_eq ht v₁ (.snd e_u), Expr.substMany_fst, Expr.substMany_snd]
  | .left v _, e_u => by
    unfold reconstructBorrowedVal; split
    · rfl
    · rw [Expr.substMany_inl, substMany_reconstructBorrowedVal_eq ht v]
      simp [Expr.substMany_matchSum, Expr.substMany_var, Expr.substMany_panic]
  | .right v _, e_u => by
    unfold reconstructBorrowedVal; split
    · rfl
    · rw [Expr.substMany_inr, substMany_reconstructBorrowedVal_eq ht v]
      simp [Expr.substMany_matchSum, Expr.substMany_var, Expr.substMany_panic]
  | .borrowMut _ v, e_u | .loanShr _ v, e_u => substMany_reconstructBorrowedVal_eq ht v e_u
  | .lit _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .sym _ _, _ | .ignored _, _ => rfl

private theorem substMany_extractBorrowsMutExprs_eq {table : List ((Loan × HLLC.Ty) × Var)} {ρ : HLLCEnv}
    (ht : ∀ q x, (q, x) ∈ table → ρ.lookup? x = none) :
    ∀ (v : Val) (e_u : HLLC.Expr),
      (extractBorrowsMutExprs v e_u table).map (fun e => e.substMany ρ) =
        extractBorrowsMutExprs v (e_u.substMany ρ) table
  | .borrowMut _ w, e_u => by simp [extractBorrowsMutExprs, substMany_reconstructBorrowedVal_eq ht w e_u]
  | .pair v₀ v₁, e_u => by
    simp [extractBorrowsMutExprs, List.map_append, substMany_extractBorrowsMutExprs_eq ht v₀ (.fst e_u),
          substMany_extractBorrowsMutExprs_eq ht v₁ (.snd e_u), Expr.substMany_fst, Expr.substMany_snd]
  | .left v _, e_u => by
    dsimp [extractBorrowsMutExprs]; rw [substMany_extractBorrowsMutExprs_eq ht v]
    simp [Expr.substMany_matchSum, Expr.substMany_var, Expr.substMany_panic]
  | .right v _, e_u => by
    dsimp [extractBorrowsMutExprs]; rw [substMany_extractBorrowsMutExprs_eq ht v]
    simp [Expr.substMany_matchSum, Expr.substMany_var, Expr.substMany_panic]
  | .loanShr _ v, e_u => substMany_extractBorrowsMutExprs_eq ht v e_u
  | .lit _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .sym _ _, _ | .ignored _, _ => rfl

private theorem substMany_lam_toAbs_closure {idx q : Nat} {e_u : HLLC.Expr} {hv : HLLC.Val} {ρ_run : HLLCEnv}
    (he_u : e_u.substMany ρ_run = .val hv)
    (he_u_tmp : ∀ m, idx ≤ m → e_u.hasVar (tmpVar m) = Bool.false)
    (mkOut : HLLC.Expr → HLLC.Expr)
    (hmk : ∀ ρ_b : HLLCEnv, (∀ i, i < q → ρ_b.lookup? (tmpVar (idx + 1 + i)) = none) →
      (mkOut e_u).substMany ρ_b = mkOut (e_u.substMany ρ_b)) :
    let param := tmpVar idx
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    (HLLC.Expr.lam param (letTuple loanVars (.var param) (mkOut e_u) (idx + 1 + q))).substMany ρ_run =
      .lam param (letTuple loanVars (.var param) (mkOut (.val hv)) (idx + 1 + q)) := by
  intro param loanVars
  rw [Expr.substMany_lam]
  obtain ⟨ρ_b, hsub, _, hmem, hkeep⟩ :=
    substMany_letTuple_congr loanVars (.var param) (mkOut e_u) (idx + 1 + q) (ρ_run.erase param)
  rw [hsub]
  simp only [Expr.substMany_var, HLLCEnv.lookup?_erase, ↓reduceIte]
  have hout : (mkOut e_u).substMany ρ_b = mkOut (.val hv) := by
    rw [hmk ρ_b (fun i hi => hmem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
    have heq_eu : e_u.substMany ρ_b = e_u.substMany ρ_run := by
      refine Expr.substMany_congr_lookup fun y hy => ?_
      have hyt : ∀ m, idx ≤ m → y ≠ tmpVar m := fun m hm hE => by subst hE; rw [he_u_tmp m hm] at hy; cases hy
      rw [hkeep y (fun hl => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; exact hyt (idx + 1 + i) (by omega) rfl)
        (fun k hk => hyt k (by omega)), HLLCEnv.lookup?_erase]
      simp [show y ≠ param from hyt idx (Nat.le_refl _)]
    rw [heq_eu, he_u]
  rw [hout]

theorem ToAbsHLLC.eval_hllc (prog : HLLC.Prog) {Ω : State} {ρ_orig : HLLCEnv}
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {k : HLLC.Expr} {idx : Nat} {k_out : HLLC.Expr}
    {prev? : Option HLLC.Val} {hv : HLLC.Val} (ρ_run ρ_base : HLLCEnv)
    (hto : ToAbsHLLC e_u v As k idx k_out)
    (hevp : EvalValWithPrev Ω ρ_orig v prev? (some hv))
    (he_u : e_u.substMany ρ_run = .val hv)
    (he_u_tmp : ∀ m, idx ≤ m → e_u.hasVar (tmpVar m) = Bool.false) :
    ∃ ρ_out ρ_run_out : HLLCEnv,
      ToAbsEnv (.val hv) v As ρ_base idx ρ_out ∧
      EvalEquiv prog (k_out.substMany ρ_run) (k.substMany ρ_run_out) ∧
      (∀ j, j < idx → ρ_run_out.lookup? (tmpVar j) = ρ_run.lookup? (tmpVar j)) ∧
      (∀ x, (∀ j, x ≠ tmpVar j) → ρ_run.lookup? x = ρ_base.lookup? x → ρ_run_out.lookup? x = ρ_out.lookup? x) := by
  induction hto generalizing prev? hv ρ_run ρ_base with
  | empty hplain =>
    exact ⟨ρ_base, ρ_run, .empty hplain, .refl prog _, fun _ _ => rfl, fun _ _ h => h⟩
  | plain absId regions hplain =>
    refine ⟨_, _, .plain absId regions hplain,
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _),
      fun j _ => by simp [(backVar_ne_tmpVar absId j).symm],
      fun x _ hx => by rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; split <;> first | rfl | exact hx⟩
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨_, _, .sharedBorrow absId regions ℓ τ,
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _),
      fun j _ => by simp [(backVar_ne_tmpVar absId j).symm],
      fun x _ hx => by rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; split <;> first | rfl | exact hx⟩
  | mutLoan absId regions ℓ τ =>
    refine ⟨_, _, .mutLoan absId regions ℓ τ,
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _),
      fun j _ => by simp [(backVar_ne_tmpVar absId j).symm],
      fun x _ hx => by rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; split <;> first | rfl | exact hx⟩
  | @sumLeft e_u v' τ₁ As k k_out idx _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with | @left _ _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; rename_i hv'
    have hs_m : HLLC.StepEval prog 1
        ((HLLC.Expr.matchSum e_u (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic).substMany ρ_run) (.val hv') := by
      rw [Expr.substMany_matchSum, he_u, Expr.substMany_var, Expr.substMany_panic]
      simp only [HLLCEnv.lookup?_erase, ↓reduceIte]; exact .matchInl (.val 0 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)
    let ρ₁ := ρ_run.set (tmpVar idx) hv'
    obtain ⟨ρ_out, ρ_run_out, htoE, heq₂, htmp, hkeep⟩ := ih ρ₁ ρ_base g₀
      (by rw [Expr.substMany_var]; simp [ρ₁])
      (fun m hm => beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega))
    refine ⟨ρ_out, ρ_run_out, .sumLeft htoE, (EvalEquiv.substMany_letIn_of_stepEval_val hs_m).trans heq₂,
      fun j hj => (htmp j (by omega)).trans (by simp [ρ₁, show tmpVar j ≠ tmpVar idx from fun h => by have := tmpVar_inj.mp h; omega]),
      fun x hnt hx => hkeep x hnt (by simpa [ρ₁, hnt idx] using hx)⟩
  | @sumRight e_u v' τ₀ As k k_out idx _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with | @right _ _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; rename_i hv'
    have hs_m : HLLC.StepEval prog 1
        ((HLLC.Expr.matchSum e_u (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))).substMany ρ_run) (.val hv') := by
      rw [Expr.substMany_matchSum, he_u, Expr.substMany_panic, Expr.substMany_var]
      simp only [HLLCEnv.lookup?_erase, ↓reduceIte]; exact .matchInr (.val 0 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)
    let ρ₁ := ρ_run.set (tmpVar idx) hv'
    obtain ⟨ρ_out, ρ_run_out, htoE, heq₂, htmp, hkeep⟩ := ih ρ₁ ρ_base g₀
      (by rw [Expr.substMany_var]; simp [ρ₁])
      (fun m hm => beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega))
    refine ⟨ρ_out, ρ_run_out, .sumRight htoE, (EvalEquiv.substMany_letIn_of_stepEval_val hs_m).trans heq₂,
      fun j hj => (htmp j (by omega)).trans (by simp [ρ₁, show tmpVar j ≠ tmpVar idx from fun h => by have := tmpVar_inj.mp h; omega]),
      fun x hnt hx => hkeep x hnt (by simpa [ρ₁, hnt idx] using hx)⟩
  | @pair e_u v_l v_r As_l As_r k k_r k_out idx _ _ hdisj ih_l ih_r =>
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with | @pair _ _ _ a? b? g_l g_r =>
    cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
    subst hout; rename_i hv_l hv_r
    have hs_f : HLLC.StepEval prog 1 ((HLLC.Expr.fst e_u).substMany ρ_run) (.val hv_l) := by
      rw [Expr.substMany_fst, he_u]; exact .fstVal (.val 0 _)
    let ρ₁ := ρ_run.set (tmpVar idx) hv_l
    have hs_s : HLLC.StepEval prog 1 ((HLLC.Expr.snd e_u).substMany ρ₁) (.val hv_r) := by
      have he_eq : e_u.substMany ρ₁ = e_u.substMany ρ_run :=
        Expr.substMany_congr_lookup fun y hy => by
          dsimp [ρ₁]; rw [HLLCEnv.lookup?_set]
          simp [show y ≠ tmpVar idx from fun hE => by subst hE; rw [he_u_tmp idx (Nat.le_refl _)] at hy; cases hy]
      rw [Expr.substMany_snd, he_eq, he_u]; exact .sndVal (.val 0 _)
    let ρ₀ := ρ₁.set (tmpVar (idx + 1)) hv_r
    obtain ⟨ρ_mid, ρ_run_mid, hto_l, heq_l, htmp_l, hkeep_l⟩ := ih_l ρ₀ ρ_base g_l
      (by rw [Expr.substMany_var]; dsimp [ρ₀, ρ₁]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; simp [show tmpVar idx ≠ tmpVar (idx + 1) from fun h => by have := tmpVar_inj.mp h; omega])
      (fun m hm => beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega))
    obtain ⟨ρ_out, ρ_run_out, hto_r, heq_r, htmp_r, hkeep_r⟩ := ih_r ρ_run_mid ρ_mid g_r
      (by rw [Expr.substMany_var, htmp_l (idx + 1) (by omega)]; dsimp [ρ₀]; simp)
      (fun m hm => beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega))
    refine ⟨ρ_out, ρ_run_out, .pair hto_l hto_r hdisj,
      (((EvalEquiv.substMany_letIn_of_stepEval_val hs_f).trans
        (EvalEquiv.substMany_letIn_of_stepEval_val hs_s)).trans heq_l).trans heq_r,
      fun j hj => (htmp_r j (by omega)).trans ((htmp_l j (by omega)).trans (by
        dsimp [ρ₀, ρ₁]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]
        simp [show tmpVar j ≠ tmpVar (idx + 1) from fun h => by have := tmpVar_inj.mp h; omega,
              show tmpVar j ≠ tmpVar idx from fun h => by have := tmpVar_inj.mp h; omega])),
      fun x hnt hx => hkeep_r x hnt (hkeep_l x hnt (by
        dsimp [ρ₀, ρ₁]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; simp [hnt (idx + 1), hnt idx, hx]))⟩
  | @sharedLoan e_u absId regions ℓ w k idx =>
    have hlam := substMany_lam_toAbs_closure (idx := idx) (q := w.activeLoansMutTyped.length) he_u he_u_tmp
      (fun e => mkTupleExpr (extractBorrowsMutExprs w e (w.activeLoansMutTyped.zip ((List.range w.activeLoansMutTyped.length).map (fun i => tmpVar (idx + 1 + i))))))
      (fun ρ_b hb => by
        rw [substMany_mkTupleExpr, substMany_extractBorrowsMutExprs_eq (fun _ x hxz => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; exact hb i (List.mem_range.mp hi))])
    refine ⟨_, _, .sharedLoan absId regions ℓ w,
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [hlam]; exact .lam 0 _ _),
      fun j _ => by simp [(backVar_ne_tmpVar absId j).symm],
      fun x _ hx => by unfold applyToAbsSharedLoanEnv; rw [Expr.substMany_val, HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; split <;> first | rfl | exact hx⟩
  | @mutBorrow e_u ℓ w As absId regions τ k idx hnoBorBot hinner hnotMem hsize hty =>
    let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
    have hlam := substMany_lam_toAbs_closure (idx := idx) (q := loansTyped.length) he_u he_u_tmp
      (fun e => reconstructBorrowedVal w e (loansTyped.zip ((List.range loansTyped.length).map (fun i => tmpVar (idx + 1 + i)))))
      (fun ρ_b hb => substMany_reconstructBorrowedVal_eq (fun _ x hxz => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; exact hb i (List.mem_range.mp hi)) w _)
    refine ⟨_, _, .mutBorrow absId regions hnoBorBot hinner hnotMem hsize hty,
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [hlam]; exact .lam 0 _ _),
      fun j _ => by simp [(backVar_ne_tmpVar absId j).symm],
      fun x _ hx => by unfold applyToAbsMutBorrowEnv; rw [Expr.substMany_val, HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; split <;> first | rfl | exact hx⟩

private theorem RefreshHoleRootEnv.exists_relocate {S : EnvState} (hS : S.WF)
    {Ω₁ : State} {h : Hole} {v w_h v_new : Val} {u : Unnamed} {hv : HLLC.Val}
    (hlook : S.Ω.lookup h = some v) (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotRootBot : ∀ id_r, h = .id id_r → v.isBot = Bool.false)
    (hupd : S.Ω.update h w_h = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hw_cnt : ∀ ℓ, w_h.countLoanShr ℓ = 0)
    (hv_cnt : ∀ ℓ, v_new.countLoanShr ℓ ≤ v.countLoanShr ℓ)
    (hv_find : ∀ ℓ, v_new.findSharedLoan? ℓ = v.findSharedLoan? ℓ)
    (hw_ev : ∀ hv_u, EvalValWithPrev (Ω₁.set (.unnamed u) v_new) (S.ρ.set (anonVar u) hv) w_h (some hv_u) (some hv_u)) :
    ∃ ρ', RefreshHoleRootEnv (Ω₁.set (.unnamed u) v_new) h (S.ρ.set (anonVar u) hv) ρ' ∧
      (∀ x, ρ'.lookup? x = (S.ρ.set (anonVar u) hv).lookup? x) := by
  let Ω₂ := Ω₁.set (.unnamed u) v_new
  let ρ₀ := S.ρ.set (anonVar u) hv
  let S₂ : EnvState := { Ω := Ω₂, ρ := ρ₀ }
  cases hroot : h.rootIdent? with
  | none => exact ⟨ρ₀, .noneRoot hroot, fun _ => rfl⟩
  | some id₀ =>
    have hv₁_ex : ∃ v₁, S.Ω id₀ = some v₁ ∧ v₁.isBot = Bool.false := by
      cases h with
      | id id' => injection hroot with hE; subst hE; exact ⟨v, hlook, hnotRootBot id' rfl⟩
      | abs _ _ => cases hroot
      | step _ _ => exact State.root_not_bot_of_step_lookup hroot hlook
    obtain ⟨v₁, hv₁, hnb₁⟩ := hv₁_ex
    have hne_u : id₀ ≠ .unnamed u := fun he => by
      subst he
      have hnone := (State.update_eq_none_iff hlook hupd (.unnamed u)).mp hfreshAnon
      rw [hv₁] at hnone; cases hnone
    have hne_var : identToHLLC id₀ ≠ anonVar u := fun hc =>
      hne_u (identToHLLC_inj.mp hc)
    obtain ⟨hv₀, hlk_S, hev₁⟩ := hS.val_coherent id₀ v₁ hv₁ hnb₁
    have hlk₀ : ρ₀.lookup? (identToHLLC id₀) = some hv₀ := by
      dsimp [ρ₀]; rw [HLLCEnv.lookup?_set]; simp [hne_var, hlk_S]
    have hsym : ∀ σ, ρ₀.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) := fun σ => by
      dsimp [ρ₀]; rw [HLLCEnv.lookup?_set]; simp [(anonVar_ne_symVar u σ).symm]
    have hshr : SharedLoansEvalPreserved S S₂ :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun ℓ _ =>
        findSharedLoanVal?_hole_relocate hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hnotInShr
          hlook hupd hfreshAnon (hw_cnt ℓ) (hv_cnt ℓ) (hv_find ℓ))
    have hself : ∀ w, Ω₂ id₀ = some w → w.isBot = Bool.false →
        EvalValWithPrev Ω₂ ρ₀ w (some hv₀) (some hv₀) := fun w hw₂ _ => by
      have hw₁ : Ω₁ id₀ = some w := by simpa [Ω₂, State.set_ne _ _ hne_u] using hw₂
      exact evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hv₁ hw₁ hlk_S hev₁ hshr
        (fun σ _ => hsym σ) (fun hv_u _ _ => hw_ev hv_u)
    obtain ⟨ρ', hr⟩ := RefreshIdentEnv.exists Ω₂ id₀ ρ₀ (fun w hw hnb =>
      ⟨some hv₀, hlk₀ ▸ hself w hw hnb⟩)
    refine ⟨ρ', .someRoot hroot hr, fun x => ?_⟩
    cases hr with
    | inactive _ => rfl
    | active hw hnb hev =>
      rw [hlk₀] at hev; cases hev.det (hself _ hw hnb)
      dsimp [HLLCEnv.setOpt]; rw [HLLCEnv.lookup?_set]
      split
      · rename_i heq; subst heq; exact hlk₀.symm
      · rfl

private theorem plainVal_no_bot_bor {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.hasNoBotLoanMutIgnored = Bool.true ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBotLoanMutIgnored, Val.containsBorrowShrRes]

private theorem isAnonClearable_no_sym_bor {v : Val} (hc : v.isAnonClearable = Bool.true) :
    (∀ σ, v.containsSym σ = Bool.false) ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsSym, Val.containsBorrowShrRes]

private theorem StateRelHLLC.eval_hllc_aux
    {prog_hllc : HLLC.Prog} {Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁) {ρ₁ : HLLCEnv}
    (hS₁ : EnvState.SemWF prog_hllc { Ω := Ω₁, ρ := ρ₁ })
    (hk₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ ρ₂ : HLLCEnv,
      EnvState.SemWF prog_hllc { Ω := Ω₂, ρ := ρ₂ } ∧
      StateRelEnv { Ω := Ω₁, ρ := ρ₁ } { Ω := Ω₂, ρ := ρ₂ } ∧
      EvalEquiv prog_hllc (k₂.substMany ρ₂) (k₁.substMany ρ₁) := by
  induction hrel generalizing ρ₁ with
  | refl _ _ => exact ⟨ρ₁, hS₁, .refl _, .refl _ _⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    obtain ⟨ρ_mid, hS_mid, hrel₀₁, heq₀₁⟩ :=
      ih₀₁ hS₁ (fun Γ₁ hw₁ => stateRelHLLC_hasType h₁₂ hk₂ hw₁)
    obtain ⟨ρ₂, hS₂, hrel₁₂, heq₁₂⟩ := ih₁₂ hS_mid hk₂
    exact ⟨ρ₂, hS₂, .trans hrel₀₁ hrel₁₂, heq₁₂.trans heq₀₁⟩
  | @toSymbolic Ω_l Ω_r h v σ τ k_r e_v hlook hplain hfresh hupd he hsize hty huniq =>
    obtain ⟨hno, hnob⟩ := plainVal_no_bot_bor hplain
    obtain ⟨hv, hev⟩ := hS₁.wf.evalVal_some hno
      (fun σ' hs => hS₁.wf.sym_bound σ' (fun hf => hf (EnvState.containsSym_of_lookup hlook hs)))
      (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inl rfl) hev
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_r, ρ := ρ₁.set (symVar σ) hv } :=
      .toSymbolic (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hplain hfresh hupd hev hsize hty huniq
    exact ⟨_, hre.preserves_semWF hS₁, hre, (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
  | @moveValue Ω_l Ω_m h v u τ k_r e_v hlook hnoOuter hnotBor hnotAbs hupd hfresh he hsize hnotBot hty =>
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h (fun ℓ hb => containsBorrowShrRes_of_lookup hlook hb)
    obtain ⟨hv, rfl, hs, _, _⟩ := he.stepEval_of_lookup prog_hllc hS₁.wf hnotAbs hlook (fun _ _ => hnotBot) heval
    have hnotShr : h.insideSharedValue = Bool.false := by
      clear hlook hnotAbs hupd he heval
      induction h with
      | id _ | abs _ _ => rfl
      | step _ δ ih => cases δ <;> simp_all [Hole.insideBorrowedValue, Hole.insideSharedValue, ValStep.isBorrowed, ValStep.isShared]
    obtain ⟨ρ₂, href, hlk_eq⟩ := RefreshHoleRootEnv.exists_relocate hS₁.wf hlook
      hnotShr (fun _ _ => hnotBot) hupd hfresh
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl) (fun hv_u => .bot τ (some hv_u))
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_m.set (.unnamed u) v, ρ := ρ₂ } :=
      .moveValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hnoOuter hnotBor hnotAbs hupd hfresh heval href hsize hnotBot hty
    have hk_eq : k_r.substMany ρ₂ = k_r.substMany (ρ₁.set (anonVar u) hv) :=
      Expr.substMany_congr_lookup fun x _ => hlk_eq x
    exact ⟨ρ₂, hre.preserves_semWF hS₁, hre, hk_eq ▸ (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh =>
    cases hbot : v.isBot with
    | false =>
      obtain ⟨hv_u, hlk_u, hevp_u⟩ := hS₁.wf.val_coherent (.unnamed u) v hlook hbot
      dsimp only [identToHLLC] at hlk_u
      obtain ⟨ρ₂, ρ_run_out, htoEnv, heq_ev, _, hkeep⟩ :=
        htoAbs.eval_hllc prog_hllc ρ₁ (ρ₁.erase (anonVar u)) hevp_u
          (by rw [Expr.substMany_var, hlk_u])
          (fun m _ => beq_false_of_ne (anonVar_ne_tmpVar u m))
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := (Ω_l.erase (.unnamed u)).pushAbsList As, ρ := ρ₂ } :=
        .toAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook (.bound hlk_u) htoEnv hnodup hfresh
      have hS₂ := hre.preserves_semWF hS₁
      have hk_eq : k_r.substMany ρ₂ = k_r.substMany ρ_run_out :=
        hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
          (fun id w hg _ => by
            have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
            exact (hkeep _ (identToHLLC_ne_tmpVar id) (by rw [HLLCEnv.lookup?_erase]; simp [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc)])).symm)
          (fun σ _ => (hkeep _ (symVar_ne_tmpVar σ) (by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_symVar u σ).symm])).symm)
          (fun B _ => (hkeep _ (backVar_ne_tmpVar B.absId) (by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_backVar u B.absId).symm])).symm)
      exact ⟨ρ₂, hS₂, hre, hk_eq ▸ heq_ev.symm⟩
    | true =>
      cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hbot; rename_i τ₀
      cases htoAbs with
      | plain _ _ hp => simp [Val.isPlainVal] at hp
      | empty hp =>
        have hsrc : ∃ e_s, ToAbsSourceExpr Ω_l ρ₁ u (.bot τ₀) e_s := by
          cases hlk : ρ₁.lookup? (anonVar u) with
          | some hv => exact ⟨_, .bound hlk⟩
          | none => exact ⟨_, .unbound rfl hlk⟩
        obtain ⟨e_s, hs_u⟩ := hsrc
        have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ }
            { Ω := (Ω_l.erase (.unnamed u)).pushAbsList [], ρ := ρ₁.erase (anonVar u) } :=
          .toAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hs_u (.empty hp) hnodup hfresh
        have hS₂ := hre.preserves_semWF hS₁
        have hk_eq : k_r.substMany (ρ₁.erase (anonVar u)) = k_r.substMany ρ₁ :=
          hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
            (fun id _ hg _ => by
              have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
              rw [HLLCEnv.lookup?_erase]; simp [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc)])
            (fun σ _ => by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_symVar u σ).symm])
            (fun B _ => by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_backVar u B.absId).symm])
        exact ⟨_, hS₂, hre, hk_eq ▸ .refl _ _⟩
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hmerge with | mk hm =>
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ }
        { Ω := ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A, ρ := applyMergeAbsHLLC A₀ A₁ A ρ₁ } :=
      .mergeAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA₀ hA₁ hne (.mk hm) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
    have hS₂ := hre.preserves_semWF hS₁
    have hlam : ∀ body : HLLC.Expr, (HLLC.Expr.lam (tmpVar 0) body).substMany ρ₁ =
        .lam (tmpVar 0) (body.substMany ρ₁) := fun body => by
      rw [Expr.substMany_lam, Expr.substMany_erase_tmpVar hS₁.wf.no_tmp]
    have heq₁ : EvalEquiv prog_hllc ((synthesizeMergeAbsCont A₀ A₁ A k_r).substMany ρ₁)
        (k_r.substMany (ρ₁.set (backVar A.absId) _)) :=
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [hlam]; exact .lam 0 _ _)
    have hk_eq : k_r.substMany (applyMergeAbsHLLC A₀ A₁ A ρ₁) =
        k_r.substMany (ρ₁.set (backVar A.absId) _) :=
      hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
        (fun id _ _ _ => by dsimp [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]; simp [identToHLLC_ne_backVar id])
        (fun σ _ => by dsimp [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]; simp [symVar_ne_backVar σ])
        (fun B hB => by
          dsimp [applyMergeAbsHLLC]
          rcases List.mem_append.mp hB with hB_rem | hBA
          · simp only [State.removeAbs, List.mem_filter] at hB_rem
            have hne₀ : backVar B.absId ≠ backVar A₀.absId := mt backVar_inj.mp (bne_iff_ne.mp hB_rem.1.2)
            have hne₁ : backVar B.absId ≠ backVar A₁.absId := mt backVar_inj.mp (bne_iff_ne.mp hB_rem.2)
            rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
            split <;> first | rfl | simp [hne₁, hne₀]
          · simp only [List.mem_singleton] at hBA; subst hBA; simp)
    exact ⟨_, hS₂, hre, hk_eq ▸ heq₁.symm⟩
  | @clearAbs Ω_l A k_r hA hempty huniq =>
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_l.removeAbs A.absId, ρ := ρ₁.erase (backVar A.absId) } :=
      .clearAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA hempty huniq
    have hS₂ := hre.preserves_semWF hS₁
    have hk_eq : k_r.substMany (ρ₁.erase (backVar A.absId)) = k_r.substMany ρ₁ :=
      hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
        (fun id _ _ _ => by rw [HLLCEnv.lookup?_erase]; simp [identToHLLC_ne_backVar id])
        (fun σ _ => by rw [HLLCEnv.lookup?_erase]; simp [symVar_ne_backVar σ])
        (fun B hB => by
          simp only [State.removeAbs, List.mem_filter] at hB
          rw [HLLCEnv.lookup?_erase]; simp [mt backVar_inj.mp (bne_iff_ne.mp hB.2)])
    exact ⟨_, hS₂, hre, hk_eq ▸ .refl _ _⟩
  | @freshMutLoan Ω_l Ω_m h v ℓ τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty =>
    by_cases hrb : ∃ id_r, h = .id id_r ∧ v.isBot = Bool.true
    · obtain ⟨id_r, rfl, hbot⟩ := hrb
      cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hbot; rename_i τ₀
      simp only [State.update, Option.some.injEq] at hupd; subst hupd
      have hnone_h : holeToExprStateHLLC Ω_l (.id id_r) = none := by
        dsimp [holeToExprStateHLLC]; rw [hlook]; rfl
      have he_eq : e_v = .val (defaultHLLCVal τ₀) := by
        cases he with
        | someHole hs => rw [hnone_h] at hs; cases hs
        | noneHole _ ht => cases ht; rfl
      subst he_eq
      have heval : EvalHoleOrVal Ω_l ρ₁ (.id id_r) (.bot τ₀) (some (defaultHLLCVal τ₀)) :=
        .noneHole hnone_h (.bot τ₀)
      have hne_ru : id_r ≠ .unnamed u := fun hc => by
        subst hc; rw [State.set_self] at hfreshAnon; cases hfreshAnon
      let ρ_mid := (ρ₁.set (anonVar u) (defaultHLLCVal τ₀)).set (identToHLLC id_r) (defaultHLLCVal τ)
      have hw_r : ((Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀))) id_r =
          some (.loanMut ℓ τ) := by rw [State.set_ne _ _ hne_ru, State.set_self]
      have hlk_r : ρ_mid.lookup? (identToHLLC id_r) = some (defaultHLLCVal τ) := by simp [ρ_mid]
      have href : RefreshHoleRootEnv ((Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀)))
          (.id id_r) (initFreshMutLoanRootEnv (.id id_r) (.bot τ₀) τ (ρ₁.setOpt (anonVar u) (some (defaultHLLCVal τ₀))))
          (ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ)) :=
        .someRoot rfl (.active hw_r rfl (by change EvalValWithPrev _ ρ_mid _ (ρ_mid.lookup? _) _; rw [hlk_r]; exact .loanMut ℓ τ _))
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ }
          { Ω := (Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀))
            ρ := ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ) } :=
        .freshMutLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan rfl hfreshAnon heval href hsize hnotInShr hnotInAbs hty
      have hk_eq : k_r.substMany (ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ)) = k_r.substMany ρ_mid :=
        Expr.substMany_congr_lookup fun x _ => by
          rw [HLLCEnv.lookup?_set]; split
          · rename_i heq; subst heq; exact hlk_r.symm
          · rfl
      have heq_ev : EvalEquiv prog_hllc
          ((HLLC.Expr.letIn (anonVar u) (.val (defaultHLLCVal τ₀))
            (.letIn (identToHLLC id_r) (.val (defaultHLLCVal τ)) k_r)).substMany ρ₁)
          (k_r.substMany ρ_mid) :=
        (EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)).trans
          (EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _))
      exact ⟨_, hre.preserves_semWF hS₁, hre, hk_eq ▸ heq_ev.symm⟩
    · have hnotRootBot : ∀ id_r, h = .id id_r → v.isBot = Bool.false := fun id_r he_id => by
        cases hb : v.isBot
        · rfl
        · exact False.elim (hrb ⟨id_r, he_id, hb⟩)
      obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook hb)
      obtain ⟨hv, rfl, hs, _, _⟩ := he.stepEval_of_lookup prog_hllc hS₁.wf hnotInAbs hlook hnotRootBot heval
      obtain ⟨ρ₂, href, hlk_eq⟩ := RefreshHoleRootEnv.exists_relocate
        (S := { Ω := Ω_l, ρ := ρ₁ }) (v_new := .borrowMut ℓ v) (hv := hv)
        hS₁.wf hlook hnotInShr hnotRootBot hupd hfreshAnon
        (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl) (fun hv_u => .loanMut ℓ τ (some hv_u))
      have hinit_eq : initFreshMutLoanRootEnv h v τ (ρ₁.setOpt (anonVar u) (some hv)) = ρ₁.set (anonVar u) hv := by
        cases h with
        | id id_r => simp [initFreshMutLoanRootEnv, hnotRootBot id_r rfl, HLLCEnv.setOpt]
        | step _ _ => rfl
        | abs _ _ => rfl
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_m.set (.unnamed u) (.borrowMut ℓ v), ρ := ρ₂ } :=
        .freshMutLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon heval (hinit_eq.symm ▸ href) hsize hnotInShr hnotInAbs hty
      have hk_eq : k_r.substMany ρ₂ = k_r.substMany (ρ₁.set (anonVar u) hv) :=
        Expr.substMany_congr_lookup fun x _ => hlk_eq x
      refine ⟨ρ₂, hre.preserves_semWF hS₁, hre, ?_⟩
      cases h with
      | id id_r =>
        simp only [hnotRootBot id_r rfl, Bool.false_eq_true, ↓reduceIte]
        exact hk_eq ▸ (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm
      | step _ _ => exact hk_eq ▸ (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm
      | abs _ _ => exact hk_eq ▸ (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hre := StateRelEnv.freshSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | @reborrowMutBorrow Ω_l Ω_m h ℓ₀ ℓ₁ v τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty =>
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h (fun ℓ' hb =>
      containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    obtain ⟨hv, rfl, hs⟩ := he.stepEval_of_lookup_borrowMut_any prog_hllc hS₁.wf hlook heval
    have hre := StateRelEnv.reborrowMutBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
    exact ⟨_, hre.preserves_semWF hS₁, hre, (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r e_v hlook hfreshAnon he hty =>
    have hf := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ) hlook (hS₁.wf.wf_Ω.allUniqueAbs.uniqueAbsIn h)
    obtain ⟨hv, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inr ⟨ℓ, rfl⟩) hev_v
    have hre := StateRelEnv.freshSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshAnon heval hty
    exact ⟨_, hre.preserves_semWF hS₁, hre, (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hre := StateRelEnv.absEndSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hinAbs hlook hnoBor hupd hfreshLoan huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    have hre := StateRelEnv.absEndDupSharedBorrow (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hloan huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | absClearValue hA hplain hvals huniq =>
    have hre := StateRelEnv.absClearValue (S_l := { Ω := _, ρ := ρ₁ }) hA hplain hvals huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    have hre := StateRelEnv.absDeconstructPair (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hplain₀ hplain₁ huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | absDeconstructSum hA hw hvals hplain huniq =>
    have hre := StateRelEnv.absDeconstructSum (S_l := { Ω := _, ρ := ρ₁ }) hA hw hvals hplain huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | substLoan hfresh hvalid =>
    have hre := StateRelEnv.substLoan (S_l := { Ω := _, ρ := ρ₁ }) hfresh hvalid
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | botCongr hlook hupd hty huniq =>
    have hre := StateRelEnv.botCongr (S_l := { Ω := _, ρ := ρ₁ }) hlook hupd hty huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | borrowCongr hv hlook hupd hty huniq =>
    have hre := StateRelEnv.borrowCongr (S_l := { Ω := _, ρ := ρ₁ }) hv hlook hupd hty huniq
    exact ⟨ρ₁, hre.preserves_semWF hS₁, hre, .refl _ _⟩
  | @reborrowSharedLoan Ω_l Ω_m₁ Ω_m₂ Ω_m₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ₀) hlook huniq
    obtain ⟨hv_v, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf₀
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h_loan (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inr ⟨ℓ₀, rfl⟩) hev_v
    have hre := StateRelEnv.reborrowSharedLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions)
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    have heq₁ := EvalEquiv.substMany_bindValSyms (v := v_fresh)
      (k := .letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)
      hs (hpart.valLiveAgree_fresh hev_v)
      (fun σ hσ => he.hasVar_freshSym hlook ((sharedReborrowVal_sym_props hpart).2.2 σ (Val.containsSym_iff_mem_allSyms.mpr hσ))
        (fun σ' hs' hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf₀ hs')))
    have heq₂ : EvalEquiv prog_hllc
        ((HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r).substMany (bindValSymsEnv v_fresh hv_v ρ₁))
        (k_r.substMany ((bindValSymsEnv v_fresh hv_v ρ₁).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)
    exact ⟨_, hre.preserves_semWF hS₁, hre, (heq₁.trans heq₂).symm⟩
  | @reborrowSharedBorrow Ω_l Ω_m₁ Ω_m₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ₀) hloan huniq
    obtain ⟨hv_v, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf₀
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h_loan (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hloan (.inr ⟨ℓ₀, rfl⟩) hev_v
    have hre := StateRelEnv.reborrowSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions)
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    have heq₁ := EvalEquiv.substMany_bindValSyms (v := v_fresh)
      (k := .letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)
      hs (hpart.valLiveAgree_fresh hev_v)
      (fun σ hσ => he.hasVar_freshSym hloan ((sharedReborrowVal_sym_props hpart).2.2 σ (Val.containsSym_iff_mem_allSyms.mpr hσ))
        (fun σ' hs' hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf₀ hs')))
    have heq₂ : EvalEquiv prog_hllc
        ((HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r).substMany (bindValSymsEnv v_fresh hv_v ρ₁))
        (k_r.substMany ((bindValSymsEnv v_fresh hv_v ρ₁).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)
    exact ⟨_, hre.preserves_semWF hS₁, hre, (heq₁.trans heq₂).symm⟩
  | @anonValue Ω_l u v k_r e_v hfreshAnon hclear he =>
    obtain ⟨hnosym, hnob⟩ := isAnonClearable_no_sym_bor hclear
    obtain ⟨hv, hevd⟩ := hS₁.wf.evalValDefault_some (v := v)
      (fun σ hs => by rw [hnosym σ] at hs; cases hs)
      (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    obtain ⟨hs, _⟩ := he.stepEval_of_evalValDefault prog_hllc hevd rfl
    have hre := StateRelEnv.anonValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hfreshAnon hclear hevd
    exact ⟨_, hre.preserves_semWF hS₁, hre, (EvalEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    have hre := StateRelEnv.absPerm (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA hperm huniq
    have hlam : ∀ body : HLLC.Expr, (HLLC.Expr.lam (tmpVar 0) body).substMany ρ₁ =
        .lam (tmpVar 0) (body.substMany ρ₁) := fun body => by
      rw [Expr.substMany_lam, Expr.substMany_erase_tmpVar hS₁.wf.no_tmp]
    have heq : EvalEquiv prog_hllc ((synthesizeAbsPermCont A vals' k_r).substMany ρ₁)
        (k_r.substMany (applyAbsPermHLLC A vals' ρ₁)) :=
      EvalEquiv.substMany_letIn_of_stepEval_val (by rw [hlam]; exact .lam 0 _ _)
    exact ⟨_, hre.preserves_semWF hS₁, hre, heq.symm⟩

/-- Horizontal Layer A Bridge (`StateRelHLLC` → `StateRelEnv` + `SemWF` + `EvalEquiv`):
    any HLLC continuation-transforming refinement step from a semantically well-formed
    bundled state `S₁` to a well-typed continuation `k₂` lifts to a `SemWF` bundled state `S₂`
    related via `StateRelEnv S₁ S₂` with `EvalEquiv` between `k₂.substMany S₂.ρ` and `k₁.substMany S₁.ρ`. -/
theorem StateRelHLLC.eval_hllc
    {prog_hllc : HLLC.Prog} {S₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₁ : S₁.SemWF prog_hllc)
    (hrel : StateRelHLLC S₁.Ω Ω₂ k₂ k₁)
    (hk₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S₂ : EnvState, S₂.Ω = Ω₂ ∧ S₂.SemWF prog_hllc ∧ StateRelEnv S₁ S₂ ∧
      EvalEquiv prog_hllc (k₂.substMany S₂.ρ) (k₁.substMany S₁.ρ) := by
  rcases S₁ with ⟨Ω₁, ρ₁⟩
  obtain ⟨ρ₂, hS₂, hre, heq⟩ := hrel.eval_hllc_aux hS₁ hk₂
  exact ⟨{ Ω := Ω₂, ρ := ρ₂ }, rfl, hS₂, hre, heq⟩

end LeanDev.LLBCSharp
