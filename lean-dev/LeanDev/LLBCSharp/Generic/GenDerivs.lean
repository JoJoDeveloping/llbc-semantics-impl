import LeanDev.LLBCSharp.Generic.BorrowCheck
import LeanDev.LLBCSharp.Generic.Decls

/-!
# Single-Pass Generic Borrow-Checking Derivations (`GenDerivs`)

Constructs one genuine generic `GenDeriv flagshipGProg gMutexGuardExternSigs gfd`
(and `BorrowChecksGen`) for each of the 5 flagship generic functions in
`LeanDev.LLBCSharp.Generic.Decls` — with zero quantification over type
substitutions `θ`:
1. `idGenDeriv` / `idGen_borrowChecksGen`
2. `swapGenDeriv` / `swapGen_borrowChecksGen`
3. `chooseGenDeriv` / `chooseGen_borrowChecksGen`
4. `fMut2GenDeriv` / `fMut2Gen_borrowChecksGen`
5. `swapViaGuardsGenDeriv` / `swapViaGuardsGen_borrowChecksGen`
-/

namespace LeanDev.LLBCSharp.Generic.Decls

open LeanDev.LLBCSharp.Generic

/-! ## Section 1: Small Generic Derivation Helpers -/

private def stateRel_cast {tps : List TyParamDecl} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (hr : StateRelGen tps Ω₀ Ω₁) : StateRelGen tps Ω₀ Ω₂ :=
  h ▸ hr

private def initExternList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : InitExternGenList tps Ω τs A₀ P₀ M₀) :
    InitExternGenList tps Ω τs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

private def projOutputList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {vs : List GVal}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : ProjOutputGenList tps Ω τs vs A₀ P₀ M₀) :
    ProjOutputGenList tps Ω τs vs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

private def stateRel_clearUnnamedEmpty {tps : List TyParamDecl} {Ω : GState}
    (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω.lookupIdent? (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows tps = true) :
    StateRelGen tps Ω (Ω.eraseIdent (.unnamed u)) := by
  have hrel := StateRelGen.toAbs (tps := tps) (Ω_l := Ω) (u := u) (v := v) (As := [])
    hlook (.empty hplain) (by simp) (fun _ hmem => by cases hmem)
  simpa [GState.pushAbsList] using hrel

private theorem sizeEqBool_of_eqUpToRegions {τ₁ τ₂ : GTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    sizeEqBool τ₁ τ₂ = true := by
  unfold sizeEqBool sizeEqBoolAux
  simp [h]

private theorem not_containsLoan_empty (ℓ : LLBC.Loan) :
    ¬ GAbsMap.containsLoan (fun _ => ([], [])) (fun _ => []) (fun _ => []) ℓ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

private theorem not_containsSym_empty (σ : LLBCSharp.SymId) :
    ¬ GAbsMap.containsSym (fun _ => ([], [])) (fun _ => []) (fun _ => []) σ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

private theorem length_ge_two_of_mem_ne {α : Type} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · have := List.length_pos_of_mem hb'; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := List.length_pos_of_mem ha'; simp; omega
      · have := ih ha' hb'; simp; omega

private theorem mem_of_list_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.lookup] at h
    split at h
    · rename_i hbeq
      simp only [Option.some.injEq] at h
      subst h
      have := beq_iff_eq.mp hbeq
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem validSubstLoan_mut_of_bool {Ω : GState} {ℓ : LLBC.Loan}
    (hl : Ω.containsLoanMut ℓ = true)
    (h1 : Ω.env.all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true)
    (h2 : (Ω.env.filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1)
    (h3 : Ω.absCountBorrowMut ℓ = 0)
    (hls : Ω.containsLoanShr ℓ = false)
    (hbs : Ω.containsBorrowShrRes ℓ = false) :
    Ω.ValidSubstLoan ℓ := by
  left
  refine ⟨hl, ⟨?_, ?_, by omega, ?_⟩, hls, hbs⟩
  · intro id v hlook
    have hmem := mem_of_list_lookup hlook
    rw [List.all_eq_true] at h1
    simpa [decide_eq_true_eq] using h1 (id, v) hmem
  · intro id₁ id₂ v₁ v₂ hne hl₁ hl₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨mem_of_list_lookup hl₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨mem_of_list_lookup hl₂, hb₂⟩
      have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h))
      omega
  · rintro ⟨_, hlt⟩; omega

private theorem gabsMap_containsLoan_of_support {R : List LLBC.RegionVar}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hsupp : ∀ r, r ∉ R → (A r).1 = [] ∧ (A r).2 = [] ∧ P r = [] ∧ M r = [])
    {ℓ : LLBC.Loan} (h : GAbsMap.containsLoan A P M ℓ) :
    R.any (fun r => (A r).1.any (GVal.containsLoan ℓ) || (A r).2.any (GAbsProj.containsLoan ℓ) ||
      (P r).any (GAbsProj.containsLoan ℓ) || (M r).any (GAbsProj.containsLoan ℓ)) = true := by
  rcases h with ⟨r, hr⟩
  have hmem : r ∈ R := by
    by_cases hm : r ∈ R
    · exact hm
    · obtain ⟨h1, h2, h3, h4⟩ := hsupp r hm
      simp [h1, h2, h3, h4] at hr
  refine List.any_eq_true.mpr ⟨r, hmem, ?_⟩
  rcases hr with hr | hr | hr | hr <;> simp [hr]

private theorem gabsMap_containsSym_of_support {R : List LLBC.RegionVar}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hsupp : ∀ r, r ∉ R → (A r).1 = [] ∧ (A r).2 = [] ∧ P r = [] ∧ M r = [])
    {σ : LLBCSharp.SymId} (h : GAbsMap.containsSym A P M σ) :
    R.any (fun r => (A r).1.any (GVal.containsSym σ) || (A r).2.any (GAbsProj.containsSym σ) ||
      (P r).any (GAbsProj.containsSym σ) || (M r).any (GAbsProj.containsSym σ)) = true := by
  rcases h with ⟨r, hr⟩
  have hmem : r ∈ R := by
    by_cases hm : r ∈ R
    · exact hm
    · obtain ⟨h1, h2, h3, h4⟩ := hsupp r hm
      simp [h1, h2, h3, h4] at hr
  refine List.any_eq_true.mpr ⟨r, hmem, ?_⟩
  rcases hr with hr | hr | hr | hr <;> simp [hr]

private theorem projsTy_of_bool {tps : List TyParamDecl} {Ω : GState} {σ : LLBCSharp.SymId} {τ : GTy}
    (h : Ω.abs.all (fun A => A.projs.all (fun p =>
      !p.containsSym σ || (A.isImplicit && decide (p.ty = τ) &&
        p.regions.all (fun r => decide (r ∈ τ.allRegionsGen tps))))) = true) :
    ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps := by
  intro A hA p hp hcs
  rw [List.all_eq_true] at h
  have hpall := h A hA
  rw [List.all_eq_true] at hpall
  have hok := hpall p hp
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  rcases hok with hfalse | ⟨⟨himp, hty⟩, hregs⟩
  · rw [hcs] at hfalse; cases hfalse
  · exact ⟨himp, hty, hregs⟩

private theorem containsLoan_eq_false_of_isPending_false :
    ∀ {p : GAbsProj} {ℓ : LLBC.Loan}, p.isPending = false → p.containsLoan ℓ = false
  | .projLoans _ _ _, _, _ | .projBorrows _ _ _, _, _ => rfl
  | .pendingProjLoans _ _ _, _, h | .pendingProjBorrows _ _ _, _, h => by
    simp [GAbsProj.isPending] at h

private theorem otherPend_of_bool {tps : List TyParamDecl} {Ω₂ : GState}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (hnoSplit : targets.all (fun (t : GSplitPendingTarget) =>
      (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2.all (fun p' => !p'.isPending)) = true)
    (hnone : Ω₂.abs.all (fun B =>
      (match targets.find? (fun (t : GSplitPendingTarget) => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p | none => B.projs).all
        (fun p => !(p.isPendingProjBorrowsGen && p.containsLoan ℓ))) = true) :
    ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun (t : GSplitPendingTarget) => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p | none => B.projs),
        ¬ (p.isPendingProjBorrowsGen = true ∧
          (p.containsLoan ℓ = true ∨
            ∃ t ∈ targets, ∃ p' ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2,
              ∃ ℓ', p'.containsLoan ℓ' = true ∧ p.containsLoan ℓ' = true)) := by
  intro B hB p hp ⟨hpb, hdisj⟩
  rw [List.all_eq_true] at hnone
  have hBall := hnone B hB
  rw [List.all_eq_true] at hBall
  have hok := hBall p hp
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, hpb] at hok
  rcases hdisj with hcl | ⟨t, ht, p', hp', ℓ', hc', _⟩
  · rcases hok with h_abs | hcl'
    · cases h_abs
    · rw [hcl] at hcl'; cases hcl'
  · rw [List.all_eq_true] at hnoSplit
    have htall := hnoSplit t ht
    rw [List.all_eq_true] at htall
    have hnp := htall p' hp'
    simp only [Bool.not_eq_true'] at hnp
    rw [containsLoan_eq_false_of_isPending_false hnp] at hc'
    cases hc'

private theorem perm_four {α : Type} (a b c d : α) :
    [a, b, c, d].Perm [c, d, a, b] :=
  List.perm_append_comm (l₁ := [a, b]) (l₂ := [c, d])

private theorem perm_four_rot {α : Type} (a b c d : α) :
    [a, b, c, d].Perm [d, c, a, b] :=
  (perm_four a b c d).trans (.swap _ _ _)

/-! ## Section 2: `id<T>` (`idGenDeriv`) -/

def id_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def id_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def id_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projBorrows 1 (.tvar 0) [10]] else []

private def id_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
private def id_P_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []
private def id_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 0 (.tvar 0) [10]] else []

private def id_abs_in : List GRegionAbs :=
  buildGenAbsList idGenDecl [] [0] [1]
    (fun r => ((id_A_ext r).1 ++ (id_A_out0 r).1, (id_A_ext r).2 ++ (id_A_out0 r).2))
    (fun r => id_P_ext r ++ id_P_out0 r)
    (fun r => id_M_ext r ++ id_M_out0 r)

def id_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("x", .symB 0 (.tvar 0))]).bindBotVars
    idGenDecl.locals).setIdent (.var idGenDecl.retVar) (.bot idGenDecl.retTy)).pushAbsList id_abs_in

private def id_init : InitSymGen idGenDecl [] id_A_ext id_P_ext id_M_ext [.symB 0 (.tvar 0)] id_Ω₀ := by
  have hext0 : InitExternGen idGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      id_A_ext id_P_ext id_M_ext :=
    InitExternGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  have hout0 : ProjOutputGen idGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0) (.symB 0 (.tvar 0))
      id_A_out0 id_P_out0 id_M_out0 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := [0]) (mainImpIds := [1])
    (A_out := id_A_out0) (P_out := id_P_out0) (M_out := id_M_out0) (A_in := id_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast (by funext r; simp [id_A_ext]) (by funext r; simp [id_P_ext])
      (by funext r; simp [id_M_ext]) (InitExternGenList.cons hext0 .nil ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
  · refine projOutputList_cast (by funext r; simp [id_A_out0]) (by funext r; simp [id_P_out0])
      (by funext r; simp [id_M_out0]) (ProjOutputGenList.cons hout0 .nil ?_)
    · refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
  · intro ℓ h
    simp only [GAbsMap.containsLoan, id_A_ext, id_P_ext, id_M_ext, List.any_nil] at h
    rcases h with ⟨r, hr⟩
    by_cases hr10 : r = 10
    · subst hr10; simp [GAbsProj.containsLoan] at hr
    · simp [hr10] at hr
  · intro σ h
    have hσ : σ = 1 := by
      simp only [GAbsMap.containsSym, id_A_ext, id_P_ext, id_M_ext, List.any_nil] at h
      rcases h with ⟨r, hr⟩
      by_cases hr10 : r = 10
      · subst hr10; simpa [GAbsProj.containsSym] using hr
      · simp [hr10] at hr
    subst hσ
    refine ⟨rfl, fun hcon => ?_⟩
    simp only [GAbsMap.containsSym, id_A_out0, id_P_out0, id_M_out0, List.any_nil] at hcon
    rcases hcon with ⟨r', hr'⟩
    by_cases hr'10 : r' = 10
    · subst hr'10; simp [GAbsProj.containsSym] at hr'
    · simp [hr'10] at hr'

private def id_Ω₁_mid : GState :=
  (id_Ω₀.updateHole? (.inVar (.var "x") .hole) (.bot (.tvar 0))).getD id_Ω₀

private def id_Ω₂_mid : GState :=
  (id_Ω₁_mid.updateHole? (.inVar (.var "ret") .hole) (.symB 0 (.tvar 0))).getD id_Ω₁_mid

def id_Ω_exit : GState :=
  id_Ω₂_mid.setIdent (.unnamed 0) (.bot (.tvar 0))

private def id_eval : SymEvalStmtGen idGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
    id_Ω₀ idGenDecl.body [(.ret, id_Ω_exit)] := by
  have hev : SymEvalStmtGen idGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      id_Ω₀ (.assign (.var "ret" (.tvar 0)) (.op (.move (.var "x" (.tvar 0)))))
      [(.unit, id_Ω_exit)] := by
    refine SymEvalStmtGen.assign (v := .symB 0 (.tvar 0)) (Ω' := id_Ω₁_mid) ?_ ?_ rfl
    · exact EvalRvalGen.op (EvalOpGen.move rfl
        (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)))
    · exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
        (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
        (by decide) (by decide)
  exact SymEvalStmtGen.seq hev (SymEvalContGen.consUnit (SymEvalStmtGen.ret id_Ω_exit) (.nil .ret))

private def id_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 2 (.tvar 0) [10]] else []

private def id_A_sig : List GRegionAbs :=
  buildGenAbsList idGenDecl [] [0] [1]
    (fun r => ((id_A_ext r).1, (id_A_ext r).2))
    (fun r => id_P_ext r) (fun r => id_M_out_f r ++ id_M_ext r)

def idFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars idGenDecl.params).bindBotVars
    idGenDecl.locals).setIdent (.var idGenDecl.retVar) (.symB 2 (.tvar 0))).pushAbsList id_A_sig

def idFinal : FinalSymGen idGenDecl [] id_A_ext id_P_ext id_M_ext id_Ω₀ id_Ω_exit idFinalState := by
  refine FinalSymGen.mk (pipeIds := [0]) (mainImpIds := [1])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := id_M_out_f)
    (impLinks := fun _ => []) (v_out := .symB 2 (.tvar 0)) (A_sig := id_A_sig)
    rfl rfl (by decide) ?_ ?_ ?_ ?_ ?_ rfl rfl ?_
  · intro p hp hne; simp [idGenDecl, GFunDecl.outerRegionsOfImplicit, GTy.collectOuterOfImplicit] at hne
  · exact ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  · exact ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  · intro p hp; simp [GInternalLink.mutBeforeSymProjGen]
  · intro r _; rfl
  · have h1 : StateRelGen idGenDecl.tyParams id_Ω_exit (id_Ω_exit.eraseIdent (.unnamed 0)) :=
      stateRel_clearUnnamedEmpty 0 (.bot (.tvar 0)) rfl rfl
    let Ω_er := id_Ω_exit.eraseIdent (.unnamed 0)
    have h2 : StateRelGen idGenDecl.tyParams Ω_er (Ω_er.substSymB 2 0) :=
      StateRelGen.substSymBAt (.inVar (.var "ret") .hole) 2 0 (.tvar 0)
        rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    let Ω_sub := Ω_er.substSymB 2 0
    let A_sub : GRegionAbs :=
      { absId := 1, regions := [10],
        projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 2 (.tvar 0) [10]],
        isImplicit := true, isPipe := false }
    have hA_sub : Ω_sub.lookupAbs? 1 = some A_sub := rfl
    have h3 : StateRelGen idGenDecl.tyParams Ω_sub
        (Ω_sub.updateAbsProjs 1 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10]]) :=
      StateRelGen.absPermProjs (Ω_l := Ω_sub) (A := A_sub) hA_sub (List.Perm.swap _ _ _)
        (by decide) (by unfold GState.UniqueAbsAt; decide)
    have hfin : Ω_sub.updateAbsProjs 1 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10]] = idFinalState :=
      rfl
    exact .trans h1 (.trans h2 (stateRel_cast hfin h3))

def idFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen idGenDecl [] id_A_ext id_P_ext id_M_ext id_Ω₀ Ω' Ω₁) :=
  if h : Ω' = id_Ω_exit then some (h ▸ ⟨idFinalState, idFinal⟩) else none

@[simp] theorem idFinalHint_exit :
    idFinalHint id_Ω_exit = some ⟨idFinalState, idFinal⟩ := by
  simp only [idFinalHint, dite_true]

def idGenDeriv : GenDeriv flagshipGProg gMutexGuardExternSigs idGenDecl := by
  refine GenDeriv.mk id_init id_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨idFinalState, rfl, ⟨idFinal⟩⟩

theorem idGen_borrowChecksGen :
    BorrowChecksGen flagshipGProg gMutexGuardExternSigs idGenDecl :=
  ⟨idGenDeriv⟩

/-! ## Section 3: `swap<'0, T>` (`swapGenDeriv`) -/

def swap_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))], []) else ([], [])
def swap_P_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]] else []
def swap_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]] else []

private def swap_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.loanMut 1 (.tvar 0), .loanMut 3 (.tvar 0)], []) else ([], [])
private def swap_P_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjBorrows 3 (.tvar 0) [10]] else []
private def swap_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 1 (.tvar 0) [10], .projLoans 3 (.tvar 0) [10]] else []

private def swap_paramVals : List GVal :=
  [.borrowMut 1 (.symB 1 (.tvar 0)), .borrowMut 3 (.symB 3 (.tvar 0))]

private def swap_abs_in : List GRegionAbs :=
  buildGenAbsList swapGenDecl [0] [1] [2]
    (fun r => ((swap_A_ext r).1 ++ (swap_A_out0 r).1, (swap_A_ext r).2 ++ (swap_A_out0 r).2))
    (fun r => swap_P_ext r ++ swap_P_out0 r)
    (fun r => swap_M_ext r ++ swap_M_out0 r)

def swap_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars (["x", "y"].zip swap_paramVals)).bindBotVars
    swapGenDecl.locals).setIdent (.var swapGenDecl.retVar) (.bot swapGenDecl.retTy)).pushAbsList swap_abs_in

private def swap_init :
    InitSymGen swapGenDecl [0] swap_A_ext swap_P_ext swap_M_ext swap_paramVals swap_Ω₀ := by
  let tp0 : TyParamDecl := { id := 0, implicitRegion := some 10, outlivesRegions := [0] }
  let A_ex : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
  let P_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10]] else []
  let M_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []
  let A_ey : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowMut 2 (.ignored (.tvar 0))] else [], [])
  let P_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 2 (.tvar 0) [10]] else []
  let M_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 2 (.tvar 0) [10]] else []
  have hex : InitExternGen swapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) A_ex P_ex M_ex :=
    InitExternGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ_ext := 0) (σ_ext := 0) (by decide) rfl rfl (by decide) rfl rfl
  have hey : InitExternGen swapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) A_ey P_ey M_ey :=
    InitExternGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ_ext := 2) (σ_ext := 2) (by decide) rfl rfl (by decide) rfl rfl
  let A_ox : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 1 (.tvar 0)] else [], [])
  let P_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10]] else []
  let M_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 1 (.tvar 0) [10]] else []
  let A_oy : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 3 (.tvar 0)] else [], [])
  let P_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 3 (.tvar 0) [10]] else []
  let M_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 3 (.tvar 0) [10]] else []
  have hox : ProjOutputGen swapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 1 (.symB 1 (.tvar 0))) A_ox P_ox M_ox :=
    ProjOutputGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ := 1) (σ := 1) (by decide) rfl rfl (by decide) rfl rfl
  have hoy : ProjOutputGen swapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 3 (.symB 3 (.tvar 0))) A_oy P_oy M_oy :=
    ProjOutputGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ := 3) (σ := 3) (by decide) rfl rfl (by decide) rfl rfl
  refine InitSymGen.mk (pipeIds := [1]) (mainImpIds := [2])
    (A_out := swap_A_out0) (P_out := swap_P_out0) (M_out := swap_M_out0) (A_in := swap_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [swap_A_ext, A_ex, A_ey, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [swap_P_ext, P_ex, P_ey, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [swap_M_ext, M_ex, M_ey, hr])
      (InitExternGenList.cons hex (InitExternGenList.cons hey .nil ?_ ?_) ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
    · intro ℓ h hcon
      have hb := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsLoan, GAbsProj.containsLoan] at hb
      subst hb
      have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
    · intro σ h hcon
      have hb := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsSym, GAbsProj.containsSym] at hb
      subst hb
      have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
  · refine projOutputList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [swap_A_out0, A_ox, A_oy, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [swap_P_out0, P_ox, P_oy, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [swap_M_out0, M_ox, M_oy, hr])
      (ProjOutputGenList.cons hox (ProjOutputGenList.cons hoy .nil ?_) ?_)
    · refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · have hℓ : ℓ = 1 := by
          rcases h with h | h
          · simpa [GVal.containsLoan] using h
          · have hb := gabsMap_containsLoan_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsLoan, GAbsProj.containsLoan] using hb
        subst hℓ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsLoan_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
      · have hσ : σ = 1 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · have hb := gabsMap_containsSym_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsSym, GAbsProj.containsSym] using hb
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [0, 10])
      (fun r hr => by simp at hr; simp [swap_A_ext, swap_P_ext, swap_M_ext, hr.1, hr.2]) h
    simp [swap_A_ext, swap_P_ext, swap_M_ext, GVal.containsLoan, GAbsProj.containsLoan] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [swap_A_out0, swap_P_out0, swap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [swap_A_out0, swap_P_out0, swap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [0, 10])
      (fun r hr => by simp at hr; simp [swap_A_ext, swap_P_ext, swap_M_ext, hr.1, hr.2]) h
    simp [swap_A_ext, swap_P_ext, swap_M_ext, GVal.containsSym, GAbsProj.containsSym] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [swap_A_out0, swap_P_out0, swap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [swap_A_out0, swap_P_out0, swap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide

private def swap_Ω₁ : GState :=
  (swap_Ω₀.updateHole? (.inVar (.var "y") .hole) (.bot (.refMut 0 (.tvar 0)))).getD swap_Ω₀

private def swap_Ω₂ : GState :=
  (swap_Ω₁.updateHole? (.inVar (.var "x") .hole) (.bot (.refMut 0 (.tvar 0)))).getD swap_Ω₁

private def swap_vret : GVal :=
  .pair (.borrowMut 3 (.symB 3 (.tvar 0))) (.borrowMut 1 (.symB 1 (.tvar 0)))

private def swap_Ω₃ : GState :=
  (swap_Ω₂.updateHole? (.inVar (.var "ret") .hole) swap_vret).getD swap_Ω₂

def swap_Ω_exit : GState :=
  swap_Ω₃.setIdent (.unnamed 0) (.bot (.pair (.refMut 0 (.tvar 0)) (.refMut 0 (.tvar 0))))

private def swap_eval : SymEvalStmtGen swapGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
    swap_Ω₀ swapGenDecl.body [(.ret, swap_Ω_exit)] := by
  have hy : EvalOpGen swapGenDecl.tyParams swap_Ω₀ (.move (.var "y" (.refMut 0 (.tvar 0))))
      (.borrowMut 3 (.symB 3 (.tvar 0))) swap_Ω₁ :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hx : EvalOpGen swapGenDecl.tyParams swap_Ω₁ (.move (.var "x" (.refMut 0 (.tvar 0))))
      (.borrowMut 1 (.symB 1 (.tvar 0))) swap_Ω₂ :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hpair : EvalOpGen swapGenDecl.tyParams swap_Ω₀
      (.pair (.move (.var "y" (.refMut 0 (.tvar 0)))) (.move (.var "x" (.refMut 0 (.tvar 0)))))
      swap_vret swap_Ω₂ := by
    refine EvalOpGen.pair hy hx ?_
    intro σ h _; simp only [GVal.containsSym, beq_iff_eq] at h; subst h; rfl
  have hev : SymEvalStmtGen swapGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      swap_Ω₀ (.assign (.var "ret" (.pair (.refMut 0 (.tvar 0)) (.refMut 0 (.tvar 0))))
        (.op (.pair (.move (.var "y" (.refMut 0 (.tvar 0)))) (.move (.var "x" (.refMut 0 (.tvar 0)))))))
      [(.unit, swap_Ω_exit)] := by
    refine SymEvalStmtGen.assign (v := swap_vret) (Ω' := swap_Ω₂) (.op hpair) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide)
  exact SymEvalStmtGen.seq hev (SymEvalContGen.consUnit (SymEvalStmtGen.ret swap_Ω_exit) (.nil .ret))

private def swap_A_out_f : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.loanMut 4 (.tvar 0), .loanMut 5 (.tvar 0)], []) else ([], [])
private def swap_P_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10]] else []
private def swap_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10]] else []
private def swap_v_out_f : GVal :=
  .pair (.borrowMut 4 (.symB 4 (.tvar 0))) (.borrowMut 5 (.symB 5 (.tvar 0)))
private def swap_A_sig_f : List GRegionAbs :=
  buildGenAbsList swapGenDecl [0] [1] [2]
    (fun r => ((swap_A_out_f r).1 ++ (swap_A_ext r).1, (swap_A_out_f r).2 ++ (swap_A_ext r).2))
    (fun r => swap_P_out_f r ++ swap_P_ext r) (fun r => swap_M_out_f r ++ swap_M_ext r)

def swapFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars swapGenDecl.params).bindBotVars
    swapGenDecl.locals).setIdent (.var swapGenDecl.retVar) swap_v_out_f).pushAbsList swap_A_sig_f

def swapFinal :
    FinalSymGen swapGenDecl [0] swap_A_ext swap_P_ext swap_M_ext swap_Ω₀ swap_Ω_exit swapFinalState := by
  let A_o4 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 4 (.tvar 0)] else [], [])
  let P_o4 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 4 (.tvar 0) [10]] else []
  let M_o4 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10]] else []
  let A_o5 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 5 (.tvar 0)] else [], [])
  let P_o5 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 5 (.tvar 0) [10]] else []
  let M_o5 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 5 (.tvar 0) [10]] else []
  have hret_of : ∀ Ω (hf4l : Ω.FreshLoan 4) (hf4s : Ω.FreshSym 4)
      (hf5l : Ω.FreshLoan 5) (hf5s : Ω.FreshSym 5),
      ProjOutputGen swapGenDecl.tyParams Ω swapGenDecl.retTy swap_v_out_f
        swap_A_out_f swap_P_out_f swap_M_out_f := by
    intro Ω hf4l hf4s hf5l hf5s
    have h4 : ProjOutputGen swapGenDecl.tyParams Ω (.refMut 0 (.tvar 0))
        (.borrowMut 4 (.symB 4 (.tvar 0))) A_o4 P_o4 M_o4 :=
      ProjOutputGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := Ω) (ρ := 0)
        (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
        (ℓ := 4) (σ := 4) (by decide) rfl rfl (by decide) hf4s hf4l
    have h5 : ProjOutputGen swapGenDecl.tyParams Ω (.refMut 0 (.tvar 0))
        (.borrowMut 5 (.symB 5 (.tvar 0))) A_o5 P_o5 M_o5 :=
      ProjOutputGen.mutNestedTvar (tps := swapGenDecl.tyParams) (Ω := Ω) (ρ := 0)
        (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
        (ℓ := 5) (σ := 5) (by decide) rfl rfl (by decide) hf5s hf5l
    refine cast ?_ (ProjOutputGen.pair h4 h5 ?_)
    · congr 1 <;> funext r <;> (try (by_cases hr : r = 0 <;> simp [swap_A_out_f, A_o4, A_o5, hr])) <;>
        (by_cases hr : r = 10 <;> simp [swap_P_out_f, P_o4, P_o5, swap_M_out_f, M_o4, M_o5, hr])
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · have hℓ : ℓ = 4 := by
          rcases h with h | h
          · simpa [GVal.containsLoan] using h
          · have hb := gabsMap_containsLoan_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_o4, P_o4, M_o4, hr.1, hr.2]) h
            simpa [A_o4, P_o4, M_o4, GVal.containsLoan, GAbsProj.containsLoan] using hb
        subst hℓ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsLoan_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_o5, P_o5, M_o5, hr.1, hr.2]) hcon
        revert hc; decide
      · have hσ : σ = 4 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · have hb := gabsMap_containsSym_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_o4, P_o4, M_o4, hr.1, hr.2]) h
            simpa [A_o4, P_o4, M_o4, GVal.containsSym, GAbsProj.containsSym] using hb
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_o5, P_o5, M_o5, hr.1, hr.2]) hcon
        revert hc; decide
  refine FinalSymGen.mk (pipeIds := [1]) (mainImpIds := [2])
    (A_out := swap_A_out_f) (P_out := swap_P_out_f) (M_out := swap_M_out_f)
    (impLinks := fun _ => []) (v_out := swap_v_out_f) (A_sig := swap_A_sig_f)
    rfl rfl (by decide) ?_ (hret_of swap_Ω₀ rfl rfl rfl rfl)
    (hret_of swap_Ω_exit rfl rfl rfl rfl) ?_ ?_ rfl rfl ?_
  · intro p hp _
    simp only [swapGenDecl, GFunDecl.implicitRegions, List.filterMap, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp
    refine ⟨swap_Ω₀.abs[1]'(by decide), ?_, rfl, rfl, rfl⟩
    decide
  · intro p hp; simp [GInternalLink.mutBeforeSymProjGen]
  · intro r _; rfl
  · have h1 : StateRelGen swapGenDecl.tyParams swap_Ω_exit (swap_Ω_exit.eraseIdent (.unnamed 0)) :=
      stateRel_clearUnnamedEmpty 0 (.bot (.pair (.refMut 0 (.tvar 0)) (.refMut 0 (.tvar 0)))) rfl rfl
    let Ωa := swap_Ω_exit.eraseIdent (.unnamed 0)
    have h2 : StateRelGen swapGenDecl.tyParams Ωa (Ωa.substLoan 4 3) :=
      StateRelGen.substLoan 4 3 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
    let Ωb := Ωa.substLoan 4 3
    have h3 : StateRelGen swapGenDecl.tyParams Ωb (Ωb.substSymB 4 3) :=
      StateRelGen.substSymBAt
        (.inVar (.var "ret") (.pairL (.borrowMut 4 .hole) (.borrowMut 1 (.symB 1 (.tvar 0)))))
        4 3 (.tvar 0) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    let Ωc := Ωb.substSymB 4 3
    have h4 : StateRelGen swapGenDecl.tyParams Ωc (Ωc.substLoan 5 1) :=
      StateRelGen.substLoan 5 1 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
    let Ωd := Ωc.substLoan 5 1
    have h5 : StateRelGen swapGenDecl.tyParams Ωd (Ωd.substSymB 5 1) :=
      StateRelGen.substSymBAt
        (.inVar (.var "ret") (.pairR (.borrowMut 4 (.symB 4 (.tvar 0))) (.borrowMut 5 .hole)))
        5 1 (.tvar 0) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    let Ωe := Ωd.substSymB 5 1
    let Ae0 : GRegionAbs :=
      { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)),
                 .loanMut 5 (.tvar 0), .loanMut 4 (.tvar 0)],
        edgeOutIds := [1] }
    have hAe0 : Ωe.lookupAbs? 0 = some Ae0 := rfl
    have h6 : StateRelGen swapGenDecl.tyParams Ωe
        (Ωe.updateAbsVals 0 [.loanMut 4 (.tvar 0), .loanMut 5 (.tvar 0),
          .borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))]) :=
      StateRelGen.absPerm (Ω_l := Ωe) (A := Ae0) hAe0 (perm_four_rot _ _ _ _)
        (by unfold GState.UniqueAbsAt; decide)
    let Ωf := Ωe.updateAbsVals 0 [.loanMut 4 (.tvar 0), .loanMut 5 (.tvar 0),
      .borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))]
    let Af1 : GRegionAbs :=
      { absId := 1, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 5 (.tvar 0) [10], .pendingProjBorrows 4 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true }
    have hAf1 : Ωf.lookupAbs? 1 = some Af1 := rfl
    have h7 : StateRelGen swapGenDecl.tyParams Ωf
        (Ωf.updateAbsProjs 1 [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10],
          .pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]]) :=
      StateRelGen.absPermProjs (Ω_l := Ωf) (A := Af1) hAf1 (perm_four_rot _ _ _ _)
        (by decide) (by unfold GState.UniqueAbsAt; decide)
    let Ωg := Ωf.updateAbsProjs 1 [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10],
      .pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]]
    let Ag2 : GRegionAbs :=
      { absId := 2, regions := [10],
        projs := [.projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10],
                  .projLoans 5 (.tvar 0) [10], .projLoans 4 (.tvar 0) [10]],
        waitsOn := [1], isImplicit := true, isPipe := false }
    have hAg2 : Ωg.lookupAbs? 2 = some Ag2 := rfl
    have h8 : StateRelGen swapGenDecl.tyParams Ωg
        (Ωg.updateAbsProjs 2 [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10],
          .projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]]) :=
      StateRelGen.absPermProjs (Ω_l := Ωg) (A := Ag2) hAg2 (perm_four_rot _ _ _ _)
        (by decide) (by unfold GState.UniqueAbsAt; decide)
    have hfin : Ωg.updateAbsProjs 2 [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10],
      .projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]] = swapFinalState := rfl
    exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 (.trans h6 (.trans h7 (stateRel_cast hfin h8)))))))

def swapFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen swapGenDecl [0] swap_A_ext swap_P_ext swap_M_ext swap_Ω₀ Ω' Ω₁) :=
  if h : Ω' = swap_Ω_exit then some (h ▸ ⟨swapFinalState, swapFinal⟩) else none

@[simp] theorem swapFinalHint_exit :
    swapFinalHint swap_Ω_exit = some ⟨swapFinalState, swapFinal⟩ := by
  simp only [swapFinalHint, dite_true]

def swapGenDeriv : GenDeriv flagshipGProg gMutexGuardExternSigs swapGenDecl := by
  refine GenDeriv.mk swap_init swap_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨swapFinalState, rfl, ⟨swapFinal⟩⟩

theorem swapGen_borrowChecksGen :
    BorrowChecksGen flagshipGProg gMutexGuardExternSigs swapGenDecl :=
  ⟨swapGenDeriv⟩

/-! ## Section 4: `f_mut2<'0, '1, T>` (`fMut2GenDeriv`) -/

def fMut2_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r =>
    if r == 0 then ([.borrowMut 0 (.ignored (.tvar 0))], [])
    else if r == 1 then ([.borrowMut 2 (.ignored (.tvar 0))], [])
    else ([], [])
def fMut2_P_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]] else []
def fMut2_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]] else []

private def fMut2_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r =>
    if r == 0 then ([.loanMut 1 (.tvar 0)], [])
    else if r == 1 then ([.loanMut 3 (.tvar 0)], [])
    else ([], [])
private def fMut2_P_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjBorrows 3 (.tvar 0) [10]] else []
private def fMut2_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 1 (.tvar 0) [10], .projLoans 3 (.tvar 0) [10]] else []

private def fMut2_paramVals : List GVal :=
  [.borrowMut 1 (.symB 1 (.tvar 0)), .borrowMut 3 (.symB 3 (.tvar 0))]

private def fMut2_abs_in : List GRegionAbs :=
  buildGenAbsList fMut2GenDecl [0, 1] [2] [3]
    (fun r => ((fMut2_A_ext r).1 ++ (fMut2_A_out0 r).1, (fMut2_A_ext r).2 ++ (fMut2_A_out0 r).2))
    (fun r => fMut2_P_ext r ++ fMut2_P_out0 r)
    (fun r => fMut2_M_ext r ++ fMut2_M_out0 r)

def fMut2_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars (["x", "y"].zip fMut2_paramVals)).bindBotVars
    fMut2GenDecl.locals).setIdent (.var fMut2GenDecl.retVar) (.bot fMut2GenDecl.retTy)).pushAbsList fMut2_abs_in

private def fMut2_init :
    InitSymGen fMut2GenDecl [0, 1] fMut2_A_ext fMut2_P_ext fMut2_M_ext fMut2_paramVals fMut2_Ω₀ := by
  let A_ex : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
  let P_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10]] else []
  let M_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []
  let A_ey : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 1 then [.borrowMut 2 (.ignored (.tvar 0))] else [], [])
  let P_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 2 (.tvar 0) [10]] else []
  let M_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 2 (.tvar 0) [10]] else []
  have hex : InitExternGen fMut2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) A_ex P_ex M_ex :=
    InitExternGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
      (ℓ_ext := 0) (σ_ext := 0) (by decide) rfl rfl (by decide) rfl rfl
  have hey : InitExternGen fMut2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 1 (.tvar 0)) A_ey P_ey M_ey :=
    InitExternGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 1) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
      (ℓ_ext := 2) (σ_ext := 2) (by decide) rfl rfl (by decide) rfl rfl
  let A_ox : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 1 (.tvar 0)] else [], [])
  let P_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10]] else []
  let M_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 1 (.tvar 0) [10]] else []
  let A_oy : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 1 then [.loanMut 3 (.tvar 0)] else [], [])
  let P_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 3 (.tvar 0) [10]] else []
  let M_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 3 (.tvar 0) [10]] else []
  have hox : ProjOutputGen fMut2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 1 (.symB 1 (.tvar 0))) A_ox P_ox M_ox :=
    ProjOutputGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
      (ℓ := 1) (σ := 1) (by decide) rfl rfl (by decide) rfl rfl
  have hoy : ProjOutputGen fMut2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 1 (.tvar 0))
      (.borrowMut 3 (.symB 3 (.tvar 0))) A_oy P_oy M_oy :=
    ProjOutputGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 1) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
      (ℓ := 3) (σ := 3) (by decide) rfl rfl (by decide) rfl rfl
  refine InitSymGen.mk (pipeIds := [2]) (mainImpIds := [3])
    (A_out := fMut2_A_out0) (P_out := fMut2_P_out0) (M_out := fMut2_M_out0) (A_in := fMut2_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast
      (by funext r; by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [fMut2_A_ext, A_ex, A_ey, h0, h1])
      (by funext r; by_cases hr : r = 10 <;> simp [fMut2_P_ext, P_ex, P_ey, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [fMut2_M_ext, M_ex, M_ey, hr])
      (InitExternGenList.cons hex (InitExternGenList.cons hey .nil ?_ ?_) ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
    · intro ℓ h hcon
      have hb := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsLoan, GAbsProj.containsLoan] at hb
      subst hb
      have hc := gabsMap_containsLoan_of_support (R := [1, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
    · intro σ h hcon
      have hb := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsSym, GAbsProj.containsSym] at hb
      subst hb
      have hc := gabsMap_containsSym_of_support (R := [1, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
  · refine projOutputList_cast
      (by funext r; by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [fMut2_A_out0, A_ox, A_oy, h0, h1])
      (by funext r; by_cases hr : r = 10 <;> simp [fMut2_P_out0, P_ox, P_oy, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [fMut2_M_out0, M_ox, M_oy, hr])
      (ProjOutputGenList.cons hox (ProjOutputGenList.cons hoy .nil ?_) ?_)
    · refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · have hℓ : ℓ = 1 := by
          rcases h with h | h
          · simpa [GVal.containsLoan] using h
          · have hb := gabsMap_containsLoan_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsLoan, GAbsProj.containsLoan] using hb
        subst hℓ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsLoan_of_support (R := [1, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
      · have hσ : σ = 1 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · have hb := gabsMap_containsSym_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsSym, GAbsProj.containsSym] using hb
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [1, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [0, 1, 10])
      (fun r hr => by simp at hr; simp [fMut2_A_ext, fMut2_P_ext, fMut2_M_ext, hr.1, hr.2.1, hr.2.2]) h
    simp [fMut2_A_ext, fMut2_P_ext, fMut2_M_ext, GVal.containsLoan, GAbsProj.containsLoan] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩ <;>
    · have hc := gabsMap_containsLoan_of_support (R := [0, 1, 10])
        (fun r hr => by simp at hr; simp [fMut2_A_out0, fMut2_P_out0, fMut2_M_out0, hr.1, hr.2.1, hr.2.2]) hcon
      revert hc; decide
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [0, 1, 10])
      (fun r hr => by simp at hr; simp [fMut2_A_ext, fMut2_P_ext, fMut2_M_ext, hr.1, hr.2.1, hr.2.2]) h
    simp [fMut2_A_ext, fMut2_P_ext, fMut2_M_ext, GVal.containsSym, GAbsProj.containsSym] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsSym_of_support (R := [0, 1, 10])
        (fun r hr => by simp at hr; simp [fMut2_A_out0, fMut2_P_out0, fMut2_M_out0, hr.1, hr.2.1, hr.2.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsSym_of_support (R := [0, 1, 10])
        (fun r hr => by simp at hr; simp [fMut2_A_out0, fMut2_P_out0, fMut2_M_out0, hr.1, hr.2.1, hr.2.2]) hcon
      revert hc; decide

private def fMut2_Ω₁ : GState :=
  (fMut2_Ω₀.updateHole? (.inVar (.var "x") .hole) (.bot (.refMut 0 (.tvar 0)))).getD fMut2_Ω₀

private def fMut2_Ω₂ : GState :=
  (fMut2_Ω₁.updateHole? (.inVar (.var "y") .hole) (.bot (.refMut 1 (.tvar 0)))).getD fMut2_Ω₁

private def fMut2_vret : GVal :=
  .pair (.borrowMut 1 (.symB 1 (.tvar 0))) (.borrowMut 3 (.symB 3 (.tvar 0)))

private def fMut2_Ω₃ : GState :=
  (fMut2_Ω₂.updateHole? (.inVar (.var "ret") .hole) fMut2_vret).getD fMut2_Ω₂

def fMut2_Ω_exit : GState :=
  fMut2_Ω₃.setIdent (.unnamed 0) (.bot (.pair (.refMut 0 (.tvar 0)) (.refMut 1 (.tvar 0))))

private def fMut2_eval : SymEvalStmtGen fMut2GenDecl.tyParams flagshipGProg gMutexGuardExternSigs
    fMut2_Ω₀ fMut2GenDecl.body [(.ret, fMut2_Ω_exit)] := by
  have hx : EvalOpGen fMut2GenDecl.tyParams fMut2_Ω₀ (.move (.var "x" (.refMut 0 (.tvar 0))))
      (.borrowMut 1 (.symB 1 (.tvar 0))) fMut2_Ω₁ :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hy : EvalOpGen fMut2GenDecl.tyParams fMut2_Ω₁ (.move (.var "y" (.refMut 1 (.tvar 0))))
      (.borrowMut 3 (.symB 3 (.tvar 0))) fMut2_Ω₂ :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hpair : EvalOpGen fMut2GenDecl.tyParams fMut2_Ω₀
      (.pair (.move (.var "x" (.refMut 0 (.tvar 0)))) (.move (.var "y" (.refMut 1 (.tvar 0)))))
      fMut2_vret fMut2_Ω₂ := by
    refine EvalOpGen.pair hx hy ?_
    intro σ h _; simp only [GVal.containsSym, beq_iff_eq] at h; subst h; rfl
  have hev : SymEvalStmtGen fMut2GenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      fMut2_Ω₀ (.assign (.var "ret" (.pair (.refMut 0 (.tvar 0)) (.refMut 1 (.tvar 0))))
        (.op (.pair (.move (.var "x" (.refMut 0 (.tvar 0)))) (.move (.var "y" (.refMut 1 (.tvar 0)))))))
      [(.unit, fMut2_Ω_exit)] := by
    refine SymEvalStmtGen.assign (v := fMut2_vret) (Ω' := fMut2_Ω₂) (.op hpair) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide)
  exact SymEvalStmtGen.seq hev (SymEvalContGen.consUnit (SymEvalStmtGen.ret fMut2_Ω_exit) (.nil .ret))

private def fMut2_A_out_f : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r =>
    if r == 0 then ([.loanMut 4 (.tvar 0)], [])
    else if r == 1 then ([.loanMut 5 (.tvar 0)], [])
    else ([], [])
private def fMut2_P_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10]] else []
private def fMut2_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10]] else []
private def fMut2_v_out_f : GVal :=
  .pair (.borrowMut 4 (.symB 4 (.tvar 0))) (.borrowMut 5 (.symB 5 (.tvar 0)))
private def fMut2_A_sig_f : List GRegionAbs :=
  buildGenAbsList fMut2GenDecl [0, 1] [2] [3]
    (fun r => ((fMut2_A_out_f r).1 ++ (fMut2_A_ext r).1, (fMut2_A_out_f r).2 ++ (fMut2_A_ext r).2))
    (fun r => fMut2_P_out_f r ++ fMut2_P_ext r) (fun r => fMut2_M_out_f r ++ fMut2_M_ext r)

def fMut2FinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars fMut2GenDecl.params).bindBotVars
    fMut2GenDecl.locals).setIdent (.var fMut2GenDecl.retVar) fMut2_v_out_f).pushAbsList fMut2_A_sig_f

def fMut2Final :
    FinalSymGen fMut2GenDecl [0, 1] fMut2_A_ext fMut2_P_ext fMut2_M_ext fMut2_Ω₀ fMut2_Ω_exit fMut2FinalState := by
  let A_o4 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 4 (.tvar 0)] else [], [])
  let P_o4 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 4 (.tvar 0) [10]] else []
  let M_o4 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10]] else []
  let A_o5 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 1 then [.loanMut 5 (.tvar 0)] else [], [])
  let P_o5 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 5 (.tvar 0) [10]] else []
  let M_o5 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 5 (.tvar 0) [10]] else []
  have hret_of : ∀ Ω (hf4l : Ω.FreshLoan 4) (hf4s : Ω.FreshSym 4)
      (hf5l : Ω.FreshLoan 5) (hf5s : Ω.FreshSym 5),
      ProjOutputGen fMut2GenDecl.tyParams Ω fMut2GenDecl.retTy fMut2_v_out_f
        fMut2_A_out_f fMut2_P_out_f fMut2_M_out_f := by
    intro Ω hf4l hf4s hf5l hf5s
    have h4 : ProjOutputGen fMut2GenDecl.tyParams Ω (.refMut 0 (.tvar 0))
        (.borrowMut 4 (.symB 4 (.tvar 0))) A_o4 P_o4 M_o4 :=
      ProjOutputGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := Ω) (ρ := 0)
        (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
        (ℓ := 4) (σ := 4) (by decide) rfl rfl (by decide) hf4s hf4l
    have h5 : ProjOutputGen fMut2GenDecl.tyParams Ω (.refMut 1 (.tvar 0))
        (.borrowMut 5 (.symB 5 (.tvar 0))) A_o5 P_o5 M_o5 :=
      ProjOutputGen.mutNestedTvar (tps := fMut2GenDecl.tyParams) (Ω := Ω) (ρ := 1)
        (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] })
        (ℓ := 5) (σ := 5) (by decide) rfl rfl (by decide) hf5s hf5l
    refine cast ?_ (ProjOutputGen.pair h4 h5 ?_)
    · congr 1 <;> funext r <;>
        (try (by_cases h0 : r = 0 <;> by_cases h1 : r = 1 <;> simp [fMut2_A_out_f, A_o4, A_o5, h0, h1])) <;>
        (by_cases hr : r = 10 <;> simp [fMut2_P_out_f, P_o4, P_o5, fMut2_M_out_f, M_o4, M_o5, hr])
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · have hℓ : ℓ = 4 := by
          rcases h with h | h
          · simpa [GVal.containsLoan] using h
          · have hb := gabsMap_containsLoan_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_o4, P_o4, M_o4, hr.1, hr.2]) h
            simpa [A_o4, P_o4, M_o4, GVal.containsLoan, GAbsProj.containsLoan] using hb
        subst hℓ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsLoan_of_support (R := [1, 10])
          (fun r hr => by simp at hr; simp [A_o5, P_o5, M_o5, hr.1, hr.2]) hcon
        revert hc; decide
      · have hσ : σ = 4 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · have hb := gabsMap_containsSym_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_o4, P_o4, M_o4, hr.1, hr.2]) h
            simpa [A_o4, P_o4, M_o4, GVal.containsSym, GAbsProj.containsSym] using hb
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [1, 10])
          (fun r hr => by simp at hr; simp [A_o5, P_o5, M_o5, hr.1, hr.2]) hcon
        revert hc; decide
  refine FinalSymGen.mk (pipeIds := [2]) (mainImpIds := [3])
    (A_out := fMut2_A_out_f) (P_out := fMut2_P_out_f) (M_out := fMut2_M_out_f)
    (impLinks := fun _ => []) (v_out := fMut2_v_out_f) (A_sig := fMut2_A_sig_f)
    rfl rfl (by decide) ?_ (hret_of fMut2_Ω₀ rfl rfl rfl rfl)
    (hret_of fMut2_Ω_exit rfl rfl rfl rfl) ?_ ?_ rfl rfl ?_
  · intro p hp _
    simp only [fMut2GenDecl, GFunDecl.implicitRegions, List.filterMap, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp
    refine ⟨fMut2_Ω₀.abs[2]'(by decide), ?_, rfl, rfl, rfl⟩
    decide
  · intro p hp; simp [GInternalLink.mutBeforeSymProjGen]
  · intro r _; rfl
  · have h1 : StateRelGen fMut2GenDecl.tyParams fMut2_Ω_exit (fMut2_Ω_exit.eraseIdent (.unnamed 0)) :=
      stateRel_clearUnnamedEmpty 0 (.bot (.pair (.refMut 0 (.tvar 0)) (.refMut 1 (.tvar 0)))) rfl rfl
    let Ωa := fMut2_Ω_exit.eraseIdent (.unnamed 0)
    have h2 : StateRelGen fMut2GenDecl.tyParams Ωa (Ωa.substLoan 4 1) :=
      StateRelGen.substLoan 4 1 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
    let Ωb := Ωa.substLoan 4 1
    have h3 : StateRelGen fMut2GenDecl.tyParams Ωb (Ωb.substSymB 4 1) :=
      StateRelGen.substSymBAt
        (.inVar (.var "ret") (.pairL (.borrowMut 4 .hole) (.borrowMut 3 (.symB 3 (.tvar 0)))))
        4 1 (.tvar 0) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    let Ωc := Ωb.substSymB 4 1
    have h4 : StateRelGen fMut2GenDecl.tyParams Ωc (Ωc.substLoan 5 3) :=
      StateRelGen.substLoan 5 3 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
    let Ωd := Ωc.substLoan 5 3
    have h5 : StateRelGen fMut2GenDecl.tyParams Ωd (Ωd.substSymB 5 3) :=
      StateRelGen.substSymBAt
        (.inVar (.var "ret") (.pairR (.borrowMut 4 (.symB 4 (.tvar 0))) (.borrowMut 5 .hole)))
        5 3 (.tvar 0) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    let Ωe := Ωd.substSymB 5 3
    let Ae0 : GRegionAbs :=
      { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .loanMut 4 (.tvar 0)],
        edgeOutIds := [2] }
    have hAe0 : Ωe.lookupAbs? 0 = some Ae0 := rfl
    have h6 : StateRelGen fMut2GenDecl.tyParams Ωe
        (Ωe.updateAbsVals 0 [.loanMut 4 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0))]) :=
      StateRelGen.absPerm (Ω_l := Ωe) (A := Ae0) hAe0 (.swap _ _ _) (by unfold GState.UniqueAbsAt; decide)
    let Ωf := Ωe.updateAbsVals 0 [.loanMut 4 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0))]
    let Af1 : GRegionAbs :=
      { absId := 1, regions := [1],
        vals := [.borrowMut 2 (.ignored (.tvar 0)), .loanMut 5 (.tvar 0)],
        edgeOutIds := [2] }
    have hAf1 : Ωf.lookupAbs? 1 = some Af1 := rfl
    have h7 : StateRelGen fMut2GenDecl.tyParams Ωf
        (Ωf.updateAbsVals 1 [.loanMut 5 (.tvar 0), .borrowMut 2 (.ignored (.tvar 0))]) :=
      StateRelGen.absPerm (Ω_l := Ωf) (A := Af1) hAf1 (.swap _ _ _) (by unfold GState.UniqueAbsAt; decide)
    let Ωg := Ωf.updateAbsVals 1 [.loanMut 5 (.tvar 0), .borrowMut 2 (.ignored (.tvar 0))]
    let Ag2 : GRegionAbs :=
      { absId := 2, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10]],
        waitsOn := [0, 1], edgeOutIds := [3], isImplicit := true, isPipe := true }
    have hAg2 : Ωg.lookupAbs? 2 = some Ag2 := rfl
    have h8 : StateRelGen fMut2GenDecl.tyParams Ωg
        (Ωg.updateAbsProjs 2 [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10],
          .pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]]) :=
      StateRelGen.absPermProjs (Ω_l := Ωg) (A := Ag2) hAg2 (perm_four _ _ _ _)
        (by decide) (by unfold GState.UniqueAbsAt; decide)
    let Ωh := Ωg.updateAbsProjs 2 [.pendingProjBorrows 4 (.tvar 0) [10], .pendingProjBorrows 5 (.tvar 0) [10],
      .pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]]
    let Ah3 : GRegionAbs :=
      { absId := 3, regions := [10],
        projs := [.projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10],
                  .projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10]],
        waitsOn := [2], isImplicit := true, isPipe := false }
    have hAh3 : Ωh.lookupAbs? 3 = some Ah3 := rfl
    have h9 : StateRelGen fMut2GenDecl.tyParams Ωh
        (Ωh.updateAbsProjs 3 [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10],
          .projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]]) :=
      StateRelGen.absPermProjs (Ω_l := Ωh) (A := Ah3) hAh3 (perm_four _ _ _ _)
        (by decide) (by unfold GState.UniqueAbsAt; decide)
    have hfin : Ωh.updateAbsProjs 3 [.projLoans 4 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10],
      .projBorrows 0 (.tvar 0) [10], .projBorrows 2 (.tvar 0) [10]] = fMut2FinalState := rfl
    exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 (.trans h6 (.trans h7 (.trans h8 (stateRel_cast hfin h9))))))))

def fMut2FinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen fMut2GenDecl [0, 1] fMut2_A_ext fMut2_P_ext fMut2_M_ext fMut2_Ω₀ Ω' Ω₁) :=
  if h : Ω' = fMut2_Ω_exit then some (h ▸ ⟨fMut2FinalState, fMut2Final⟩) else none

@[simp] theorem fMut2FinalHint_exit :
    fMut2FinalHint fMut2_Ω_exit = some ⟨fMut2FinalState, fMut2Final⟩ := by
  simp only [fMut2FinalHint, dite_true]

def fMut2GenDeriv : GenDeriv flagshipGProg gMutexGuardExternSigs fMut2GenDecl := by
  refine GenDeriv.mk fMut2_init fMut2_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨fMut2FinalState, rfl, ⟨fMut2Final⟩⟩

theorem fMut2Gen_borrowChecksGen :
    BorrowChecksGen flagshipGProg gMutexGuardExternSigs fMut2GenDecl :=
  ⟨fMut2GenDeriv⟩

/-! ## Section 5: `choose<'0, T>` (`chooseGenDeriv`) -/

def choose_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))], []) else ([], [])
def choose_P_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]] else []
def choose_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10]] else []

private def choose_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.loanMut 1 (.tvar 0), .loanMut 3 (.tvar 0)], []) else ([], [])
private def choose_P_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjBorrows 3 (.tvar 0) [10]] else []
private def choose_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 2 (.tvar 0) [10], .projLoans 4 (.tvar 0) [10]] else []

private def choose_paramVals : List GVal :=
  [.sym 0 .bool, .borrowMut 1 (.symB 2 (.tvar 0)), .borrowMut 3 (.symB 4 (.tvar 0))]

private def choose_abs_in : List GRegionAbs :=
  buildGenAbsList chooseGenDecl [0] [1] [2]
    (fun r => ((choose_A_ext r).1 ++ (choose_A_out0 r).1, (choose_A_ext r).2 ++ (choose_A_out0 r).2))
    (fun r => choose_P_ext r ++ choose_P_out0 r)
    (fun r => choose_M_ext r ++ choose_M_out0 r)

def choose_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars (["b", "x", "y"].zip choose_paramVals)).bindBotVars
    chooseGenDecl.locals).setIdent (.var chooseGenDecl.retVar) (.bot chooseGenDecl.retTy)).pushAbsList choose_abs_in

private def choose_init :
    InitSymGen chooseGenDecl [0] choose_A_ext choose_P_ext choose_M_ext choose_paramVals choose_Ω₀ := by
  let A_eb : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
  let P_eb : LLBC.RegionVar → List GAbsProj := fun _ => []
  let M_eb : LLBC.RegionVar → List GAbsProj := fun _ => []
  let A_ex : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
  let P_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 0 (.tvar 0) [10]] else []
  let M_ex : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 1 (.tvar 0) [10]] else []
  let A_ey : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowMut 2 (.ignored (.tvar 0))] else [], [])
  let P_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjLoans 2 (.tvar 0) [10]] else []
  let M_ey : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 3 (.tvar 0) [10]] else []
  have heb : InitExternGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) .bool A_eb P_eb M_eb :=
    InitExternGen.symbolic rfl
  have hex : InitExternGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) A_ex P_ex M_ex :=
    InitExternGen.mutNestedTvar (tps := chooseGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ_ext := 0) (σ_ext := 1) (by decide) rfl rfl (by decide) rfl rfl
  have hey : InitExternGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) A_ey P_ey M_ey :=
    InitExternGen.mutNestedTvar (tps := chooseGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ_ext := 2) (σ_ext := 3) (by decide) rfl rfl (by decide) rfl rfl
  let A_ob : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
  let P_ob : LLBC.RegionVar → List GAbsProj := fun _ => []
  let M_ob : LLBC.RegionVar → List GAbsProj := fun _ => []
  let A_ox : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 1 (.tvar 0)] else [], [])
  let P_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 1 (.tvar 0) [10]] else []
  let M_ox : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 2 (.tvar 0) [10]] else []
  let A_oy : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 3 (.tvar 0)] else [], [])
  let P_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.pendingProjBorrows 3 (.tvar 0) [10]] else []
  let M_oy : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10]] else []
  have hob : ProjOutputGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) .bool (.sym 0 .bool) A_ob P_ob M_ob :=
    ProjOutputGen.symbolic rfl rfl
  have hox : ProjOutputGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 1 (.symB 2 (.tvar 0))) A_ox P_ox M_ox :=
    ProjOutputGen.mutNestedTvar (tps := chooseGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ := 1) (σ := 2) (by decide) rfl rfl (by decide) rfl rfl
  have hoy : ProjOutputGen chooseGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 3 (.symB 4 (.tvar 0))) A_oy P_oy M_oy :=
    ProjOutputGen.mutNestedTvar (tps := chooseGenDecl.tyParams) (Ω := GState.mk [] [] 0 0 0)
      (ρ := 0) (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ := 3) (σ := 4) (by decide) rfl rfl (by decide) rfl rfl
  refine InitSymGen.mk (pipeIds := [1]) (mainImpIds := [2])
    (A_out := choose_A_out0) (P_out := choose_P_out0) (M_out := choose_M_out0) (A_in := choose_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [choose_A_ext, A_eb, A_ex, A_ey, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [choose_P_ext, P_eb, P_ex, P_ey, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [choose_M_ext, M_eb, M_ex, M_ey, hr])
      (InitExternGenList.cons heb (InitExternGenList.cons hex (InitExternGenList.cons hey .nil ?_ ?_) ?_ ?_) ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
    · intro ℓ h hcon
      have hb := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsLoan, GAbsProj.containsLoan] at hb
      subst hb
      have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
    · intro σ h hcon
      have hb := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ex, P_ex, M_ex, hr.1, hr.2]) h
      simp [A_ex, P_ex, M_ex, GVal.containsSym, GAbsProj.containsSym] at hb
      subst hb
      have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [A_ey, P_ey, M_ey, hr.1, hr.2]) hcon
      revert hc; decide
    · intro ℓ h; exact absurd h (not_containsLoan_empty ℓ)
    · intro σ h; exact absurd h (not_containsSym_empty σ)
  · refine projOutputList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [choose_A_out0, A_ob, A_ox, A_oy, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [choose_P_out0, P_ob, P_ox, P_oy, hr])
      (by funext r; by_cases hr : r = 10 <;> simp [choose_M_out0, M_ob, M_ox, M_oy, hr])
      (ProjOutputGenList.cons hob (ProjOutputGenList.cons hox (ProjOutputGenList.cons hoy .nil ?_) ?_) ?_)
    · refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · have hℓ : ℓ = 1 := by
          rcases h with h | h
          · simpa [GVal.containsLoan] using h
          · have hb := gabsMap_containsLoan_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsLoan, GAbsProj.containsLoan] using hb
        subst hℓ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsLoan_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
      · have hσ : σ = 2 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · have hb := gabsMap_containsSym_of_support (R := [0, 10])
              (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, hr.1, hr.2]) h
            simpa [A_ox, P_ox, M_ox, GVal.containsSym, GAbsProj.containsSym] using hb
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
    · refine ⟨fun ℓ h => ?_, fun σ h => ?_⟩
      · rcases h with h | h
        · simp [GVal.containsLoan] at h
        · exact absurd h (not_containsLoan_empty ℓ)
      · have hσ : σ = 0 := by
          rcases h with h | h
          · simpa [GVal.containsSym] using h
          · exact absurd h (not_containsSym_empty σ)
        subst hσ
        refine ⟨rfl, fun hcon => ?_⟩
        have hc := gabsMap_containsSym_of_support (R := [0, 10])
          (fun r hr => by simp at hr; simp [A_ox, P_ox, M_ox, A_oy, P_oy, M_oy, hr.1, hr.2]) hcon
        revert hc; decide
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [0, 10])
      (fun r hr => by simp at hr; simp [choose_A_ext, choose_P_ext, choose_M_ext, hr.1, hr.2]) h
    simp [choose_A_ext, choose_P_ext, choose_M_ext, GVal.containsLoan, GAbsProj.containsLoan] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [choose_A_out0, choose_P_out0, choose_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsLoan_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [choose_A_out0, choose_P_out0, choose_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [0, 10])
      (fun r hr => by simp at hr; simp [choose_A_ext, choose_P_ext, choose_M_ext, hr.1, hr.2]) h
    simp [choose_A_ext, choose_P_ext, choose_M_ext, GVal.containsSym, GAbsProj.containsSym] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [choose_A_out0, choose_P_out0, choose_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsSym_of_support (R := [0, 10])
        (fun r hr => by simp at hr; simp [choose_A_out0, choose_P_out0, choose_M_out0, hr.1, hr.2]) hcon
      revert hc; decide

private def choose_Ω_t₀ : GState := choose_Ω₀.substSym 5 (.lit (.bool true))
private def choose_Ω_f₀ : GState := choose_Ω₀.substSym 5 (.lit (.bool false))

private def choose_Ω_t₁ : GState :=
  (choose_Ω_t₀.updateHole? (.inVar (.var "x") .hole) (.bot (.refMut 0 (.tvar 0)))).getD choose_Ω_t₀
private def choose_Ω_t₂ : GState :=
  (choose_Ω_t₁.updateHole? (.inVar (.var "ret") .hole) (.borrowMut 1 (.symB 2 (.tvar 0)))).getD choose_Ω_t₁
def choose_Ω_exit₁ : GState :=
  choose_Ω_t₂.setIdent (.unnamed 0) (.bot (.refMut 0 (.tvar 0)))

private def choose_Ω_f₁ : GState :=
  (choose_Ω_f₀.updateHole? (.inVar (.var "y") .hole) (.bot (.refMut 0 (.tvar 0)))).getD choose_Ω_f₀
private def choose_Ω_f₂ : GState :=
  (choose_Ω_f₁.updateHole? (.inVar (.var "ret") .hole) (.borrowMut 3 (.symB 4 (.tvar 0)))).getD choose_Ω_f₁
def choose_Ω_exit₂ : GState :=
  choose_Ω_f₂.setIdent (.unnamed 0) (.bot (.refMut 0 (.tvar 0)))

def choose_Ω_j : GState :=
  let abs_j : List GRegionAbs :=
    [ { absId := 0, regions := [0],
        vals := [.loanMut 1 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))],
        edgeOutIds := [1] },
      { absId := 1, regions := [10],
        projs := [.pendingProjBorrows 1 (.tvar 0) [10],
                  .pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .projBorrows 7 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true },
      { absId := 2, regions := [10],
        projs := [.projLoans 2 (.tvar 0) [10],
                  .projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10],
                  .projLoans 7 (.tvar 0) [10]],
        waitsOn := [1], isImplicit := true, isPipe := false } ]
  ((((GState.mk [] [] 0 0 0).bindBotVars chooseGenDecl.params).bindBotVars
    chooseGenDecl.locals).setIdent (.var chooseGenDecl.retVar) (.borrowMut 1 (.symB 2 (.tvar 0)))).pushAbsList abs_j

def choose_Ω_t_sub : GState := choose_Ω_exit₁.substSymB 7 4

private def choose_t_tgt : GSplitPendingTarget :=
  { pipeId := 1, R_reg := [10],
    pre_p := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
              .pendingProjBorrows 1 (.tvar 0) [10]],
    suf_p := [] }

private def choose_Ω_t₁' : GState :=
  (choose_Ω_t_sub.updateHole? (.inVar (.var "y") .hole) (.bot (.refMut 0 (.tvar 0)))).getD choose_Ω_t_sub
private def choose_Ω_t₂' : GState :=
  (choose_Ω_t₁'.updateHole? (.inAbs 0 3 .hole) (.ignored (.tvar 0))).getD choose_Ω_t₁'
private def choose_t_pre : List GVal :=
  [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)), .loanMut 1 (.tvar 0)]
def choose_Ω_t_split : GState :=
  (updateGAbsListMulti chooseGenDecl.tyParams choose_Ω_t₂' [choose_t_tgt] (.symB 7 (.tvar 0)) (.tvar 0)).updateAbsVals 0 choose_t_pre

private def choose_Ω_d1 : GState :=
  let abs_d : List GRegionAbs :=
    [ { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)), .loanMut 1 (.tvar 0)],
        edgeOutIds := [1] },
      { absId := 1, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 1 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true },
      { absId := 2, regions := [10],
        projs := [.projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10],
                  .projLoans 2 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]],
        waitsOn := [1], isImplicit := true, isPipe := false } ]
  ((((GState.mk [] [] 0 0 0).bindBotVars chooseGenDecl.params).bindBotVars
    chooseGenDecl.locals).setIdent (.var chooseGenDecl.retVar) (.borrowMut 1 (.symB 2 (.tvar 0)))).pushAbsList abs_d

private def choose_branch1_step1 : StateRelGen chooseGenDecl.tyParams choose_Ω_t_split choose_Ω_d1 := by
  have h1 : StateRelGen chooseGenDecl.tyParams choose_Ω_t_split (choose_Ω_t_split.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  let Ωa := choose_Ω_t_split.eraseIdent (.unnamed 0)
  have h2a : StateRelGen chooseGenDecl.tyParams Ωa
      (((Ωa.updateHole? (.inVar (.var "b") .hole) (.bot .bool)).getD Ωa).setIdent (.unnamed 0) (.sym 0 .bool)) :=
    StateRelGen.moveValue (h := .inVar (.var "b") .hole) (v := .sym 0 .bool) (u := 0) (τ := .bool)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl (by decide)
  let Ωb0 := ((Ωa.updateHole? (.inVar (.var "b") .hole) (.bot .bool)).getD Ωa).setIdent (.unnamed 0) (.sym 0 .bool)
  have h2b : StateRelGen chooseGenDecl.tyParams Ωb0 (Ωb0.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.sym 0 .bool) rfl rfl
  have heq : Ωb0.eraseIdent (.unnamed 0) = choose_Ω_d1 := by decide
  exact .trans h1 (.trans h2a (stateRel_cast heq h2b))

private def choose_branch1_step3 : StateRelGen chooseGenDecl.tyParams choose_Ω_d1 choose_Ω_j := by
  let Ae0 : GRegionAbs :=
    { absId := 0, regions := [0],
      vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)), .loanMut 1 (.tvar 0)],
      edgeOutIds := [1] }
  have h6 : StateRelGen chooseGenDecl.tyParams choose_Ω_d1
      (choose_Ω_d1.updateAbsVals 0 [.loanMut 1 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0)),
        .borrowMut 2 (.ignored (.tvar 0))]) :=
    StateRelGen.absPerm (Ω_l := choose_Ω_d1) (A := Ae0) rfl (by decide) (by unfold GState.UniqueAbsAt; decide)
  let Ωf := choose_Ω_d1.updateAbsVals 0 [.loanMut 1 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0)),
    .borrowMut 2 (.ignored (.tvar 0))]
  let Af1 : GRegionAbs :=
    { absId := 1, regions := [10],
      projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                .pendingProjBorrows 1 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]],
      waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true }
  have h7 : StateRelGen chooseGenDecl.tyParams Ωf
      (Ωf.updateAbsProjs 1 [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjLoans 0 (.tvar 0) [10],
        .pendingProjLoans 2 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]]) :=
    StateRelGen.absPermProjs (Ω_l := Ωf) (A := Af1) rfl (by decide) (by decide)
      (by unfold GState.UniqueAbsAt; decide)
  let Ωg := Ωf.updateAbsProjs 1 [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjLoans 0 (.tvar 0) [10],
    .pendingProjLoans 2 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]]
  let Ag2 : GRegionAbs :=
    { absId := 2, regions := [10],
      projs := [.projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10],
                .projLoans 2 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]],
      waitsOn := [1], isImplicit := true, isPipe := false }
  have h8 : StateRelGen chooseGenDecl.tyParams Ωg
      (Ωg.updateAbsProjs 2 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10],
        .projBorrows 3 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]]) :=
    StateRelGen.absPermProjs (Ω_l := Ωg) (A := Ag2) rfl (by decide) (by decide)
      (by unfold GState.UniqueAbsAt; decide)
  have hfin : Ωg.updateAbsProjs 2 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10],
    .projBorrows 3 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]] = choose_Ω_j := by decide
  exact .trans h6 (.trans h7 (stateRel_cast hfin h8))

def choose_branch1_to_j : StateRelGen chooseGenDecl.tyParams choose_Ω_t_split choose_Ω_j :=
  .trans choose_branch1_step1 choose_branch1_step3

def choose_Ω_f_sub : GState := choose_Ω_exit₂.substSymB 7 2

private def choose_f_tgt : GSplitPendingTarget :=
  { pipeId := 1, R_reg := [10],
    pre_p := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10]],
    suf_p := [.pendingProjBorrows 3 (.tvar 0) [10]] }

private def choose_Ω_f₁' : GState :=
  (choose_Ω_f_sub.updateHole? (.inVar (.var "x") .hole) (.bot (.refMut 0 (.tvar 0)))).getD choose_Ω_f_sub
private def choose_Ω_f₂' : GState :=
  (choose_Ω_f₁'.updateHole? (.inAbs 0 2 .hole) (.ignored (.tvar 0))).getD choose_Ω_f₁'
private def choose_f_pre : List GVal :=
  [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0))]
private def choose_f_suf : List GVal := [.loanMut 3 (.tvar 0)]
def choose_Ω_f_split : GState :=
  (updateGAbsListMulti chooseGenDecl.tyParams choose_Ω_f₂' [choose_f_tgt] (.symB 7 (.tvar 0)) (.tvar 0)).updateAbsVals 0 (choose_f_pre ++ choose_f_suf)

private def choose_Ω_e2 : GState :=
  let abs_e : List GRegionAbs :=
    [ { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)), .loanMut 3 (.tvar 0)],
        edgeOutIds := [1] },
      { absId := 1, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 3 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true },
      { absId := 2, regions := [10],
        projs := [.projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10],
                  .projLoans 7 (.tvar 0) [10], .projLoans 4 (.tvar 0) [10]],
        waitsOn := [1], isImplicit := true, isPipe := false } ]
  ((((GState.mk [] [] 0 0 0).bindBotVars chooseGenDecl.params).bindBotVars
    chooseGenDecl.locals).setIdent (.var chooseGenDecl.retVar) (.borrowMut 3 (.symB 4 (.tvar 0)))).pushAbsList abs_e

private def choose_branch2_step1 : StateRelGen chooseGenDecl.tyParams choose_Ω_f_split choose_Ω_e2 := by
  have h1 : StateRelGen chooseGenDecl.tyParams choose_Ω_f_split (choose_Ω_f_split.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  let Ωa := choose_Ω_f_split.eraseIdent (.unnamed 0)
  have h2a : StateRelGen chooseGenDecl.tyParams Ωa
      (((Ωa.updateHole? (.inVar (.var "b") .hole) (.bot .bool)).getD Ωa).setIdent (.unnamed 0) (.sym 0 .bool)) :=
    StateRelGen.moveValue (h := .inVar (.var "b") .hole) (v := .sym 0 .bool) (u := 0) (τ := .bool)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl (by decide)
  let Ωb0 := ((Ωa.updateHole? (.inVar (.var "b") .hole) (.bot .bool)).getD Ωa).setIdent (.unnamed 0) (.sym 0 .bool)
  have h2b : StateRelGen chooseGenDecl.tyParams Ωb0 (Ωb0.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.sym 0 .bool) rfl rfl
  have heq : Ωb0.eraseIdent (.unnamed 0) = choose_Ω_e2 := by decide
  exact .trans h1 (.trans h2a (stateRel_cast heq h2b))

private def choose_branch2_step3 : StateRelGen chooseGenDecl.tyParams choose_Ω_e2 choose_Ω_j := by
  have h6 : StateRelGen chooseGenDecl.tyParams choose_Ω_e2 (choose_Ω_e2.substLoan 1 3) :=
    StateRelGen.substLoan 1 3 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
  let Ωf := choose_Ω_e2.substLoan 1 3
  have h7 : StateRelGen chooseGenDecl.tyParams Ωf (Ωf.substSymB 2 4) :=
    StateRelGen.substSymBAt (.inVar (.var "ret") (.borrowMut 1 .hole)) 2 4 (.tvar 0)
      rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
  let Ωg := Ωf.substSymB 2 4
  let Ag0 : GRegionAbs :=
    { absId := 0, regions := [0],
      vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)), .loanMut 1 (.tvar 0)],
      edgeOutIds := [1] }
  have h8 : StateRelGen chooseGenDecl.tyParams Ωg
      (Ωg.updateAbsVals 0 [.loanMut 1 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0)),
        .borrowMut 2 (.ignored (.tvar 0))]) :=
    StateRelGen.absPerm (Ω_l := Ωg) (A := Ag0) rfl (by decide) (by unfold GState.UniqueAbsAt; decide)
  let Ωh := Ωg.updateAbsVals 0 [.loanMut 1 (.tvar 0), .borrowMut 0 (.ignored (.tvar 0)),
    .borrowMut 2 (.ignored (.tvar 0))]
  let Ah1 : GRegionAbs :=
    { absId := 1, regions := [10],
      projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                .pendingProjBorrows 1 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]],
      waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true }
  have h9 : StateRelGen chooseGenDecl.tyParams Ωh
      (Ωh.updateAbsProjs 1 [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjLoans 0 (.tvar 0) [10],
        .pendingProjLoans 2 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]]) :=
    StateRelGen.absPermProjs (Ω_l := Ωh) (A := Ah1) rfl (by decide) (by decide)
      (by unfold GState.UniqueAbsAt; decide)
  let Ωi := Ωh.updateAbsProjs 1 [.pendingProjBorrows 1 (.tvar 0) [10], .pendingProjLoans 0 (.tvar 0) [10],
    .pendingProjLoans 2 (.tvar 0) [10], .projBorrows 7 (.tvar 0) [10]]
  let Ai2 : GRegionAbs :=
    { absId := 2, regions := [10],
      projs := [.projBorrows 1 (.tvar 0) [10], .projBorrows 3 (.tvar 0) [10],
                .projLoans 7 (.tvar 0) [10], .projLoans 2 (.tvar 0) [10]],
      waitsOn := [1], isImplicit := true, isPipe := false }
  have h10 : StateRelGen chooseGenDecl.tyParams Ωi
      (Ωi.updateAbsProjs 2 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10],
        .projBorrows 3 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]]) :=
    StateRelGen.absPermProjs (Ω_l := Ωi) (A := Ai2) rfl (by decide) (by decide)
      (by unfold GState.UniqueAbsAt; decide)
  have hfin : Ωi.updateAbsProjs 2 [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10],
    .projBorrows 3 (.tvar 0) [10], .projLoans 7 (.tvar 0) [10]] = choose_Ω_j := by decide
  exact .trans h6 (.trans h7 (.trans h8 (.trans h9 (stateRel_cast hfin h10))))

def choose_branch2_to_j : StateRelGen chooseGenDecl.tyParams choose_Ω_f_split choose_Ω_j :=
  .trans choose_branch2_step1 choose_branch2_step3

def choose_t_sub_rel : StateRelGen chooseGenDecl.tyParams choose_Ω_exit₁ choose_Ω_t_sub :=
  StateRelGen.substSymBAt (.inVar (.var "y") (.borrowMut 3 .hole)) 7 4 (.tvar 0)
    rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl

def choose_f_sub_rel : StateRelGen chooseGenDecl.tyParams choose_Ω_exit₂ choose_Ω_f_sub :=
  StateRelGen.substSymBAt (.inVar (.var "x") (.borrowMut 1 .hole)) 7 2 (.tvar 0)
    rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl

def chooseRelHint (Ω₀ Ω₁ : GState) : Option (StateRelGen chooseGenDecl.tyParams Ω₀ Ω₁) :=
  if h₀ : Ω₀ = choose_Ω_t_split then
    if h₁ : Ω₁ = choose_Ω_j then some (h₀ ▸ h₁ ▸ choose_branch1_to_j) else none
  else if h₀ : Ω₀ = choose_Ω_f_split then
    if h₁ : Ω₁ = choose_Ω_j then some (h₀ ▸ h₁ ▸ choose_branch2_to_j) else none
  else if h₀ : Ω₀ = choose_Ω_exit₁ then
    if h₁ : Ω₁ = choose_Ω_t_sub then some (h₀ ▸ h₁ ▸ choose_t_sub_rel) else none
  else if h₀ : Ω₀ = choose_Ω_exit₂ then
    if h₁ : Ω₁ = choose_Ω_f_sub then some (h₀ ▸ h₁ ▸ choose_f_sub_rel) else none
  else none

@[simp] theorem chooseRelHint_t :
    chooseRelHint choose_Ω_t_split choose_Ω_j = some choose_branch1_to_j := by
  simp only [chooseRelHint, dite_true]

@[simp] theorem chooseRelHint_f :
    chooseRelHint choose_Ω_f_split choose_Ω_j = some choose_branch2_to_j := by
  have h1 : choose_Ω_f_split ≠ choose_Ω_t_split := by decide
  simp only [chooseRelHint, h1, dite_false, dite_true]

@[simp] theorem chooseRelHint_t_sub :
    chooseRelHint choose_Ω_exit₁ choose_Ω_t_sub = some choose_t_sub_rel := by
  have h1 : choose_Ω_exit₁ ≠ choose_Ω_t_split := by decide
  have h2 : choose_Ω_exit₁ ≠ choose_Ω_f_split := by decide
  simp only [chooseRelHint, h1, h2, dite_false, dite_true]

@[simp] theorem chooseRelHint_f_sub :
    chooseRelHint choose_Ω_exit₂ choose_Ω_f_sub = some choose_f_sub_rel := by
  have h1 : choose_Ω_exit₂ ≠ choose_Ω_t_split := by decide
  have h2 : choose_Ω_exit₂ ≠ choose_Ω_f_split := by decide
  have h3 : choose_Ω_exit₂ ≠ choose_Ω_exit₁ := by decide
  simp only [chooseRelHint, h1, h2, h3, dite_false, dite_true]

private def choose_join :
    JoinStateGen chooseGenDecl.tyParams (.ret, choose_Ω_t_split) (.ret, choose_Ω_f_split) (.ret, choose_Ω_j) :=
  JoinStateGen.mk choose_branch1_to_j choose_branch2_to_j

private def choose_eval : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
    choose_Ω₀ chooseGenDecl.body [(.ret, choose_Ω_j)] := by
  have hcond : EvalOpGen chooseGenDecl.tyParams choose_Ω₀ (.copy (.var "b" .bool))
      (.sym 5 .bool) choose_Ω₀ :=
    EvalOpGen.copy (ReadPlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl
      (sizeEqBool_of_eqUpToRegions (by decide))) (CopyValGen.sym rfl rfl)
  have ht0 : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_t₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "x" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_exit₁)] := by
    refine SymEvalStmtGen.assign (v := .borrowMut 1 (.symB 2 (.tvar 0))) (Ω' := choose_Ω_t₁) ?_ ?_ (by decide)
    · exact EvalRvalGen.op (EvalOpGen.move rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide))
        (by decide) rfl (by decide) (sizeEqBool_of_eqUpToRegions (by decide)))
    · exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide))
        (by decide) rfl (by decide)
        (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
        (by decide) (by decide)
  have ht_sub : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_t₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "x" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_t_sub)] := by
    refine SymEvalStmtGen.join ht0 ?_ ?_
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨(.unit, choose_Ω_t_sub), List.mem_singleton.mpr rfl, rfl, ⟨choose_t_sub_rel⟩⟩
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact ⟨(.unit, choose_Ω_exit₁), List.mem_singleton.mpr rfl, rfl, ⟨choose_t_sub_rel⟩⟩
  have ht : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_t₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "x" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_t_split)] := by
    let A_t0 : GRegionAbs :=
      { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)),
                 .loanMut 1 (.tvar 0), .loanMut 3 (.tvar 0)],
        edgeOutIds := [1] }
    let A_tp1 : GRegionAbs :=
      { absId := 1, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 1 (.tvar 0) [10], .pendingProjBorrows 3 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true }
    refine SymEvalStmtGen.postSplitPendingAndClear ht_sub
      (Ω₁ := choose_Ω_t₁') (Ω₂ := choose_Ω_t₂') (aid := 0) (A := A_t0)
      (pre := choose_t_pre) (suf := []) (h_borrow := .inVar (.var "y") .hole)
      (ℓ := 3) (τ_in := .tvar 0) (v_gb := .symB 7 (.tvar 0)) (targets := [choose_t_tgt])
      (by simp) (by simp) (by simp) (by decide) rfl rfl (by unfold GState.UniqueAbsAt; decide)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) rfl rfl rfl ?_
      (otherPend_of_bool (by decide) (by decide)) ?_
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨A_tp1, rfl, by unfold GState.UniqueAbsAt; decide, rfl, rfl⟩
    · refine Or.inr ⟨rfl, fun t ht => ?_⟩
      simp only [List.mem_singleton] at ht; subst ht
      refine ⟨A_tp1, rfl, rfl, fun r hr => ?_⟩
      simp only [choose_t_tgt, List.mem_singleton] at hr; subst hr
      exact ⟨by simp [A_tp1], { id := 0, implicitRegion := some 10, outlivesRegions := [0] }, by decide, rfl, rfl, rfl⟩
  have hf0 : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_f₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "y" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_exit₂)] := by
    refine SymEvalStmtGen.assign (v := .borrowMut 3 (.symB 4 (.tvar 0))) (Ω' := choose_Ω_f₁) ?_ ?_ (by decide)
    · exact EvalRvalGen.op (EvalOpGen.move rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide))
        (by decide) rfl (by decide) (sizeEqBool_of_eqUpToRegions (by decide)))
    · exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide))
        (by decide) rfl (by decide)
        (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
        (by decide) (by decide)
  have hf_sub : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_f₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "y" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_f_sub)] := by
    refine SymEvalStmtGen.join hf0 ?_ ?_
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨(.unit, choose_Ω_f_sub), List.mem_singleton.mpr rfl, rfl, ⟨choose_f_sub_rel⟩⟩
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact ⟨(.unit, choose_Ω_exit₂), List.mem_singleton.mpr rfl, rfl, ⟨choose_f_sub_rel⟩⟩
  have hf : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω_f₀ (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "y" (.refMut 0 (.tvar 0))))))
      [(.unit, choose_Ω_f_split)] := by
    let A_f0 : GRegionAbs :=
      { absId := 0, regions := [0],
        vals := [.borrowMut 0 (.ignored (.tvar 0)), .borrowMut 2 (.ignored (.tvar 0)),
                 .loanMut 1 (.tvar 0), .loanMut 3 (.tvar 0)],
        edgeOutIds := [1] }
    let A_fp1 : GRegionAbs :=
      { absId := 1, regions := [10],
        projs := [.pendingProjLoans 0 (.tvar 0) [10], .pendingProjLoans 2 (.tvar 0) [10],
                  .pendingProjBorrows 1 (.tvar 0) [10], .pendingProjBorrows 3 (.tvar 0) [10]],
        waitsOn := [0], edgeOutIds := [2], isImplicit := true, isPipe := true }
    refine SymEvalStmtGen.postSplitPendingAndClear hf_sub
      (Ω₁ := choose_Ω_f₁') (Ω₂ := choose_Ω_f₂') (aid := 0) (A := A_f0)
      (pre := choose_f_pre) (suf := choose_f_suf) (h_borrow := .inVar (.var "x") .hole)
      (ℓ := 1) (τ_in := .tvar 0) (v_gb := .symB 7 (.tvar 0)) (targets := [choose_f_tgt])
      (by simp) (by simp) (by simp) (by decide) rfl rfl (by unfold GState.UniqueAbsAt; decide)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) rfl rfl rfl ?_
      (otherPend_of_bool (by decide) (by decide)) ?_
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨A_fp1, rfl, by unfold GState.UniqueAbsAt; decide, rfl, rfl⟩
    · refine Or.inr ⟨rfl, fun t ht => ?_⟩
      simp only [List.mem_singleton] at ht; subst ht
      refine ⟨A_fp1, rfl, rfl, fun r hr => ?_⟩
      simp only [choose_f_tgt, List.mem_singleton] at hr; subst hr
      exact ⟨by simp [A_fp1], { id := 0, implicitRegion := some 10, outlivesRegions := [0] }, by decide, rfl, rfl, rfl⟩
  have hite : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω₀
      (.ite (.copy (.var "b" .bool))
        (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "x" (.refMut 0 (.tvar 0))))))
        (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "y" (.refMut 0 (.tvar 0)))))))
      [(.unit, choose_Ω_t_split), (.unit, choose_Ω_f_split)] :=
    SymEvalStmtGen.ifSymbolic hcond rfl ht hf
  have hseq : SymEvalStmtGen chooseGenDecl.tyParams flagshipGProg gMutexGuardExternSigs
      choose_Ω₀ chooseGenDecl.body [(.ret, choose_Ω_t_split), (.ret, choose_Ω_f_split)] :=
    SymEvalStmtGen.seq hite
      (SymEvalContGen.consUnit (SymEvalStmtGen.ret choose_Ω_t_split)
        (SymEvalContGen.consUnit (SymEvalStmtGen.ret choose_Ω_f_split) (.nil .ret)))
  cases choose_join with
  | mk hj₀ hj₁ =>
    refine SymEvalStmtGen.join hseq ?_ ?_
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨(.ret, choose_Ω_j), by simp, rfl, ⟨hj₀⟩⟩
      · exact ⟨(.ret, choose_Ω_j), by simp, rfl, ⟨hj₁⟩⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨(.ret, choose_Ω_t_split), by simp, rfl, ⟨hj₀⟩⟩

private def choose_A_out_f : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 0 then [.loanMut 4 (.tvar 0)] else [], [])
private def choose_P_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.pendingProjBorrows 4 (.tvar 0) [10]] else []
private def choose_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 6 (.tvar 0) [10]] else []
private def choose_impLinks_f : LLBC.RegionVar → List GInternalLink :=
  fun r => if r == 10 then [.symProj 7 (.tvar 0)] else []
private def choose_v_out_f : GVal := .borrowMut 4 (.symB 6 (.tvar 0))
private def choose_A_sig_f : List GRegionAbs :=
  buildGenAbsList chooseGenDecl [0] [1] [2]
    (fun r => ((choose_A_out_f r).1 ++ (choose_A_ext r).1, (choose_A_out_f r).2 ++ (choose_A_ext r).2))
    (fun r => choose_P_out_f r ++ choose_P_ext r) (fun r => choose_M_out_f r ++ choose_M_ext r)
    (fun _ => []) choose_impLinks_f

def chooseFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars chooseGenDecl.params).bindBotVars
    chooseGenDecl.locals).setIdent (.var chooseGenDecl.retVar) choose_v_out_f).pushAbsList choose_A_sig_f

def chooseFinal :
    FinalSymGen chooseGenDecl [0] choose_A_ext choose_P_ext choose_M_ext choose_Ω₀ choose_Ω_j chooseFinalState := by
  have hret_of : ∀ Ω (hf4l : Ω.FreshLoan 4) (hf6s : Ω.FreshSym 6),
      ProjOutputGen chooseGenDecl.tyParams Ω chooseGenDecl.retTy choose_v_out_f
        choose_A_out_f choose_P_out_f choose_M_out_f :=
    fun Ω hf4l hf6s => ProjOutputGen.mutNestedTvar (tps := chooseGenDecl.tyParams) (Ω := Ω) (ρ := 0)
      (tp := { id := 0, implicitRegion := some 10, outlivesRegions := [0] })
      (ℓ := 4) (σ := 6) (by decide) rfl rfl (by decide) hf6s hf4l
  refine FinalSymGen.mk (pipeIds := [1]) (mainImpIds := [2])
    (A_out := choose_A_out_f) (P_out := choose_P_out_f) (M_out := choose_M_out_f)
    (impLinks := choose_impLinks_f) (v_out := choose_v_out_f) (A_sig := choose_A_sig_f)
    rfl rfl (by decide) ?_ (hret_of choose_Ω₀ rfl rfl)
    (hret_of choose_Ω_j rfl rfl) ?_ ?_ rfl rfl ?_
  · intro p hp _
    simp only [chooseGenDecl, GFunDecl.implicitRegions, List.filterMap, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp
    refine ⟨choose_Ω₀.abs[1]'(by decide), ?_, rfl, rfl, rfl⟩
    decide
  · intro p hp
    simp only [chooseGenDecl, GFunDecl.implicitRegions, List.filterMap, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, List.mem_singleton] at hp
    subst hp
    decide
  · intro r hr
    have hr10 : r ≠ 10 := by
      intro h
      subst h
      rcases hr with hr | hmt
      · exact (hr ({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10) (by decide)) rfl
      · revert hmt; decide
    simp [choose_impLinks_f, hr10]
  · have h1 : StateRelGen chooseGenDecl.tyParams choose_Ω_j (choose_Ω_j.substLoan 4 1) :=
      StateRelGen.substLoan 4 1 rfl (validSubstLoan_mut_of_bool rfl (by decide) (by decide) rfl rfl rfl)
    let Ωa := choose_Ω_j.substLoan 4 1
    have h2 : StateRelGen chooseGenDecl.tyParams Ωa (Ωa.substSymB 6 2) :=
      StateRelGen.substSymBAt (.inVar (.var "ret") (.borrowMut 4 .hole)) 6 2 (.tvar 0)
        rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
    have hfin : Ωa.substSymB 6 2 = chooseFinalState := rfl
    exact .trans h1 (stateRel_cast hfin h2)

def chooseFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen chooseGenDecl [0] choose_A_ext choose_P_ext choose_M_ext choose_Ω₀ Ω' Ω₁) :=
  if h : Ω' = choose_Ω_j then some (h ▸ ⟨chooseFinalState, chooseFinal⟩) else none

@[simp] theorem chooseFinalHint_exit :
    chooseFinalHint choose_Ω_j = some ⟨chooseFinalState, chooseFinal⟩ := by
  simp only [chooseFinalHint, dite_true]

def chooseGenDeriv : GenDeriv flagshipGProg gMutexGuardExternSigs chooseGenDecl := by
  refine GenDeriv.mk choose_init choose_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨chooseFinalState, rfl, ⟨chooseFinal⟩⟩

theorem chooseGen_borrowChecksGen :
    BorrowChecksGen flagshipGProg gMutexGuardExternSigs chooseGenDecl :=
  ⟨chooseGenDeriv⟩

/-! ## Section 6: `swap_via_guards<'0, T: Send + NoBorrows>` (`swapViaGuardsGenDeriv`) -/

abbrev svg_tps : List TyParamDecl := swapViaGuardsGenDecl.tyParams
private abbrev svg_mInner : GTy := .adt (gMutexSpec (.tvar 0))
private abbrev svg_mTy : GTy := .ref 0 svg_mInner
private abbrev svg_gTy : GTy := .adt (gMutexGuardSpec 0 (.tvar 0))
private abbrev svg_gm1Ty : GTy := .refMut 1 svg_gTy
private abbrev svg_gm2Ty : GTy := .refMut 2 svg_gTy
private abbrev svg_p1Ty : GTy := .refMut 1 (.tvar 0)
private abbrev svg_p2Ty : GTy := .refMut 2 (.tvar 0)

def svg_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner], []) else ([], [])
def svg_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def svg_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []

private def svg_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => if r == 0 then ([.loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)], []) else ([], [])
private def svg_P_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []
private def svg_M_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []

private def svg_abs_in : List GRegionAbs :=
  buildGenAbsList swapViaGuardsGenDecl [0] [] []
    (fun r => ((svg_A_ext r).1 ++ (svg_A_out0 r).1, (svg_A_ext r).2 ++ (svg_A_out0 r).2))
    (fun r => svg_P_ext r ++ svg_P_out0 r)
    (fun r => svg_M_ext r ++ svg_M_out0 r)

def svg_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("m1", .borrowShr 2 svg_mInner), ("m2", .borrowShr 3 svg_mInner)]).bindBotVars
    swapViaGuardsGenDecl.locals).setIdent (.var swapViaGuardsGenDecl.retVar) (.bot swapViaGuardsGenDecl.retTy)).pushAbsList svg_abs_in

private def svg_init :
    InitSymGen swapViaGuardsGenDecl [0] svg_A_ext svg_P_ext svg_M_ext
      [.borrowShr 2 svg_mInner, .borrowShr 3 svg_mInner] svg_Ω₀ := by
  let A_e0 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowShr 0 svg_mInner] else [], [])
  let A_e1 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.borrowShr 1 svg_mInner] else [], [])
  have he0 : InitExternGen svg_tps (GState.mk [] [] 0 0 0) svg_mTy A_e0 (fun _ => []) (fun _ => []) :=
    InitExternGen.shared (ℓ := 0) (by decide) rfl
  have he1 : InitExternGen svg_tps (GState.mk [] [] 0 0 0) svg_mTy A_e1 (fun _ => []) (fun _ => []) :=
    InitExternGen.shared (ℓ := 1) (by decide) rfl
  have hext : InitExternGenList svg_tps (GState.mk [] [] 0 0 0)
      (swapViaGuardsGenDecl.params.map Prod.snd) svg_A_ext svg_P_ext svg_M_ext := by
    refine initExternList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [svg_A_ext, A_e0, A_e1, hr])
      (by funext r; simp [svg_P_ext]) (by funext r; simp [svg_M_ext])
      (InitExternGenList.cons he0 (InitExternGenList.cons he1 .nil ?_ ?_) ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
    · intro ℓ h
      have hℓ : ℓ = 0 := by
        have hb := gabsMap_containsLoan_of_support (R := [0])
          (fun r hr => by simp at hr; simp [A_e0, hr]) h
        simpa [A_e0, GVal.containsLoan, GAbsProj.containsLoan] using hb
      subst hℓ
      intro hcon
      have hc := gabsMap_containsLoan_of_support (R := [0])
        (fun r hr => by simp at hr; simp [A_e1, hr]) hcon
      revert hc; decide
    · intro σ h
      have hb := gabsMap_containsSym_of_support (R := [0])
        (fun r hr => by simp at hr; simp [A_e0, hr]) h
      simp [A_e0, GVal.containsSym] at hb
  let A_o0 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanShr 2 (.sym 0 svg_mInner)] else [], [])
  let A_o1 : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanShr 3 (.sym 1 svg_mInner)] else [], [])
  have ho0 : ProjOutputGen svg_tps (GState.mk [] [] 0 0 0) svg_mTy (.borrowShr 2 svg_mInner)
      A_o0 (fun _ => []) (fun _ => []) :=
    ProjOutputGen.shared (σ := 0) (ℓ := 2) (by decide) rfl rfl
  have ho1 : ProjOutputGen svg_tps (GState.mk [] [] 0 0 0) svg_mTy (.borrowShr 3 svg_mInner)
      A_o1 (fun _ => []) (fun _ => []) :=
    ProjOutputGen.shared (σ := 1) (ℓ := 3) (by decide) rfl rfl
  have hout : ProjOutputGenList svg_tps (GState.mk [] [] 0 0 0)
      (swapViaGuardsGenDecl.params.map Prod.snd) [.borrowShr 2 svg_mInner, .borrowShr 3 svg_mInner]
      svg_A_out0 svg_P_out0 svg_M_out0 := by
    refine projOutputList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [svg_A_out0, A_o0, A_o1, hr])
      (by funext r; simp [svg_P_out0]) (by funext r; simp [svg_M_out0])
      (ProjOutputGenList.cons ho0 (ProjOutputGenList.cons ho1 .nil ⟨fun ℓ _ => ?_, fun σ _ => ?_⟩)
        ⟨fun ℓ h => ?_, fun σ h => ?_⟩)
    · exact ⟨by simp, not_containsLoan_empty ℓ⟩
    · exact ⟨by simp, not_containsSym_empty σ⟩
    · have hℓ : ℓ = 2 := by
        rcases h with h | h
        · simpa [GVal.containsLoan] using h
        · have hb := gabsMap_containsLoan_of_support (R := [0])
            (fun r hr => by simp at hr; simp [A_o0, hr]) h
          simpa [A_o0, GVal.containsLoan, GAbsProj.containsLoan] using hb
      subst hℓ
      refine ⟨by decide, fun hcon => ?_⟩
      have hc := gabsMap_containsLoan_of_support (R := [0])
        (fun r hr => by simp at hr; simp [A_o1, hr]) hcon
      revert hc; decide
    · have hσ : σ = 0 := by
        rcases h with h | h
        · simp [GVal.containsSym] at h
        · have hb := gabsMap_containsSym_of_support (R := [0])
            (fun r hr => by simp at hr; simp [A_o0, hr]) h
          simpa [A_o0, GVal.containsSym, GAbsProj.containsSym] using hb
      subst hσ
      refine ⟨by decide, fun hcon => ?_⟩
      have hc := gabsMap_containsSym_of_support (R := [0])
        (fun r hr => by simp at hr; simp [A_o1, hr]) hcon
      revert hc; decide
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := svg_A_out0) (P_out := svg_P_out0) (M_out := svg_M_out0) (A_in := svg_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) hext hout ?_ ?_ rfl rfl
  · intro ℓ h
    have hmem : ℓ = 0 ∨ ℓ = 1 := by
      have hb := gabsMap_containsLoan_of_support (R := [0])
        (fun r hr => by simp at hr; simp [svg_A_ext, svg_P_ext, svg_M_ext, hr]) h
      simpa [svg_A_ext, svg_P_ext, svg_M_ext, GVal.containsLoan, GAbsProj.containsLoan] using hb
    refine ⟨?_, fun hc => ?_⟩
    · rcases hmem with rfl | rfl <;> decide
    · have hb := gabsMap_containsLoan_of_support (R := [0])
        (fun r hr => by simp at hr; simp [svg_A_out0, svg_P_out0, svg_M_out0, hr]) hc
      rcases hmem with rfl | rfl <;> (revert hb; decide)
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [0])
      (fun r hr => by simp at hr; simp [svg_A_ext, svg_P_ext, svg_M_ext, hr]) h
    simp [svg_A_ext, svg_P_ext, svg_M_ext, GVal.containsSym] at hb

private theorem svg_gTy_region_zero (r : LLBC.RegionVar)
    (h : svg_gTy.containsRegion svg_tps r = true) : r = 0 := by
  by_cases hr : r = 0
  · exact hr
  · simp [GTy.containsRegion, GAdtSpec.containsRegion, GTyList.containsRegion, gMutexGuardSpec,
      svg_tps, swapViaGuardsGenDecl, hr] at h

private theorem svg_validTyInst_guard (sigRegs : List LLBC.RegionVar)
    (regMap : LLBC.RegionVar → LLBC.RegionVar) :
    ValidTyInstGen svg_tps sigRegs gMutexLockSig.tyParams (fun _ => .tvar 0) regMap := by
  intro tp htp
  simp only [gMutexLockSig, List.mem_singleton] at htp
  subst htp
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, nofun, fun _ => rfl, nofun⟩
  · simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy]
  · intro h; cases h
  · intro h; cases h
  · intro _; rfl
  · intro h; cases h
  · intro _; rfl
  · intro _; rfl
  · intro ρ h; simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h
  · intro _ _ _ ρ h; simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h

private theorem svg_validTyInst_memSwap (sigRegs : List LLBC.RegionVar)
    (regMap : LLBC.RegionVar → LLBC.RegionVar) :
    ValidTyInstGen svg_tps sigRegs gMemSwapSig.tyParams (fun _ => .tvar 0) regMap := by
  intro tp htp
  simp only [gMemSwapSig, List.mem_singleton] at htp
  subst htp
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, nofun, fun _ => rfl, nofun⟩
  · simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro _; rfl
  · intro ρ h; simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h
  · intro _ _ _ ρ h; simp [svg_tps, swapViaGuardsGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h

-- Step 1: call g1 "mutex_lock" [move m1]
private def svg_Ω₁_n : GState :=
  (svg_Ω₀.updateHole? (.inVar (.var "m1") .hole) (.bot svg_mTy)).getD svg_Ω₀
private def svg_lock1_abs : GRegionAbs :=
  { absId := 1, regions := [0], vals := [.borrowShr 2 svg_mInner],
    projs := [.projLoans 2 svg_gTy [0]], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω₁_abs : GState := svg_Ω₁_n.pushAbs svg_lock1_abs
private def svg_Ω₁_u : GState :=
  (svg_Ω₁_abs.updateHole? (.inVar (.var "g1") .hole) (.symB 2 svg_gTy)).getD svg_Ω₁_abs
private def svg_Ω₁ : GState := svg_Ω₁_u.setIdent (.unnamed 0) (.bot svg_gTy)

private def svg_step1 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₀ (.call (.var "g1" svg_gTy) "mutex_lock" [.move (.var "m1" svg_mTy)]) [(.unit, svg_Ω₁)] := by
  have hm1 : EvalOpGen svg_tps svg_Ω₀ (.move (.var "m1" svg_mTy)) (.borrowShr 2 svg_mInner) svg_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₀ [.move (.var "m1" svg_mTy)] [.borrowShr 2 svg_mInner] svg_Ω₁_n :=
    EvalArgsGen.cons hm1 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₁_n [0] [.borrowShr 2 svg_mInner] [svg_mTy] :=
    WellTypedArgsGen.cons (WellTypedArgGen.shared (h_loan := .inAbs 0 2 .hole)
      (by decide) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen svg_tps ρ [.borrowShr 2 svg_mInner] [svg_mTy]
      (if ρ == 0 then [.borrowShr 2 svg_mInner] else []) [] []) := by
    intro ρ hρ; simp at hρ; subst hρ
    exact ⟨ProjInputsGen.cons (ProjInputGen.shared (by decide)) .nil⟩
  have hout : ProjOutputGen svg_tps svg_Ω₁_n svg_gTy (.symB 2 svg_gTy)
      (fun r => ([], if [0].contains r then [.projLoans 2 svg_gTy [r]] else []))
      (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symProjAdt (by decide) (by decide) rfl
  have hinst : GInstSig svg_tps gMutexLockSig (fun _ => .tvar 0) id svg_Ω₁_n
      [.borrowShr 2 svg_mInner] (.symB 2 svg_gTy) [svg_lock1_abs] svg_Ω₁_abs := by
    refine GInstSig.mk (absIds := [1]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv
      simp only [GVal.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
      exact ⟨.inAbs 0 2 .hole, .sym 0 svg_mInner, rfl⟩
    · intro v hv ℓ hc; simp at hv; subst hv
      rcases hc with hc | ⟨w, h' | h' | h' | h'⟩
      · simp [GVal.containsLoan] at hc
      · simp at h'
      · simp only [List.any_eq_true] at h'
        rcases h' with ⟨x, hx, hb⟩
        split at hx <;> simp at hx
        subst hx; cases hb
      · simp at h'
      · simp at h'
  have hupd : UpdatePlaceGen svg_Ω₁_abs (.var "g1" svg_gTy) (.symB 2 svg_gTy) (.bot svg_gTy) svg_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.callSymbolic (sig := gMutexLockSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 0)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [0] id) (by decide) hargs hinst hupd rfl

-- Step 2: call g2 "mutex_lock" [move m2]
private def svg_Ω₂_n : GState :=
  (svg_Ω₁.updateHole? (.inVar (.var "m2") .hole) (.bot svg_mTy)).getD svg_Ω₁
private def svg_lock2_abs : GRegionAbs :=
  { absId := 2, regions := [0], vals := [.borrowShr 3 svg_mInner],
    projs := [.projLoans 4 svg_gTy [0]], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω₂_abs : GState := svg_Ω₂_n.pushAbs svg_lock2_abs
private def svg_Ω₂_u : GState :=
  (svg_Ω₂_abs.updateHole? (.inVar (.var "g2") .hole) (.symB 4 svg_gTy)).getD svg_Ω₂_abs
private def svg_Ω₂ : GState := svg_Ω₂_u.setIdent (.unnamed 1) (.bot svg_gTy)

private def svg_step2 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₁ (.call (.var "g2" svg_gTy) "mutex_lock" [.move (.var "m2" svg_mTy)]) [(.unit, svg_Ω₂)] := by
  have hm2 : EvalOpGen svg_tps svg_Ω₁ (.move (.var "m2" svg_mTy)) (.borrowShr 3 svg_mInner) svg_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₁ [.move (.var "m2" svg_mTy)] [.borrowShr 3 svg_mInner] svg_Ω₂_n :=
    EvalArgsGen.cons hm2 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₂_n [0] [.borrowShr 3 svg_mInner] [svg_mTy] :=
    WellTypedArgsGen.cons (WellTypedArgGen.shared (h_loan := .inAbs 0 3 .hole)
      (by decide) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen svg_tps ρ [.borrowShr 3 svg_mInner] [svg_mTy]
      (if ρ == 0 then [.borrowShr 3 svg_mInner] else []) [] []) := by
    intro ρ hρ; simp at hρ; subst hρ
    exact ⟨ProjInputsGen.cons (ProjInputGen.shared (by decide)) .nil⟩
  have hout : ProjOutputGen svg_tps svg_Ω₂_n svg_gTy (.symB 4 svg_gTy)
      (fun r => ([], if [0].contains r then [.projLoans 4 svg_gTy [r]] else []))
      (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symProjAdt (by decide) (by decide) rfl
  have hinst : GInstSig svg_tps gMutexLockSig (fun _ => .tvar 0) id svg_Ω₂_n
      [.borrowShr 3 svg_mInner] (.symB 4 svg_gTy) [svg_lock2_abs] svg_Ω₂_abs := by
    refine GInstSig.mk (absIds := [2]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv
      simp only [GVal.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
      exact ⟨.inAbs 0 3 .hole, .sym 1 svg_mInner, rfl⟩
    · intro v hv ℓ hc; simp at hv; subst hv
      rcases hc with hc | ⟨w, h' | h' | h' | h'⟩
      · simp [GVal.containsLoan] at hc
      · simp at h'
      · simp only [List.any_eq_true] at h'
        rcases h' with ⟨x, hx, hb⟩
        split at hx <;> simp at hx
        subst hx; cases hb
      · simp at h'
      · simp at h'
  have hupd : UpdatePlaceGen svg_Ω₂_abs (.var "g2" svg_gTy) (.symB 4 svg_gTy) (.bot svg_gTy) svg_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.callSymbolic (sig := gMutexLockSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 1)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [0] id) (by decide) hargs hinst hupd rfl

-- Step 3: gm1 := &mut g1
private def svg_Ω₃_r : GState :=
  (svg_Ω₂.updateHole? (.inVar (.var "g1") .hole) (.loanMut 4 svg_gTy)).getD svg_Ω₂
private def svg_Ω₃_u : GState :=
  (svg_Ω₃_r.updateHole? (.inVar (.var "gm1") .hole) (.borrowMut 4 (.symB 2 svg_gTy))).getD svg_Ω₃_r
private def svg_Ω₃ : GState := svg_Ω₃_u.setIdent (.unnamed 2) (.bot svg_gm1Ty)

private def svg_step3 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₂ (.assign (.var "gm1" svg_gm1Ty) (.mutBorrow (.var "g1" svg_gTy))) [(.unit, svg_Ω₃)] := by
  have hrv : EvalRvalGen svg_tps svg_Ω₂ (.mutBorrow (.var "g1" svg_gTy))
      (.borrowMut 4 (.symB 2 svg_gTy)) svg_Ω₃_r :=
    EvalRvalGen.mutBorrow rfl (ResolvePlaceGen.base rfl) rfl rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
  have hupd : UpdatePlaceGen svg_Ω₃_r (.var "gm1" svg_gm1Ty)
      (.borrowMut 4 (.symB 2 svg_gTy)) (.bot svg_gm1Ty) svg_Ω₃_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.assign (u := 2) hrv hupd rfl

-- Step 4: call p1 "guard_deref_mut" [move gm1]
private def svg_Ω₄_n : GState :=
  (svg_Ω₃.updateHole? (.inVar (.var "gm1") .hole) (.bot svg_gm1Ty)).getD svg_Ω₃
private def svg_deref1_main1 : GRegionAbs :=
  { absId := 3, regions := [1], vals := [.borrowMut 4 (.ignored svg_gTy), .loanMut 5 (.tvar 0)],
    projs := [], waitsOn := [], edgeOutIds := [4],
    isImplicit := false, isPipe := false, noPureShr := true }
private def svg_deref1_pipe0 : GRegionAbs :=
  { absId := 4, regions := [0], vals := [], projs := [.pendingProjLoans 4 svg_gTy [0]],
    waitsOn := [3], edgeOutIds := [5], isImplicit := false, isPipe := true, noPureShr := true }
private def svg_deref1_main0 : GRegionAbs :=
  { absId := 5, regions := [0], vals := [], projs := [.projBorrows 2 svg_gTy [0]],
    waitsOn := [4], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := true }
private def svg_Ω₄_abs : GState :=
  svg_Ω₄_n.pushAbsList [svg_deref1_main1, svg_deref1_pipe0, svg_deref1_main0]
private def svg_Ω₄_u : GState :=
  (svg_Ω₄_abs.updateHole? (.inVar (.var "p1") .hole) (.borrowMut 5 (.sym 3 (.tvar 0)))).getD svg_Ω₄_abs
private def svg_Ω₄ : GState := svg_Ω₄_u.setIdent (.unnamed 3) (.bot svg_p1Ty)

private def svg_step4 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₃ (.call (.var "p1" svg_p1Ty) "guard_deref_mut" [.move (.var "gm1" svg_gm1Ty)]) [(.unit, svg_Ω₄)] := by
  have hgm1 : EvalOpGen svg_tps svg_Ω₃ (.move (.var "gm1" svg_gm1Ty))
      (.borrowMut 4 (.symB 2 svg_gTy)) svg_Ω₄_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₃ [.move (.var "gm1" svg_gm1Ty)]
      [.borrowMut 4 (.symB 2 svg_gTy)] svg_Ω₄_n :=
    EvalArgsGen.cons hgm1 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₄_n [1, 0] [.borrowMut 4 (.symB 2 svg_gTy)] [svg_gm1Ty] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.mutNested (by decide) (by decide) (by decide) (by decide)
        (WellTypedArgGen.symProj (by decide) (by decide)
          (fun r hr => by simp [svg_gTy_region_zero r hr])
          (by decide) (Or.inl rfl) (by decide) (by decide))) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun ρ => if ρ == 1 then [.borrowMut 4 (.ignored svg_gTy)] else []
  let A_in_p : LLBC.RegionVar → List GAbsProj := fun ρ => if ρ == 0 then [.projBorrows 2 svg_gTy [0]] else []
  let P_in : LLBC.RegionVar → List GAbsProj := fun ρ => if ρ == 0 then [.pendingProjLoans 4 svg_gTy [0]] else []
  have hin : ∀ ρ ∈ [1, 0], Nonempty (ProjInputsGen svg_tps ρ [.borrowMut 4 (.symB 2 svg_gTy)] [svg_gm1Ty]
      (A_in_v ρ) (A_in_p ρ) (P_in ρ)) := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨ProjInputsGen.cons (ProjInputGen.mutNested (by decide) (by decide) (by decide)
        (ProjInputGen.ignore (by decide))) .nil⟩
    · simp at hρ; subst hρ
      exact ⟨ProjInputsGen.cons (ProjInputGen.mutNested (by decide) (by decide) (by decide)
        (ProjInputGen.symProj (by decide) (by decide) (by decide) (by decide))) .nil⟩
  let A_out : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 1 then [.loanMut 5 (.tvar 0)] else [], [])
  have hout : ProjOutputGen svg_tps svg_Ω₄_n svg_p1Ty (.borrowMut 5 (.sym 3 (.tvar 0)))
      A_out (fun _ => []) (fun _ => []) :=
    ProjOutputGen.mutPlain (σ := 3) (ℓ := 5) (by decide) rfl rfl
  have hinst : GInstSig svg_tps gGuardDerefMutSig (fun _ => .tvar 0) id svg_Ω₄_n
      [.borrowMut 4 (.symB 2 svg_gTy)] (.borrowMut 5 (.sym 3 (.tvar 0)))
      [svg_deref1_main1, svg_deref1_pipe0, svg_deref1_main0] svg_Ω₄_abs := by
    refine GInstSig.mk (absIds := [3, 5]) (pipeIds := [4]) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv; cases hc
    · intro v hv ℓ hc; simp at hv; subst hv
      have hℓ : ℓ = 5 := by
        rcases hc with hc | ⟨r, hr⟩
        · simpa [GVal.containsLoan] using hc
        · rcases hr with hr | hr | hr | hr
          · simp only [A_out] at hr; split at hr <;> simp [GVal.containsLoan] at hr; exact hr
          · simp [A_out] at hr
          · simp at hr
          · simp at hr
      subst hℓ; rfl
  have hupd : UpdatePlaceGen svg_Ω₄_abs (.var "p1" svg_p1Ty)
      (.borrowMut 5 (.sym 3 (.tvar 0))) (.bot svg_p1Ty) svg_Ω₄_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.callSymbolic (sig := gGuardDerefMutSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 3)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [1, 0] id) (by decide) hargs hinst hupd rfl

-- Step 5: gm2 := &mut g2
private def svg_Ω₅_r : GState :=
  (svg_Ω₄.updateHole? (.inVar (.var "g2") .hole) (.loanMut 6 svg_gTy)).getD svg_Ω₄
private def svg_Ω₅_u : GState :=
  (svg_Ω₅_r.updateHole? (.inVar (.var "gm2") .hole) (.borrowMut 6 (.symB 4 svg_gTy))).getD svg_Ω₅_r
private def svg_Ω₅ : GState := svg_Ω₅_u.setIdent (.unnamed 4) (.bot svg_gm2Ty)

private def svg_step5 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₄ (.assign (.var "gm2" svg_gm2Ty) (.mutBorrow (.var "g2" svg_gTy))) [(.unit, svg_Ω₅)] := by
  have hrv : EvalRvalGen svg_tps svg_Ω₄ (.mutBorrow (.var "g2" svg_gTy))
      (.borrowMut 6 (.symB 4 svg_gTy)) svg_Ω₅_r :=
    EvalRvalGen.mutBorrow rfl (ResolvePlaceGen.base rfl) rfl rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
  have hupd : UpdatePlaceGen svg_Ω₅_r (.var "gm2" svg_gm2Ty)
      (.borrowMut 6 (.symB 4 svg_gTy)) (.bot svg_gm2Ty) svg_Ω₅_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.assign (u := 4) hrv hupd rfl

-- Step 6: call p2 "guard_deref_mut" [move gm2]
private def svg_Ω₆_n : GState :=
  (svg_Ω₅.updateHole? (.inVar (.var "gm2") .hole) (.bot svg_gm2Ty)).getD svg_Ω₅
private def svg_deref2_main1 : GRegionAbs :=
  { absId := 6, regions := [1], vals := [.borrowMut 6 (.ignored svg_gTy), .loanMut 7 (.tvar 0)],
    projs := [], waitsOn := [], edgeOutIds := [7],
    isImplicit := false, isPipe := false, noPureShr := true }
private def svg_deref2_pipe0 : GRegionAbs :=
  { absId := 7, regions := [0], vals := [], projs := [.pendingProjLoans 6 svg_gTy [0]],
    waitsOn := [6], edgeOutIds := [8], isImplicit := false, isPipe := true, noPureShr := true }
private def svg_deref2_main0 : GRegionAbs :=
  { absId := 8, regions := [0], vals := [], projs := [.projBorrows 4 svg_gTy [0]],
    waitsOn := [7], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := true }
private def svg_Ω₆_abs : GState :=
  svg_Ω₆_n.pushAbsList [svg_deref2_main1, svg_deref2_pipe0, svg_deref2_main0]
private def svg_Ω₆_u : GState :=
  (svg_Ω₆_abs.updateHole? (.inVar (.var "p2") .hole) (.borrowMut 7 (.sym 5 (.tvar 0)))).getD svg_Ω₆_abs
private def svg_Ω₆ : GState := svg_Ω₆_u.setIdent (.unnamed 5) (.bot svg_p2Ty)

private def svg_step6 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₅ (.call (.var "p2" svg_p2Ty) "guard_deref_mut" [.move (.var "gm2" svg_gm2Ty)]) [(.unit, svg_Ω₆)] := by
  have hgm2 : EvalOpGen svg_tps svg_Ω₅ (.move (.var "gm2" svg_gm2Ty))
      (.borrowMut 6 (.symB 4 svg_gTy)) svg_Ω₆_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₅ [.move (.var "gm2" svg_gm2Ty)]
      [.borrowMut 6 (.symB 4 svg_gTy)] svg_Ω₆_n :=
    EvalArgsGen.cons hgm2 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₆_n [1, 0] [.borrowMut 6 (.symB 4 svg_gTy)] [.refMut 1 svg_gTy] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.mutNested (by decide) (by decide) (by decide) (by decide)
        (WellTypedArgGen.symProj (by decide) (by decide)
          (fun r hr => by simp [svg_gTy_region_zero r hr])
          (by decide) (Or.inl rfl) (by decide) (by decide))) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun ρ => if ρ == 1 then [.borrowMut 6 (.ignored svg_gTy)] else []
  let A_in_p : LLBC.RegionVar → List GAbsProj := fun ρ => if ρ == 0 then [.projBorrows 4 svg_gTy [0]] else []
  let P_in : LLBC.RegionVar → List GAbsProj := fun ρ => if ρ == 0 then [.pendingProjLoans 6 svg_gTy [0]] else []
  have hin : ∀ ρ ∈ [1, 0], Nonempty (ProjInputsGen svg_tps ρ [.borrowMut 6 (.symB 4 svg_gTy)] [.refMut 1 svg_gTy]
      (A_in_v ρ) (A_in_p ρ) (P_in ρ)) := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨ProjInputsGen.cons (ProjInputGen.mutNested (by decide) (by decide) (by decide)
        (ProjInputGen.ignore (by decide))) .nil⟩
    · simp at hρ; subst hρ
      exact ⟨ProjInputsGen.cons (ProjInputGen.mutNested (by decide) (by decide) (by decide)
        (ProjInputGen.symProj (by decide) (by decide) (by decide) (by decide))) .nil⟩
  let A_out : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 1 then [.loanMut 7 (.tvar 0)] else [], [])
  have hout : ProjOutputGen svg_tps svg_Ω₆_n (.refMut 1 (.tvar 0)) (.borrowMut 7 (.sym 5 (.tvar 0)))
      A_out (fun _ => []) (fun _ => []) :=
    ProjOutputGen.mutPlain (σ := 5) (ℓ := 7) (by decide) rfl rfl
  have hinst : GInstSig svg_tps gGuardDerefMutSig (fun _ => .tvar 0) id svg_Ω₆_n
      [.borrowMut 6 (.symB 4 svg_gTy)] (.borrowMut 7 (.sym 5 (.tvar 0)))
      [svg_deref2_main1, svg_deref2_pipe0, svg_deref2_main0] svg_Ω₆_abs := by
    refine GInstSig.mk (absIds := [6, 8]) (pipeIds := [7]) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv; cases hc
    · intro v hv ℓ hc; simp at hv; subst hv
      have hℓ : ℓ = 7 := by
        rcases hc with hc | ⟨r, hr⟩
        · simpa [GVal.containsLoan] using hc
        · rcases hr with hr | hr | hr | hr
          · simp only [A_out] at hr; split at hr <;> simp [GVal.containsLoan] at hr; exact hr
          · simp [A_out] at hr
          · simp at hr
          · simp at hr
      subst hℓ; rfl
  have hupd : UpdatePlaceGen svg_Ω₆_abs (.var "p2" svg_p2Ty)
      (.borrowMut 7 (.sym 5 (.tvar 0))) (.bot svg_p2Ty) svg_Ω₆_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.callSymbolic (sig := gGuardDerefMutSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 5)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [1, 0] id) (by decide) hargs hinst hupd rfl

-- Step 7: call u3 "mem_swap" [move p1, move p2]
private def svg_Ω₇_n1 : GState :=
  (svg_Ω₆.updateHole? (.inVar (.var "p1") .hole) (.bot svg_p1Ty)).getD svg_Ω₆
private def svg_Ω₇_n2 : GState :=
  (svg_Ω₇_n1.updateHole? (.inVar (.var "p2") .hole) (.bot svg_p2Ty)).getD svg_Ω₇_n1
private def svg_swap1_abs : GRegionAbs :=
  { absId := 9, regions := [0], vals := [.borrowMut 5 (.ignored (.tvar 0))],
    projs := [], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }
private def svg_swap2_abs : GRegionAbs :=
  { absId := 10, regions := [1], vals := [.borrowMut 7 (.ignored (.tvar 0))],
    projs := [], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω₇_abs : GState := svg_Ω₇_n2.pushAbsList [svg_swap1_abs, svg_swap2_abs]
private def svg_Ω₇_u : GState :=
  (svg_Ω₇_abs.updateHole? (.inVar (.var "u3") .hole) (.sym 6 .unit)).getD svg_Ω₇_abs
def svg_Ω₇ : GState := svg_Ω₇_u.setIdent (.unnamed 6) (.bot .unit)

private def svg_step7 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₆ (.call (.var "u3" .unit) "mem_swap" [.move (.var "p1" svg_p1Ty), .move (.var "p2" svg_p2Ty)])
    [(.unit, svg_Ω₇)] := by
  have hp1 : EvalOpGen svg_tps svg_Ω₆ (.move (.var "p1" svg_p1Ty)) (.borrowMut 5 (.sym 3 (.tvar 0))) svg_Ω₇_n1 :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hp2 : EvalOpGen svg_tps svg_Ω₇_n1 (.move (.var "p2" svg_p2Ty)) (.borrowMut 7 (.sym 5 (.tvar 0))) svg_Ω₇_n2 :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₆ [.move (.var "p1" svg_p1Ty), .move (.var "p2" svg_p2Ty)]
      [.borrowMut 5 (.sym 3 (.tvar 0)), .borrowMut 7 (.sym 5 (.tvar 0))] svg_Ω₇_n2 :=
    EvalArgsGen.cons hp1 (EvalArgsGen.cons hp2 (.nil _))
  have hwt : WellTypedArgsGen svg_tps svg_Ω₇_n2 [0, 1]
      [.borrowMut 5 (.sym 3 (.tvar 0)), .borrowMut 7 (.sym 5 (.tvar 0))] [.refMut 0 (.tvar 0), .refMut 1 (.tvar 0)] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.mutPlain (by decide) (by decide) (by decide)
        (sizeEqBool_of_eqUpToRegions (by decide)) rfl)
      (WellTypedArgsGen.cons
        (WellTypedArgGen.mutPlain (by decide) (by decide) (by decide)
          (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil)
  let A_in_v : LLBC.RegionVar → List GVal := fun ρ =>
    if ρ == 0 then [.borrowMut 5 (.ignored (.tvar 0))]
    else if ρ == 1 then [.borrowMut 7 (.ignored (.tvar 0))] else []
  have hin : ∀ ρ ∈ [0, 1], Nonempty (ProjInputsGen svg_tps ρ
      [.borrowMut 5 (.sym 3 (.tvar 0)), .borrowMut 7 (.sym 5 (.tvar 0))] [.refMut 0 (.tvar 0), .refMut 1 (.tvar 0)]
      (A_in_v ρ) [] []) := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨ProjInputsGen.cons (ProjInputGen.mutPlain (by decide) (by decide))
        (ProjInputsGen.cons (ProjInputGen.ignore (by decide)) .nil)⟩
    · simp at hρ; subst hρ
      exact ⟨ProjInputsGen.cons (ProjInputGen.ignore (by decide))
        (ProjInputsGen.cons (ProjInputGen.mutPlain (by decide) (by decide)) .nil)⟩
  have hout : ProjOutputGen svg_tps svg_Ω₇_n2 .unit (.sym 6 .unit)
      (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl rfl
  have hinst : GInstSig svg_tps gMemSwapSig (fun _ => .tvar 0) id svg_Ω₇_n2
      [.borrowMut 5 (.sym 3 (.tvar 0)), .borrowMut 7 (.sym 5 (.tvar 0))] (.sym 6 .unit)
      [svg_swap1_abs, svg_swap2_abs] svg_Ω₇_abs := by
    refine GInstSig.mk (absIds := [9, 10]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · simp at hm; subst hm; rfl
    · intro v hv ℓ hc
      rcases List.mem_cons.mp hv with rfl | hv
      · cases hc
      · simp at hv; subst hv; cases hc
    · intro v hv ℓ hc
      rcases List.mem_cons.mp hv with rfl | hv
      · rcases hc with hc | hc
        · simp [GVal.containsLoan] at hc
        · exact absurd hc (not_containsLoan_empty ℓ)
      · simp at hv; subst hv
        rcases hc with hc | hc
        · simp [GVal.containsLoan] at hc
        · exact absurd hc (not_containsLoan_empty ℓ)
  have hupd : UpdatePlaceGen svg_Ω₇_abs (.var "u3" .unit) (.sym 6 .unit) (.bot .unit) svg_Ω₇_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gMemSwapSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 6)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_memSwap [0, 1] id) (by decide) hargs hinst hupd rfl

-- Step 8: ReorgGen before guard_drop (release swap1, swap2, end ℓ=5, ℓ=7, release deref1_main1, deref2_main1, end ℓ=4, ℓ=6)
private def svg_Ω₇_a1 : GState :=
  (svg_Ω₇.removeAbs 9).setIdent (.unnamed 7) (.borrowMut 5 (.sym 7 (.tvar 0)))
private def svg_Ω₇_a2 : GState :=
  (svg_Ω₇_a1.removeAbs 10).setIdent (.unnamed 8) (.borrowMut 7 (.sym 8 (.tvar 0)))
private def svg_Ω₇_a3 : GState :=
  let Ω₁ := (svg_Ω₇_a2.updateHole? (.inVar (.unnamed 7) .hole) (.bot (.refMut 0 (.tvar 0)))).getD svg_Ω₇_a2
  (Ω₁.updateHole? (.inAbs 3 1 .hole) (.sym 7 (.tvar 0))).getD Ω₁
private def svg_Ω₇_a4 : GState :=
  let Ω₁ := (svg_Ω₇_a3.updateHole? (.inVar (.unnamed 8) .hole) (.bot (.refMut 0 (.tvar 0)))).getD svg_Ω₇_a3
  (Ω₁.updateHole? (.inAbs 6 1 .hole) (.sym 8 (.tvar 0))).getD Ω₁

private def svg_reorgA : ReorgGen svg_tps svg_Ω₇ svg_Ω₇_a4 := by
  have h1 : ReorgGen svg_tps svg_Ω₇ svg_Ω₇_a1 := by
    refine ReorgGen.endAbstraction (Ω := svg_Ω₇) (A := svg_swap1_abs)
      (rels := [(7, .borrowMut 5 (.sym 7 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      ?_ rfl (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsValsGen.mutBorrow (u := 7) (σ := 7) (τ := .tvar 0)
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _)
  have h2 : ReorgGen svg_tps svg_Ω₇_a1 svg_Ω₇_a2 := by
    refine ReorgGen.endAbstraction (Ω := svg_Ω₇_a1) (A := svg_swap2_abs)
      (rels := [(8, .borrowMut 7 (.sym 8 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      ?_ rfl (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsValsGen.mutBorrow (u := 8) (σ := 8) (τ := .tvar 0)
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _)
  have h3 : ReorgGen svg_tps svg_Ω₇_a2 svg_Ω₇_a3 :=
    ReorgGen.endMutBorrow (h_loan := .inAbs 3 1 .hole) (h_borrow := .inVar (.unnamed 7) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
      (by simp [GHole.UniqueAbsIn, GHole.absId?, GState.UniqueAbsAt]; decide)
      (by intro B hB p hp; revert B hB p hp; decide)
  have h4 : ReorgGen svg_tps svg_Ω₇_a3 svg_Ω₇_a4 :=
    ReorgGen.endMutBorrow (h_loan := .inAbs 6 1 .hole) (h_borrow := .inVar (.unnamed 8) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)
      (by simp [GHole.UniqueAbsIn, GHole.absId?, GState.UniqueAbsAt]; decide)
      (by intro B hB p hp; revert B hB p hp; decide)
  exact .trans h1 (.trans h2 (.trans h3 h4))

private def svg_Ω₈_b1 : GState :=
  (((svg_Ω₇_a4.removeAbs 3).setIdent (.unnamed 9) (.borrowMut 4 (.symB 9 svg_gTy))).resolvePendingLoanProjs 4 9).removeWaitsOnAll 3
private def svg_Ω₈_b2 : GState :=
  (((svg_Ω₈_b1.removeAbs 6).setIdent (.unnamed 10) (.borrowMut 6 (.symB 10 svg_gTy))).resolvePendingLoanProjs 6 10).removeWaitsOnAll 6
private def svg_Ω₈_b3 : GState :=
  let Ω₁ := (svg_Ω₈_b2.updateHole? (.inVar (.unnamed 9) .hole) (.bot (.refMut 0 svg_gTy))).getD svg_Ω₈_b2
  (Ω₁.updateHole? (.inVar (.var "g1") .hole) (.symB 9 svg_gTy)).getD Ω₁
private def svg_Ω₈_raw : GState :=
  let Ω₁ := (svg_Ω₈_b3.updateHole? (.inVar (.unnamed 10) .hole) (.bot (.refMut 0 svg_gTy))).getD svg_Ω₈_b3
  (Ω₁.updateHole? (.inVar (.var "g2") .hole) (.symB 10 svg_gTy)).getD Ω₁

def svg_Ω₈ : GState :=
  { env :=
      [ (.var "m1", .bot svg_mTy), (.var "m2", .bot svg_mTy),
        (.var "g1", .symB 9 svg_gTy), (.var "g2", .symB 10 svg_gTy),
        (.var "gm1", .bot svg_gm1Ty), (.var "gm2", .bot svg_gm2Ty),
        (.var "p1", .bot svg_p1Ty), (.var "p2", .bot svg_p2Ty),
        (.var "u3", .sym 6 .unit), (.var "u1", .bot .unit), (.var "u2", .bot .unit),
        (.var "ret", .bot .unit),
        (.unnamed 0, .bot svg_gTy), (.unnamed 1, .bot svg_gTy),
        (.unnamed 2, .bot svg_gm1Ty), (.unnamed 3, .bot svg_p1Ty),
        (.unnamed 4, .bot svg_gm2Ty), (.unnamed 5, .bot svg_p2Ty),
        (.unnamed 6, .bot .unit),
        (.unnamed 7, .bot (.refMut 0 (.tvar 0))), (.unnamed 8, .bot (.refMut 0 (.tvar 0))),
        (.unnamed 9, .bot (.refMut 0 svg_gTy)), (.unnamed 10, .bot (.refMut 0 svg_gTy)) ]
    abs :=
      [ { absId := 0, regions := [0],
          vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner,
                   .loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)],
          projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false },
        svg_lock1_abs, svg_lock2_abs,
        { absId := 4, regions := [0], vals := [], projs := [.projLoans 9 svg_gTy [0]],
          waitsOn := [], edgeOutIds := [5], isImplicit := false, isPipe := true, noPureShr := true },
        svg_deref1_main0,
        { absId := 7, regions := [0], vals := [], projs := [.projLoans 10 svg_gTy [0]],
          waitsOn := [], edgeOutIds := [8], isImplicit := false, isPipe := true, noPureShr := true },
        svg_deref2_main0 ]
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem svg_Ω₈_raw_eq : svg_Ω₈_raw = svg_Ω₈ := by decide

private def svg_reorgB : ReorgGen svg_tps svg_Ω₇_a4 svg_Ω₈ := by
  have h1 : ReorgGen svg_tps svg_Ω₇_a4 svg_Ω₈_b1 := by
    let A3 : GRegionAbs :=
      { absId := 3, regions := [1], vals := [.borrowMut 4 (.ignored svg_gTy), .sym 7 (.tvar 0)],
        projs := [], waitsOn := [], edgeOutIds := [4], isImplicit := false, isPipe := false, noPureShr := true }
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₇_a4) (A := A3)
      (rels := [(9, .borrowMut 4 (.symB 9 svg_gTy))])
      rfl rfl rfl (by intro C hC _; revert C hC; decide) ?_ ?_ (.nil _) (by unfold GState.UniqueAbsAt; decide)
    · exact ReleaseAbsValsGen.mutBorrowPending (u := 9) (σ_new := 9) (τ_in := svg_gTy)
        (by decide) (by decide) (by decide) (Or.inl rfl) rfl rfl
        (ReleaseAbsValsGen.plain (by decide) (.nil _))
    · exact ⟨rfl, trivial⟩
  have h2 : ReorgGen svg_tps svg_Ω₈_b1 svg_Ω₈_b2 := by
    let A6 : GRegionAbs :=
      { absId := 6, regions := [1], vals := [.borrowMut 6 (.ignored svg_gTy), .sym 8 (.tvar 0)],
        projs := [], waitsOn := [], edgeOutIds := [7], isImplicit := false, isPipe := false, noPureShr := true }
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₈_b1) (A := A6)
      (rels := [(10, .borrowMut 6 (.symB 10 svg_gTy))])
      rfl rfl rfl (by intro C hC _; revert C hC; decide) ?_ ?_ (.nil _) (by unfold GState.UniqueAbsAt; decide)
    · exact ReleaseAbsValsGen.mutBorrowPending (u := 10) (σ_new := 10) (τ_in := svg_gTy)
        (by decide) (by decide) (by decide) (Or.inl rfl) rfl rfl
        (ReleaseAbsValsGen.plain (by decide) (.nil _))
    · exact ⟨rfl, trivial⟩
  have h3 : ReorgGen svg_tps svg_Ω₈_b2 svg_Ω₈_b3 :=
    ReorgGen.endMutBorrow (h_loan := .inVar (.var "g1") .hole) (h_borrow := .inVar (.unnamed 9) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun h => by cases h) (fun h => by cases h) (by simp [GHole.UniqueAbsIn, GHole.absId?])
      (by intro B hB p hp; revert B hB p hp; decide)
  have h4 : ReorgGen svg_tps svg_Ω₈_b3 svg_Ω₈_raw :=
    ReorgGen.endMutBorrow (h_loan := .inVar (.var "g2") .hole) (h_borrow := .inVar (.unnamed 10) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun h => by cases h) (fun h => by cases h) (by simp [GHole.UniqueAbsIn, GHole.absId?])
      (by intro B hB p hp; revert B hB p hp; decide)
  exact svg_Ω₈_raw_eq ▸ .trans h1 (.trans h2 (.trans h3 h4))

def svg_reorgAB : ReorgGen svg_tps svg_Ω₇ svg_Ω₈ :=
  .trans svg_reorgA svg_reorgB

-- Step 9: call u1 "guard_drop" [move g1]
private def svg_Ω₉_n : GState :=
  (svg_Ω₈.updateHole? (.inVar (.var "g1") .hole) (.bot svg_gTy)).getD svg_Ω₈
private def svg_drop1_abs : GRegionAbs :=
  { absId := 11, regions := [0], vals := [], projs := [.projBorrows 9 svg_gTy [0]],
    waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω₉_abs : GState := svg_Ω₉_n.pushAbs svg_drop1_abs
private def svg_Ω₉_u : GState :=
  (svg_Ω₉_abs.updateHole? (.inVar (.var "u1") .hole) (.sym 11 .unit)).getD svg_Ω₉_abs
private def svg_Ω₉ : GState := svg_Ω₉_u.setIdent (.unnamed 11) (.bot .unit)

private def svg_step9 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₈ (.call (.var "u1" .unit) "guard_drop" [.move (.var "g1" svg_gTy)]) [(.unit, svg_Ω₉)] := by
  have hg1 : EvalOpGen svg_tps svg_Ω₈ (.move (.var "g1" svg_gTy)) (.symB 9 svg_gTy) svg_Ω₉_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₈ [.move (.var "g1" svg_gTy)] [.symB 9 svg_gTy] svg_Ω₉_n :=
    EvalArgsGen.cons hg1 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₉_n [0] [.symB 9 svg_gTy] [svg_gTy] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.symProj (by decide) (by decide)
        (fun r hr => by simp [svg_gTy_region_zero r hr])
        (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide)) .nil
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen svg_tps ρ [.symB 9 svg_gTy] [svg_gTy]
      [] (if ρ == 0 then [.projBorrows 9 svg_gTy [0]] else []) []) := by
    intro ρ hρ; simp at hρ; subst hρ
    exact ⟨ProjInputsGen.cons (ProjInputGen.symProj (by decide) (by decide) (by decide) (by decide)) .nil⟩
  have hout : ProjOutputGen svg_tps svg_Ω₉_n .unit (.sym 11 .unit)
      (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl rfl
  have hinst : GInstSig svg_tps gGuardDropSig (fun _ => .tvar 0) id svg_Ω₉_n
      [.symB 9 svg_gTy] (.sym 11 .unit) [svg_drop1_abs] svg_Ω₉_abs := by
    refine GInstSig.mk (absIds := [11]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv; cases hc
    · intro v hv ℓ hc; simp at hv; subst hv
      rcases hc with hc | hc
      · simp [GVal.containsLoan] at hc
      · exact absurd hc (not_containsLoan_empty ℓ)
  have hupd : UpdatePlaceGen svg_Ω₉_abs (.var "u1" .unit) (.sym 11 .unit) (.bot .unit) svg_Ω₉_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gGuardDropSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 11)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [0] id) (by decide) hargs hinst hupd rfl

-- Step 10: call u2 "guard_drop" [move g2]
private def svg_Ω₁₀_n : GState :=
  (svg_Ω₉.updateHole? (.inVar (.var "g2") .hole) (.bot svg_gTy)).getD svg_Ω₉
private def svg_drop2_abs : GRegionAbs :=
  { absId := 12, regions := [0], vals := [], projs := [.projBorrows 10 svg_gTy [0]],
    waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω₁₀_abs : GState := svg_Ω₁₀_n.pushAbs svg_drop2_abs
private def svg_Ω₁₀_u : GState :=
  (svg_Ω₁₀_abs.updateHole? (.inVar (.var "u2") .hole) (.sym 12 .unit)).getD svg_Ω₁₀_abs
def svg_Ω₁₀ : GState := svg_Ω₁₀_u.setIdent (.unnamed 12) (.bot .unit)

private def svg_step10 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₉ (.call (.var "u2" .unit) "guard_drop" [.move (.var "g2" svg_gTy)]) [(.unit, svg_Ω₁₀)] := by
  have hg2 : EvalOpGen svg_tps svg_Ω₉ (.move (.var "g2" svg_gTy)) (.symB 10 svg_gTy) svg_Ω₁₀_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen svg_tps svg_Ω₉ [.move (.var "g2" svg_gTy)] [.symB 10 svg_gTy] svg_Ω₁₀_n :=
    EvalArgsGen.cons hg2 (.nil _)
  have hwt : WellTypedArgsGen svg_tps svg_Ω₁₀_n [0] [.symB 10 svg_gTy] [svg_gTy] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.symProj (by decide) (by decide)
        (fun r hr => by simp [svg_gTy_region_zero r hr])
        (by decide) (Or.inr (Or.inl rfl)) (by decide) (by decide)) .nil
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen svg_tps ρ [.symB 10 svg_gTy] [svg_gTy]
      [] (if ρ == 0 then [.projBorrows 10 svg_gTy [0]] else []) []) := by
    intro ρ hρ; simp at hρ; subst hρ
    exact ⟨ProjInputsGen.cons (ProjInputGen.symProj (by decide) (by decide) (by decide) (by decide)) .nil⟩
  have hout : ProjOutputGen svg_tps svg_Ω₁₀_n .unit (.sym 12 .unit)
      (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl rfl
  have hinst : GInstSig svg_tps gGuardDropSig (fun _ => .tvar 0) id svg_Ω₁₀_n
      [.symB 10 svg_gTy] (.sym 12 .unit) [svg_drop2_abs] svg_Ω₁₀_abs := by
    refine GInstSig.mk (absIds := [12]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv ℓ hc; simp at hv; subst hv; cases hc
    · intro v hv ℓ hc; simp at hv; subst hv
      rcases hc with hc | hc
      · simp [GVal.containsLoan] at hc
      · exact absurd hc (not_containsLoan_empty ℓ)
  have hupd : UpdatePlaceGen svg_Ω₁₀_abs (.var "u2" .unit) (.sym 12 .unit) (.bot .unit) svg_Ω₁₀_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gGuardDropSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 12)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp only [svg_tps, swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb)
    (svg_validTyInst_guard [0] id) (by decide) hargs hinst hupd rfl

-- Step 11: ReorgGen after guard_drop (end drop1, pipe1, main0_1, drop2, pipe2, main0_2)
private def svg_Ω₁₁_c1 : GState :=
  (((svg_Ω₁₀.removeAbs 11).updateAbsProjs 4 []).removeWaitsOnAll 11)
private def svg_Ω₁₁_c2 : GState :=
  ((svg_Ω₁₁_c1.removeAbs 4).removeWaitsOnAll 4)
private def svg_Ω₁₁_c3 : GState :=
  (((svg_Ω₁₁_c2.removeAbs 5).updateAbsProjs 1 []).removeWaitsOnAll 5)
private def svg_Ω₁₁_c4 : GState :=
  (((svg_Ω₁₁_c3.removeAbs 12).updateAbsProjs 7 []).removeWaitsOnAll 12)
private def svg_Ω₁₁_c5 : GState :=
  ((svg_Ω₁₁_c4.removeAbs 7).removeWaitsOnAll 7)
private def svg_Ω₁₁_raw : GState :=
  (((svg_Ω₁₁_c5.removeAbs 8).updateAbsProjs 2 []).removeWaitsOnAll 8)

def svg_Ω₁₁ : GState :=
  { env :=
      [ (.var "m1", .bot svg_mTy), (.var "m2", .bot svg_mTy),
        (.var "g1", .bot svg_gTy), (.var "g2", .bot svg_gTy),
        (.var "gm1", .bot svg_gm1Ty), (.var "gm2", .bot svg_gm2Ty),
        (.var "p1", .bot svg_p1Ty), (.var "p2", .bot svg_p2Ty),
        (.var "u3", .sym 6 .unit), (.var "u1", .sym 11 .unit), (.var "u2", .sym 12 .unit),
        (.var "ret", .bot .unit),
        (.unnamed 0, .bot svg_gTy), (.unnamed 1, .bot svg_gTy),
        (.unnamed 2, .bot svg_gm1Ty), (.unnamed 3, .bot svg_p1Ty),
        (.unnamed 4, .bot svg_gm2Ty), (.unnamed 5, .bot svg_p2Ty),
        (.unnamed 6, .bot .unit),
        (.unnamed 7, .bot (.refMut 0 (.tvar 0))), (.unnamed 8, .bot (.refMut 0 (.tvar 0))),
        (.unnamed 9, .bot (.refMut 0 svg_gTy)), (.unnamed 10, .bot (.refMut 0 svg_gTy)),
        (.unnamed 11, .bot .unit), (.unnamed 12, .bot .unit) ]
    abs :=
      [ { absId := 0, regions := [0],
          vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner,
                   .loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)],
          projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false },
        { svg_lock1_abs with projs := [] },
        { svg_lock2_abs with projs := [] } ]
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem svg_Ω₁₁_raw_eq : svg_Ω₁₁_raw = svg_Ω₁₁ := rfl

def svg_reorgC : ReorgGen svg_tps svg_Ω₁₀ svg_Ω₁₁ := by
  have h1 : ReorgGen svg_tps svg_Ω₁₀ svg_Ω₁₁_c1 := by
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₁₀) (A := svg_drop1_abs)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial ?_ (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsProjsGen.projBorrows (ancId := 4) (pre := []) (suf := [])
      rfl (by unfold GState.UniqueAbsAt; decide) rfl (fun _ hp => by cases hp)
      (fun B hB hne p hp => by revert B hB hne p hp; decide)
      rfl rfl (by decide) (Or.inl rfl) (.nil _)
  have h2 : ReorgGen svg_tps svg_Ω₁₁_c1 svg_Ω₁₁_c2 := by
    let A4 : GRegionAbs :=
      { absId := 4, regions := [0], vals := [], projs := [],
        waitsOn := [], edgeOutIds := [5], isImplicit := false, isPipe := true, noPureShr := true }
    exact ReorgGen.endAbstractionNested (Ω := svg_Ω₁₁_c1) (A := A4)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial (.nil _) (by unfold GState.UniqueAbsAt; decide)
  have h3 : ReorgGen svg_tps svg_Ω₁₁_c2 svg_Ω₁₁_c3 := by
    let A5 : GRegionAbs :=
      { absId := 5, regions := [0], vals := [], projs := [.projBorrows 2 svg_gTy [0]],
        waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := true }
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₁₁_c2) (A := A5)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial ?_ (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsProjsGen.projBorrows (ancId := 1) (pre := []) (suf := [])
      rfl (by unfold GState.UniqueAbsAt; decide) rfl (fun _ hp => by cases hp)
      (fun B hB hne p hp => by revert B hB hne p hp; decide)
      rfl rfl (by decide) (Or.inl rfl) (.nil _)
  have h4 : ReorgGen svg_tps svg_Ω₁₁_c3 svg_Ω₁₁_c4 := by
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₁₁_c3) (A := svg_drop2_abs)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial ?_ (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsProjsGen.projBorrows (ancId := 7) (pre := []) (suf := [])
      rfl (by unfold GState.UniqueAbsAt; decide) rfl (fun _ hp => by cases hp)
      (fun B hB hne p hp => by revert B hB hne p hp; decide)
      rfl rfl (by decide) (Or.inl rfl) (.nil _)
  have h5 : ReorgGen svg_tps svg_Ω₁₁_c4 svg_Ω₁₁_c5 := by
    let A7 : GRegionAbs :=
      { absId := 7, regions := [0], vals := [], projs := [],
        waitsOn := [], edgeOutIds := [8], isImplicit := false, isPipe := true, noPureShr := true }
    exact ReorgGen.endAbstractionNested (Ω := svg_Ω₁₁_c4) (A := A7)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial (.nil _) (by unfold GState.UniqueAbsAt; decide)
  have h6 : ReorgGen svg_tps svg_Ω₁₁_c5 svg_Ω₁₁_raw := by
    let A8 : GRegionAbs :=
      { absId := 8, regions := [0], vals := [], projs := [.projBorrows 4 svg_gTy [0]],
        waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := true }
    refine ReorgGen.endAbstractionNested (Ω := svg_Ω₁₁_c5) (A := A8)
      rfl rfl rfl (by intro C hC _; revert C hC; decide) (.nil _) trivial ?_ (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsProjsGen.projBorrows (ancId := 2) (pre := []) (suf := [])
      rfl (by unfold GState.UniqueAbsAt; decide) rfl (fun _ hp => by cases hp)
      (fun B hB hne p hp => by revert B hB hne p hp; decide)
      rfl rfl (by decide) (Or.inl rfl) (.nil _)
  exact svg_Ω₁₁_raw_eq ▸ .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 h6))))

-- Step 12: ret := (); ret
private def svg_Ω₁₂_u : GState :=
  (svg_Ω₁₁.updateHole? (.inVar (.var "ret") .hole) .unit).getD svg_Ω₁₁
def svg_Ω_exit : GState := svg_Ω₁₂_u.setIdent (.unnamed 13) (.bot .unit)

private def svg_step12 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₁₁ (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret) [(.ret, svg_Ω_exit)] := by
  have hev : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
      svg_Ω₁₁ (.assign (.var "ret" .unit) (.op (.lit .unit))) [(.unit, svg_Ω_exit)] := by
    refine SymEvalStmtGen.assign (u := 13) (.op EvalOpGen.unit) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.seq hev (SymEvalContGen.consUnit (SymEvalStmtGen.ret svg_Ω_exit) (.nil .ret))

private def svg_eval_raw : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₀ swapViaGuardsGenDecl.body [(.ret, svg_Ω_exit)] := by
  have h10 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs svg_Ω₉
      (.seq (.call (.var "u2" .unit) "guard_drop" [.move (.var "g2" svg_gTy)])
        (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret))
      [(.ret, svg_Ω_exit)] :=
    SymEvalStmtGen.seq
      (SymEvalStmtGen.postReorg svg_step10
        (fun p hp => by simp at hp; subst hp; exact ⟨(.unit, svg_Ω₁₁), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorgC⟩⟩)
        (fun q hq => by simp at hq; subst hq; exact ⟨(.unit, svg_Ω₁₀), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorgC⟩⟩))
      (SymEvalContGen.consUnit svg_step12 (.nil _))
  have h9 := SymEvalStmtGen.seq svg_step9 (SymEvalContGen.consUnit h10 (.nil _))
  have h7 : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs svg_Ω₆
      (.seq (.call (.var "u3" .unit) "mem_swap" [.move (.var "p1" svg_p1Ty), .move (.var "p2" svg_p2Ty)])
        (.seq (.call (.var "u1" .unit) "guard_drop" [.move (.var "g1" svg_gTy)])
          (.seq (.call (.var "u2" .unit) "guard_drop" [.move (.var "g2" svg_gTy)])
            (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret))))
      [(.ret, svg_Ω_exit)] :=
    SymEvalStmtGen.seq
      (SymEvalStmtGen.postReorg svg_step7
        (fun p hp => by simp at hp; subst hp; exact ⟨(.unit, svg_Ω₈), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorgAB⟩⟩)
        (fun q hq => by simp at hq; subst hq; exact ⟨(.unit, svg_Ω₇), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorgAB⟩⟩))
      (SymEvalContGen.consUnit h9 (.nil _))
  have h6 := SymEvalStmtGen.seq svg_step6 (SymEvalContGen.consUnit h7 (.nil _))
  have h5 := SymEvalStmtGen.seq svg_step5 (SymEvalContGen.consUnit h6 (.nil _))
  have h4 := SymEvalStmtGen.seq svg_step4 (SymEvalContGen.consUnit h5 (.nil _))
  have h3 := SymEvalStmtGen.seq svg_step3 (SymEvalContGen.consUnit h4 (.nil _))
  have h2 := SymEvalStmtGen.seq svg_step2 (SymEvalContGen.consUnit h3 (.nil _))
  exact SymEvalStmtGen.seq svg_step1 (SymEvalContGen.consUnit h2 (.nil _))

-- Step 13: Final state relation svg_Ω_exit ≤_gen Ω₁
private def svg_Ω_u6_raw : GState :=
  ((((((svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)).eraseIdent (.unnamed 4)).eraseIdent (.unnamed 5)).eraseIdent (.unnamed 6)

private def svg_Ω_u6 : GState :=
  { env :=
      [ (.var "m1", .bot svg_mTy), (.var "m2", .bot svg_mTy),
        (.var "g1", .bot svg_gTy), (.var "g2", .bot svg_gTy),
        (.var "gm1", .bot svg_gm1Ty), (.var "gm2", .bot svg_gm2Ty),
        (.var "p1", .bot svg_p1Ty), (.var "p2", .bot svg_p2Ty),
        (.var "u3", .sym 6 .unit), (.var "u1", .sym 11 .unit), (.var "u2", .sym 12 .unit),
        (.var "ret", .unit),
        (.unnamed 7, .bot (.refMut 0 (.tvar 0))), (.unnamed 8, .bot (.refMut 0 (.tvar 0))),
        (.unnamed 9, .bot (.refMut 0 svg_gTy)), (.unnamed 10, .bot (.refMut 0 svg_gTy)),
        (.unnamed 11, .bot .unit), (.unnamed 12, .bot .unit), (.unnamed 13, .bot .unit) ]
    abs := svg_Ω₁₁.abs
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem svg_Ω_u6_raw_eq : svg_Ω_u6_raw = svg_Ω_u6 := by decide

private def svg_rel_vars1 : StateRelGen svg_tps svg_Ω_exit svg_Ω_u6 := by
  have hu0 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := svg_Ω_exit) 0 (.bot svg_gTy) rfl rfl
  have hu1 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := svg_Ω_exit.eraseIdent (.unnamed 0)) 1 (.bot svg_gTy) rfl rfl
  have hu2 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := (svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)) 2 (.bot svg_gm1Ty) rfl rfl
  have hu3 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := ((svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)) 3 (.bot svg_p1Ty) rfl rfl
  have hu4 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := (((svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)) 4 (.bot svg_gm2Ty) rfl rfl
  have hu5 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := ((((svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)).eraseIdent (.unnamed 4)) 5 (.bot svg_p2Ty) rfl rfl
  have hu6 := stateRel_clearUnnamedEmpty (tps := svg_tps) (Ω := (((((svg_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)).eraseIdent (.unnamed 4)).eraseIdent (.unnamed 5)) 6 (.bot .unit) rfl rfl
  exact svg_Ω_u6_raw_eq ▸ .trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hu4 (.trans hu5 hu6)))))

private def svg_Ω_u7 : GState := svg_Ω_u6.eraseIdent (.unnamed 7)
private def svg_Ω_u8 : GState := svg_Ω_u7.eraseIdent (.unnamed 8)
private def svg_Ω_u9 : GState := svg_Ω_u8.eraseIdent (.unnamed 9)
private def svg_Ω_u10 : GState := svg_Ω_u9.eraseIdent (.unnamed 10)
private def svg_Ω_u11 : GState := svg_Ω_u10.eraseIdent (.unnamed 11)
private def svg_Ω_u12 : GState := svg_Ω_u11.eraseIdent (.unnamed 12)
private def svg_Ω_u13 : GState := svg_Ω_u12.eraseIdent (.unnamed 13)
private def svg_Ω_cu3 : GState :=
  (svg_Ω_u13.updateHole? (.inVar (.var "u3") .hole) (.bot .unit)).getD svg_Ω_u13
private def svg_Ω_cu1 : GState :=
  (svg_Ω_cu3.updateHole? (.inVar (.var "u1") .hole) (.bot .unit)).getD svg_Ω_cu3
private def svg_Ω_cu2_raw : GState :=
  (svg_Ω_cu1.updateHole? (.inVar (.var "u2") .hole) (.bot .unit)).getD svg_Ω_cu1

private def svg_Ω_clean_vars : GState :=
  { env :=
      [ (.var "m1", .bot svg_mTy), (.var "m2", .bot svg_mTy),
        (.var "g1", .bot svg_gTy), (.var "g2", .bot svg_gTy),
        (.var "gm1", .bot svg_gm1Ty), (.var "gm2", .bot svg_gm2Ty),
        (.var "p1", .bot svg_p1Ty), (.var "p2", .bot svg_p2Ty),
        (.var "u3", .bot .unit), (.var "u1", .bot .unit), (.var "u2", .bot .unit),
        (.var "ret", .unit) ]
    abs := svg_Ω₁₁.abs
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem svg_Ω_cu2_raw_eq : svg_Ω_cu2_raw = svg_Ω_clean_vars := by decide

private def svg_rel_vars2 : StateRelGen svg_tps svg_Ω_u6 svg_Ω_clean_vars := by
  have hu7 : StateRelGen svg_tps svg_Ω_u6 svg_Ω_u7 :=
    stateRel_clearUnnamedEmpty 7 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  have hu8 : StateRelGen svg_tps svg_Ω_u7 svg_Ω_u8 :=
    stateRel_clearUnnamedEmpty 8 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  have hu9 : StateRelGen svg_tps svg_Ω_u8 svg_Ω_u9 :=
    stateRel_clearUnnamedEmpty 9 (.bot (.refMut 0 svg_gTy)) rfl rfl
  have hu10 : StateRelGen svg_tps svg_Ω_u9 svg_Ω_u10 :=
    stateRel_clearUnnamedEmpty 10 (.bot (.refMut 0 svg_gTy)) rfl rfl
  have hu11 : StateRelGen svg_tps svg_Ω_u10 svg_Ω_u11 :=
    stateRel_clearUnnamedEmpty 11 (.bot .unit) rfl rfl
  have hu12 : StateRelGen svg_tps svg_Ω_u11 svg_Ω_u12 :=
    stateRel_clearUnnamedEmpty 12 (.bot .unit) rfl rfl
  have hu13 : StateRelGen svg_tps svg_Ω_u12 svg_Ω_u13 :=
    stateRel_clearUnnamedEmpty 13 (.bot .unit) rfl rfl
  have hcu3 : StateRelGen svg_tps svg_Ω_u13 svg_Ω_cu3 :=
    .trans
      (StateRelGen.moveValue (h := .inVar (.var "u3") .hole) (u := 14) (τ := .unit)
        rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl)
      (stateRel_clearUnnamedEmpty 14 (.sym 6 .unit) rfl rfl)
  have hcu1 : StateRelGen svg_tps svg_Ω_cu3 svg_Ω_cu1 :=
    .trans
      (StateRelGen.moveValue (h := .inVar (.var "u1") .hole) (u := 14) (τ := .unit)
        rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl)
      (stateRel_clearUnnamedEmpty 14 (.sym 11 .unit) rfl rfl)
  have hcu2 : StateRelGen svg_tps svg_Ω_cu1 svg_Ω_cu2_raw :=
    .trans
      (StateRelGen.moveValue (h := .inVar (.var "u2") .hole) (u := 14) (τ := .unit)
        rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl)
      (stateRel_clearUnnamedEmpty 14 (.sym 12 .unit) rfl rfl)
  exact svg_Ω_cu2_raw_eq ▸ .trans hu7 (.trans hu8 (.trans hu9 (.trans hu10 (.trans hu11
    (.trans hu12 (.trans hu13 (.trans hcu3 (.trans hcu1 hcu2))))))))

private def svg_A_m13 : GRegionAbs :=
  { absId := 13, regions := [0],
    vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner, .loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)],
    projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def svg_Ω_m1_pre : GState := ((svg_Ω_clean_vars.removeAbs 0).removeAbs 1).pushAbs svg_A_m13
private def svg_A_m0 : GRegionAbs :=
  { absId := 0, regions := [0],
    vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner, .loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)],
    projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
def svg_Ω_m2_pre : GState := ((svg_Ω_m1_pre.removeAbs 13).removeAbs 2).pushAbs svg_A_m0
private def svg_Ω_es2_pre : GState :=
  (svg_Ω_m2_pre.updateHole? (.inAbs 0 2 .hole) (.sym 0 svg_mInner)).getD svg_Ω_m2_pre
def svg_Ω_es3_pre : GState :=
  (svg_Ω_es2_pre.updateHole? (.inAbs 0 3 .hole) (.sym 1 svg_mInner)).getD svg_Ω_es2_pre
private def svg_Ω_es3 : GState :=
  (svg_Ω_es3_pre.updateHole? (.inVar (.var "ret") .hole) (.sym 13 .unit)).getD svg_Ω_es3_pre
private def svg_Ω_cl0 : GState :=
  svg_Ω_es3.updateAbsVals 0 [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner, .sym 1 svg_mInner]
private def svg_Ω_cl1 : GState :=
  svg_Ω_cl0.updateAbsVals 0 [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner]

private def svg_rel_pre : StateRelGen svg_tps svg_Ω_clean_vars svg_Ω_m2_pre := by
  let A0c : GRegionAbs :=
    { absId := 0, regions := [0],
      vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner,
               .loanShr 2 (.sym 0 svg_mInner), .loanShr 3 (.sym 1 svg_mInner)],
      projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
  let A1c : GRegionAbs := { svg_lock1_abs with projs := [] }
  let A2c : GRegionAbs := { svg_lock2_abs with projs := [] }
  have habs0 : svg_Ω_clean_vars.abs = [A0c, A1c, A2c] := by decide
  have hm1 : StateRelGen svg_tps svg_Ω_clean_vars svg_Ω_m1_pre := by
    refine StateRelGen.mergeAbs (Ω_l := svg_Ω_clean_vars) (A₀ := A0c) (A₁ := A1c) (A := svg_A_m13)
      (by decide) (by decide) (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact MergeAbsGen.sharedCancel (v := .sym 0 svg_mInner) (pre₁ := []) (suf₁ := []) (by decide) rfl
        (MergeAbsGen.union _ _ 13 ⟨by decide, by decide⟩ ⟨rfl, rfl⟩)
    · intro ℓ h1 _
      have hℓ : ℓ = 2 := by
        simp [A1c, svg_lock1_abs, GRegionAbs.containsBorrowShrRes, GVal.containsBorrowShrRes] at h1
        exact h1
      subst hℓ; decide
    · intro ℓ h0 _
      simp [A0c, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro ℓ h0 _
      simp [A0c, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro _ _ _ _ _ h _; cases h
    · intro _ h; cases h
    · decide
    · decide
    · decide
    · intro C hC _ _
      rw [habs0] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;> decide
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs0] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;> simp [A0c, A1c, A2c] at hp
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs0] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;> simp [A0c, A1c, A2c] at hp
    · intro p hp; cases hp
    · intro p hp; cases hp
    · rfl
    · rfl
  have habs1 : svg_Ω_m1_pre.abs = [A2c, svg_A_m13] := by decide
  have hm2 : StateRelGen svg_tps svg_Ω_m1_pre svg_Ω_m2_pre := by
    refine StateRelGen.mergeAbs (Ω_l := svg_Ω_m1_pre) (A₀ := svg_A_m13) (A₁ := A2c) (A := svg_A_m0)
      (by decide) (by decide) (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact MergeAbsGen.sharedCancel (v := .sym 1 svg_mInner) (pre₁ := []) (suf₁ := []) (by decide) rfl
        (MergeAbsGen.union _ _ 0 ⟨by decide, by decide⟩ ⟨rfl, rfl⟩)
    · intro ℓ h1 _
      have hℓ : ℓ = 3 := by
        simp [A2c, svg_lock2_abs, GRegionAbs.containsBorrowShrRes, GVal.containsBorrowShrRes] at h1
        exact h1
      subst hℓ; decide
    · intro ℓ h0 _
      simp [svg_A_m13, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro ℓ h0 _
      simp [svg_A_m13, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro _ _ _ _ _ h _; cases h
    · intro _ h; cases h
    · decide
    · decide
    · decide
    · intro C hC _ _
      rw [habs1] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> decide
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs1] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> simp [A2c, svg_A_m13] at hp
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs1] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> simp [A2c, svg_A_m13] at hp
    · intro p hp; cases hp
    · intro p hp; cases hp
    · rfl
    · rfl
  exact .trans hm1 hm2

def svg_rel_exit_to_pre : StateRelGen svg_tps svg_Ω_exit svg_Ω_m2_pre :=
  .trans svg_rel_vars1 (.trans svg_rel_vars2 svg_rel_pre)

def svg_reorg_post : ReorgGen svg_tps svg_Ω_m2_pre svg_Ω_es3_pre := by
  have hes2 : ReorgGen svg_tps svg_Ω_m2_pre svg_Ω_es2_pre :=
    ReorgGen.endSharedLoan (h := .inAbs 0 2 .hole) rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (by simp [GHole.UniqueAbsIn, GHole.absId?, GState.UniqueAbsAt]; decide)
  have hes3 : ReorgGen svg_tps svg_Ω_es2_pre svg_Ω_es3_pre :=
    ReorgGen.endSharedLoan (h := .inAbs 0 3 .hole) rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (by simp [GHole.UniqueAbsIn, GHole.absId?, GState.UniqueAbsAt]; decide)
  exact .trans hes2 hes3

private def svg_eval : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
    svg_Ω₀ swapViaGuardsGenDecl.body [(.ret, svg_Ω_es3_pre)] :=
  let hj : SymEvalStmtGen svg_tps flagshipGProg gMutexGuardExternSigs
      svg_Ω₀ swapViaGuardsGenDecl.body [(.ret, svg_Ω_m2_pre)] :=
    SymEvalStmtGen.join svg_eval_raw
      (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨(.ret, svg_Ω_m2_pre), List.mem_singleton.mpr rfl, rfl, ⟨svg_rel_exit_to_pre⟩⟩)
      (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact ⟨(.ret, svg_Ω_exit), List.mem_singleton.mpr rfl, rfl, ⟨svg_rel_exit_to_pre⟩⟩)
  SymEvalStmtGen.postReorg hj
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨(.ret, svg_Ω_es3_pre), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorg_post⟩⟩)
    (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨(.ret, svg_Ω_m2_pre), List.mem_singleton.mpr rfl, rfl, ⟨svg_reorg_post⟩⟩)

private def svg_rel_final : StateRelGen svg_tps svg_Ω_es3_pre svg_Ω_cl1 := by
  have hsym : StateRelGen svg_tps svg_Ω_es3_pre svg_Ω_es3 :=
    StateRelGen.toSymbolic (h := .inVar (.var "ret") .hole) (σ := 13) (τ := .unit)
      rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl
      (by simp [GHole.UniqueAbsIn, GHole.absId?])
  have hcl0 : StateRelGen svg_tps svg_Ω_es3 svg_Ω_cl0 :=
    StateRelGen.absClearValue (A := { svg_A_m0 with vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner, .sym 0 svg_mInner, .sym 1 svg_mInner] })
      (pre := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner]) (v := .sym 0 svg_mInner)
      (suf := [.sym 1 svg_mInner]) rfl (by decide) rfl (by unfold GState.UniqueAbsAt; decide)
  have hcl1 : StateRelGen svg_tps svg_Ω_cl0 svg_Ω_cl1 :=
    StateRelGen.absClearValue (A := { svg_A_m0 with vals := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner, .sym 1 svg_mInner] })
      (pre := [.borrowShr 0 svg_mInner, .borrowShr 1 svg_mInner]) (v := .sym 1 svg_mInner)
      (suf := []) rfl (by decide) rfl (by unfold GState.UniqueAbsAt; decide)
  exact .trans hsym (.trans hcl0 hcl1)

private def svg_A_sig_f : List GRegionAbs :=
  buildGenAbsList swapViaGuardsGenDecl [0] [] []
    (fun r => ((svg_A_ext r).1, (svg_A_ext r).2)) svg_P_ext svg_M_ext (fun _ => []) (fun _ => [])

def svgFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars swapViaGuardsGenDecl.params).bindBotVars
    swapViaGuardsGenDecl.locals).setIdent (.var swapViaGuardsGenDecl.retVar) (.sym 13 .unit)).pushAbsList svg_A_sig_f

def svgFinal :
    FinalSymGen swapViaGuardsGenDecl [0] svg_A_ext svg_P_ext svg_M_ext svg_Ω₀ svg_Ω_es3_pre svgFinalState := by
  have hret_of : ∀ Ω (hf : Ω.FreshSym 13),
      ProjOutputGen svg_tps Ω .unit (.sym 13 .unit) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    fun _ hf => ProjOutputGen.symbolic rfl hf
  refine FinalSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
    (impLinks := fun _ => []) (v_out := .sym 13 .unit) (A_sig := svg_A_sig_f)
    rfl rfl (by decide) (fun p hp => by simp [swapViaGuardsGenDecl, GFunDecl.implicitRegions] at hp)
    (hret_of svg_Ω₀ rfl) (hret_of svg_Ω_es3_pre rfl)
    (fun p hp => by simp [swapViaGuardsGenDecl, GFunDecl.implicitRegions] at hp)
    (fun _ _ => rfl) rfl rfl ?_
  exact stateRel_cast (by decide) svg_rel_final

def svgReorgHint (Ω₀ Ω₁ : GState) : Option (ReorgGen swapViaGuardsGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = svg_Ω₇ then
    if h1 : Ω₁ = svg_Ω₈ then some (h0 ▸ h1 ▸ svg_reorgAB) else none
  else if h0 : Ω₀ = svg_Ω₁₀ then
    if h1 : Ω₁ = svg_Ω₁₁ then some (h0 ▸ h1 ▸ svg_reorgC) else none
  else if h0 : Ω₀ = svg_Ω_m2_pre then
    if h1 : Ω₁ = svg_Ω_es3_pre then some (h0 ▸ h1 ▸ svg_reorg_post) else none
  else none

@[simp] theorem svgReorgHint_7_8 :
    svgReorgHint svg_Ω₇ svg_Ω₈ = some svg_reorgAB := by
  simp only [svgReorgHint, dite_true]

@[simp] theorem svgReorgHint_10_11 :
    svgReorgHint svg_Ω₁₀ svg_Ω₁₁ = some svg_reorgC := by
  have hne : svg_Ω₁₀ ≠ svg_Ω₇ := fun h => by
    have := congrArg (fun Ω => Ω.lookupIdent? (.unnamed 12)) h
    cases this
  simp only [svgReorgHint, hne, dite_false, dite_true]

@[simp] theorem svgReorgHint_post :
    svgReorgHint svg_Ω_m2_pre svg_Ω_es3_pre = some svg_reorg_post := by
  have hne1 : svg_Ω_m2_pre ≠ svg_Ω₇ := fun h => by
    have := congrArg (fun Ω => Ω.lookupAbs? 4) h
    cases this
  have hne2 : svg_Ω_m2_pre ≠ svg_Ω₁₀ := fun h => by
    have := congrArg (fun Ω => Ω.lookupIdent? (.unnamed 12)) h
    cases this
  simp only [svgReorgHint, hne1, hne2, dite_false, dite_true]

def svgRelHint (Ω₀ Ω₁ : GState) : Option (StateRelGen swapViaGuardsGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = svg_Ω_exit then
    if h1 : Ω₁ = svg_Ω_m2_pre then some (h0 ▸ h1 ▸ svg_rel_exit_to_pre) else none
  else none

@[simp] theorem svgRelHint_exit_pre :
    svgRelHint svg_Ω_exit svg_Ω_m2_pre = some svg_rel_exit_to_pre := by
  simp only [svgRelHint, dite_true]

def svgFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen swapViaGuardsGenDecl [0] svg_A_ext svg_P_ext svg_M_ext svg_Ω₀ Ω' Ω₁) :=
  if h : Ω' = svg_Ω_es3_pre then some (h ▸ ⟨svgFinalState, svgFinal⟩) else none

@[simp] theorem svgFinalHint_exit :
    svgFinalHint svg_Ω_es3_pre = some ⟨svgFinalState, svgFinal⟩ := by
  simp only [svgFinalHint, dite_true]

def swapViaGuardsGenDeriv : GenDeriv flagshipGProg gMutexGuardExternSigs swapViaGuardsGenDecl := by
  refine GenDeriv.mk svg_init svg_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨svgFinalState, rfl, ⟨svgFinal⟩⟩

theorem swapViaGuardsGen_borrowChecksGen :
    BorrowChecksGen flagshipGProg gMutexGuardExternSigs swapViaGuardsGenDecl :=
  ⟨swapViaGuardsGenDeriv⟩

/-! ## Section 7: Definitional Alignment of `GenDeriv` Indices with Hint Types -/

private theorem idGenDeriv_indices_eq :
    (match idGenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([], id_A_ext, id_P_ext, id_M_ext, id_Ω₀) := rfl

private theorem swapGenDeriv_indices_eq :
    (match swapGenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([0], swap_A_ext, swap_P_ext, swap_M_ext, swap_Ω₀) := rfl

private theorem fMut2GenDeriv_indices_eq :
    (match fMut2GenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([0, 1], fMut2_A_ext, fMut2_P_ext, fMut2_M_ext, fMut2_Ω₀) := rfl

private theorem chooseGenDeriv_indices_eq :
    (match chooseGenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([0], choose_A_ext, choose_P_ext, choose_M_ext, choose_Ω₀) := rfl

private theorem swapViaGuardsGenDeriv_indices_eq :
    (match swapViaGuardsGenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([0], svg_A_ext, svg_P_ext, svg_M_ext, svg_Ω₀) := rfl

end LeanDev.LLBCSharp.Generic.Decls