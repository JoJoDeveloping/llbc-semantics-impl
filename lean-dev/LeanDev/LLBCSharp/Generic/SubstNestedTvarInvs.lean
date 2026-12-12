import LeanDev.LLBCSharp.Generic.SubstNestedTvarInitFinal

/-!
# 2-Tier Nested `&mut` in `T` — State Invariants & `substSymB` Lowering (`Generic/SubstNestedTvarInvs.lean`)

`ImplicitProjSymsNodup`, `ExplicitLoansDisjoint` preservation, and `substSymB` state-update lemmas.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

/-! ## Section 2: `StateRelGen` Lowering, `ImplicitProjSymsNodup`, & Invariant Preservation -/

section Nested2StateRel

def GAbsProj.projBorrowsSym? : GAbsProj → Option LLBCSharp.SymId
  | .projBorrows σ _ _ => some σ
  | _ => none

def GAbsProj.projLoansSym? : GAbsProj → Option LLBCSharp.SymId
  | .projLoans σ _ _ => some σ
  | _ => none

def ImplicitProjSymsNodup (Ω : GState) : Prop :=
  ∀ A ∈ Ω.abs, A.isImplicit = true →
    (A.projs.filterMap GAbsProj.projBorrowsSym?).Nodup ∧
    (A.projs.filterMap GAbsProj.projLoansSym?).Nodup

theorem mem_of_lookup_eq_some_n2 {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    dsimp only [List.lookup] at h
    cases hk : k == a
    · rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_n2 rest h)
    · rw [hk] at h; cases h; have := beq_iff_eq.mp hk; subst this; exact List.mem_cons_self

private theorem lookupHole?_some_inVar_iff_n2 {Ω : GState} {id : LLBCSharp.Ident} {vh : GHole}
    {v : GVal} :
    Ω.lookupHole? (.inVar id vh) = some v ↔
      ∃ v₀, Ω.lookupIdent? id = some v₀ ∧ vh.lookupVal? v₀ = some v := by
  dsimp only [GState.lookupHole?]
  cases h : Ω.lookupIdent? id with
  | none => simp
  | some v₀ => simp

theorem updateHole?_inVar_iff_n2 {Ω Ω' : GState} {id : LLBCSharp.Ident} {vh : GHole}
    {w : GVal} :
    Ω.updateHole? (.inVar id vh) w = some Ω' ↔
      ∃ v₀ v₀', Ω.lookupIdent? id = some v₀ ∧ vh.updateVal? v₀ w = some v₀' ∧
        Ω' = Ω.setIdent id v₀' := by
  dsimp only [GState.updateHole?]
  cases h : Ω.lookupIdent? id with
  | none => simp
  | some v₀ =>
    dsimp only [Option.bind]
    cases hu : vh.updateVal? v₀ w with
    | none =>
      exact ⟨(fun hc => by cases hc), (fun ⟨w₀, _, h', hu', _⟩ => by
        have heq : v₀ = w₀ := Option.some.inj h'
        subst heq; rw [hu] at hu'; cases hu')⟩
    | some v₀' =>
      exact ⟨(fun heq => ⟨v₀, v₀', rfl, hu, (Option.some.inj heq).symm⟩),
        (fun ⟨w₀, w₀', h', hu', heq⟩ => by
          have e1 : v₀ = w₀ := Option.some.inj h'
          subst e1; rw [hu] at hu'
          have e2 : v₀' = w₀' := Option.some.inj hu'
          subst e2; exact congrArg some heq.symm)⟩

theorem find?_implicit_unique_n2 {tps : List TyParamDecl}
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.noBorrows = false → tp₁.implicitRegion = some r →
      tp₂.noBorrows = false → tp₂.implicitRegion = some r → tp₁ = tp₂)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp) :
    tps.find? (fun x => !x.noBorrows && (x.implicitRegion == some r_tp)) = some tp := by
  cases hfind : tps.find? (fun x => !x.noBorrows && (x.implicitRegion == some r_tp)) with
  | none =>
    exfalso
    have hp : (!tp.noBorrows && (tp.implicitRegion == some r_tp)) = true := by simp [hnb, hreg]
    exact (List.find?_eq_none.mp hfind) tp htp hp |> fun hc => by cases hc
  | some tp' =>
    have htp' := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    rw [himp_uniq tp htp tp' htp' r_tp hnb hreg hp.1 hp.2]

theorem list_sum_eq_zero_iff_n2 :
    ∀ {xs : List Nat}, xs.sum = 0 ↔ ∀ x ∈ xs, x = 0
  | [] => by simp
  | x :: xs => by simp [List.sum_cons, list_sum_eq_zero_iff_n2, Nat.add_eq_zero_iff]

theorem list_nodup_of_map_n2 {α β : Type _} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil
  | a :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), list_nodup_of_map_n2 f h.2⟩

private theorem gVal_substSymB_containsLoan (σ_new σ_old : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ v : GVal, (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .symB _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    by simp [GVal.substSymB, GVal.containsLoan, gVal_substSymB_containsLoan σ_new σ_old ℓ v]
  | .pair v₀ v₁ =>
    by simp [GVal.substSymB, GVal.containsLoan,
      gVal_substSymB_containsLoan σ_new σ_old ℓ v₀,
      gVal_substSymB_containsLoan σ_new σ_old ℓ v₁]

private theorem gAbsProj_substSymB_containsLoan (σ_new σ_old : LLBCSharp.SymId) (ℓ : LLBC.Loan) :
    ∀ p : GAbsProj, (p.substSymB σ_new σ_old).containsLoan ℓ = p.containsLoan ℓ
  | .projLoans _ _ _ | .projBorrows _ _ _ => rfl
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => rfl

theorem explicitLoansDisjoint_substSymB {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω : GState} (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) (σ_new σ_old : LLBCSharp.SymId) :
    ExplicitLoansDisjoint outerLoanOf (Ω.substSymB σ_new σ_old) := by
  intro σ ℓ hcl
  apply hdisj σ ℓ
  simp only [GState.containsLoan, GState.substSymB, Bool.or_eq_true, List.any_eq_true, Prod.exists] at hcl ⊢
  rcases hcl with ⟨id, v, hmem, hvl⟩ | ⟨A, hA, hAl⟩
  · rw [List.mem_map] at hmem; obtain ⟨⟨id', w⟩, hw, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [gVal_substSymB_containsLoan] at hvl
    exact .inl ⟨id', w, hw, hvl⟩
  · rw [List.mem_map] at hA; obtain ⟨B, hB, rfl⟩ := hA
    simp only [GRegionAbs.containsLoan, GRegionAbs.substSymB, Bool.or_eq_true, List.any_eq_true] at hAl
    right; refine ⟨B, hB, ?_⟩
    simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases hAl with ⟨v, hv, hvl⟩ | ⟨p, hp, hpl⟩
    · rw [List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
      rw [gVal_substSymB_containsLoan] at hvl
      exact .inl ⟨w, hw, hvl⟩
    · rw [List.mem_map] at hp; obtain ⟨q, hq, rfl⟩ := hp
      rw [gAbsProj_substSymB_containsLoan] at hpl
      exact .inr ⟨q, hq, hpl⟩

theorem gState_lookupAbs?_mem {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (h : Ω.lookupAbs? aid = some A) : A ∈ Ω.abs :=
  List.mem_of_find?_eq_some h

theorem explicitLoansDisjoint_updateAbsProjs_perm {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω : GState} (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (hperm : A.projs.Perm projs') :
    ExplicitLoansDisjoint outerLoanOf (Ω.updateAbsProjs A.absId projs') := by
  intro σ ℓ hcl
  apply hdisj σ ℓ
  simp only [GState.containsLoan, GState.updateAbsProjs, Bool.or_eq_true, List.any_eq_true, Prod.exists] at hcl ⊢
  rcases hcl with ⟨id, v, hmem, hvl⟩ | ⟨B, hB, hBl⟩
  · exact .inl ⟨id, v, hmem, hvl⟩
  · rw [List.mem_map] at hB; obtain ⟨C, hC, rfl⟩ := hB
    split at hBl
    · rename_i hAid
      have hCA : C.absId = A.absId := beq_iff_eq.mp hAid
      simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true] at hBl
      rcases hBl with ⟨v, hv, hvl⟩ | ⟨p, hp, hpl⟩
      · exact .inr ⟨C, hC, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inl ⟨v, hv, hvl⟩⟩
      · exact .inr ⟨A, gState_lookupAbs?_mem hA,
          by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inr ⟨p, hperm.symm.mem_iff.mp hp, hpl⟩⟩
    · exact .inr ⟨C, hC, hBl⟩

private theorem gVal_updateVal?_containsLoan {v : GVal} {vh : GHole} {w v' : GVal} {ℓ : LLBC.Loan}
    (hu : vh.updateVal? v w = some v') (hnl : w.containsLoan ℓ = false)
    (hvl : v'.containsLoan ℓ = true) : v.containsLoan ℓ = true := by
  induction vh generalizing v v' with
  | hole =>
    simp [GHole.updateVal?] at hu; subst hu; rw [hnl] at hvl; cases hvl
  | pairL h₀ _ ih =>
    cases v with
    | pair a b =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a w with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_true] at hvl ⊢
        rcases hvl with h | h
        · exact .inl (ih ha h)
        · exact .inr h
    | _ => cases hu
  | pairR _ h₁ ih =>
    cases v with
    | pair a b =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b w with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_true] at hvl ⊢
        rcases hvl with h | h
        · exact .inl h
        · exact .inr (ih hb h)
    | _ => cases hu
  | sumLeft h₀ _ ih =>
    cases v with
    | left a _ =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a w with
      | none => rw [ha] at hu; cases hu
      | some a' => rw [ha] at hu; cases hu; dsimp only [GVal.containsLoan]; exact ih ha hvl
    | _ => cases hu
  | sumRight _ h₁ ih =>
    cases v with
    | right _ b =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b w with
      | none => rw [hb] at hu; cases hu
      | some b' => rw [hb] at hu; cases hu; dsimp only [GVal.containsLoan]; exact ih hb hvl
    | _ => cases hu
  | borrowMut _ h₀ ih =>
    cases v with
    | borrowMut _ a =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a w with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_true] at hvl ⊢
        rcases hvl with h | h
        · exact .inl h
        · exact .inr (ih ha h)
    | _ => cases hu
  | loanShr _ h₀ ih =>
    cases v with
    | loanShr _ a =>
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a w with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_true] at hvl ⊢
        rcases hvl with h | h
        · exact .inl h
        · exact .inr (ih ha h)
    | _ => cases hu
  | inVar _ _ | inAbs _ _ _ => simp [GHole.updateVal?] at hu

theorem gHole_lookupVal?_containsLoan {v : GVal} {vh : GHole} {u : GVal} {ℓ : LLBC.Loan}
    (hl : vh.lookupVal? v = some u) (hul : u.containsLoan ℓ = true) : v.containsLoan ℓ = true := by
  induction vh generalizing v with
  | hole => simp [GHole.lookupVal?] at hl; subst hl; exact hul
  | pairL h₀ _ ih =>
    cases v with
    | pair a _ => simp only [GHole.lookupVal?] at hl; simp only [GVal.containsLoan, Bool.or_eq_true]; exact .inl (ih hl)
    | _ => cases hl
  | pairR _ h₁ ih =>
    cases v with
    | pair _ b => simp only [GHole.lookupVal?] at hl; simp only [GVal.containsLoan, Bool.or_eq_true]; exact .inr (ih hl)
    | _ => cases hl
  | sumLeft h₀ _ ih =>
    cases v with
    | left a _ => simp only [GHole.lookupVal?] at hl; dsimp only [GVal.containsLoan]; exact ih hl
    | _ => cases hl
  | sumRight _ h₁ ih =>
    cases v with
    | right _ b => simp only [GHole.lookupVal?] at hl; dsimp only [GVal.containsLoan]; exact ih hl
    | _ => cases hl
  | borrowMut _ h₀ ih =>
    cases v with
    | borrowMut _ a => simp only [GHole.lookupVal?] at hl; simp only [GVal.containsLoan, Bool.or_eq_true]; exact .inr (ih hl)
    | _ => cases hl
  | loanShr _ h₀ ih =>
    cases v with
    | loanShr _ a => simp only [GHole.lookupVal?] at hl; simp only [GVal.containsLoan, Bool.or_eq_true]; exact .inr (ih hl)
    | _ => cases hl
  | inVar _ _ | inAbs _ _ _ => simp [GHole.lookupVal?] at hl

private theorem assocSet_mem_iff_n2 {α β : Type _} [BEq α] [LawfulBEq α]
    {k : α} {v : β} :
    ∀ {xs : List (α × β)} {p : α × β}, p ∈ assocSet k v xs → p = (k, v) ∨ p ∈ xs
  | [], p, hp => by simp [assocSet] at hp; exact .inl hp
  | (k', v') :: rest, p, hp => by
    dsimp only [assocSet] at hp
    by_cases hk : k' == k
    · simp only [hk, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem _ hmem)
    · have hkf : (k' == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact .inr List.mem_cons_self
      · rcases assocSet_mem_iff_n2 hmem with rfl | hr
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ hr)

private theorem assocErase_mem_n2 {α β : Type _} [BEq α]
    {k : α} : ∀ {xs : List (α × β)} {p : α × β}, p ∈ assocErase k xs → p ∈ xs
  | [], _, hp => by cases hp
  | (k', v') :: rest, p, hp => by
    dsimp only [assocErase] at hp
    split at hp
    · exact List.mem_cons_of_mem _ (assocErase_mem_n2 hp)
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (assocErase_mem_n2 hmem)

theorem explicitLoansDisjoint_updateHole?_noLoan {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) (hna : h.insideAbs = false)
    (hupd : Ω.updateHole? h w = some Ω')
    (hnw : ∀ σ ℓ, w.containsLoan ℓ = true → outerLoanOf σ ≠ ℓ) :
    ExplicitLoansDisjoint outerLoanOf Ω' := by
  intro σ ℓ hcl
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
    simp [GState.updateHole?] at hupd
  | inVar id vh =>
    obtain ⟨v₀, v₀', hid, hvh, rfl⟩ := updateHole?_inVar_iff_n2.mp hupd
    simp only [GState.containsLoan, GState.setIdent, Bool.or_eq_true, List.any_eq_true, Prod.exists] at hcl
    rcases hcl with ⟨id', v', hmem, hvl⟩ | ⟨A, hA, hAl⟩
    · rcases assocSet_mem_iff_n2 hmem with hpair | hmem_old
      · cases hpair
        by_cases hnl : w.containsLoan ℓ = true
        · exact hnw σ ℓ hnl
        · simp only [Bool.not_eq_true] at hnl
          have hv₀l := gVal_updateVal?_containsLoan hvh hnl hvl
          apply hdisj σ ℓ
          simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
          exact .inl ⟨id, v₀, mem_of_lookup_eq_some_n2 Ω.env hid, hv₀l⟩
      · apply hdisj σ ℓ
        simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
        exact .inl ⟨id', v', hmem_old, hvl⟩
    · apply hdisj σ ℓ
      simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨A, hA, hAl⟩

theorem explicitLoansDisjoint_setIdent_noLoan {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω : GState} {id : LLBCSharp.Ident} {w : GVal}
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnw : ∀ σ ℓ, w.containsLoan ℓ = true → outerLoanOf σ ≠ ℓ) :
    ExplicitLoansDisjoint outerLoanOf (Ω.setIdent id w) := by
  intro σ ℓ hcl
  simp only [GState.containsLoan, GState.setIdent, Bool.or_eq_true, List.any_eq_true, Prod.exists] at hcl
  rcases hcl with ⟨id', v', hmem, hvl⟩ | ⟨A, hA, hAl⟩
  · rcases assocSet_mem_iff_n2 hmem with hpair | hmem_old
    · cases hpair; exact hnw σ ℓ hvl
    · apply hdisj σ ℓ; simp [GState.containsLoan, List.any_eq_true]; exact .inl ⟨id', v', hmem_old, hvl⟩
  · apply hdisj σ ℓ; simp [GState.containsLoan, List.any_eq_true]; exact .inr ⟨A, hA, hAl⟩

theorem explicitLoansDisjoint_eraseIdent_pushNil {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω : GState} {id : LLBCSharp.Ident}
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) :
    ExplicitLoansDisjoint outerLoanOf ((Ω.eraseIdent id).pushAbsList []) := by
  intro σ ℓ hcl
  apply hdisj σ ℓ
  simp only [GState.containsLoan, GState.pushAbsList, GState.eraseIdent, List.append_nil,
    Bool.or_eq_true, List.any_eq_true, Prod.exists] at hcl ⊢
  rcases hcl with ⟨id', v', hmem, hvl⟩ | hA
  · exact .inl ⟨id', v', assocErase_mem_n2 hmem, hvl⟩
  · exact .inr hA

theorem lookupHole?_containsLoan {Ω : GState} {h : GHole} {v : GVal} {ℓ : LLBC.Loan}
    (hna : h.insideAbs = false) (hlook : Ω.lookupHole? h = some v) (hvl : v.containsLoan ℓ = true) :
    Ω.containsLoan ℓ = true := by
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
    simp [GState.lookupHole?] at hlook
  | inVar id vh =>
    obtain ⟨v₀, hid, hvh⟩ := lookupHole?_some_inVar_iff_n2.mp hlook
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
    exact .inl ⟨id, v₀, mem_of_lookup_eq_some_n2 Ω.env hid, gHole_lookupVal?_containsLoan hvh hvl⟩

theorem validAbsShapeNested2_substSymB {tps : List TyParamDecl} {Ω : GState}
    (hvs : ValidAbsShapeNested2 tps Ω) (σ_new σ_old : LLBCSharp.SymId) :
    ValidAbsShapeNested2 tps (Ω.substSymB σ_new σ_old) := by
  refine ⟨hvs.1, hvs.2.1, fun A hA => ?_⟩
  simp only [GState.substSymB, List.mem_map] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hBs := hvs.2.2 B hB
  dsimp only [GRegionAbs.substSymB] at hBs ⊢
  by_cases himp : B.isImplicit
  · simp only [himp, ↓reduceIte] at hBs ⊢
    rcases hBs with ⟨hvals, hwaits, hed, tp, htp, r_tp, hnb, hreg, hregs, hp⟩
    refine ⟨by simp [hvals], hwaits, hed, tp, htp, r_tp, hnb, hreg, hregs, fun p hp' => ?_⟩
    rw [List.mem_map] at hp'; obtain ⟨q, hq, rfl⟩ := hp'
    rcases hp q hq with ⟨hq1, hq2⟩
    cases q <;> exact ⟨hq1, hq2⟩
  · simp only [himp, Bool.false_eq_true, ↓reduceIte] at hBs ⊢
    refine ⟨hBs.1, hBs.2.1, fun p hp' => ?_⟩
    rw [List.mem_map] at hp'; obtain ⟨q, hq, rfl⟩ := hp'
    have hqt := hBs.2.2 q hq
    cases q <;> exact hqt

private theorem uniqueAbsAt_mem_eq {Ω : GState} {A C : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hC : C ∈ Ω.abs) (hid : C.absId = A.absId) : C = A := by
  have hAm := List.mem_of_find?_eq_some hA
  have hlen : (Ω.abs.filter (fun X => X.absId == A.absId)).length ≤ 1 := huniq
  have hmemA : A ∈ Ω.abs.filter (fun X => X.absId == A.absId) :=
    List.mem_filter.mpr ⟨hAm, beq_self_eq_true _⟩
  have hmemC : C ∈ Ω.abs.filter (fun X => X.absId == A.absId) :=
    List.mem_filter.mpr ⟨hC, beq_iff_eq.mpr hid⟩
  cases hf : Ω.abs.filter (fun X => X.absId == A.absId) with
  | nil => rw [hf] at hmemA; cases hmemA
  | cons x xs =>
    rw [hf] at hlen hmemA hmemC
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst hxs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemA hmemC
    exact hmemC.trans hmemA.symm

theorem validAbsShapeNested2_updateAbsProjs_perm {tps : List TyParamDecl} {Ω : GState}
    (hvs : ValidAbsShapeNested2 tps Ω) {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.projs.Perm projs') :
    ValidAbsShapeNested2 tps (Ω.updateAbsProjs A.absId projs') := by
  refine ⟨hvs.1, hvs.2.1, fun B hB => ?_⟩
  simp only [GState.updateAbsProjs, List.mem_map] at hB
  obtain ⟨C, hC, rfl⟩ := hB
  split
  · rename_i hCid
    have hCA := uniqueAbsAt_mem_eq hA huniq hC (beq_iff_eq.mp hCid)
    subst hCA
    have hAs := hvs.2.2 C (gState_lookupAbs?_mem hA)
    by_cases himp : C.isImplicit
    · simp only [himp, ↓reduceIte] at hAs ⊢
      rcases hAs with ⟨hvals, hwaits, hed, tp, htp, r_tp, hnb, hreg, hregs, hp⟩
      exact ⟨hvals, hwaits, hed, tp, htp, r_tp, hnb, hreg, hregs, fun p hp' => hp p (hperm.symm.mem_iff.mp hp')⟩
    · simp only [himp, Bool.false_eq_true, ↓reduceIte] at hAs ⊢
      exact ⟨hAs.1, hAs.2.1, fun p hp' => hAs.2.2 p (hperm.symm.mem_iff.mp hp')⟩
  · exact hvs.2.2 C hC

private theorem filterMap_projBorrowsSym_append {xs ys : List GAbsProj} :
    (xs ++ ys).filterMap GAbsProj.projBorrowsSym? =
      xs.filterMap GAbsProj.projBorrowsSym? ++ ys.filterMap GAbsProj.projBorrowsSym? :=
  List.filterMap_append

private theorem filterMap_projLoansSym_append {xs ys : List GAbsProj} :
    (xs ++ ys).filterMap GAbsProj.projLoansSym? =
      xs.filterMap GAbsProj.projLoansSym? ++ ys.filterMap GAbsProj.projLoansSym? :=
  List.filterMap_append

private theorem initExternGen_projSyms_nodup {tps : List TyParamDecl} {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGen tps Ω τ A P M) (r : LLBC.RegionVar) :
    ((M r).filterMap GAbsProj.projBorrowsSym?).Nodup ∧
    (M r).filterMap GAbsProj.projLoansSym? = [] ∧
    (∀ σ ∈ (M r).filterMap GAbsProj.projBorrowsSym?, GAbsMap.containsSym A P M σ) := by
  induction hext with
  | symbolic _ | shared _ _ | mutPlain _ _ | symProjAdt _ _ _ =>
    simp
  | @mutNestedTvar ρ tp r_tp ℓ σ htp hnb hreg hnoSelf _ _ =>
    by_cases hr : r = r_tp
    · subst hr
      refine ⟨by simp [GAbsProj.projBorrowsSym?], by simp [GAbsProj.projLoansSym?], fun σ' hσ' => ?_⟩
      simp [GAbsProj.projBorrowsSym?] at hσ'; subst hσ'
      exact ⟨r, .inr (.inr (.inr (by simp [GAbsProj.containsSym])))⟩
    · simp [hr]
  | @symProjTvar tp r_tp σ htp hnb hreg _ =>
    by_cases hr : r = r_tp
    · subst hr
      refine ⟨by simp [GAbsProj.projBorrowsSym?], by simp [GAbsProj.projLoansSym?], fun σ' hσ' => ?_⟩
      simp [GAbsProj.projBorrowsSym?] at hσ'; subst hσ'
      exact ⟨r, .inr (.inr (.inr (by simp [GAbsProj.containsSym])))⟩
    · simp [hr]
  | pair _ _ _ hdisj ih₀ ih₁ =>
    rcases ih₀ with ⟨hnd₀, hl₀, hmem₀⟩
    rcases ih₁ with ⟨hnd₁, hl₁, hmem₁⟩
    refine ⟨?_, by simp [hl₀, hl₁], ?_⟩
    · rw [filterMap_projBorrowsSym_append, List.nodup_append]
      refine ⟨hnd₀, hnd₁, fun σ hσ₀ σ' hσ₁ heq => ?_⟩
      subst heq; exact hdisj σ (hmem₀ σ hσ₀) (hmem₁ σ hσ₁)
    · intro σ hσ
      rw [filterMap_projBorrowsSym_append, List.mem_append] at hσ
      rcases hσ with h | h
      · exact gAbsMap_containsSym_append_left (hmem₀ σ h)
      · exact gAbsMap_containsSym_append_right (hmem₁ σ h)

private theorem initExternGenList_projSyms_nodup {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGenList tps Ω τs A P M) (r : LLBC.RegionVar) :
    ((M r).filterMap GAbsProj.projBorrowsSym?).Nodup ∧
    (M r).filterMap GAbsProj.projLoansSym? = [] ∧
    (∀ σ ∈ (M r).filterMap GAbsProj.projBorrowsSym?, GAbsMap.containsSym A P M σ) := by
  induction hext with
  | nil => simp
  | cons hh _ _ hdisj ih =>
    rcases initExternGen_projSyms_nodup hh r with ⟨hnd₀, hl₀, hmem₀⟩
    rcases ih with ⟨hnd₁, hl₁, hmem₁⟩
    refine ⟨?_, by simp [hl₀, hl₁], ?_⟩
    · rw [filterMap_projBorrowsSym_append, List.nodup_append]
      refine ⟨hnd₀, hnd₁, fun σ hσ₀ σ' hσ₁ heq => ?_⟩
      subst heq; exact hdisj σ (hmem₀ σ hσ₀) (hmem₁ σ hσ₁)
    · intro σ hσ
      rw [filterMap_projBorrowsSym_append, List.mem_append] at hσ
      rcases hσ with h | h
      · exact gAbsMap_containsSym_append_left (hmem₀ σ h)
      · exact gAbsMap_containsSym_append_right (hmem₁ σ h)

private theorem projOutputGen_projSyms_nodup {tps : List TyParamDecl} {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGen tps Ω τ v A P M) (r : LLBC.RegionVar) :
    (M r).filterMap GAbsProj.projBorrowsSym? = [] ∧
    ((M r).filterMap GAbsProj.projLoansSym?).Nodup ∧
    (∀ σ ∈ (M r).filterMap GAbsProj.projLoansSym?, v.containsSym σ = true ∨ GAbsMap.containsSym A P M σ) := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ | mutPlain _ _ _ | symProjAdt _ _ _ =>
    simp
  | @mutNestedTvar ρ tp r_tp ℓ σ htp hnb hreg hnoSelf _ _ =>
    by_cases hr : r = r_tp
    · subst hr
      refine ⟨by simp [GAbsProj.projBorrowsSym?], by simp [GAbsProj.projLoansSym?], fun σ' hσ' => ?_⟩
      simp [GAbsProj.projLoansSym?] at hσ'; subst hσ'
      exact .inr ⟨r, .inr (.inr (.inr (by simp [GAbsProj.containsSym])))⟩
    · simp [hr]
  | @symProjTvar tp r_tp σ htp hnb hreg _ =>
    by_cases hr : r = r_tp
    · subst hr
      refine ⟨by simp [GAbsProj.projBorrowsSym?], by simp [GAbsProj.projLoansSym?], fun σ' hσ' => ?_⟩
      simp [GAbsProj.projLoansSym?] at hσ'; subst hσ'
      exact .inr ⟨r, .inr (.inr (.inr (by simp [GAbsProj.containsSym])))⟩
    · simp [hr]
  | pair _ _ hdisj ih₀ ih₁ =>
    rcases ih₀ with ⟨hb₀, hnd₀, hmem₀⟩
    rcases ih₁ with ⟨hb₁, hnd₁, hmem₁⟩
    refine ⟨by simp [hb₀, hb₁], ?_, ?_⟩
    · rw [filterMap_projLoansSym_append, List.nodup_append]
      refine ⟨hnd₀, hnd₁, fun σ hσ₀ σ' hσ₁ heq => ?_⟩
      subst heq
      rcases hmem₁ σ hσ₁ with h | h
      · exact absurd h (by simp [(hdisj.2 σ (hmem₀ σ hσ₀)).1])
      · exact (hdisj.2 σ (hmem₀ σ hσ₀)).2 h
    · intro σ hσ
      rw [filterMap_projLoansSym_append, List.mem_append] at hσ
      rcases hσ with h | h
      · rcases hmem₀ σ h with hv | hm
        · exact .inl (by simp [GVal.containsSym, hv])
        · exact .inr (gAbsMap_containsSym_append_left hm)
      · rcases hmem₁ σ h with hv | hm
        · exact .inl (by simp [GVal.containsSym, hv])
        · exact .inr (gAbsMap_containsSym_append_right hm)

private theorem projOutputGenList_projSyms_nodup {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGenList tps Ω τs vs A P M) (r : LLBC.RegionVar) :
    (M r).filterMap GAbsProj.projBorrowsSym? = [] ∧
    ((M r).filterMap GAbsProj.projLoansSym?).Nodup ∧
    (∀ σ ∈ (M r).filterMap GAbsProj.projLoansSym?,
      vs.any (·.containsSym σ) = true ∨ GAbsMap.containsSym A P M σ) := by
  induction hproj with
  | nil => simp
  | cons hh _ hdisj ih =>
    rcases projOutputGen_projSyms_nodup hh r with ⟨hb₀, hnd₀, hmem₀⟩
    rcases ih with ⟨hb₁, hnd₁, hmem₁⟩
    refine ⟨by simp [hb₀, hb₁], ?_, ?_⟩
    · rw [filterMap_projLoansSym_append, List.nodup_append]
      refine ⟨hnd₀, hnd₁, fun σ hσ₀ σ' hσ₁ heq => ?_⟩
      subst heq
      rcases hmem₁ σ hσ₁ with hv | hm
      · exact absurd hv (by simp [(hdisj.2 σ (hmem₀ σ hσ₀)).1])
      · exact (hdisj.2 σ (hmem₀ σ hσ₀)).2 hm
    · intro σ hσ
      rw [filterMap_projLoansSym_append, List.mem_append] at hσ
      rcases hσ with h | h
      · rcases hmem₀ σ h with hv | hm
        · exact .inl (by simp [hv])
        · exact .inr (gAbsMap_containsSym_append_left hm)
      · rcases hmem₁ σ h with hv | hm
        · exact .inl (by simp [hv])
        · exact .inr (gAbsMap_containsSym_append_right hm)

theorem initSymGen_implicitProjSymsNodup {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hout_imp : ∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = []) :
    ImplicitProjSymsNodup Ω₀ := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId _ _ _ _ _ _ hext hparams _ _ hA_in hΩ _ _ _ _ _ =>
    intro A hA himp
    have hΩ_abs : Ω₀.abs = A_in := by
      rw [hΩ]; simp [GState.pushAbsList, GState.setIdent]
    rw [hΩ_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hst
    · dsimp only [buildGenAbsList] at hA
      rcases List.mem_append.mp hA with h_exp | h_imp
      · rw [List.mem_map] at h_exp; obtain ⟨_, _, rfl⟩ := h_exp; cases himp
      · rw [List.mem_flatMap] at h_imp; obtain ⟨r_tp, hr_tp, hmem⟩ := h_imp
        rw [List.mem_map] at hr_tp; obtain ⟨q, hq, rfl⟩ := hr_tp
        have hempty : (List.filterMap (fun ρ => Option.map Prod.fst
            (List.find? (fun p => p.2 == ρ) (absIds.zip gfd.regions)))
            (gfd.outerRegionsOfImplicit q.2)).isEmpty = true := by
          simp [hout_imp q hq]
        rw [hempty] at hmem
        simp only [↓reduceIte, List.mem_singleton] at hmem
        subst hmem; dsimp only
        rcases initExternGenList_projSyms_nodup hext q.2 with ⟨hnd_b, hl_b, _⟩
        rcases projOutputGenList_projSyms_nodup hparams q.2 with ⟨hb_l, hnd_l, _⟩
        simp only [List.flatMap_nil, List.append_nil]
        rw [filterMap_projBorrowsSym_append, hb_l, List.append_nil]
        rw [filterMap_projLoansSym_append, hl_b, List.nil_append]
        exact ⟨hnd_b, hnd_l⟩
    · dsimp only [mkStaticOutGAbs] at hst
      split at hst
      · cases hst
      · rw [List.mem_singleton] at hst; subst hst; cases himp

theorem implicitProjSymsNodup_setIdent {Ω : GState} (h : ImplicitProjSymsNodup Ω)
    (id : LLBCSharp.Ident) (v : GVal) : ImplicitProjSymsNodup (Ω.setIdent id v) := h

theorem implicitProjSymsNodup_eraseIdent {Ω : GState} (h : ImplicitProjSymsNodup Ω)
    (id : LLBCSharp.Ident) : ImplicitProjSymsNodup (Ω.eraseIdent id) := h

theorem implicitProjSymsNodup_pushAbsList_nil {Ω : GState} (h : ImplicitProjSymsNodup Ω) :
    ImplicitProjSymsNodup (Ω.pushAbsList []) := by
  intro A hA himp; simp [GState.pushAbsList] at hA; exact h A hA himp

theorem implicitProjSymsNodup_updateHole?_noAbs {Ω Ω' : GState} (h : ImplicitProjSymsNodup Ω)
    {gh : GHole} {w : GVal} (hna : gh.insideAbs = false) (hupd : Ω.updateHole? gh w = some Ω') :
    ImplicitProjSymsNodup Ω' := by
  cases gh with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
    simp [GState.updateHole?] at hupd
  | inVar id vh =>
    obtain ⟨_, _, _, _, rfl⟩ := updateHole?_inVar_iff_n2.mp hupd
    exact h

private theorem list_nodup_map_subst {α : Type _} [DecidableEq α] (a_new a_old : α) :
    ∀ {xs : List α}, xs.Nodup → a_new ∉ xs →
      (xs.map fun x => if x == a_old then a_new else x).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hnotin => by
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hnotin
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map_subst a_new a_old hnd.2 hnotin.2⟩
    intro hm
    rw [List.mem_map] at hm; obtain ⟨y, hy, hy_eq⟩ := hm
    by_cases hx : x == a_old <;> by_cases hyo : y == a_old <;> simp [hx, hyo] at hy_eq
    · have : x = y := (beq_iff_eq.mp hx).trans (beq_iff_eq.mp hyo).symm
      exact hnd.1 (this ▸ hy)
    · exact hnotin.2 (hy_eq ▸ hy)
    · exact hnotin.1 hy_eq
    · exact hnd.1 (hy_eq ▸ hy)

private theorem filterMap_projBorrowsSym_substSymB (σ_new σ_old : LLBCSharp.SymId) (ps : List GAbsProj) :
    ((ps.map (GAbsProj.substSymB σ_new σ_old)).filterMap GAbsProj.projBorrowsSym?) =
      (ps.filterMap GAbsProj.projBorrowsSym?).map (fun σ => if σ == σ_old then σ_new else σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ _ _ =>
      by_cases h : σ = σ_old <;> simp [GAbsProj.substSymB, GAbsProj.projBorrowsSym?, ih, h]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [List.filterMap_cons, GAbsProj.substSymB, GAbsProj.projBorrowsSym?, ih]

private theorem filterMap_projLoansSym_substSymB (σ_new σ_old : LLBCSharp.SymId) (ps : List GAbsProj) :
    ((ps.map (GAbsProj.substSymB σ_new σ_old)).filterMap GAbsProj.projLoansSym?) =
      (ps.filterMap GAbsProj.projLoansSym?).map (fun σ => if σ == σ_old then σ_new else σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ _ _ =>
      by_cases h : σ = σ_old <;> simp [GAbsProj.substSymB, GAbsProj.projLoansSym?, ih, h]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [List.filterMap_cons, GAbsProj.substSymB, GAbsProj.projLoansSym?, ih]

theorem implicitProjSymsNodup_substSymB {Ω : GState} (h : ImplicitProjSymsNodup Ω)
    {σ_new σ_old : LLBCSharp.SymId} (hfresh : Ω.FreshSym σ_new) :
    ImplicitProjSymsNodup (Ω.substSymB σ_new σ_old) := by
  intro A hA himp
  simp only [GState.substSymB, List.mem_map] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rcases h B hB himp with ⟨hnd_b, hnd_l⟩
  have hnb : σ_new ∉ B.projs.filterMap GAbsProj.projBorrowsSym? := by
    intro hm
    rw [List.mem_filterMap] at hm; obtain ⟨p, hp, hpe⟩ := hm
    have hcs : p.containsSym σ_new = true := by
      cases p with
      | projBorrows _ _ _ => simp [GAbsProj.projBorrowsSym?] at hpe; subst hpe; simp [GAbsProj.containsSym]
      | _ => simp [GAbsProj.projBorrowsSym?] at hpe
    have hΩc : Ω.containsSym σ_new = true := by
      simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨B, hB, by simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨p, hp, hcs⟩⟩
    exact absurd hΩc (by simp [GState.FreshSym] at hfresh; simp [hfresh])
  have hnl : σ_new ∉ B.projs.filterMap GAbsProj.projLoansSym? := by
    intro hm
    rw [List.mem_filterMap] at hm; obtain ⟨p, hp, hpe⟩ := hm
    have hcs : p.containsSym σ_new = true := by
      cases p with
      | projLoans _ _ _ => simp [GAbsProj.projLoansSym?] at hpe; subst hpe; simp [GAbsProj.containsSym]
      | _ => simp [GAbsProj.projLoansSym?] at hpe
    have hΩc : Ω.containsSym σ_new = true := by
      simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨B, hB, by simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨p, hp, hcs⟩⟩
    exact absurd hΩc (by simp [GState.FreshSym] at hfresh; simp [hfresh])
  dsimp only [GRegionAbs.substSymB]
  rw [filterMap_projBorrowsSym_substSymB, filterMap_projLoansSym_substSymB]
  exact ⟨list_nodup_map_subst σ_new σ_old hnd_b hnb, list_nodup_map_subst σ_new σ_old hnd_l hnl⟩

theorem implicitProjSymsNodup_updateAbsProjs_perm {Ω : GState} (h : ImplicitProjSymsNodup Ω)
    {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.projs.Perm projs') :
    ImplicitProjSymsNodup (Ω.updateAbsProjs A.absId projs') := by
  intro B hB himp
  simp only [GState.updateAbsProjs, List.mem_map] at hB
  obtain ⟨C, hC, rfl⟩ := hB
  split
  · rename_i hCid
    have hCA := uniqueAbsAt_mem_eq hA huniq hC (beq_iff_eq.mp hCid)
    subst hCA
    simp only [beq_self_eq_true, ↓reduceIte] at himp
    rcases h C (gState_lookupAbs?_mem hA) himp with ⟨hnd_b, hnd_l⟩
    exact ⟨(hperm.filterMap _).nodup_iff.mp hnd_b, (hperm.filterMap _).nodup_iff.mp hnd_l⟩
  · rename_i hne
    have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr hne
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at himp
    exact h C hC himp

theorem substGValNested2_ty_eq_of_isPlain (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.isPlain tps = true →
      (substGValNested2 outerLoanOf θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ => rfl
  | .sym _ _, _ => rfl
  | .left v τ₁, h => by
    simp only [GVal.isPlain] at h
    simp [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum,
      substGValNested2_ty_eq_of_isPlain outerLoanOf θ h]
  | .right τ₀ v, h => by
    simp only [GVal.isPlain] at h
    simp [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum,
      substGValNested2_ty_eq_of_isPlain outerLoanOf θ h]
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_pair,
      substGValNested2_ty_eq_of_isPlain outerLoanOf θ h.1,
      substGValNested2_ty_eq_of_isPlain outerLoanOf θ h.2]
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h
  | .loanMut _ _, h | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by
    simp [GVal.isPlain] at h

theorem val_hasOuterLoan_false_of_isPlainVal :
    ∀ (v : LLBCSharp.Val), v.isPlainVal = true → v.hasOuterLoan = false := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => intro _; rfl
  | left _ _ ih | right _ _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at h
    simp [LLBCSharp.Val.hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    intro h; simp [LLBCSharp.Val.isPlainVal] at h

theorem holeOrValITree_holeOrFallback_n2 {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false) :
    LLBCSharp.HoleOrValITree (E := E) Ω h v (holeOrFallbackReaderITree Ω h v) := by
  dsimp only [holeOrFallbackReaderITree]
  cases hs : LLBCSharp.holeToITreeState (E := E) Ω h with
  | some f => exact .someHole hs
  | none =>
    obtain ⟨f_h, hf_h⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
    have hstrip : v.stripLoans = v := by
      cases v <;> simp_all [LLBCSharp.Val.hasOuterLoan, LLBCSharp.Val.stripLoans]
    have hs' := hs
    dsimp only [LLBCSharp.holeToITreeState] at hs'
    rw [hlook, Option.map_some, hstrip] at hs'
    cases hv : v with
    | bot τ => exact .noneHole hs (.bot τ)
    | loanMut _ _ => simp [hv, LLBCSharp.Val.hasOuterLoan] at hno
    | sym _ _ | symB _ _ => simp [hv] at hs'
    | borrowMut _ w =>
      cases w <;> simp [hv] at hs'
      all_goals rw [hf_h] at hs'; cases hs'
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | borrowShr _ _ | borrowRes _ _
    | loanShr _ _ | ignored _ =>
      simp only [hv] at hs'; rw [hf_h] at hs'; cases hs'

theorem toAbsGen_hasNoLoansOrBorrows_of_nil {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As → As = [] →
      v.hasNoLoansOrBorrows tps = true
  | _, _, .empty hp, _ => hp
  | _, _, .sumLeft h, he => by simp [GVal.hasNoLoansOrBorrows, toAbsGen_hasNoLoansOrBorrows_of_nil h he]
  | _, _, .sumRight h, he => by simp [GVal.hasNoLoansOrBorrows, toAbsGen_hasNoLoansOrBorrows_of_nil h he]
  | _, _, .pair h₀ h₁ _, he => by
    simp only [List.append_eq_nil_iff] at he
    simp [GVal.hasNoLoansOrBorrows,
      toAbsGen_hasNoLoansOrBorrows_of_nil h₀ he.1,
      toAbsGen_hasNoLoansOrBorrows_of_nil h₁ he.2]

theorem substGValNested2_hasNoLoansOrBorrows_n2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {tps : List TyParamDecl} :
    ∀ (v : GVal), v.hasNoLoansOrBorrows tps = true →
      (substGValNested2 outerLoanOf θ v).hasNoLoansOrBorrows = true := by
  intro v; induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ => intro _; rfl
  | left v _ ih | right _ v ih => intro h; exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h; simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _
  | borrowShr _ _ | resBorrowMut _ _ | symB _ _ =>
    intro h; simp [GVal.hasNoLoansOrBorrows] at h

theorem gState_unpack_substSymBAt_n2 {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {Ω : GState} {h : GHole} {σ_old : LLBCSharp.SymId} {τ : GTy}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) :
    ∃ (id : LLBCSharp.Ident) (vh : GHole) (v₀ v₀_bot : GVal),
      h = .inVar id vh ∧
      Ω.lookupIdent? id = some v₀ ∧
      vh.lookupVal? v₀ = some (.symB σ_old τ) ∧
      vh.updateVal? v₀ (.bot τ) = some v₀_bot ∧
      v₀_bot.containsSym σ_old = false ∧
      v₀_bot.containsLoan (outerLoanOf σ_old) = false ∧
      (∀ id' w, id' ≠ id → Ω.lookupIdent? id' = some w →
        w.containsSym σ_old = false ∧ w.containsLoan (outerLoanOf σ_old) = false) ∧
      (∀ A ∈ Ω.abs, ∀ v ∈ A.vals,
        v.containsSym σ_old = false ∧ v.containsLoan (outerLoanOf σ_old) = false) := by
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
  | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ | hole =>
    simp [GState.lookupHole?] at hlook
  | inVar id vh =>
    obtain ⟨v₀, hid, hvh⟩ := lookupHole?_some_inVar_iff_n2.mp hlook
    cases hupd : Ω.updateHole? (.inVar id vh) (.bot τ) with
    | none => rw [hupd] at hunique; cases hunique
    | some Ω_bot =>
      rw [hupd] at hunique
      simp only [Option.map_some, Option.some.injEq] at hunique
      obtain ⟨v₁, v₀_bot, hid₁, hvh_upd, rfl⟩ := updateHole?_inVar_iff_n2.mp hupd
      rw [hid] at hid₁; cases hid₁
      simp only [GState.hasNoEnvOrValsSym, Bool.and_eq_true, List.all_eq_true, Prod.forall] at hunique
      have hbot_mem : (id, v₀_bot) ∈ (Ω.setIdent id v₀_bot).env :=
        mem_of_lookup_eq_some_n2 _ (by dsimp [GState.setIdent, GState.lookupIdent?]; rw [assocSet_lookup]; simp)
      have hbot_ns : v₀_bot.containsSym σ_old = false := by
        have h := hunique.1 id v₀_bot hbot_mem
        simpa using h
      have hbot_nl : v₀_bot.containsLoan (outerLoanOf σ_old) = false := by
        cases hcl : v₀_bot.containsLoan (outerLoanOf σ_old) with
        | false => rfl
        | true =>
          exfalso
          have hv₀l := gVal_updateVal?_containsLoan hvh_upd (by simp [GVal.containsLoan]) hcl
          exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
            exact .inl ⟨id, v₀, mem_of_lookup_eq_some_n2 Ω.env hid, hv₀l⟩))
      refine ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hbot_nl, ?_, ?_⟩
      · intro id' w hne hl'
        have hw_mem : (id', w) ∈ Ω.env := mem_of_lookup_eq_some_n2 Ω.env hl'
        have hset_lk : (Ω.setIdent id v₀_bot).lookupIdent? id' = some w := by
          dsimp [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup_preserved hne]; exact hl'
        have hns : w.containsSym σ_old = false := by
          have h := hunique.1 id' w (mem_of_lookup_eq_some_n2 _ hset_lk)
          simpa using h
        have hnl : w.containsLoan (outerLoanOf σ_old) = false := by
          cases hcl : w.containsLoan (outerLoanOf σ_old) with
          | false => rfl
          | true =>
            exfalso
            exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
              simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
              exact .inl ⟨id', w, hw_mem, hcl⟩))
        exact ⟨hns, hnl⟩
      · intro A hA v hv
        have hns : v.containsSym σ_old = false := by
          have h := hunique.2 A hA v hv
          simpa using h
        have hnl : v.containsLoan (outerLoanOf σ_old) = false := by
          cases hcl : v.containsLoan (outerLoanOf σ_old) with
          | false => rfl
          | true =>
            exfalso
            exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
              simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨A, hA, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inl ⟨v, hv, hcl⟩⟩))
        exact ⟨hns, hnl⟩

private theorem gVal_substSymB_of_noSym_n2 (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (v : GVal), v.containsSym σ_old = false → v.substSymB σ_new σ_old = v
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .sym _ _, _ => rfl
  | .symB σ _, hs => by
    simp only [GVal.containsSym, beq_eq_false_iff_ne] at hs
    simp [GVal.substSymB, beq_false_of_ne (Ne.symm hs)]
  | .left v _, hs | .right _ v, hs | .borrowMut _ v, hs | .loanShr _ v, hs => by
    simp [GVal.substSymB, gVal_substSymB_of_noSym_n2 σ_new σ_old v hs]
  | .pair v₀ v₁, hs => by
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hs
    simp [GVal.substSymB,
      gVal_substSymB_of_noSym_n2 σ_new σ_old v₀ hs.1,
      gVal_substSymB_of_noSym_n2 σ_new σ_old v₁ hs.2]

private theorem gHole_updateVal?_substSymB_of_noSym {vh : GHole} {v₀ v₀_bot : GVal}
    {σ_new σ_old : LLBCSharp.SymId} {τ : GTy}
    (hl : vh.lookupVal? v₀ = some (.symB σ_old τ))
    (hu : vh.updateVal? v₀ (.bot τ) = some v₀_bot)
    (hns : v₀_bot.containsSym σ_old = false) :
    vh.updateVal? v₀ (.symB σ_new τ) = some (v₀.substSymB σ_new σ_old) := by
  induction vh generalizing v₀ v₀_bot with
  | hole =>
    simp [GHole.lookupVal?] at hl; subst hl
    simp [GHole.updateVal?, GVal.substSymB]
  | pairL h₀ _ ih =>
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl
      dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        rw [ih hl ha hns.1]
        simp [GVal.substSymB, gVal_substSymB_of_noSym_n2 σ_new σ_old b hns.2]
    | _ => cases hl
  | pairR _ h₁ ih =>
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl
      dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases hb : h₁.updateVal? b (.bot τ) with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        rw [ih hl hb hns.2]
        simp [GVal.substSymB, gVal_substSymB_of_noSym_n2 σ_new σ_old a hns.1]
    | _ => cases hl
  | sumLeft h₀ _ ih =>
    cases v₀ with
    | left a _ =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' => rw [ha] at hu; cases hu; rw [ih hl ha hns]; rfl
    | _ => cases hl
  | sumRight _ h₁ ih =>
    cases v₀ with
    | right _ b =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases hb : h₁.updateVal? b (.bot τ) with
      | none => rw [hb] at hu; cases hu
      | some b' => rw [hb] at hu; cases hu; rw [ih hl hb hns]; rfl
    | _ => cases hl
  | borrowMut _ h₀ ih =>
    cases v₀ with
    | borrowMut _ a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' => rw [ha] at hu; cases hu; rw [ih hl ha hns]; rfl
    | _ => cases hl
  | loanShr _ h₀ ih =>
    cases v₀ with
    | loanShr _ a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu ⊢
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' => rw [ha] at hu; cases hu; rw [ih hl ha hns]; rfl
    | _ => cases hl
  | inVar _ _ | inAbs _ _ _ => simp [GHole.lookupVal?] at hl

private theorem gAbsProj_substSymB_of_noSym_n2 (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (p : GAbsProj), p.containsSym σ_old = false → p.substSymB σ_new σ_old = p
  | .projLoans σ _ _, hs | .projBorrows σ _ _, hs => by
    simp only [GAbsProj.containsSym, beq_eq_false_iff_ne] at hs
    simp [GAbsProj.substSymB, beq_false_of_ne (Ne.symm hs)]
  | .pendingProjLoans _ _ _, _ | .pendingProjBorrows _ _ _, _ => rfl

private theorem list_lookup_map_snd_n2 {α β : Type _} [BEq α] (f : β → β) :
    ∀ (xs : List (α × β)) (k : α), (xs.map fun (a, b) => (a, f b)).lookup k = (xs.lookup k).map f
  | [], _ => rfl
  | (a, b) :: rest, k => by
    simp only [List.map_cons, List.lookup]
    cases k == a <;> simp [list_lookup_map_snd_n2 f rest k]

private theorem list_map_eq_self_n2 {α : Type _} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [h x List.mem_cons_self, list_map_eq_self_n2 (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_flatMap_congr_mem_n2 {α β : Type _} :
    ∀ (xs : List α) (f g : α → List β), (∀ a ∈ xs, f a = g a) → xs.flatMap f = xs.flatMap g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      list_flatMap_congr_mem_n2 xs f g (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem substGValNested2_borrowFree_substSymB_updateHole {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} {h : GHole}
    {σ_new σ_old : LLBCSharp.SymId} {τ : GTy}
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hb : (substGTySym θ τ).hasBorrows = false) :
    (substGStateNested2 outerLoanOf tps θ Ω).update (substGHoleNested2 h)
        (.sym σ_new (substGTySym θ τ)) =
      some (substGStateNested2 outerLoanOf tps θ (Ω.substSymB σ_new σ_old)) := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, _, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
  have h1 := gHole_updateVal?_substSymB_of_noSym (σ_new := σ_new) hvh hvh_upd hbot_ns
  have hupd_g : Ω.updateHole? (.inVar id vh) (.symB σ_new τ) =
      some (Ω.setIdent id (v₀.substSymB σ_new σ_old)) :=
    updateHole?_inVar_iff_n2.mpr ⟨v₀, v₀.substSymB σ_new σ_old, hid, h1, rfl⟩
  have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs
    (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd_g
  rw [substGValNested2, substSymBNested2_eq_sym_of_hasBorrows_false outerLoanOf σ_new hb] at hupd_c
  rw [hupd_c]; congr 1
  apply LLBCSharp.State.ext
  · intro id'
    simp only [substGStateNested2_lookupIdent?, GState.substSymB, GState.setIdent]
    dsimp only [GState.lookupIdent?]
    rw [list_lookup_map_snd_n2]
    by_cases heq : id' = id
    · subst heq
      have hid' : Ω.env.lookup id' = some v₀ := hid
      rw [assocSet_lookup, hid']; simp
    · rw [assocSet_lookup_preserved heq]
      cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        simp only [Option.map_some]
        rw [gVal_substSymB_of_noSym_n2 σ_new σ_old w (hother_ns id' w heq hl').1]
  · dsimp only [substGStateNested2, GState.setIdent, GState.substSymB]
    rw [List.flatMap_map]
    apply list_flatMap_congr_mem_n2 Ω.abs
    intro A hA
    have hvals_eq : A.vals.map (GVal.substSymB σ_new σ_old) = A.vals :=
      list_map_eq_self_n2 fun v hv => gVal_substSymB_of_noSym_n2 σ_new σ_old v (habs_ns A hA v hv).1
    by_cases himp : A.isImplicit = true
    · have hAs := hvs.2.2 A hA; simp only [himp, ↓reduceIte] at hAs
      rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, hp⟩
      simp only [substGRegionAbsListNested2, himp, ↓reduceIte, GRegionAbs.substSymB, hregs]
      cases hfind : tps.find? (fun x => !x.noBorrows && (x.implicitRegion == some r_tp)) with
      | none => simp
      | some tp' =>
        dsimp only
        cases hτs : LLBCSharp.toSymbolicTy (θ tp'.id) with
        | refMut ρ_out τ_in =>
          by_cases hbor : τ_in.hasBorrows
          · have htp_mem : tp' ∈ tps := List.mem_of_find?_eq_some hfind
            have htp_pr := List.find?_some hfind
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at htp_pr
            obtain rfl := hvs.2.1 tp htp tp' htp_mem r_tp hnb hreg htp_pr.1 htp_pr.2
            have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
              intro p hp_mem
              cases hcs : p.containsSym σ_old with
              | false => rfl
              | true =>
                exfalso
                have hpty := (hprojsTy A hA p hp_mem hcs).2.1
                rw [(hp p hp_mem).1] at hpty; subst hpty
                simp [substGTySym, substGTy, hτs, LLBCSharp.Ty.hasBorrows] at hb
            have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
              list_map_eq_self_n2 fun p hp_mem => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp_mem)
            simp only [hbor, ↓reduceIte, hprojs_eq]
          · simp [hbor]
        | _ => simp
    · have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
        intro p hp_mem
        cases hcs : p.containsSym σ_old with
        | false => rfl
        | true => exfalso; exact himp (hprojsTy A hA p hp_mem hcs).1
      have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
        list_map_eq_self_n2 fun p hp_mem => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp_mem)
      simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte,
        GRegionAbs.substSymB, hvals_eq, hprojs_eq]

theorem gHole_substSymB_nested2_val {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    (hinj : Function.Injective outerLoanOf) {θ : TySubst} {α : TyVar} {ρ_out : LLBC.RegionVar}
    {τ_in : LLBCSharp.Ty} (hτs : LLBCSharp.toSymbolicTy (θ α) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (σ_new σ_old : LLBCSharp.SymId) :
    ∀ {vh : GHole} {v₀ v₀_bot : GVal},
      vh.lookupVal? v₀ = some (.symB σ_old (.tvar α)) →
      vh.updateVal? v₀ (.bot (.tvar α)) = some v₀_bot →
      v₀_bot.containsSym σ_old = false →
      v₀_bot.containsLoan (outerLoanOf σ_old) = false →
      (((substGValNested2 outerLoanOf θ v₀).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).substSymB
          σ_new σ_old = substGValNested2 outerLoanOf θ (v₀.substSymB σ_new σ_old)) ∧
      (substGValNested2 outerLoanOf θ v₀).countBorrowMut (outerLoanOf σ_old) ≤ 1 ∧
      (substGValNested2 outerLoanOf θ v₀).containsSym σ_old = true
  | .hole, v₀, v₀_bot, hl, _, _, _ => by
    simp [GHole.lookupVal?] at hl; subst hl
    refine ⟨?_, ?_, ?_⟩
    · simp [substGValNested2, substGTySym, substGTy, hτs, substSymBNested2, hbor,
        LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB]
    · simp [substGValNested2, substGTySym, substGTy, hτs, substSymBNested2, hbor,
        LLBCSharp.Val.countBorrowMut]
    · simp [substGValNested2, substGTySym, substGTy, hτs, substSymBNested2, hbor,
        LLBCSharp.Val.containsSym]
  | .pairL h₀ _, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot (.tvar α)) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl ha hns.1 hnl.1
        have hbl := substGValNested2_substLoan_of_noSym outerLoanOf hinj θ (outerLoanOf σ_new) σ_old b hnl.2 hns.2
        have hbs := substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old b hns.2
        have hcb_b := LLBCSharp.Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
          (substGValNested2_containsBorrowMut_false outerLoanOf (fun _ _ h => hinj h) θ σ_old b hnl.2 hns.2)
        refine ⟨?_, ?_, ?_⟩
        · simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB,
            ih1, hbl, hbs, gVal_substSymB_of_noSym_n2 σ_new σ_old b hns.2]
        · simp [substGValNested2, LLBCSharp.Val.countBorrowMut]; omega
        · simp [substGValNested2, LLBCSharp.Val.containsSym, ih3]
    | _ => simp [GHole.lookupVal?] at hl
  | .pairR _ h₁, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl
      dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b (.bot (.tvar α)) with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl hb hns.2 hnl.2
        have hal := substGValNested2_substLoan_of_noSym outerLoanOf hinj θ (outerLoanOf σ_new) σ_old a hnl.1 hns.1
        have has := substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old a hns.1
        have hcb_a := LLBCSharp.Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
          (substGValNested2_containsBorrowMut_false outerLoanOf (fun _ _ h => hinj h) θ σ_old a hnl.1 hns.1)
        refine ⟨?_, ?_, ?_⟩
        · simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB,
            ih1, hal, has, gVal_substSymB_of_noSym_n2 σ_new σ_old a hns.1]
        · simp [substGValNested2, LLBCSharp.Val.countBorrowMut]; omega
        · simp [substGValNested2, LLBCSharp.Val.containsSym, ih3]
    | _ => simp [GHole.lookupVal?] at hl
  | .sumLeft h₀ _, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | left a _ =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot (.tvar α)) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl ha hns hnl
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB, ih1],
          ih2, ih3⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .sumRight _ h₁, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | right _ b =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b (.bot (.tvar α)) with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl hb hns hnl
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB, ih1],
          ih2, ih3⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .borrowMut _ h₀, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | borrowMut ℓ' a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot (.tvar α)) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnl
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl ha hns hnl.2
        have hne' : (ℓ' == outerLoanOf σ_old) = false := beq_false_of_ne (Ne.symm hnl.1)
        refine ⟨?_, ?_, ?_⟩
        · simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB, hne', ih1]
        · simp [substGValNested2, LLBCSharp.Val.countBorrowMut, beq_false_of_ne hnl.1]; exact ih2
        · exact ih3
    | _ => simp [GHole.lookupVal?] at hl
  | .loanShr _ h₀, v₀, v₀_bot, hl, hu, hns, hnl => by
    cases v₀ with
    | loanShr ℓ' a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot (.tvar α)) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnl
        obtain ⟨ih1, ih2, ih3⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hl ha hns hnl.2
        have hne' : (ℓ' == outerLoanOf σ_old) = false := beq_false_of_ne (Ne.symm hnl.1)
        refine ⟨?_, ?_, ?_⟩
        · simp [substGValNested2, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB, GVal.substSymB, hne', ih1]
        · exact ih2
        · exact ih3
    | _ => simp [GHole.lookupVal?] at hl
  | .inVar _ _, _, _, hl, _, _, _ | .inAbs _ _ _, _, _, hl, _, _, _ => by
    simp [GHole.lookupVal?] at hl

theorem gHole_substSymB_noBorrowTvar_val (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ)
    {τ : GTy} (hnbt : noBorrowTvarIn tps τ = true) (hnnm : noExplicitNestedMut tps τ = true)
    (htb : (substGTySym θ τ).hasBorrows = true)
    (σ_new σ_old : LLBCSharp.SymId) :
    ∀ {vh : GHole} {v₀ v₀_bot : GVal},
      vh.lookupVal? v₀ = some (.symB σ_old τ) →
      vh.updateVal? v₀ (.bot τ) = some v₀_bot →
      v₀_bot.containsSym σ_old = false →
      ((substGValNested2 outerLoanOf θ v₀).substSymB σ_new σ_old =
          substGValNested2 outerLoanOf θ (v₀.substSymB σ_new σ_old)) ∧
      (substGValNested2 outerLoanOf θ v₀).containsSym σ_old = true
  | .hole, v₀, _, hl, _, _ => by
    simp [GHole.lookupVal?] at hl; subst hl
    have hnot_nested : ∀ ρ_out τ_in, substGTySym θ τ = .refMut ρ_out τ_in → τ_in.hasBorrows = false := by
      intro ρ_out τ_in hτs
      cases τ with
      | tvar α =>
        exfalso
        simp only [noBorrowTvarIn] at hnbt
        cases hfind : tps.find? (fun x => x.id == α) with
        | none => rw [hfind] at hnbt; cases hnbt
        | some tp =>
          rw [hfind] at hnbt; dsimp only at hnbt
          have htp_mem := List.mem_of_find?_eq_some hfind
          have htp_id : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hfind)
          have hnb_tp := (hval tp htp_mem).2.2.2.2.2.1 hnbt
          rw [htp_id] at hnb_tp
          simp [substGTySym, substGTy, hnb_tp] at htb
      | refMut _ τ₀ =>
        simp only [noExplicitNestedMut, Bool.and_eq_true, Bool.not_eq_true'] at hnnm
        simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.refMut.injEq] at hτs
        rw [← hτs.2]
        exact substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnnm.1
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
        simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at hτs
    cases hτc : substGTySym θ τ with
    | refMut ρ_out τ_in =>
      have hf := hnot_nested ρ_out τ_in hτc
      simp [substGValNested2, hτc, substSymBNested2, hf, LLBCSharp.Val.substSymB,
        LLBCSharp.Val.containsSym, GVal.substSymB]
    | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
      rw [hτc] at htb
      simp [substGValNested2, hτc, substSymBNested2, htb, LLBCSharp.Val.substSymB,
        LLBCSharp.Val.containsSym, GVal.substSymB]
  | .pairL h₀ _, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl ha hns.1
        have hbs := substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old b hns.2
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB, ih1, hbs,
            gVal_substSymB_of_noSym_n2 σ_new σ_old b hns.2],
          by simp [substGValNested2, LLBCSharp.Val.containsSym, ih2]⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .pairR _ h₁, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | pair a b =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b (.bot τ) with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl hb hns.2
        have has := substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old a hns.1
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB, ih1, has,
            gVal_substSymB_of_noSym_n2 σ_new σ_old a hns.1],
          by simp [substGValNested2, LLBCSharp.Val.containsSym, ih2]⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .sumLeft h₀ _, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | left a _ =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl ha hns
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB, ih1], ih2⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .sumRight _ h₁, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | right _ b =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases hb : h₁.updateVal? b (.bot τ) with
      | none => rw [hb] at hu; cases hu
      | some b' =>
        rw [hb] at hu; cases hu
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl hb hns
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB, ih1], ih2⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .borrowMut _ h₀, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | borrowMut _ a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl ha hns
        exact ⟨by simp [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB, ih1], ih2⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .loanShr _ h₀, v₀, v₀_bot, hl, hu, hns => by
    cases v₀ with
    | loanShr _ a =>
      dsimp only [GHole.lookupVal?] at hl; dsimp only [GHole.updateVal?, Option.map] at hu
      cases ha : h₀.updateVal? a (.bot τ) with
      | none => rw [ha] at hu; cases hu
      | some a' =>
        rw [ha] at hu; cases hu
        obtain ⟨ih1, ih2⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hl ha hns
        exact ⟨by dsimp only [substGValNested2, LLBCSharp.Val.substSymB, GVal.substSymB]; rw [ih1], ih2⟩
    | _ => simp [GHole.lookupVal?] at hl
  | .inVar _ _, _, _, hl, _, _ | .inAbs _ _ _, _, _, hl, _, _ => by
    simp [GHole.lookupVal?] at hl

theorem absProj_substLoan_containsSym {ℓ_new ℓ_old : LLBC.Loan} {σ : LLBCSharp.SymId} :
    ∀ p : LLBCSharp.AbsProj, (p.substLoan ℓ_new ℓ_old).containsSym σ = p.containsSym σ
  | .projLoans _ _ _ | .projBorrows _ _ _ => rfl
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => rfl

theorem val_substLoan_containsSym {ℓ_new ℓ_old : LLBC.Loan} {σ : LLBCSharp.SymId} :
    ∀ v : LLBCSharp.Val, (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _ | .ignored _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v =>
    by simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsSym, val_substLoan_containsSym v]
  | .pair v₀ v₁ =>
    by simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsSym,
      val_substLoan_containsSym v₀, val_substLoan_containsSym v₁]

theorem substGStateNested2_substSymB_nested2 {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    (hinj : Function.Injective outerLoanOf) {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {h : GHole} {σ_new σ_old : LLBCSharp.SymId} {α : TyVar}
    {ρ_out ρ_in : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hlook : Ω.lookupHole? h = some (.symB σ_old (.tvar α))) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot (.tvar α))).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = .tvar α ∧ ∀ r ∈ p.regions, r ∈ (GTy.tvar α).allRegionsGen tps)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hτs : LLBCSharp.toSymbolicTy (θ α) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    (((substGStateNested2 outerLoanOf tps θ Ω).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).substSymB
        σ_new σ_old) =
      substGStateNested2 outerLoanOf tps θ (Ω.substSymB σ_new σ_old) := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hbot_nl, hother, habs_ns⟩ :=
    gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
  obtain ⟨hv₀_eq, _, _⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hvh hvh_upd hbot_ns hbot_nl
  apply LLBCSharp.State.ext
  · intro id'
    simp only [LLBCSharp.State.substSymB_apply, LLBCSharp.State.substLoan_apply,
      substGStateNested2_lookupIdent?, GState.substSymB]
    dsimp only [GState.lookupIdent?]
    rw [list_lookup_map_snd_n2]
    by_cases heq : id' = id
    · subst heq
      have hid' : Ω.env.lookup id' = some v₀ := hid
      rw [hid']; simp only [Option.map_some]; exact congrArg some hv₀_eq
    · cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        simp only [Option.map_some]
        rw [substGValNested2_substLoan_of_noSym outerLoanOf hinj θ (outerLoanOf σ_new) σ_old w
            (hother id' w heq hl').2 (hother id' w heq hl').1,
          substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old w (hother id' w heq hl').1,
          gVal_substSymB_of_noSym_n2 σ_new σ_old w (hother id' w heq hl').1]
  · dsimp only [LLBCSharp.State.substSymB, LLBCSharp.State.substLoan, substGStateNested2, GState.substSymB]
    rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
    apply list_flatMap_congr_mem_n2 Ω.abs
    intro A hA
    have hvals_nl : ∀ v ∈ A.vals, v.containsLoan (outerLoanOf σ_old) = false ∧ v.containsSym σ_old = false :=
      fun v hv => ⟨(habs_ns A hA v hv).2, (habs_ns A hA v hv).1⟩
    by_cases himp : A.isImplicit = true
    · have hAs := hvs.2.2 A hA; simp only [himp, ↓reduceIte] at hAs
      rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, hp⟩
      simp only [substGRegionAbsListNested2, himp, ↓reduceIte, GRegionAbs.substSymB, hregs]
      cases hfind : tps.find? (fun x => !x.noBorrows && (x.implicitRegion == some r_tp)) with
      | none => simp
      | some tp' =>
        dsimp only
        cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
        | refMut ρ_out' τ_in' =>
          by_cases hbor' : τ_in'.hasBorrows
          · have htp_mem : tp' ∈ tps := List.mem_of_find?_eq_some hfind
            have htp_pr := List.find?_some hfind
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at htp_pr
            obtain rfl := hvs.2.1 tp htp tp' htp_mem r_tp hnb hreg htp_pr.1 htp_pr.2
            by_cases hα : tp.id = α
            · subst hα; rw [hτs] at hτs'; cases hτs'; dsimp only; rw [hed]
              simp only [hbor, ↓reduceIte, List.map_cons, List.map_nil, LLBCSharp.RegionAbs.substLoan,
                LLBCSharp.RegionAbs.substSymB, List.map_flatMap]
              have h_out : ∀ q : GAbsProj,
                  ((nested2OuterVal outerLoanOf τ_in q).map (LLBCSharp.Val.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                    (LLBCSharp.Val.substSymB σ_new σ_old) =
                  nested2OuterVal outerLoanOf τ_in (q.substSymB σ_new σ_old) := by
                intro q; cases q with
                | projBorrows σ _ _ =>
                  by_cases hσ : σ == σ_old
                  · have : σ = σ_old := beq_iff_eq.mp hσ; subst this
                    simp [nested2OuterVal, GAbsProj.substSymB, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB]
                  · have hne : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                      beq_false_of_ne (fun h => hσ (beq_iff_eq.mpr (hinj h)))
                    simp [nested2OuterVal, GAbsProj.substSymB, hσ, LLBCSharp.Val.substLoan, hne, LLBCSharp.Val.substSymB]
                | projLoans σ _ _ =>
                  by_cases hσ : σ == σ_old
                  · have : σ = σ_old := beq_iff_eq.mp hσ; subst this
                    simp [nested2OuterVal, GAbsProj.substSymB, LLBCSharp.Val.substLoan, LLBCSharp.Val.substSymB]
                  · have hne : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                      beq_false_of_ne (fun h => hσ (beq_iff_eq.mpr (hinj h)))
                    simp [nested2OuterVal, GAbsProj.substSymB, hσ, LLBCSharp.Val.substLoan, hne, LLBCSharp.Val.substSymB]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
              have h_pipe : ∀ q : GAbsProj,
                  ((nested2PipeProj outerLoanOf τ_in ρ_in q).map (LLBCSharp.AbsProj.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                    (LLBCSharp.AbsProj.substSymB σ_new σ_old) =
                  nested2PipeProj outerLoanOf τ_in ρ_in (q.substSymB σ_new σ_old) := by
                intro q; cases q with
                | projBorrows σ _ _ | projLoans σ _ _ =>
                  by_cases hσ : σ == σ_old
                  · have : σ = σ_old := beq_iff_eq.mp hσ; subst this
                    simp [nested2PipeProj, GAbsProj.substSymB, LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB]
                  · have hne : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                      beq_false_of_ne (fun h => hσ (beq_iff_eq.mpr (hinj h)))
                    simp [nested2PipeProj, GAbsProj.substSymB, hσ, LLBCSharp.AbsProj.substLoan, hne, LLBCSharp.AbsProj.substSymB]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
              have h_main : ∀ q : GAbsProj,
                  ((nested2MainProj τ_in ρ_in q).map (LLBCSharp.AbsProj.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                    (LLBCSharp.AbsProj.substSymB σ_new σ_old) =
                  nested2MainProj τ_in ρ_in (q.substSymB σ_new σ_old) := by
                intro q; cases q with
                | projBorrows σ _ _ | projLoans σ _ _ =>
                  by_cases hσ : σ == σ_old
                  · have : σ = σ_old := beq_iff_eq.mp hσ; subst this
                    simp [nested2MainProj, GAbsProj.substSymB, LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB]
                  · simp [nested2MainProj, GAbsProj.substSymB, hσ, LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
              simp only [List.cons.injEq, LLBCSharp.RegionAbs.mk.injEq, and_true, true_and,
                List.flatMap_map]
              refine ⟨list_flatMap_congr_mem_n2 A.projs _ _ fun q _ => h_out q,
                list_flatMap_congr_mem_n2 A.projs _ _ fun q _ => h_pipe q,
                list_flatMap_congr_mem_n2 A.projs _ _ fun q _ => h_main q⟩
            · have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
                intro p hp_mem
                cases hcs : p.containsSym σ_old with
                | false => rfl
                | true =>
                  exfalso
                  have hpty := (hprojsTy A hA p hp_mem hcs).2.1
                  rw [(hp p hp_mem).1] at hpty; cases hpty; exact hα rfl
              have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
                list_map_eq_self_n2 fun p hp_mem => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp_mem)
              simp only [hbor', ↓reduceIte, hprojs_eq]
              cases h_ed : τ_in'.allRegions.eraseDups with
              | nil => simp
              | cons ρ_in' rest =>
                cases rest with
                | cons _ _ => simp
                | nil =>
                  simp only [List.map_cons, List.map_nil, LLBCSharp.RegionAbs.substLoan,
                    LLBCSharp.RegionAbs.substSymB, List.map_flatMap]
                  have h_out_ne : ∀ q ∈ A.projs,
                      ((nested2OuterVal outerLoanOf τ_in' q).map (LLBCSharp.Val.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                        (LLBCSharp.Val.substSymB σ_new σ_old) = nested2OuterVal outerLoanOf τ_in' q := by
                    intro q hq; have hns := hp_ns q hq
                    cases q with
                    | projBorrows σ _ _ | projLoans σ _ _ =>
                      have hneσ : σ ≠ σ_old := by
                        simp only [GAbsProj.containsSym, beq_eq_false_iff_ne] at hns; exact hns.symm
                      have hneℓ : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                        beq_false_of_ne (fun h => hneσ (hinj h))
                      simp [nested2OuterVal, LLBCSharp.Val.substLoan, hneℓ, LLBCSharp.Val.substSymB]
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
                  have h_pipe_ne : ∀ q ∈ A.projs,
                      ((nested2PipeProj outerLoanOf τ_in' ρ_in' q).map (LLBCSharp.AbsProj.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                        (LLBCSharp.AbsProj.substSymB σ_new σ_old) = nested2PipeProj outerLoanOf τ_in' ρ_in' q := by
                    intro q hq; have hns := hp_ns q hq
                    cases q with
                    | projBorrows σ _ _ | projLoans σ _ _ =>
                      have hneσ : σ ≠ σ_old := by
                        simp only [GAbsProj.containsSym, beq_eq_false_iff_ne] at hns; exact hns.symm
                      have hneℓ : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                        beq_false_of_ne (fun h => hneσ (hinj h))
                      simp [nested2PipeProj, LLBCSharp.AbsProj.substLoan, hneℓ, LLBCSharp.AbsProj.substSymB]
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
                  have h_main_ne : ∀ q ∈ A.projs,
                      ((nested2MainProj τ_in' ρ_in' q).map (LLBCSharp.AbsProj.substLoan (outerLoanOf σ_new) (outerLoanOf σ_old))).map
                        (LLBCSharp.AbsProj.substSymB σ_new σ_old) = nested2MainProj τ_in' ρ_in' q := by
                    intro q hq; have hns := hp_ns q hq
                    cases q with
                    | projBorrows σ _ _ | projLoans σ _ _ =>
                      have hneσ : σ ≠ σ_old := by
                        simp only [GAbsProj.containsSym, beq_eq_false_iff_ne] at hns; exact hns.symm
                      simp [nested2MainProj, LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB,
                        beq_false_of_ne hneσ]
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
                  simp only [List.cons.injEq, LLBCSharp.RegionAbs.mk.injEq, and_true, true_and]
                  refine ⟨list_flatMap_congr_mem_n2 A.projs _ _ h_out_ne,
                    list_flatMap_congr_mem_n2 A.projs _ _ h_pipe_ne,
                    list_flatMap_congr_mem_n2 A.projs _ _ h_main_ne⟩
          · simp [hbor']
        | _ => simp
    · have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
        intro p hp_mem
        cases hcs : p.containsSym σ_old with
        | false => rfl
        | true => exfalso; exact himp (hprojsTy A hA p hp_mem hcs).1
      have hp_nl : ∀ p ∈ A.projs, p.containsLoan (outerLoanOf σ_old) = false := by
        intro p hp_mem
        cases hcl : p.containsLoan (outerLoanOf σ_old) with
        | false => rfl
        | true =>
          exfalso
          exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨A, hA, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inr ⟨p, hp_mem, hcl⟩⟩))
      have hvals_eq : A.vals.map (GVal.substSymB σ_new σ_old) = A.vals :=
        list_map_eq_self_n2 fun v hv => gVal_substSymB_of_noSym_n2 σ_new σ_old v (hvals_nl v hv).2
      have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
        list_map_eq_self_n2 fun p hp => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp)
      simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte, GRegionAbs.substSymB,
        hvals_eq, hprojs_eq, List.map_cons, List.map_nil, LLBCSharp.RegionAbs.substLoan,
        LLBCSharp.RegionAbs.substSymB, List.map_map, Function.comp_def]
      congr 1; congr 1
      · apply List.map_congr_left; intro v hv
        rw [substGValNested2_substLoan_of_noSym outerLoanOf hinj θ (outerLoanOf σ_new) σ_old v
            (hvals_nl v hv).1 (hvals_nl v hv).2,
          substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old v (hvals_nl v hv).2]
      · simp only [List.map_filterMap]
        clear hvals_nl hvals_eq hprojs_eq
        generalize hps_eq : A.projs = ps at hp_ns hp_nl; clear hps_eq
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          dsimp only [List.filterMap_cons]
          have hpn := hp_ns p List.mem_cons_self
          have hpl := hp_nl p List.mem_cons_self
          have ih' := ih (fun q hq => hp_ns q (List.mem_cons_of_mem _ hq))
            (fun q hq => hp_nl q (List.mem_cons_of_mem _ hq))
          cases hsp : substGAbsProj? tps θ p with
          | none => exact ih'
          | some pc =>
            simp only [Option.map_some, List.cons.injEq]
            refine ⟨?_, ih'⟩
            cases p with
            | projBorrows σ _ _ | projLoans σ _ _ =>
              simp [GAbsProj.containsSym] at hpn
              simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩
              simp [LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB, beq_false_of_ne (Ne.symm hpn)]
            | pendingProjLoans ℓ _ _ | pendingProjBorrows ℓ _ _ =>
              simp [GAbsProj.containsLoan] at hpl
              simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩
              simp [LLBCSharp.AbsProj.substLoan, LLBCSharp.AbsProj.substSymB, beq_false_of_ne (Ne.symm hpl)]

private theorem tyParamDecl_eq_of_nodup_id_n2 :
    ∀ {tps : List TyParamDecl} {tp₁ tp₂ : TyParamDecl},
      (tps.map TyParamDecl.id).Nodup → tp₁ ∈ tps → tp₂ ∈ tps → tp₁.id = tp₂.id → tp₁ = tp₂
  | [], _, _, _, h1, _, _ => by cases h1
  | t :: ts, tp₁, tp₂, hnd, h1, h2, hid => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | hm1 <;> rcases List.mem_cons.mp h2 with rfl | hm2
    · rfl
    · exact absurd (List.mem_map.mpr ⟨tp₂, hm2, hid.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨tp₁, hm1, hid⟩) hnd.1
    · exact tyParamDecl_eq_of_nodup_id_n2 hnd.2 hm1 hm2 hid

theorem substGStateNested2_substSymB_explicit {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ)
    {Ω : GState} {h : GHole} {σ_new σ_old : LLBCSharp.SymId} {τ : GTy}
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnbt : noBorrowTvarIn tps τ = true) (hnnm : noExplicitNestedMut tps τ = true)
    (htb : (substGTySym θ τ).hasBorrows = true) :
    (substGStateNested2 outerLoanOf tps θ Ω).substSymB σ_new σ_old =
      substGStateNested2 outerLoanOf tps θ (Ω.substSymB σ_new σ_old) := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, _, hother, habs_ns⟩ :=
    gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
  obtain ⟨hv₀_eq, _⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hnbt hnnm htb σ_new σ_old hvh hvh_upd hbot_ns
  apply LLBCSharp.State.ext
  · intro id'
    simp only [LLBCSharp.State.substSymB_apply, substGStateNested2_lookupIdent?, GState.substSymB]
    dsimp only [GState.lookupIdent?]
    rw [list_lookup_map_snd_n2]
    by_cases heq : id' = id
    · subst heq
      have hid' : Ω.env.lookup id' = some v₀ := hid
      rw [hid']; simp only [Option.map_some]; exact congrArg some hv₀_eq
    · cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        simp only [Option.map_some]
        rw [substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old w (hother id' w heq hl').1,
          gVal_substSymB_of_noSym_n2 σ_new σ_old w (hother id' w heq hl').1]
  · dsimp only [LLBCSharp.State.substSymB, substGStateNested2, GState.substSymB]
    rw [List.flatMap_map, List.map_flatMap]
    apply list_flatMap_congr_mem_n2 Ω.abs
    intro A hA
    have hvals_eq : A.vals.map (GVal.substSymB σ_new σ_old) = A.vals :=
      list_map_eq_self_n2 fun v hv => gVal_substSymB_of_noSym_n2 σ_new σ_old v (habs_ns A hA v hv).1
    have hvals_c : (A.vals.map (substGValNested2 outerLoanOf θ)).map (LLBCSharp.Val.substSymB σ_new σ_old) =
        A.vals.map (substGValNested2 outerLoanOf θ) := by
      rw [List.map_map]
      apply List.map_congr_left; intro v hv
      exact substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old v (habs_ns A hA v hv).1
    by_cases himp : A.isImplicit = true
    · have hAs := hvs.2.2 A hA; simp only [himp, ↓reduceIte] at hAs
      rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, hp⟩
      have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
        intro p hp_mem
        cases hcs : p.containsSym σ_old with
        | false => rfl
        | true =>
          exfalso
          have hpty := (hprojsTy A hA p hp_mem hcs).2.1
          rw [(hp p hp_mem).1] at hpty
          rw [← hpty, noBorrowTvarIn] at hnbt
          cases hf : tps.find? (fun x => x.id == tp.id) with
          | none =>
            exfalso
            have hc : (fun x : TyParamDecl => x.id == tp.id) tp = true := beq_self_eq_true _
            exact List.find?_eq_none.mp hf tp htp hc
          | some tp' =>
            rw [hf] at hnbt; dsimp only at hnbt
            have htp'_id : tp'.id = tp.id := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == tp.id) hf)
            have htp'_mem := List.mem_of_find?_eq_some hf
            have heq := tyParamDecl_eq_of_nodup_id_n2 hvs.1 htp'_mem htp htp'_id
            subst heq; simp [hnb] at hnbt
      have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
        list_map_eq_self_n2 fun p hp_mem => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp_mem)
      simp only [substGRegionAbsListNested2, himp, ↓reduceIte, GRegionAbs.substSymB, hregs]
      cases hfind : tps.find? (fun x => !x.noBorrows && (x.implicitRegion == some r_tp)) with
      | none => simp
      | some tp' =>
        dsimp only
        cases LLBCSharp.toSymbolicTy (θ tp'.id) with
        | refMut ρ_out' τ_in' =>
          by_cases hbor' : τ_in'.hasBorrows
          · simp only [hbor', ↓reduceIte, hprojs_eq]
            cases h_ed : τ_in'.allRegions.eraseDups with
            | nil => simp
            | cons ρ_in' rest =>
              cases rest with
              | cons _ _ => simp
              | nil =>
                simp only [List.map_cons, List.map_nil, LLBCSharp.RegionAbs.substSymB]
                have h_out_ne : ∀ q ∈ A.projs,
                    (nested2OuterVal outerLoanOf τ_in' q).map (LLBCSharp.Val.substSymB σ_new σ_old) =
                      nested2OuterVal outerLoanOf τ_in' q := by
                  intro q _; cases q <;> rfl
                have h_main_ne : ∀ q ∈ A.projs,
                    (nested2MainProj τ_in' ρ_in' q).map (LLBCSharp.AbsProj.substSymB σ_new σ_old) =
                      nested2MainProj τ_in' ρ_in' q := by
                  intro q hq; have hns := hp_ns q hq
                  cases q with
                  | projBorrows σ _ _ | projLoans σ _ _ =>
                    simp only [GAbsProj.containsSym, beq_eq_false_iff_ne] at hns
                    simp [nested2MainProj, LLBCSharp.AbsProj.substSymB, beq_false_of_ne hns.symm]
                  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
                simp only [List.cons.injEq, LLBCSharp.RegionAbs.mk.injEq, and_true, true_and,
                  List.map_flatMap]
                refine ⟨list_flatMap_congr_mem_n2 A.projs _ _ h_out_ne, ?_,
                  list_flatMap_congr_mem_n2 A.projs _ _ h_main_ne⟩
                simp only [nested2PipeProj]
                exact list_flatMap_congr_mem_n2 A.projs _ _ fun q _ => by cases q <;> rfl
          · simp [hbor']
        | _ => simp
    · have hp_ns : ∀ p ∈ A.projs, p.containsSym σ_old = false := by
        intro p hp_mem
        cases hcs : p.containsSym σ_old with
        | false => rfl
        | true => exfalso; exact himp (hprojsTy A hA p hp_mem hcs).1
      have hprojs_eq : A.projs.map (GAbsProj.substSymB σ_new σ_old) = A.projs :=
        list_map_eq_self_n2 fun p hp_mem => gAbsProj_substSymB_of_noSym_n2 σ_new σ_old p (hp_ns p hp_mem)
      simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte, GRegionAbs.substSymB,
        hvals_eq, hprojs_eq, List.map_cons, List.map_nil, LLBCSharp.RegionAbs.substSymB, hvals_c]
      congr 2
      simp only [List.map_filterMap]
      clear hvals_eq hvals_c hprojs_eq
      generalize hps_eq : A.projs = ps at hp_ns; clear hps_eq
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        dsimp only [List.filterMap_cons]
        have hpn := hp_ns p List.mem_cons_self
        have ih' := ih (fun q hq => hp_ns q (List.mem_cons_of_mem _ hq))
        cases hsp : substGAbsProj? tps θ p with
        | none => exact ih'
        | some pc =>
          simp only [Option.map_some, List.cons.injEq]
          refine ⟨?_, ih'⟩
          cases p with
          | projBorrows σ _ _ | projLoans σ _ _ =>
            simp [GAbsProj.containsSym] at hpn
            simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩
            simp [LLBCSharp.AbsProj.substSymB, beq_false_of_ne (Ne.symm hpn)]
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩; rfl

private theorem substSymBNested2_containsBorrowShrRes_false_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan)
    (τ : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τ).containsBorrowShrRes ℓ = false := by
  dsimp only [substSymBNested2]
  cases τ with
  | refMut ρ_out τ_in =>
    by_cases hb : τ_in.hasBorrows <;> simp [hb, LLBCSharp.Val.containsBorrowShrRes]
  | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    dsimp only [substSymBNested2]
    split <;> rfl

theorem substGValNested2_containsBorrowShrRes_false_of_noLoan
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      v.containsLoan ℓ = false →
      (substGValNested2 outerLoanOf θ v).containsBorrowShrRes ℓ = false
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .loanMut _ _, _ => rfl
  | .borrowShr ℓ' _, h | .resBorrowMut ℓ' _, h => by
    simpa [substGValNested2, LLBCSharp.Val.containsBorrowShrRes, GVal.containsLoan] using h
  | .left v _, h | .right _ v, h =>
    substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ ℓ v h
  | .borrowMut _ v, h | .loanShr _ v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    exact substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ ℓ v h.2
  | .pair v₀ v₁, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    simp [substGValNested2, LLBCSharp.Val.containsBorrowShrRes,
      substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ ℓ v₀ h.1,
      substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ ℓ v₁ h.2]
  | .symB σ τ, _ => substSymBNested2_containsBorrowShrRes_false_n2 outerLoanOf σ ℓ (substGTySym θ τ)


end Nested2StateRel

end LeanDev.LLBCSharp.Generic
