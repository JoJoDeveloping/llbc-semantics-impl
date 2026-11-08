import LeanDev.LLBCSharp.Reorg.EndShrResBorrow
import LeanDev.LLBCSharp.Reorg.ActivateReserved
import LeanDev.LLBCSharp.Reborrow.Sync
import LeanDev.LLBCSharp.HLLC.BridgeReorg

namespace LeanDev.LLBCSharp

theorem ReleaseAbsValsHLLC.snoc_sharedBorrow {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hfresh : Ω' (.unnamed u) = Option.none) :
    ReleaseAbsValsHLLC Ω (vs ++ [.borrowShr ℓ τ]) (Ω'.set (.unnamed u) (.borrowShr ℓ τ))
      pairs (shrPairs ++ [(u, ℓ, τ)]) := by
  induction hrel with
  | nil _ => exact .sharedBorrow hfresh (.nil _)
  | plain hp _ ih => exact .plain hp (ih hfresh)
  | sharedBorrow hf _ ih => exact .sharedBorrow hf (ih hfresh)
  | mutBorrow hfa hfs _ hsize hty hv' ih => exact .mutBorrow hfa hfs (ih hfresh) hsize hty hv'

alias ReleaseAbsValsHLLC.snoc_sharedBorrow_local := ReleaseAbsValsHLLC.snoc_sharedBorrow

theorem ReleaseAbsValsHLLC.containsLoanMut_false {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanMut ℓ = Bool.false := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows hp ℓ
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rfl
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hv' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Val.containsLoanMut_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    · exact ih hw'

alias ReleaseAbsValsHLLC.containsLoanMut_false_of_mem := ReleaseAbsValsHLLC.containsLoanMut_false

theorem ReleaseAbsValsHLLC.not_lookup_loanShr {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {w : Val} (hw : w ∈ vs) {vh : ValHole}
    {ℓ : Loan} {v : Val} (hlook : w.lookup vh = some (.loanShr ℓ v)) : False := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
    · exact ih hw'
  | mutBorrow _ _ _ _ _ hp ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
        have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
        rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
          (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon
    · exact ih hw'

theorem Hole.root_absId?_ne_some_of_lookup_loanShr
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {v : Val} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hA : Ω.findAbs? a = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs a) A.vals Ω' pairs shrPairs) :
    h.root.absId? ≠ some a := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_loanShr (List.mem_of_getElem? hlook₀) hlook

alias Hole.root_absId?_ne_some_of_lookup_loanShr' := Hole.root_absId?_ne_some_of_lookup_loanShr

/-- A single `ReorgEnv.endAbstraction` step ending abstraction `a`. -/
inductive IsEndAbstractionAt (a : AbsId) : EnvState → EnvState → Prop where
  | step {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
      (hA : S.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ')
      (huniq : S.UniqueAbsAt A.absId)
      (hId : A.absId = a := by first | rfl | assumption | symm; assumption) :
      IsEndAbstractionAt a S (S.stepTo Ω' ρ')

/-- A zero or one `ReorgEnv.endAbstraction` step. -/
inductive IsEndAbstractionSeq : EnvState → EnvState → Prop where
  | refl (S : EnvState) : IsEndAbstractionSeq S S
  | step {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
      (hA : S.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ')
      (huniq : S.UniqueAbsAt A.absId) :
      IsEndAbstractionSeq S (S.stepTo Ω' ρ')

theorem IsEndAbstractionAt.toSeq {a : AbsId} {S S' : EnvState}
    (h : IsEndAbstractionAt a S S') : IsEndAbstractionSeq S S' := by
  cases h with
  | step hA hrel happly huniq _ => exact .step hA hrel happly huniq

theorem IsEndAbstractionAt.toReorg {a : AbsId} {S S' : EnvState}
    (h : IsEndAbstractionAt a S S') : ReorgEnv .llbcPlus S S' := by
  cases h with
  | step hA hrel happly huniq _ => exact .endAbstraction (Or.inl rfl) hA hrel happly huniq

theorem IsEndAbstractionSeq.toReorg {S S' : EnvState}
    (h : IsEndAbstractionSeq S S') : ReorgEnv .llbcPlus S S' := by
  induction h with
  | refl => exact .none
  | step hA hrel happly huniq => exact .endAbstraction (Or.inl rfl) hA hrel happly huniq

theorem StateRelMEnv.trans₀ {S₀ S₁ S₂ : EnvState}
    (h₁ : StateRelMEnv 0 S₀ S₁) (h₂ : StateRelMEnv 0 S₁ S₂) : StateRelMEnv 0 S₀ S₂ :=
  h₁.trans_zero_right h₂

theorem ApplyReleaseAbsValsEnv.sym_back_eq_of_backVar_eq₂ {Ω_rem₁ Ω_rem₂ : State} {a : AbsId}
    {ρ₁ ρ₂ ρ'₁ ρ'₂ : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₁ shrPairs₂ : List (Unnamed × Loan × Ty)}
    (h₁ : ApplyReleaseAbsValsEnv Ω_rem₁ a ρ₁ pairs shrPairs₁ ρ'₁)
    (h₂ : ApplyReleaseAbsValsEnv Ω_rem₂ a ρ₂ pairs shrPairs₂ ρ'₂)
    (hback : ∃ x₀ b₀, ρ₁.lookup? (backVar a) = some (.lam x₀ b₀) ∧
                      ρ₂.lookup? (backVar a) = some (.lam x₀ b₀)) :
    (∀ b, ρ'₁.lookup? (backVar b) = (ρ₁.erase (backVar a)).lookup? (backVar b) ∧
          ρ'₂.lookup? (backVar b) = (ρ₂.erase (backVar a)).lookup? (backVar b)) ∧
    (∀ σ₀, ((∃ u τ, (u, σ₀, τ) ∈ pairs) ∧ ρ'₁.lookup? (symVar σ₀) = ρ'₂.lookup? (symVar σ₀)) ∨
           ((∀ u τ, (u, σ₀, τ) ∉ pairs) ∧
            ρ'₁.lookup? (symVar σ₀) = ρ₁.lookup? (symVar σ₀) ∧
            ρ'₂.lookup? (symVar σ₀) = ρ₂.lookup? (symVar σ₀))) := by
  rcases hback with ⟨x₀, b₀, hb₁, hb₂⟩
  cases h₁ with
  | mk hev₁ hshr₁ =>
    cases h₂ with
    | mk hev₂ hshr₂ =>
      have he₁ : ((HLLC.Expr.app (.var (backVar a)) (.val (.lit .unit))).substMany ρ₁) =
          .app (.val (.lam x₀ b₀)) (.val (.lit .unit)) := by
        simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₁]
      have he₂ : ((HLLC.Expr.app (.var (backVar a)) (.val (.lit .unit))).substMany ρ₂) =
          .app (.val (.lam x₀ b₀)) (.val (.lit .unit)) := by
        simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₂]
      rw [he₁] at hev₁; rw [he₂] at hev₂
      cases hev₁.det hev₂
      refine ⟨fun b => ⟨(hshr₁.lookup?_backVar b).trans (lookup?_backVar_bindReleaseTupleEnv _ _ _ b),
                        (hshr₂.lookup?_backVar b).trans (lookup?_backVar_bindReleaseTupleEnv _ _ _ b)⟩,
              fun σ₀ => ?_⟩
      by_cases hm : ∃ u τ, (u, σ₀, τ) ∈ pairs
      · exact .inl ⟨hm, (hshr₁.lookup?_symVar σ₀).trans
          ((lookup?_symVar_bindReleaseTupleEnv_of_mem _ _ _ _ hm).trans (hshr₂.lookup?_symVar σ₀).symm)⟩
      · have hnot : ∀ u τ, (u, σ₀, τ) ∉ pairs := fun u τ h => hm ⟨u, τ, h⟩
        refine .inr ⟨hnot, ?_, ?_⟩
        · rw [hshr₁.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot]
          simp [symVar_ne_backVar σ₀ a]
        · rw [hshr₂.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot]
          simp [symVar_ne_backVar σ₀ a]

theorem lookup?_bindValSymsEnv_symVar_congr (v : Val) (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hsym : ∀ σ, ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    ∀ σ, (bindValSymsEnv v hv ρ₁).lookup? (symVar σ) = (bindValSymsEnv v hv ρ₂).lookup? (symVar σ) := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ' _ =>
    intro σ
    by_cases he : σ = σ'
    · subst he; simp [bindValSymsEnv]
    · simp [bindValSymsEnv, mt symVar_inj.mp he, hsym σ]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ hsym)
    | _ => exact ih₁ _ (ih₀ _ hsym)
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv hsym
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hsym

theorem evalVal_congr_find_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
                (ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowShr τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowRes τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem applyMergeAbsHLLC_lookup?_eq (A₀ A₁ A : RegionAbs) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (h₀ : ρ₁.lookup? (backVar A₀.absId) = ρ₂.lookup? (backVar A₀.absId))
    (h₁ : ρ₁.lookup? (backVar A₁.absId) = ρ₂.lookup? (backVar A₁.absId)) :
    (∀ σ, (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∧
    (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar A.absId) =
      (applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? (backVar A.absId) ∧
    (∀ b, b ≠ A.absId → (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar b) =
      ((ρ₁.erase (backVar A₀.absId)).erase (backVar A₁.absId)).lookup? (backVar b)) := by
  refine ⟨fun σ => by
    unfold applyMergeAbsHLLC
    simp [symVar_ne_backVar σ A.absId, symVar_ne_backVar σ A₁.absId,
          symVar_ne_backVar σ A₀.absId], ?_, fun b hb => by
    unfold applyMergeAbsHLLC
    simp [HLLCEnv.lookup?_set, mt backVar_inj.mp hb]⟩
  let P : Var → Prop := fun y => y = backVar A₀.absId ∨ y = backVar A₁.absId ∨ ∃ i, y = tmpVar i
  have htmp : ∀ i, P (tmpVar i) := fun i => .inr (.inr ⟨i, rfl⟩)
  have hzip : ∀ (ls : List (Loan × HLLC.Ty)) (n k : Nat) q x,
      (q, x) ∈ ls.zip ((List.range n).map (fun i => tmpVar (k + i))) → P x := by
    intro ls n k q x hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
    exact htmp _
  have hzip₂ : ∀ (ls₁ ls₂ : List (Loan × HLLC.Ty)) (n₁ n₂ k₁ k₂ : Nat) q x,
      (q, x) ∈ ls₁.zip ((List.range n₁).map (fun i => tmpVar (k₁ + i))) ++
               ls₂.zip ((List.range n₂).map (fun i => tmpVar (k₂ + i))) → P x := by
    intro ls₁ ls₂ n₁ n₂ k₁ k₂ q x hm
    rcases List.mem_append.mp hm with h₁' | h₂'
    · exact hzip _ _ _ _ _ h₁'
    · exact hzip _ _ _ _ _ h₂'
  unfold applyMergeAbsHLLC
  simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
  refine HLLC.Expr.SubstOn.letTuple htmp _
    (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
    (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
    (HLLC.Expr.SubstOn.letTuple htmp _
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
      (fun ρa ρb h => by
        simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inr (.inl rfl))]
        congr 1
        refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
        exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip _ _ _))
      (HLLC.Expr.SubstOn.letTuple htmp _
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
        (fun ρa ρb h => by
          simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl rfl)]
          congr 1
          refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))
        (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))))) ρ₁ ρ₂ ?_
  rintro y (rfl | rfl | ⟨i, rfl⟩)
  · exact h₀
  · exact h₁
  · exact (hno₁ i).trans (hno₂ i).symm

theorem ReleaseAbsValsMin.set_some_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {id : Ident} {w₁ w₂ : Val}
    (hrel : ReleaseAbsValsMin bound (Ω.set id w₁) vs Ω' pairs shrPairs)
    (hsym : ∀ σ, w₂.containsSym σ = w₁.containsSym σ) :
    ReleaseAbsValsMin bound (Ω.set id w₂) vs (Ω'.set id w₂) pairs shrPairs ∧ Ω' id = some w₁ := by
  generalize hΩ₀ : Ω.set id w₁ = Ω₀ at hrel
  induction hrel generalizing Ω with
  | nil _ =>
    subst hΩ₀
    rw [State.set_set_self]
    exact ⟨.nil _, State.set_self _ _ _⟩
  | plain hplain _ ih =>
    obtain ⟨hrel₂, hget⟩ := ih hΩ₀
    exact ⟨.plain hplain hrel₂, hget⟩
  | @sharedBorrow _ _ ℓ τ _ u _ _ hgt hfresh _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfresh; cases hfresh
    have hfresh₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfresh
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowShr ℓ τ)).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowShr ℓ τ)] at hrel₂
    exact ⟨.sharedBorrow hgt hfresh₂ hrel₂, hget⟩
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfreshAnon; cases hfreshAnon
    have hfreshAnon₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfreshAnon
    have hfreshSym₂ : (Ω.set id w₂).FreshSym σ :=
      State.FreshSym.set_eq_of_containsSym_eq hsym hfreshSym
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowMut ℓ (.sym σ τ))).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowMut ℓ (.sym σ τ))] at hrel₂
    exact ⟨.mutBorrow hgtAnon hgtSym hfreshAnon₂ hfreshSym₂ hrel₂ hsize hty hv', hget⟩

theorem ReleaseAbsValsHLLC.valHole_eq_here_of_lookup_borrowMut {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {w : Val} {vh : ValHole} {ℓ : Loan} {v : Val}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs)
    (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowMut ℓ v)) :
    vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  obtain ⟨_, _, _, _, hrel'⟩ := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows hp hlook)
  | sharedBorrow _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | mutBorrow _ _ _ _ _ hv' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') hlook)

theorem ReleaseAbsValsMin.of_set_borrowMut {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {idx : Nat} {ℓ₀ ℓ₁ : Loan} {v : Val}
    (hget : vals[idx]? = some (.borrowMut ℓ₀ v))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowMut ℓ₁ v)) Ω₁' pairs shrPairs) :
    ∃ Ω₀' u' σ' τ',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' pairs shrPairs ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowMut ℓ₀ (.sym σ' τ')) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowMut ℓ₁ (.sym σ' τ')) = some Ω₁' ∧
      v.sizeof = τ'.sizeof ∧
      v.ty = τ' := by
  induction vals generalizing idx Ω₀ pairs shrPairs with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @mutBorrow _ _ _ _ _ u' σ' τ' _ _ hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨hrest₀, hget₁'⟩ :=
          hrest.set_some_comm (w₂ := .borrowMut ℓ₀ (.sym σ' τ')) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowMut ℓ₀ (.sym σ' τ')), u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest₀ hsize hty hv',
          State.set_self _ _ _, ?_, hsize, hty⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .plain hp hrel₀, hlook', hupd', hsize', hty'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .sharedBorrow hgt hfresh hrel₀, hlook', hupd', hsize', hty'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize', hty'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv',
          hlook', hupd', hsize', hty'⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.reborrowMutBorrow`. -/
theorem endAbstraction_comm_reborrowMutBorrow {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)
  have hS_r : S_r.WF :=
    (StateRelMEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_l
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  by_cases hne : h.root.absId? = some A.absId
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq
      change S_l.Ω.lookup h = _ at hlook
      rw [h_eq] at hlook hupd
      cases hlook₀ : S_l.Ω.lookup (.abs A.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        have hlook_wr : w_r.lookup vh = some (.borrowMut ℓ₁ v) := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀
        simp only [State.update] at hupd₀
        cases hA_l : S_l.Ω.findAbs? A.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have hId_l : A_l.absId = A.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA_l)
          have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
            have hfind' := findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)
            rw [hfind'] at hA₁
            exact (Option.some.inj hA₁).symm
          have hwr_mem : w_r ∈ A.vals := by
            rw [hA_eq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          have hvh_here : vh = .here :=
            ReleaseAbsValsHLLC.valHole_eq_here_of_lookup_borrowMut hrel_vals hwr_mem hlook_wr
          subst hvh_here
          simp only [Val.lookup, Option.some.injEq] at hlook
          simp only [Val.update, Option.some.injEq] at hw_upd
          subst hlook; subst hw_upd
          obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
            ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly u
          have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
            ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
          dsimp only [S_r, EnvState.stepTo] at hmin
          rw [State.removeAbs_set, State.removeAbs_updateAbsVals_self, hA_eq] at hmin
          obtain ⟨Ω₁'_l, hmin₁, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
          obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ', hty_τ'⟩ :=
            ReleaseAbsValsMin.of_set_borrowMut hlook₀ hmin₁
          have hfresh_u : Ω₁'_l (.unnamed u) = Option.none := by
            rw [hmin₁.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]; exact hfreshAnon
          have ⟨hAl_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
          have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ₁ = Bool.false :=
            fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hAl_mem hw
          have hA_l' : S_l.findAbs? A_l.absId = some A_l := hId_l.symm ▸ hA_l
          have hmin_l' : ReleaseAbsValsMin u (S_l.Ω.removeAbs A_l.absId) A_l.vals Ω'_l p_min sp_min :=
            hId_l.symm ▸ hmin_l
          have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
            ReleaseAbsValsMin.freshLoan hmin_l' hvs (hfreshLoan.of_removeAbs A_l.absId)
          have hsize_sym : (Val.sym σ' τ').sizeof = τ.sizeof := by
            simp [Val.sizeof, ← hsize_τ', hsize]
          have hty_sym : EqUpToRegions (stateValTy Ω'_l (.sym σ' τ')) τ := by
            simpa [stateValTy_eq, Val.ty, ← hty_τ'] using hty
          obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hmin_l'.to_releaseAbsValsHLLC
          have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
            .step hA_l' hmin_l'.to_releaseAbsValsHLLC ha_l (hId_l.symm ▸ huniqA_l) hId_l
          have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
          obtain ⟨hv'_u', hev_u'⟩ := EvalHoleOrVal.exists_of_wf hS'_l (.id (.unnamed u')) (v := .sym σ' τ')
            (by intro _ hc; cases hc)
          have hstep_rb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
              ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (ρ'_l.setOpt (anonVar u) hv'_u')) :=
            .reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hev_u' hsize_sym trivial hty_sym
          obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_l hAl_mem
          have ha_l_id : ApplyReleaseAbsValsEnv (S_l.Ω.removeAbs A.absId) A.absId S_l.ρ p_min sp_min ρ'_l := hId_l ▸ ha_l
          obtain ⟨hback_eq, hsym_eq⟩ := ha_l_id.sym_back_eq_of_backVar_eq ha_min
            ⟨x₀, b₀, hId_l ▸ hA_ρ, by dsimp [S_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm]; exact hId_l ▸ hA_ρ⟩
          have heq_mid : StateRelMEnv 0
              ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (ρ'_l.setOpt (anonVar u) hv'_u'))
              (S_r.stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ'_min) :=
            StateRelMEnv.of_wf_sym_abs rfl (hstep_rb.preserves_wf hS'_l) hS'_min
              (fun σ₀ _ => by
                dsimp [S_r, EnvState.stepTo]
                rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
                rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
                · exact h₁₂
                · dsimp [S_r, EnvState.stepTo] at h₂
                  rw [h₁, h₂, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm])
              (fun B _ f₀ f₁ hf₀ hf₁ => by
                dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
                rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
                rw [(hback_eq B.absId).2] at hf₁
                dsimp [S_r, EnvState.stepTo] at hf₁
                have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
                    ((S_l.ρ.setOpt (anonVar u) hv?).erase (backVar A.absId)).lookup? (backVar B.absId) := by
                  simp [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
                rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
          exact ⟨_, hend_l, (hstep_rb.trans₀ heq_mid).trans₀ hrel_min⟩
  · have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
    let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max u h.root.unnamedId)
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
    obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
      hmin.pullback_set hfreshAnon
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.borrowMut ℓ₁ v) = some (Ω₁.removeAbs A.absId) :=
      State.update_removeAbs_ne_root hne hupd
    have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some (.borrowMut ℓ₀ v) := by
      rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
    obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
      hmin₁.pullback_update hupd_rem
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
    have hlook_l' : Ω'_l.lookup h = some (.borrowMut ℓ₀ v) := by
      rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
    have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
      rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]; exact hfreshAnon
    have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
    have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ₁ = Bool.false :=
      fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA_mem hw
    have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
      ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
    have huniq_l' : h.UniqueAbsIn Ω'_l :=
      (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    obtain ⟨hv'_l, heval_l'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h
      (fun _ hc => containsBorrowShrRes_of_lookup hlook_l' (by simpa [Val.containsBorrowShrRes] using hc))
    have hty_l' : EqUpToRegions (stateValTy Ω'_l v) τ := hty
    have hstep_rb : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (ρ'_l.setOpt (anonVar u) hv'_l)) :=
      .reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' heval_l' hsize huniq_l' hty_l'
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A hA_mem
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
      ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm]; exact hA_ρ⟩
    have heq_mid : StateRelMEnv 0
        ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (ρ'_l.setOpt (anonVar u) hv'_l))
        (S_r.stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep_rb.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by
          dsimp [S_r, EnvState.stepTo]
          rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · dsimp [S_r, EnvState.stepTo] at h₂
            rw [h₁, h₂, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
          rw [(hback_eq B.absId).2] at hf₁
          dsimp [S_r, EnvState.stepTo] at hf₁
          have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
              ((S_l.ρ.setOpt (anonVar u) hv?).erase (backVar A.absId)).lookup? (backVar B.absId) := by
            simp [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep_rb.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.absEndDupSharedBorrow` when `A.absId ≠ A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_ne {S_l : EnvState} {Ω'_r : State} {A_dup A : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_dup : S_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, S_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : S_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId ≠ A_dup.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId) A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ
  have hS_r : S_r.WF :=
    (StateRelMEnv.absEndDupSharedBorrow hA_dup hvals hloan huniq_dup).preserves_wf hS_l
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).findAbs? A.absId = some A at hA
    rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId :=
    (State.uniqueAbsAt_updateAbsVals S_l.Ω A_dup.absId _ A.absId).mp huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym h_l.root.unnamedId
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin
  rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
  let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l p_min sp_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hrel_l := hmin_l.to_releaseAbsValsHLLC
  have hne_loan : h_l.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr' hlook_l hA_l hrel_l
  have hlook_l' : Ω'_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), State.lookup_removeAbs_ne_root S_l.Ω hne_loan]; exact hlook_l
  have hA_dup' : Ω'_l.findAbs? A_dup.absId = some A_dup := by
    change (S_l.Ω.removeAbs A.absId).findAbs? A_dup.absId = some A_dup
    rw [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]; exact hA_dup
  have hupd_eq : Ω'_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf) = Ω'_min := by
    refine State.ext (fun _ => rfl) ?_
    simp only [State.updateAbsVals, Ω'_l]
    exact hmin.abs_eq.symm
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hrel_l
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hrel_l ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) := by
    have hs := StateRelMEnv.absEndDupSharedBorrow (S_l := S_l.stepTo Ω'_l ρ'_l)
      hA_dup' hvals ⟨h_l, v_l, hlook_l'⟩ (huniq_dup.removeAbs A.absId)
    rw [show (S_l.stepTo Ω'_l ρ'_l).Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf) = Ω'_min from hupd_eq] at hs
    exact hs
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · exact h₁.trans h₂.symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [(hback_eq B.absId).1] at hf₀; rw [(hback_eq B.absId).2] at hf₁
        dsimp [S_r, EnvState.stepTo] at hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem ReleaseAbsValsHLLC.valHole_eq_here_of_lookup_borrowShr {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowShr ℓ τ)) : vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  obtain ⟨_, _, _, _, hrel'⟩ := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    exact (Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook).1
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon

theorem ReleaseAbsValsHLLC.not_lookup_borrowRes {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowRes ℓ τ)) : False := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  obtain ⟨_, _, _, _, hrel'⟩ := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at hcon; cases hcon

theorem ReleaseAbsValsMin.of_set_borrowShr {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {idx : Nat} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hget : vals[idx]? = some (.borrowShr ℓ₀ τ))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ₁ τ)) Ω₁' pairs shrPairs) :
    ∃ Ω₀' u' shrPairs₀,
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' pairs shrPairs₀ ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ₀ τ) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ₁ τ) = some Ω₁' := by
  induction vals generalizing idx Ω₀ pairs shrPairs with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ _ u' _ _ hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ₀ τ) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ₀ τ), u', _,
          .sharedBorrow hgt hfresh hrest₀, State.set_self _ _ _, ?_⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', sp₀, .plain hp hrel₀, hlook', hupd'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', _, .sharedBorrow hgt hfresh hrel₀, hlook', hupd'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', sp₀, .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv', hlook', hupd'⟩

theorem Hole.root_ne_unnamed_of_lookup_none {Ω : State} {h : Hole} {w : Val} {u : Unnamed}
    (hlook : Ω.lookup h = some w) (hfresh : Ω (.unnamed u) = none) :
    h.root ≠ .id (.unnamed u) := by
  intro hr
  obtain ⟨vh, heq⟩ := Hole.exists_root_append h
  rw [heq, hr, Hole.ofRoot, State.lookup_append_none (h := .id (.unnamed u)) hfresh] at hlook
  cases hlook

theorem ReleaseAbsValsMin.pullback_update_borrow {bound : Nat} {Ω_l Ω_r Ω'_r : State}
    {h : Hole} {u_b w_b : Val} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hlook : Ω_l.lookup h = some u_b)
    (hupd : Ω_l.update h w_b = some Ω_r)
    (hfresh_imp : ∀ σ, bound < σ → Ω_r.FreshSym σ → Ω_l.FreshSym σ)
    (hrel : ReleaseAbsValsMin bound Ω_r vs Ω'_r pairs shrPairs) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l pairs shrPairs ∧
      Ω'_l.lookup h = some u_b ∧ Ω'_l.update h w_b = some Ω'_r := by
  induction hrel generalizing Ω_l with
  | nil _ => exact ⟨Ω_l, .nil Ω_l, hlook, hupd⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook hupd hfresh_imp
    exact ⟨Ω'_l, .plain hplain hrel_l, hlook_l, hupd_l⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) :=
      Hole.root_ne_unnamed_of_lookup_none (State.lookup_of_update hupd) hfresh
    have hfresh_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfresh]
    have hlook_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).lookup h = some u_b := by
      rw [State.lookup_set_ne_root Ω_l (.borrowShr ℓ τ) hne, hlook]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).update h w_b =
        some (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)) := by
      rw [State.update_set_ne_root Ω_l (.borrowShr ℓ τ) w_b hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).FreshSym σ := by
      intro σ hσ hfr_set
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl rfl
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook_set hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .sharedBorrow hgt hfresh_l hrel_l, hlook_l, hupd_l⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ₀ τ _ _ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) :=
      Hole.root_ne_unnamed_of_lookup_none (State.lookup_of_update hupd) hfreshAnon
    have hfreshAnon_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfreshAnon]
    have hfreshSym_l : Ω_l.FreshSym σ₀ := hfresh_imp σ₀ hgtSym hfreshSym
    have hlook_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).lookup h = some u_b := by
      rw [State.lookup_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) hne, hlook]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).update h w_b =
        some (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))) := by
      rw [State.update_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) w_b hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ := by
      intro σ hσ hfr_set
      have hne_σ : σ ≠ σ₀ := fun hEq => by
        subst hEq
        exact hfr_set (Or.inl ⟨.unnamed u, .borrowMut ℓ (.sym σ τ),
          State.set_self Ω₀ (.unnamed u) _, by simp [Val.containsSym]⟩)
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v'', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfreshAnon] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl
        (by simp [Val.containsSym, hne_σ])
    obtain ⟨Ω'_l, hrel_l, hlook_l, hupd_l⟩ := ih hlook_set hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .mutBorrow hgtAnon hgtSym hfreshAnon_l hfreshSym_l hrel_l hsize hty hv', hlook_l, hupd_l⟩

theorem State.FreshSym.of_update_removeAbs_noSym {Ω₁ Ω₂ : State} {h : Hole} {u_b w_b : Val}
    {a : AbsId} {σ : SymId}
    (hlook : Ω₁.lookup h = some u_b)
    (hupd : Ω₁.update h w_b = some Ω₂)
    (hw_sym : w_b.containsSym σ = Bool.false)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  by_cases hne : h.root.absId? = some a
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq; rw [h_eq] at hlook hupd
      cases hlook₀ : Ω₁.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        obtain ⟨w_r, _, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        simp only [State.update] at hupd₀
        cases hA₁ : Ω₁.findAbs? a with
        | none => simp [hA₁] at hupd₀
        | some A₁ =>
          simp only [hA₁] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀; subst hupd₀
          rw [State.removeAbs_updateAbsVals_self]
          exact hf
  · exact State.FreshSym.of_update hf (State.update_removeAbs_ne_root hne hupd) hw_sym

theorem RewriteBorrowShr.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

theorem ReleaseAbsValsMin.pullback_borrowShr_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₂ : List (Unnamed × Loan × Ty)}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀ τ))
    (hupd : Ω₁.update h (.borrowShr ℓ₁ τ) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs₂)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h' shrPairs₁,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs₁ ∧
      Ω'_1.lookup h' = some (.borrowShr ℓ₀ τ) ∧
      Ω'_1.update h' (.borrowShr ℓ₁ τ) = some Ω'_2 ∧
      h'.UniqueAbsIn Ω'_1 := by
  by_cases hne : h.root.absId? = some a
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
    | abs absId₀ idx =>
      rw [hr] at hne h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hne
      rw [hne, Hole.ofRoot] at h_eq; rw [h_eq] at hlook hupd
      cases hlook₀ : Ω₁.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        have hlook_wr : w_r.lookup vh = some (.borrowShr ℓ₁ τ) := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA₁ : Ω₁.findAbs? a with
        | none => simp [hA₁] at hlook₀
        | some A₁ =>
          simp only [hA₁] at hlook₀ hupd₀
          have hlt : idx < A₁.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀; subst hupd₀
          have hA_eq : A₂ = { A₁ with vals := A₁.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA₁ (A₁.vals.set idx w_r)] at hA₂
            exact (Option.some.inj hA₂).symm
          have hwr_mem : w_r ∈ A₂.vals := by
            rw [hA_eq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          have hvh_here : vh = .here :=
            ReleaseAbsValsHLLC.valHole_eq_here_of_lookup_borrowShr hmin₂.to_releaseAbsValsHLLC hwr_mem hlook_wr
          subst hvh_here
          simp only [Val.lookup, Option.some.injEq] at hlook
          simp only [Val.update, Option.some.injEq] at hw_upd
          subst hlook; subst hw_upd
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hmin₂
          obtain ⟨Ω'_1, u', sp₁, hmin₁, hlook_u', hupd_u'⟩ :=
            ReleaseAbsValsMin.of_set_borrowShr hlook₀ hmin₂
          exact ⟨A₁, Ω'_1, .id (.unnamed u'), sp₁, rfl, hmin₁, hlook_u', hupd_u', trivial⟩
  · have hA₁ : Ω₁.findAbs? a = some A₂ := by
      rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₂
    have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
    have hupd_rem : (Ω₁.removeAbs a).update h (.borrowShr ℓ₁ τ) = some (Ω₂.removeAbs a) :=
      State.update_removeAbs_ne_root hne hupd
    obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
      hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
    exact ⟨A₂, Ω'_1, h, shrPairs₂, hA₁, hmin₁, hlook_1', hupd_1',
      (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

theorem RewriteBorrowShr.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | step _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShr {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₂ : List (Unnamed × Loan × Ty)}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs₂)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 shrPairs₁,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs₁ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 shrPairs₂ with
  | refl => exact ⟨A₂, Ω'_2, shrPairs₂, hA₂, hmin₂, .refl Ω'_2⟩
  | step hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', sp_mid, hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowShr_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, .step hrew' hlook' hupd' huniq'⟩

theorem RewriteBorrowShrList.freshAbsId {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hf : Ω₁.FreshAbsId a) :
    Ω₂.FreshAbsId a := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshAbsId hf)

theorem RewriteBorrowShrList.freshSym_removeAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.freshSym_removeAbs hf)

theorem RewriteBorrowShrList.uniqueAbsAt_inv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {a : AbsId} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | nil => exact huniq
  | cons hstep _ ih => exact hstep.uniqueAbsAt_inv (ih huniq)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrList {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₂ : List (Unnamed × Loan × Ty)}
    {splits : List (Loan × Loan)} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs₂)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 shrPairs₁,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs₁ ∧
      RewriteBorrowShrList splits Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 shrPairs₂ with
  | nil _ => exact ⟨A₂, Ω'_2, shrPairs₂, hA₂, hmin₂, .nil Ω'_2⟩
  | cons hstep _ ih =>
    obtain ⟨A_mid, Ω'_mid, sp_mid, hA_mid, hmin_mid, hrest'⟩ :=
      ih hA₂ hmin₂ (fun σ hgt => hstep.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hstep'⟩ :=
      ReleaseAbsValsMin.pullback_rewriteBorrowShr hstep hA_mid hmin_mid hfresh₁
    exact ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, .cons hstep' hrest'⟩

theorem ReleaseAbsValsMin.not_containsLoanShr_mut_borrowMut {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ₀ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ₀ ∧ ¬ Ω.containsLoanMut ℓ₀ ∧ ¬ Ω.containsBorrowMut ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ ∧ ¬ Ω'.containsLoanMut ℓ₀ ∧ ¬ Ω'.containsBorrowMut ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih (fun w hw => hvs w (.tail _ hw)) hno
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
        · exact hno.1 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.1 (Or.inr hA)
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanMut] at hcon'
        · exact hno.2.1 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.2.1 (Or.inr hA)
    · rintro (⟨id', v', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsBorrowMut] at hcon'
        · exact hno.2.2 (Or.inl ⟨id', v', hlook', hcon'⟩)
      · exact hno.2.2 (Or.inr hA)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hbm : (Val.borrowMut ℓ v').containsBorrowMut ℓ₀ = Bool.false := hvs _ (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
        · exact hno.1 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.1 (Or.inr hA)
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsLoanMut] at hcon'
        · exact hno.2.1 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.2.1 (Or.inr hA)
    · rintro (⟨id', v'', hlook', hcon'⟩ | hA)
      · simp only [State.set_apply] at hlook'
        split at hlook'
        · injection hlook' with hEq; subst hEq; simp [Val.containsBorrowMut, hbm.1] at hcon'
        · exact hno.2.2 (Or.inl ⟨id', v'', hlook', hcon'⟩)
      · exact hno.2.2 (Or.inr hA)

theorem ReleaseAbsValsMin.not_contains_of_update_unit {bound : Nat} {Ω_l Ω'_l Ω'_c : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {h_loan : Hole} {u_loan : Val} {a : AbsId} {A₁ : RegionAbs} {ℓ' : Loan}
    (hlook : Ω_l.lookup h_loan = some u_loan)
    (hne : h_loan.root.absId? ≠ some a)
    (hA_l : Ω_l.findAbs? a = some A₁)
    (hroot : h_loan.root.unnamedId ≤ bound)
    (hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs a) A₁.vals Ω'_l pairs shrPairs)
    (hno_l : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (hupd'_c : Ω'_l.update h_loan (.lit .unit) = some Ω'_c) :
    ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hno_c := hno_l Ω_c hupd_c
  have hA_c : Ω_c.findAbs? a = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd_c]
  have hupd_rem_c : (Ω_l.removeAbs a).update h_loan (.lit .unit) = some (Ω_c.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd_c
  obtain ⟨Ω'_c1, hupd'_c1, hmin_c⟩ :=
    hmin_l.update_comm hupd_rem_c hroot (Nat.zero_le bound)
  rw [hupd'_c1] at hupd'_c
  injection hupd'_c with hEq; subst hEq
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_c
  have hvs : ∀ w ∈ A₁.vals, w.containsBorrowMut ℓ' = Bool.false := by
    intro w hw
    cases hcon : w.containsBorrowMut ℓ'
    · rfl
    · exact False.elim (hno_c.2.2 (Or.inr ⟨A₁, hA_mem, List.any_eq_true.mpr ⟨w, hw, hcon⟩⟩))
  refine hmin_c.not_containsLoanShr_mut_borrowMut hvs ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.1 (Or.inl h)
    · exact hno_c.1 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.2.1 (Or.inl h)
    · exact hno_c.2.1 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  · rintro (h | ⟨B, hB, hcon⟩)
    · exact hno_c.2.2 (Or.inl h)
    · exact hno_c.2.2 (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem SharedReborrowVal.mono_freshSym_le_maxSym {Ω₁ Ω₂ : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω₁ v v_k v_f splits)
    (hfresh : ∀ σ : SymId, σ ≤ v_f.maxSym → Ω₁.FreshSym σ → Ω₂.FreshSym σ) :
    SharedReborrowVal Ω₂ v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | sym hplain hfs hsize hty => exact .sym hplain (hfresh _ (Nat.le_refl _) hfs) hsize hty
  | left τ _ ih => exact .left τ (ih hfresh)
  | right τ _ ih => exact .right τ (ih hfresh)
  | pair _ _ hdisj ih₁ ih₂ =>
    exact .pair
      (ih₁ (fun σ hle => hfresh σ (Nat.le_trans hle (Nat.le_max_left _ _))))
      (ih₂ (fun σ hle => hfresh σ (Nat.le_trans hle (Nat.le_max_right _ _))))
      hdisj
  | loanShr_keep _ ih => exact .loanShr_keep (ih hfresh)
  | loanShr_fresh _ ih => exact .loanShr_fresh (ih hfresh)
  | loanShr_split_keep _ ih => exact .loanShr_split_keep (ih hfresh)
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh (ih hfresh)

theorem lookup?_bindValSymsEnv_backVar (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) (b : AbsId) :
    (bindValSymsEnv v hv ρ).lookup? (backVar b) = ρ.lookup? (backVar b) := by
  induction v generalizing hv ρ with
  | sym σ' _ => simp [bindValSymsEnv, (symVar_ne_backVar σ' b).symm]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact (ih₁ hv₁ _).trans (ih₀ hv₀ _)
    | _ => exact (ih₁ _ _).trans (ih₀ _ _)
  | left v _ ih => cases hv with | inl hv' => exact ih hv' _ | _ => exact ih _ _
  | right v _ ih => cases hv with | inr hv' => exact ih hv' _ | _ => exact ih _ _
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem lookup?_bindValSymsEnv_symVar_cases (v : Val) (hv : HLLC.Val) (ρ₁ ρ₂ : HLLCEnv) (σ : SymId) :
    (v.containsSym σ = Bool.false ∧ (bindValSymsEnv v hv ρ₁).lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∨
    (v.containsSym σ = Bool.true ∧
      (bindValSymsEnv v hv ρ₁).lookup? (symVar σ) = (bindValSymsEnv v hv ρ₂).lookup? (symVar σ)) := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ' _ =>
    by_cases he : σ = σ'
    · subst he; exact .inr ⟨by simp [Val.containsSym], by simp [bindValSymsEnv]⟩
    · exact .inl ⟨by simp [Val.containsSym, beq_false_of_ne he],
                  by simp [bindValSymsEnv, mt symVar_inj.mp he]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    have hstep (a b : HLLC.Val) :
        ((v₀.pair v₁).containsSym σ = Bool.false ∧
          (bindValSymsEnv v₁ b (bindValSymsEnv v₀ a ρ₁)).lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∨
        ((v₀.pair v₁).containsSym σ = Bool.true ∧
          (bindValSymsEnv v₁ b (bindValSymsEnv v₀ a ρ₁)).lookup? (symVar σ) =
          (bindValSymsEnv v₁ b (bindValSymsEnv v₀ a ρ₂)).lookup? (symVar σ)) := by
      rcases ih₁ b (bindValSymsEnv v₀ a ρ₁) (bindValSymsEnv v₀ a ρ₂) with ⟨hf₁, he₁⟩ | ⟨ht₁, he₁⟩
      · rcases ih₀ a ρ₁ ρ₂ with ⟨hf₀, he₀⟩ | ⟨ht₀, he₀⟩
        · exact .inl ⟨by simp [Val.containsSym, hf₀, hf₁], he₁.trans he₀⟩
        · obtain ⟨_, he₁'⟩ | ⟨ht₁', _⟩ := ih₁ b (bindValSymsEnv v₀ a ρ₂) ρ₂
          · exact .inr ⟨by simp [Val.containsSym, ht₀], he₁.trans (he₀.trans he₁'.symm)⟩
          · rw [hf₁] at ht₁'; cases ht₁'
      · exact .inr ⟨by simp [Val.containsSym, ht₁], he₁⟩
    cases hv with
    | pair a b => exact hstep a b
    | _ => exact hstep _ _
  | left v τ ih =>
    have hstep (a : HLLC.Val) := ih a ρ₁ ρ₂
    cases hv with
    | inl a => simpa [Val.containsSym, bindValSymsEnv] using hstep a
    | _ => simpa [Val.containsSym, bindValSymsEnv] using hstep _
  | right v τ ih =>
    have hstep (a : HLLC.Val) := ih a ρ₁ ρ₂
    cases hv with
    | inr a => simpa [Val.containsSym, bindValSymsEnv] using hstep a
    | _ => simpa [Val.containsSym, bindValSymsEnv] using hstep _
  | borrowMut _ v ih | loanShr _ v ih => simpa [Val.containsSym, bindValSymsEnv] using ih hv ρ₁ ρ₂
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact .inl ⟨rfl, rfl⟩

theorem evalHoleOrVal_loanShr_after_endAbs {S_l : EnvState} {Ω'_l : State} {A₁ : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_l : HLLCEnv}
    {h_loan : Hole} {ℓ₀ : Loan} {v : Val} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF) (hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF)
    (hA_l : S_l.findAbs? A₁.absId = some A₁)
    (hrel_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A₁.absId) A₁.vals Ω'_l pairs shrPairs)
    (ha_l : ApplyReleaseAbsValsEnv (S_l.Ω.removeAbs A₁.absId) A₁.absId S_l.ρ pairs shrPairs ρ'_l)
    (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hlook' : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?) :
    ∃ hv_v, hv? = some hv_v ∧ EvalHoleOrVal Ω'_l ρ'_l h_loan v (some hv_v) := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hloan huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  have hf_rem : ∀ ℓ, (S_l.Ω.removeAbs A₁.absId).findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_removeAbs_no_loanShr hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hA_l
      (fun z hz => hrel_l.vals_countLoanShr_zero hz ℓ)
  have hf'_l : ∀ ℓ, Ω'_l.findSharedLoanVal? ℓ = S_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    ((hrel_l.preserves_loanShr (fun ℓ' => (hS_l.uniqueLoanShr ℓ').of_removeAbs A₁.absId)
      (hS_l.loanShrClean.of_removeAbs A₁.absId)).2.2 ℓ).trans (hf_rem ℓ)
  obtain ⟨x₀, b₀, hA₁_ρ⟩ := hS_l.abs_bound A₁ (List.mem_of_find?_eq_some hA_l)
  obtain ⟨_, hsym_self⟩ := ha_l.sym_back_eq_of_backVar_eq ha_l ⟨x₀, b₀, hA₁_ρ, hA₁_ρ⟩
  have hsym_rem : ∀ σ, ¬ (S_l.Ω.removeAbs A₁.absId).FreshSym σ →
      ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ hnot => by
    rcases hsym_self σ with ⟨⟨u', τ', hm⟩, _⟩ | ⟨_, h₁, _⟩
    · exact False.elim (hnot (hrel_l.inv.2.2.2.1 (u', σ, τ') hm))
    · exact h₁
  have hev_v' : EvalVal Ω'_l ρ'_l v (some hv_v) := hev_v.congr_find_and_sym hf'_l
    (fun σ hc => hsym_rem σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? ((hf_rem ℓ₀).trans hf₀) hc))
    (fun ℓ w σ hfw hc => hsym_rem σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? ((hf_rem ℓ).trans hfw) hc))
  obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h_loan fun ℓ' hc =>
    containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc)
  cases EvalHoleOrVal.of_evalVal_some hev_v' heval'
  exact ⟨hv_v, rfl, heval'⟩

theorem stateRelMEnv_after_sharedReborrow {Ω'_min Ω_rem₁ Ω_rem₂ : State}
    {v_fresh : Val} {hv_v : HLLC.Val} {absId a : AbsId} {ρ_l ρ'_l ρ'_min : HLLCEnv}
    {p_min : List (Unnamed × SymId × Ty)} {sp_l sp_min : List (Unnamed × Loan × Ty)}
    (hwf_l : EnvState.WF ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set
      (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩)
    (hwf_min : EnvState.WF ⟨Ω'_min, ρ'_min⟩)
    (hne_id : a ≠ absId)
    (ha_l : ApplyReleaseAbsValsEnv Ω_rem₁ a ρ_l p_min sp_l ρ'_l)
    (ha_min : ApplyReleaseAbsValsEnv Ω_rem₂ a
      ((bindValSymsEnv v_fresh hv_v ρ_l).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
      p_min sp_min ρ'_min)
    (hA_ρ : ∃ x₀ b₀, ρ_l.lookup? (backVar a) = some (.lam x₀ b₀))
    (hpairs_vf : ∀ {u σ τ}, (u, σ, τ) ∈ p_min → v_fresh.containsSym σ = Bool.false) :
    StateRelMEnv 0
      ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩
      ⟨Ω'_min, ρ'_min⟩ := by
  obtain ⟨x₀, b₀, hA_ρ⟩ := hA_ρ
  have hA_r : (((bindValSymsEnv v_fresh hv_v ρ_l).set
      (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))).lookup? (backVar a)) = some (.lam x₀ b₀) := by
    simp [mt backVar_inj.mp hne_id, lookup?_bindValSymsEnv_backVar, hA_ρ]
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq₂ ha_min ⟨x₀, b₀, hA_ρ, hA_r⟩
  refine StateRelMEnv.of_wf_sym_abs rfl hwf_l hwf_min (fun σ₀ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)
  · dsimp only
    simp only [HLLCEnv.lookup?_set, symVar_ne_backVar σ₀ absId, ↓reduceIte]
    rcases hsym_eq σ₀ with ⟨⟨u', τ', hm⟩, h₁₂⟩ | ⟨_, h₁, h₂⟩
    · rcases lookup?_bindValSymsEnv_symVar_cases v_fresh hv_v ρ'_l ρ_l σ₀ with ⟨_, he⟩ | ⟨ht, _⟩
      · exact he.trans h₁₂
      · rw [hpairs_vf hm] at ht; cases ht
    · simp only [HLLCEnv.lookup?_set, symVar_ne_backVar σ₀ absId, ↓reduceIte] at h₂
      rcases lookup?_bindValSymsEnv_symVar_cases v_fresh hv_v ρ'_l ρ_l σ₀ with ⟨hf, he⟩ | ⟨_, he⟩
      · rcases lookup?_bindValSymsEnv_symVar_cases v_fresh hv_v ρ_l ρ_l σ₀ with ⟨_, he'⟩ | ⟨ht', _⟩
        · exact he.trans (h₁.trans (he'.symm.trans h₂.symm))
        · rw [hf] at ht'; cases ht'
      · exact he.trans h₂.symm
  · dsimp only at hf₀ hf₁
    rw [(hback_eq B.absId).2] at hf₁
    by_cases hb : B.absId = absId
    · subst hb
      simp only [HLLCEnv.lookup?_set, ↓reduceIte] at hf₀
      simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp hne_id.symm, ↓reduceIte, HLLCEnv.lookup?_set] at hf₁
      rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
    · simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hb, ↓reduceIte,
        lookup?_bindValSymsEnv_backVar, (hback_eq B.absId).1] at hf₀
      have h : (ρ_l.erase (backVar a)).lookup? (backVar B.absId) =
          (((bindValSymsEnv v_fresh hv_v ρ_l).set (backVar absId)
            (.lam (tmpVar 0) (.val (.lit .unit)))).erase (backVar a)).lookup? (backVar B.absId) := by
        simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb, lookup?_bindValSymsEnv_backVar]
      rw [h, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.reborrowSharedBorrow`. -/
theorem endAbstraction_comm_reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hA : (S_l.stepTo (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).removeAbs A.absId) A.absId
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).stepTo Ω'_r ρ'_r) := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  let S_step := S_l.stepTo (Ω_r.pushAbs B_new) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  have hS_step : S_step.WF :=
    (StateRelMEnv.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits (regions := regions)).preserves_wf hS_l
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  have hne_id : A.absId ≠ absId := by
    intro hEq
    change (Ω_r.pushAbs B_new).findAbs? A.absId = some A at hA
    rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_r] at hA
    injection hA with hA_eq
    have hmem : Val.loanShr ℓ₁ v_fresh ∈ A.vals := by rw [← hA_eq]; simp [B_new]
    exact hrel_vals.not_loanShr_mem hmem
  have hA_r : Ω_r.findAbs? A.absId = some A := by
    change (Ω_r.pushAbs B_new).findAbs? A.absId = some A at hA
    rwa [State.findAbs?_pushAbs_ne Ω_r hne_id] at hA
  have huniqA_r : Ω_r.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max (Ω_r.removeAbs A.absId).maxSym
    (max (Ω₁.removeAbs A.absId).maxSym
      (max (S_l.Ω.removeAbs A.absId).maxSym (max v_fresh.maxSym h_loan.root.unnamedId)))
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_step hA huniqA hrel_vals happly bound
  have hS'_min : (S_step.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_step (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_step, EnvState.stepTo] at hmin
  rw [State.removeAbs_pushAbs_ne Ω_r hne_id.symm] at hmin
  let Ω'_r_min : State := { Ω'_min with abs := (Ω_r.removeAbs A.absId).abs }
  have hmin_r : ReleaseAbsValsMin bound (Ω_r.removeAbs A.absId) A.vals Ω'_r_min p_min sp_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hfresh₁_bound : ∀ σ', bound < σ' → (Ω₁.removeAbs A.absId).FreshSym σ' :=
    fun σ' hgt => State.freshSym_of_maxSym_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt)
  obtain ⟨A₂, Ω₂'_l, sp₂, hA₂, hmin₂, hrewSplits'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrList hrewSplits hA_r hmin_r
      (fun σ' hgt => hrew.freshSym_removeAbs (hfresh₁_bound σ' hgt))
  obtain ⟨A₁, Ω₁'_l, sp₁, hA₁, hmin₁, hrew'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShr hrew hA₂ hmin₂ hfresh₁_bound
  have hne : h_loan.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr'
      (State.lookup_of_update hupd) hA₁ hmin₁.to_releaseAbsValsHLLC
  have hA_l : S_l.Ω.findAbs? A.absId = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : S_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd (hrew.uniqueAbsAt_inv (hrewSplits.uniqueAbsAt_inv huniqA_r))
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hloan
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h_loan (.loanShr ℓ₀ v_keep) =
      some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hle_Ωl : (S_l.Ω.removeAbs A.absId).maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin₁.pullback_update_borrow hlook_rem hupd_rem
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hle_Ωl hgt))
  have ⟨hA₁_mem, hId₁⟩ := State.mem_abs_of_findAbs? hA_l
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA₁_mem hw)
      (hfreshLoan.of_removeAbs A.absId)
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' (hfreshSplits p hp) hA₁_mem hw)
      ((hfreshSplits p hp).of_removeAbs A.absId)
  have hfreshAbs_l' : Ω'_l.FreshAbsId absId :=
    hmin_l.freshAbsId (hfreshAbs.of_removeAbs A.absId)
  have hle_vf : v_fresh.maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym_le_maxSym (fun σ hle hfs =>
      hmin_l.freshSym_of_le_bound (Nat.le_trans hle hle_vf) (hfs.of_removeAbs A.absId))
  have hle_root : h_loan.root.unnamedId ≤ bound :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' :=
    fun _ hupd'_c ℓ' hℓ' =>
      hmin_l.not_contains_of_update_unit hloan hne hA_l hle_root
        (fun Ω_c hupd_c => huniqInner Ω_c hupd_c ℓ' hℓ') hupd'_c
  have huniq' : h_loan.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h_loan).mpr (huniq.removeAbs A.absId)
  have hpush_eq : Ω'_r_min.pushAbs B_new = Ω'_min := by
    apply State.ext
    · intro _; rfl
    · exact hmin.abs_eq.symm
  have hA_l' : S_l.findAbs? A₁.absId = some A₁ := hId₁.symm ▸ hA_l
  have hmin_l' : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A₁.absId) A₁.vals Ω'_l p_min sp₁ :=
    hId₁.symm ▸ hmin_l
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hmin_l'.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l' hmin_l'.to_releaseAbsValsHLLC ha_l (hId₁.symm ▸ huniqA_l) hId₁
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  obtain ⟨hv_v, rfl, heval'⟩ := evalHoleOrVal_loanShr_after_endAbs hS_l hS'_l hA_l'
    hmin_l'.to_releaseAbsValsHLLC ha_l hloan huniq hlook_l' heval
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
      ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩ := by
    have hs := StateRelMEnv.reborrowSharedBorrow (S_l := S_l.stepTo Ω'_l ρ'_l)
      hlook_l' hpart' hfreshLoan_l' hfreshAbs_l'
      hupd_l' hrew' heval' hnodupInner huniqInner' huniq' hfreshSplits' hneSplits hnodupSplits hrewSplits'
      (regions := regions)
    dsimp only [B_new] at hpush_eq
    simpa [hpush_eq, bindValSymsOptEnv, EnvState.stepTo] using hs
  have heq_mid : StateRelMEnv 0
      ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩
      (S_step.stepTo Ω'_min ρ'_min) :=
    stateRelMEnv_after_sharedReborrow (hstep.preserves_wf hS'_l) hS'_min hne_id
      (hId₁ ▸ ha_l) ha_min (hId₁ ▸ hS_l.abs_bound A₁ hA₁_mem)
      (fun hm => Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hle_vf (hmin.pairs_gt_bound hm).2))
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem Hole.root_absId?_ne_some_of_lookup_borrowRes
    {Ω : State} {a : AbsId} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hlook : Ω.lookup h = some (.borrowRes ℓ τ))
    (hA : Ω.findAbs? a = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs a) A.vals Ω' pairs shrPairs) :
    h.root.absId? ≠ some a := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_borrowRes (List.mem_of_getElem? hlook₀) hlook

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_state {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ₀ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hcon : Ω.containsBorrowShrRes ℓ₀) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  induction hmin with
  | nil _ => exact hcon
  | plain _ _ ih => exact ih hcon
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ hfresh _ ih =>
    apply ih
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | hB
    · have hne : id' ≠ .unnamed u := fun e => by rw [e, hfresh] at hlook'; cases hlook'
      exact Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hne, hlook'], hcon'⟩
    · exact Or.inr hB
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rcases hcon with ⟨id', v'', hlook', hcon'⟩ | hB
    · have hne : id' ≠ .unnamed u := fun e => by rw [e, hfreshAnon] at hlook'; cases hlook'
      exact Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hne, hlook'], hcon'⟩
    · exact Or.inr hB

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_vals {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ₀ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hcon : ∃ w ∈ vs, w.containsBorrowShrRes ℓ₀ = Bool.true) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  induction hmin with
  | nil _ => simp at hcon
  | plain hp _ ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hp ℓ₀] at hcon_w; cases hcon_w
    · exact ih ⟨w, hw', hcon_w⟩
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ _ hrest ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hrest.containsBorrowShrRes_of_state
        (Or.inl ⟨.unnamed u, .borrowShr ℓ τ, State.set_self _ _ _, hcon_w⟩)
    · exact ih ⟨w, hw', hcon_w⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ _ hv' ih =>
    rcases hcon with ⟨w, hw, hcon_w⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp only [Val.containsBorrowShrRes] at hcon_w
      rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ₀] at hcon_w; cases hcon_w
    · exact ih ⟨w, hw', hcon_w⟩

theorem ReleaseAbsValsMin.containsBorrowShrRes_of_orig {bound : Nat} {Ω Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {a : AbsId} {A : RegionAbs} {ℓ₀ : Loan}
    (hA : Ω.findAbs? a = some A)
    (huniq : Ω.UniqueAbsAt a)
    (hmin : ReleaseAbsValsMin bound (Ω.removeAbs a) A.vals Ω' pairs shrPairs)
    (hcon : Ω.containsBorrowShrRes ℓ₀) :
    Ω'.containsBorrowShrRes ℓ₀ := by
  rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hconB⟩
  · exact hmin.containsBorrowShrRes_of_state (Or.inl ⟨id', v', hlook', hcon'⟩)
  · by_cases hEq : B.absId = a
    · rw [eq_of_findAbs?_of_uniqueAbsAt hA huniq hB hEq] at hconB
      exact hmin.containsBorrowShrRes_of_vals (List.any_eq_true.mp hconB)
    · exact hmin.containsBorrowShrRes_of_state
        (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hEq⟩, hconB⟩)

theorem RewriteBorrowShrRes.freshSym_removeAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    {a : AbsId} {σ : SymId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hf : (Ω₁.removeAbs a).FreshSym σ) :
    (Ω₂.removeAbs a).FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih
  | stepRes _ hlook hupd _ ih => exact State.FreshSym.of_update_removeAbs_noSym hlook hupd rfl ih

theorem RewriteBorrowShrRes.uniqueAbsAt_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (huniq : Ω₂.UniqueAbsAt a) :
    Ω₁.UniqueAbsAt a := by
  induction hrew with
  | refl => exact huniq
  | stepShr _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)
  | stepRes _ _ hupd _ ih => exact ih (State.uniqueAbsAt_of_update_inv hupd huniq)

theorem ReleaseAbsValsMin.pullback_borrowRes_step {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {a : AbsId} {A₂ : RegionAbs}
    (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀ τ))
    (hupd : Ω₁.update h (.borrowRes ℓ₁ τ) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 h',
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs ∧
      Ω'_1.lookup h' = some (.borrowRes ℓ₀ τ) ∧
      Ω'_1.update h' (.borrowRes ℓ₁ τ) = some Ω'_2 ∧
      h'.UniqueAbsIn Ω'_1 := by
  have hne : h.root.absId? ≠ some a :=
    Hole.root_absId?_ne_some_of_lookup_borrowRes
      (State.lookup_of_update hupd) hA₂ hmin₂.to_releaseAbsValsHLLC
  have hA₁ : Ω₁.findAbs? a = some A₂ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₂
  have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowRes ℓ₀ τ) := by
    rw [State.lookup_removeAbs_ne_root Ω₁ hne, hlook]
  have hupd_rem : (Ω₁.removeAbs a).update h (.borrowRes ℓ₁ τ) = some (Ω₂.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd
  obtain ⟨Ω'_1, hmin₁, hlook_1', hupd_1'⟩ :=
    hmin₂.pullback_update_borrow hlook_rem hupd_rem (fun σ hgt _ => hfresh₁ σ hgt)
  exact ⟨A₂, Ω'_1, h, hA₁, hmin₁, hlook_1', hupd_1',
    (hmin₁.uniqueAbsIn_iff h).mpr (huniq.removeAbs a)⟩

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₂ : List (Unnamed × Loan × Ty)}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs₂)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 shrPairs₁,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing A₂ Ω'_2 shrPairs₂ with
  | refl => exact ⟨A₂, Ω'_2, shrPairs₂, hA₂, hmin₂, .refl Ω'_2⟩
  | stepShr hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', sp_mid, hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowShr_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes hprev hlook hupd huniq ih =>
    obtain ⟨A_mid, Ω'_mid, h', hA_mid, hmin_mid, hlook', hupd', huniq'⟩ :=
      ReleaseAbsValsMin.pullback_borrowRes_step hlook hupd huniq hA₂ hmin₂
        (fun σ hgt => hprev.freshSym_removeAbs (hfresh₁ σ hgt))
    obtain ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hrew'⟩ := ih hA_mid hmin_mid
    exact ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, .stepRes hrew' hlook' hupd' huniq'⟩

theorem ReleaseAbsValsMin.not_containsLoanShr {bound : Nat} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ₀ : Loan}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hno : ¬ Ω.containsLoanShr ℓ₀) :
    ¬ Ω'.containsLoanShr ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', v', hlook', hcon'⟩ | hA)
    · simp only [State.set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
      · exact hno (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact hno (Or.inr hA)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', v'', hlook', hcon'⟩ | hA)
    · simp only [State.set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; simp [Val.containsLoanShr] at hcon'
      · exact hno (Or.inl ⟨id', v'', hlook', hcon'⟩)
    · exact hno (Or.inr hA)

theorem ReleaseAbsValsMin.pullback_rewriteBorrowShrRes_with_noMut
    {bound : Nat} {Ω₁ Ω₂ Ω'_2 : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs₂ : List (Unnamed × Loan × Ty)}
    {ℓ₀ ℓ₁ : Loan} {a : AbsId} {A₂ : RegionAbs}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hA₂ : Ω₂.findAbs? a = some A₂)
    (huniq₂ : Ω₂.UniqueAbsAt a)
    (hmin₂ : ReleaseAbsValsMin bound (Ω₂.removeAbs a) A₂.vals Ω'_2 pairs shrPairs₂)
    (hfresh₁ : ∀ σ, bound < σ → (Ω₁.removeAbs a).FreshSym σ) :
    ∃ A₁ Ω'_1 shrPairs₁,
      Ω₁.findAbs? a = some A₁ ∧
      ReleaseAbsValsMin bound (Ω₁.removeAbs a) A₁.vals Ω'_1 pairs shrPairs₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_1 Ω'_2 ∧
      (Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀)) := by
  rcases hnoMut with rfl | hfn
  · exact ⟨A₂, Ω'_2, shrPairs₂, hA₂, hmin₂, .refl Ω'_2, Or.inl rfl⟩
  · obtain ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hrew'⟩ :=
      ReleaseAbsValsMin.pullback_rewriteBorrowShrRes hrew hA₂ hmin₂ hfresh₁
    refine ⟨A₁, Ω'_1, sp₁, hA₁, hmin₁, hrew', Or.inr (fun hnoBor' => ?_)⟩
    have hfresh₂ : Ω₂.FreshLoan ℓ₀ :=
      hfn (fun hcon => hnoBor' (hmin₂.containsBorrowShrRes_of_orig hA₂ huniq₂ hcon))
    have ⟨hA₂_mem, _⟩ := State.mem_abs_of_findAbs? hA₂
    exact ReleaseAbsValsMin.freshLoan hmin₂
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfresh₂ hA₂_mem hw)
      (hfresh₂.of_removeAbs a)

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.reborrowSharedLoan`. -/
theorem endAbstraction_comm_reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hA : (S_l.stepTo (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).removeAbs A.absId) A.absId
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
            ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).stepTo Ω'_r ρ'_r) := by
  let B_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  let S_step := S_l.stepTo (Ω₃.pushAbs B_new) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  have hS_step : S_step.WF :=
    (StateRelMEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits (regions := regions)).preserves_wf hS_l
  have hfreshAbs_r : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  have hne_id : A.absId ≠ absId := by
    intro hEq
    change (Ω₃.pushAbs B_new).findAbs? A.absId = some A at hA
    rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_r] at hA
    injection hA with hA_eq
    have hmem : Val.loanShr ℓ₀ v_keep ∈ A.vals := by rw [← hA_eq]; simp [B_new]
    exact hrel_vals.not_loanShr_mem hmem
  have hA_r : Ω₃.findAbs? A.absId = some A := by
    change (Ω₃.pushAbs B_new).findAbs? A.absId = some A at hA
    rwa [State.findAbs?_pushAbs_ne Ω₃ hne_id] at hA
  have huniqA_r : Ω₃.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max (Ω₃.removeAbs A.absId).maxSym
    (max (Ω₁.removeAbs A.absId).maxSym
      (max (S_l.Ω.removeAbs A.absId).maxSym (max v_fresh.maxSym h_loan.root.unnamedId)))
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_step hA huniqA hrel_vals happly bound
  have hS'_min : (S_step.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_step (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_step, EnvState.stepTo] at hmin
  rw [State.removeAbs_pushAbs_ne Ω₃ hne_id.symm] at hmin
  let Ω'_r_min : State := { Ω'_min with abs := (Ω₃.removeAbs A.absId).abs }
  have hmin_r : ReleaseAbsValsMin bound (Ω₃.removeAbs A.absId) A.vals Ω'_r_min p_min sp_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hfresh₁_bound : ∀ σ', bound < σ' → (Ω₁.removeAbs A.absId).FreshSym σ' :=
    fun σ' hgt => State.freshSym_of_maxSym_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hgt)
  obtain ⟨A₂, Ω₂'_l, sp₂, hA₂, hmin₂, hrewSplits'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrList hrewSplits hA_r hmin_r
      (fun σ' hgt => hrew.freshSym_removeAbs (hfresh₁_bound σ' hgt))
  have huniqA_2 : Ω₂.UniqueAbsAt A.absId := hrewSplits.uniqueAbsAt_inv huniqA_r
  obtain ⟨A₁, Ω₁'_l, sp₁, hA₁, hmin₁, hrew', hnoMut'⟩ :=
    ReleaseAbsValsMin.pullback_rewriteBorrowShrRes_with_noMut hrew hnoMut hA₂ huniqA_2 hmin₂
      hfresh₁_bound
  have hne : h_loan.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr'
      (State.lookup_of_update hupd) hA₁ hmin₁.to_releaseAbsValsHLLC
  have hA_l : S_l.Ω.findAbs? A.absId = some A₁ := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : S_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd (hrew.uniqueAbsAt_inv huniqA_2)
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hle_Ωl : (S_l.Ω.removeAbs A.absId).maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin₁.pullback_update_borrow hlook_rem hupd_rem
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hle_Ωl hgt))
  have ⟨hA₁_mem, hId₁⟩ := State.mem_abs_of_findAbs? hA_l
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA₁_mem hw)
      (hfreshLoan.of_removeAbs A.absId)
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' (hfreshSplits p hp) hA₁_mem hw)
      ((hfreshSplits p hp).of_removeAbs A.absId)
  have hfreshAbs_l' : Ω'_l.FreshAbsId absId :=
    hmin_l.freshAbsId (hfreshAbs.of_removeAbs A.absId)
  have hnoLoanShr' : ¬ Ω₁'_l.containsLoanShr ℓ₀ := by
    refine hmin₁.not_containsLoanShr ?_
    rintro (h | ⟨B, hB, hcon⟩)
    · exact hnoLoanShr (Or.inl h)
    · exact hnoLoanShr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  have hle_vf : v_fresh.maxSym ≤ bound :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym_le_maxSym (fun σ hle hfs =>
      hmin_l.freshSym_of_le_bound (Nat.le_trans hle hle_vf) (hfs.of_removeAbs A.absId))
  have hle_root : h_loan.root.unnamedId ≤ bound :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' :=
    fun _ hupd'_c ℓ' hℓ' =>
      hmin_l.not_contains_of_update_unit hlook hne hA_l hle_root
        (fun Ω_c hupd_c => huniqInner Ω_c hupd_c ℓ' hℓ') hupd'_c
  have huniq' : h_loan.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h_loan).mpr (huniq.removeAbs A.absId)
  have hpush_eq : Ω'_r_min.pushAbs B_new = Ω'_min := by
    apply State.ext
    · intro _; rfl
    · exact hmin.abs_eq.symm
  have hA_l' : S_l.findAbs? A₁.absId = some A₁ := hId₁.symm ▸ hA_l
  have hmin_l' : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A₁.absId) A₁.vals Ω'_l p_min sp₁ :=
    hId₁.symm ▸ hmin_l
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hmin_l'.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l' hmin_l'.to_releaseAbsValsHLLC ha_l (hId₁.symm ▸ huniqA_l) hId₁
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  obtain ⟨hv_v, rfl, heval'⟩ := evalHoleOrVal_loanShr_after_endAbs hS_l hS'_l hA_l'
    hmin_l'.to_releaseAbsValsHLLC ha_l hlook huniq hlook_l' heval
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
      ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩ := by
    have hs := StateRelMEnv.reborrowSharedLoan (S_l := S_l.stepTo Ω'_l ρ'_l)
      hlook_l' hpart' hfreshLoan_l' hfreshAbs_l'
      hupd_l' hnoLoanShr' hrew' heval' hnoMut' hnodupInner huniqInner' huniq'
      hfreshSplits' hneSplits hnodupSplits hrewSplits' (regions := regions)
    dsimp only [B_new] at hpush_eq
    simpa [hpush_eq, bindValSymsOptEnv, EnvState.stepTo] using hs
  have heq_mid : StateRelMEnv 0
      ⟨Ω'_min, (bindValSymsEnv v_fresh hv_v ρ'_l).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))⟩
      (S_step.stepTo Ω'_min ρ'_min) :=
    stateRelMEnv_after_sharedReborrow (hstep.preserves_wf hS'_l) hS'_min hne_id
      (hId₁ ▸ ha_l) ha_min (hId₁ ▸ hS_l.abs_bound A₁ hA₁_mem)
      (fun hm => Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hle_vf (hmin.pairs_gt_bound hm).2))
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.mergeAbs` when `A_step.absId ≠ A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_ne {S_l : EnvState} {Ω'_r : State} {A₀ A₁ A_m A_step : RegionAbs}
    {ρ_out ρ'_r : HLLCEnv} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsEnv A₀ A₁ A_m S_l.ρ ρ_out)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hne_m : A_step.absId ≠ A_m.absId)
    (hA : (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) ρ_out).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsValsHLLC
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.absId ρ_out pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) ρ_out).UniqueAbsAt A_step.absId) :
    ∃ S'_l, IsEndAbstractionAt A_step.absId S_l S'_l ∧
      StateRelMEnv 1 S'_l ((S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) ρ_out).stepTo Ω'_r ρ'_r) := by
  cases hmerge with
  | mk hmerge₀ =>
    let Ω_rem := (S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId
    let S_r := S_l.stepTo (Ω_rem.pushAbs A_m) (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ)
    have hS_r : S_r.WF :=
      (StateRelMEnv.mergeAbs hA₀ hA₁ hne (.mk hmerge₀) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
    have hA_rem : Ω_rem.findAbs? A_step.absId = some A_step := by
      change (Ω_rem.pushAbs A_m).findAbs? A_step.absId = some A_step at hA
      rwa [State.findAbs?_pushAbs_ne Ω_rem hne_m] at hA
    have hne₁ : A_step.absId ≠ A₁.absId := fun hEq => by
      change ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? A_step.absId = some A_step at hA_rem
      rw [hEq, State.findAbs?_removeAbs_self] at hA_rem; contradiction
    have hA_rem₀ : (S_l.Ω.removeAbs A₀.absId).findAbs? A_step.absId = some A_step := by
      change ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? A_step.absId = some A_step at hA_rem
      rwa [State.findAbs?_removeAbs_ne _ hne₁] at hA_rem
    have hne₀ : A_step.absId ≠ A₀.absId := fun hEq => by
      rw [hEq, State.findAbs?_removeAbs_self] at hA_rem₀; contradiction
    have hA_l : S_l.findAbs? A_step.absId = some A_step := by
      change S_l.Ω.findAbs? A_step.absId = some A_step
      rwa [State.findAbs?_removeAbs_ne _ hne₀] at hA_rem₀
    have huniqA_rem : Ω_rem.UniqueAbsAt A_step.absId :=
      State.uniqueAbsAt_of_pushAbsList (As := [A_m]) huniqA
    have huniqA_l : S_l.UniqueAbsAt A_step.absId :=
      State.uniqueAbsAt_of_removeAbs_ne hne₀ (State.uniqueAbsAt_of_removeAbs_ne hne₁ huniqA_rem)
    let bound := max (S_l.Ω.removeAbs A_step.absId).maxSym (Ω_rem.removeAbs A_step.absId).maxSym
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A_step.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A_step.absId) A_step.vals Ω'_l p_min sp_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
    let Ω'_rem : State := (Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId
    have hrem_abs_eq : Ω'_rem.abs = (Ω_rem.removeAbs A_step.absId).abs := by
      have hcomm : (S_l.Ω.removeAbs A_step.absId).removeAbs A₀.absId =
          (S_l.Ω.removeAbs A₀.absId).removeAbs A_step.absId := State.removeAbs_comm _ _ _
      have hcomm₂ : ((S_l.Ω.removeAbs A₀.absId).removeAbs A_step.absId).removeAbs A₁.absId =
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).removeAbs A_step.absId := State.removeAbs_comm _ _ _
      change (((S_l.Ω.removeAbs A_step.absId).removeAbs A₀.absId).removeAbs A₁.absId).abs = _
      rw [hcomm, hcomm₂]
    have hmin_rem : ReleaseAbsValsMin bound (Ω_rem.removeAbs A_step.absId) A_step.vals Ω'_rem p_min sp_min := by
      have h := hmin.with_abs_of_maxSym_le (abs' := (Ω_rem.removeAbs A_step.absId).abs) (Nat.le_max_right _ _)
      have hEq : { Ω'_min with abs := (Ω_rem.removeAbs A_step.absId).abs } = Ω'_rem :=
        State.ext (fun _ => rfl) hrem_abs_eq.symm
      rwa [hEq] at h
    have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
      change (S_l.Ω.removeAbs A_step.absId).findAbs? A₀.absId = some A₀
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hne₀)]
    have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
      change (S_l.Ω.removeAbs A_step.absId).findAbs? A₁.absId = some A₁
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hne₁)]
    have hfreshAbs' : Ω'_rem.FreshAbsId A_m.absId := by
      rintro ⟨B, hB, hId⟩
      rw [hrem_abs_eq] at hB
      exact (hfreshAbs.of_removeAbs A_step.absId) ⟨B, hB, hId⟩
    have hnoDupShr' : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
          ¬ Ω'_rem.containsLoanShr ℓ := by
      intro ℓ h₁ h₂
      refine hmin_rem.not_containsLoanShr ?_
      rintro (h | ⟨B, hB, hc⟩)
      · exact hnoDupShr ℓ h₁ h₂ (Or.inl h)
      · exact hnoDupShr ℓ h₁ h₂ (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have ⟨hA_rem_mem, _⟩ := State.mem_abs_of_findAbs? hA_rem
    have hnoDupMut' : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
          Ω'_rem.FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false := by
      intro ℓ h₁ h₂
      obtain ⟨hf_rem, hc_m⟩ := hnoDupMut ℓ h₁ h₂
      refine ⟨ReleaseAbsValsMin.freshLoan hmin_rem
        (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hf_rem hA_rem_mem hw)
        (hf_rem.of_removeAbs A_step.absId), hc_m⟩
    have hpush_eq : Ω'_rem.pushAbs A_m = Ω'_min := by
      refine State.ext (fun _ => rfl) ?_
      calc (Ω'_rem.pushAbs A_m).abs
        _ = Ω'_rem.abs ++ [A_m] := rfl
        _ = (Ω_rem.removeAbs A_step.absId).abs ++ [A_m] := by rw [hrem_abs_eq]
        _ = ((Ω_rem.pushAbs A_m).removeAbs A_step.absId).abs := by
          rw [State.removeAbs_pushAbs_ne Ω_rem (Ne.symm hne_m)]; rfl
        _ = Ω'_min.abs := hmin.abs_eq.symm
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A_step.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    have hstep : StateRelMEnv 1 (S_l.stepTo Ω'_l ρ'_l) ⟨Ω'_min, applyMergeAbsHLLC A₀ A₁ A_m ρ'_l⟩ := by
      have hs := StateRelMEnv.mergeAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA₀' hA₁' hne (.mk hmerge₀)
        (huniq₀.removeAbs A_step.absId) (huniq₁.removeAbs A_step.absId)
        hfreshAbs' hnoDupShr' hnoDupMut'
      simpa [show ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m = Ω'_min from hpush_eq,
        EnvState.stepTo] using hs
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_step (List.mem_of_find?_eq_some hA_l)
    have hm_self := applyMergeAbsHLLC_lookup?_eq A₀ A₁ A_m hS_l.no_tmp hS_l.no_tmp rfl rfl
    have hA_Sr : (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ).lookup? (backVar A_step.absId) = some (.lam x₀ b₀) := by
      rw [hm_self.2.2 _ hne_m]
      simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hne₁, mt backVar_inj.mp hne₀, hA_ρ]
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_Sr⟩
    have hm_eq := applyMergeAbsHLLC_lookup?_eq A₀ A₁ A_m (ρ₁ := ρ'_l) hS'_l.no_tmp hS_l.no_tmp
      ((hback_eq A₀.absId).1.trans (by simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hne₀.symm]))
      ((hback_eq A₁.absId).1.trans (by simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hne₁.symm]))
    have heq_mid : StateRelMEnv 0 ⟨Ω'_min, applyMergeAbsHLLC A₀ A₁ A_m ρ'_l⟩ (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by
          dsimp [S_r, EnvState.stepTo]
          rw [hm_eq.1 σ₀]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · exact h₁.trans ((hm_self.1 σ₀).symm.trans h₂.symm))
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          rw [(hback_eq B.absId).2] at hf₁
          dsimp [S_r, EnvState.stepTo] at hf₁
          by_cases hb : B.absId = A_m.absId
          · rw [hb] at hf₀ hf₁
            rw [hm_eq.2.1] at hf₀
            simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp hne_m.symm, ↓reduceIte] at hf₁
            rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
          · rw [hm_eq.2.2 _ hb] at hf₀
            by_cases h1 : B.absId = A₁.absId
            · rw [h1] at hf₀; simp [HLLCEnv.lookup?_erase] at hf₀
            · by_cases h0 : B.absId = A₀.absId
              · rw [h0] at hf₀; simp [HLLCEnv.lookup?_erase] at hf₀
              · simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp h1, mt backVar_inj.mp h0,
                  ↓reduceIte, (hback_eq B.absId).1] at hf₀
                by_cases hs : B.absId = A_step.absId
                · rw [hs] at hf₀; simp at hf₀
                · simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp hs, ↓reduceIte,
                    hm_self.2.2 _ hb, mt backVar_inj.mp h1, mt backVar_inj.mp h0] at hf₀ hf₁
                  rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans heq_mid).trans hrel_min⟩

theorem ReleaseAbsValsHLLC.snoc_plain {Ω Ω' : State} {vs : List Val} {v : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    ReleaseAbsValsHLLC Ω (vs ++ [v]) Ω' pairs shrPairs := by
  induction hrel with
  | nil _ => exact .plain hplain (.nil _)
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hf _ ih => exact .sharedBorrow hf ih
  | mutBorrow hfa hfs _ hsize hty hv' ih => exact .mutBorrow hfa hfs ih hsize hty hv'

theorem ReleaseAbsValsHLLC.snoc_mutBorrow {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ℓ : Loan} {v' : Val} {u : Unnamed} {σ : SymId} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hfreshAnon : Ω' (.unnamed u) = Option.none)
    (hfreshSym : Ω'.FreshSym σ)
    (hsize : v'.sizeof = τ.sizeof)
    (hty : v'.ty = τ)
    (hv' : v'.isPlainOrIgnored = Bool.true) :
    ReleaseAbsValsHLLC Ω (vs ++ [.borrowMut ℓ v']) (Ω'.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)))
      (pairs ++ [(u, σ, τ)]) shrPairs := by
  induction hrel with
  | nil _ => exact .mutBorrow hfreshAnon hfreshSym (.nil _) hsize hty hv'
  | plain hp _ ih => exact .plain hp (ih hfreshAnon hfreshSym)
  | sharedBorrow hf _ ih => exact .sharedBorrow hf (ih hfreshAnon hfreshSym)
  | mutBorrow hfa hfs _ hs ht hv ih =>
    exact .mutBorrow hfa hfs (ih hfreshAnon hfreshSym) hs ht hv

theorem ReleaseAbsValsHLLC.apply_of_set {Ω Ω' : State} {vs : List Val} {id : Ident} {w : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC (Ω.set id w) vs Ω' pairs shrPairs) :
    Ω' id = some w := by
  generalize hΩ₀ : Ω.set id w = Ω₀ at hrel
  induction hrel generalizing Ω with
  | nil _ => subst hΩ₀; exact State.set_self _ _ _
  | plain _ _ ih => exact ih hΩ₀
  | @sharedBorrow _ _ ℓ τ _ u _ _ hf _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by rw [← e, State.set_self] at hf; cases hf
    exact ih (State.set_comm_of_ne Ω hne w (.borrowShr ℓ τ)).symm
  | @mutBorrow _ _ ℓ _ _ u σ τ _ _ hfa _ _ _ _ _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by rw [← e, State.set_self] at hfa; cases hfa
    exact ih (State.set_comm_of_ne Ω hne w (.borrowMut ℓ (.sym σ τ))).symm

theorem ReleaseAbsValsHLLC.set_comm_of_target_none {Ω Ω' : State} {vs : List Val} {id : Ident} {w : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hnone : Ω' id = Option.none)
    (hnoSym : ∀ σ, w.containsSym σ = Bool.false) :
    ReleaseAbsValsHLLC (Ω.set id w) vs (Ω'.set id w) pairs shrPairs := by
  induction hrel with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp (ih hnone)
  | @sharedBorrow Ω₀ _ ℓ τ _ u _ _ hf hrest ih =>
    have hne : id ≠ .unnamed u := fun e => by
      subst e; rw [hrest.apply_of_set] at hnone; cases hnone
    have hf' : (Ω₀.set id w) (.unnamed u) = Option.none := by
      rw [State.set_ne _ _ hne.symm, hf]
    have ih' := ih hnone
    rw [State.set_comm_of_ne Ω₀ hne.symm] at ih'
    exact .sharedBorrow hf' ih'
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ _ _ hfa hfs hrest hsize hty hv' ih =>
    have hne : id ≠ .unnamed u := fun e => by
      subst e; rw [hrest.apply_of_set] at hnone; cases hnone
    have hfa' : (Ω₀.set id w) (.unnamed u) = Option.none := by
      rw [State.set_ne _ _ hne.symm, hfa]
    have hfs' : (Ω₀.set id w).FreshSym σ := by
      rintro (⟨id', z, hget, hcon⟩ | hA)
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hget; injection hget with hz; subst hz
          rw [hnoSym] at hcon; cases hcon
        · rw [State.set_ne _ _ heq] at hget
          exact hfs (Or.inl ⟨id', z, hget, hcon⟩)
      · exact hfs (Or.inr hA)
    have ih' := ih hnone
    rw [State.set_comm_of_ne Ω₀ hne.symm] at ih'
    exact .mutBorrow hfa' hfs' ih' hsize hty hv'

theorem ReleaseAbsValsHLLC.insert_sharedBorrow {Ω Ω' : State} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hrel : ReleaseAbsValsHLLC Ω (pre ++ suf) Ω' pairs shrPairs)
    (hfresh : Ω' (.unnamed u) = Option.none) :
    ∃ shrPairs', ReleaseAbsValsHLLC Ω (pre ++ .borrowShr ℓ τ :: suf)
      (Ω'.set (.unnamed u) (.borrowShr ℓ τ)) pairs shrPairs' := by
  induction pre generalizing Ω pairs shrPairs with
  | nil =>
    have hf₀ : Ω (.unnamed u) = Option.none := by
      cases hg : Ω (.unnamed u) with
      | none => rfl
      | some z =>
        have hset : Ω.set (.unnamed u) z = Ω :=
          State.ext (fun id => by by_cases h : id = .unnamed u <;> simp [h, hg]) rfl
        rw [← hset] at hrel; rw [hrel.apply_of_set] at hfresh; cases hfresh
    exact ⟨(u, ℓ, τ) :: shrPairs, .sharedBorrow hf₀ (hrel.set_comm_of_target_none hfresh (fun _ => rfl))⟩
  | cons v₀ pre' ih =>
    cases hrel with
    | plain hp hr => obtain ⟨sp', hr'⟩ := ih hr; exact ⟨sp', .plain hp hr'⟩
    | sharedBorrow hf hr => obtain ⟨sp', hr'⟩ := ih hr; exact ⟨_, .sharedBorrow hf hr'⟩
    | mutBorrow hfa hfs hr hs ht hv => obtain ⟨sp', hr'⟩ := ih hr; exact ⟨_, .mutBorrow hfa hfs hr' hs ht hv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.absEndDupSharedBorrow` when `A.absId = A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_eq {S_l : EnvState} {Ω'_r : State}
    {A_dup A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_dup : S_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, S_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : S_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId = A_dup.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC
      ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv
      ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId)
      A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ
  have hS_r : S_r.WF :=
    (StateRelMEnv.absEndDupSharedBorrow hA_dup hvals hloan huniq_dup).preserves_wf hS_l
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_eq : A = { A_dup with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } := by
    change (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).findAbs? A.absId = some A at hA
    rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dup] at hA
    exact (Option.some.inj hA).symm
  have hrem_eq : (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A.absId =
      S_l.Ω.removeAbs A_dup.absId := by
    rw [hEq_id]
    exact State.removeAbs_updateAbsVals_self S_l.Ω A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)
  let bound := h_l.root.unnamedId
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin ha_min
  rw [hrem_eq, hA_eq] at hmin
  obtain ⟨u_dup, hgt_dup, hfresh_dup⟩ := Ω'_min.exists_fresh_unnamed_gt bound
  obtain ⟨sp_dup, hrel_dup₀⟩ :=
    hmin.to_releaseAbsValsHLLC.insert_sharedBorrow (pre := pre ++ [.borrowShr ℓ τ₁]) (suf := suf)
      (ℓ := ℓ) (τ := τ₂) hfresh_dup
  have hvals_eq : (pre ++ [Val.borrowShr ℓ τ₁]) ++ Val.borrowShr ℓ τ₂ :: suf = A_dup.vals := by
    simp [hvals, List.append_assoc]
  have hrel_dup : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dup.absId) A_dup.vals
      (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)) p_min sp_dup :=
    hvals_eq ▸ hrel_dup₀
  have hne_loan : h_l.root.absId? ≠ some A_dup.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook_l hA_dup hrel_dup
  have hlook_min : Ω'_min.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin.lookup_eq (Nat.le_refl bound), State.lookup_removeAbs_ne_root S_l.Ω hne_loan]; exact hlook_l
  have hne_root_dup : h_l.root ≠ .id (.unnamed u_dup) := fun hEq => by
    have : h_l.root.unnamedId = u_dup := by rw [hEq]; rfl
    omega
  let Ω₁_l := Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)
  have hlook₁_loan : Ω₁_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [State.lookup_set_ne_root Ω'_min _ hne_root_dup, hlook_min]
  have hlook₁_bor : Ω₁_l.lookup (.id (.unnamed u_dup)) = some (.borrowShr ℓ τ₂) :=
    State.set_self Ω'_min (.unnamed u_dup) (.borrowShr ℓ τ₂)
  have hupd₁_bot : Ω₁_l.update (.id (.unnamed u_dup)) (.bot (.ref 0 τ₂)) =
      some (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) := by
    simp [Ω₁_l, State.update, State.set_set_self]
  obtain ⟨ρ₁_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_dup hrel_dup
  have hend_l : ReorgEnv .llbcPlus S_l (S_l.stepTo Ω₁_l ρ₁_l) :=
    .endAbstraction (Or.inl rfl) hA_dup hrel_dup ha_l huniq_dup
  have hend_shr : ReorgEnv .llbcPlus (S_l.stepTo Ω₁_l ρ₁_l)
      (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l) :=
    .endSharedReservedBorrow hlook₁_bor ⟨τ₂, Or.inl rfl⟩ rfl rfl hlook₁_loan hupd₁_bot
  have hS₂_l : (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l).WF :=
    ReorgEnv.preserves_wf (ReorgEnv.preserves_wf hS_l hend_l) hend_shr
  have hbot : StateRelMEnv 0 (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l)
      (S_l.stepTo Ω'_min (ρ₁_l.erase (anonVar u_dup))) :=
    StateRelMEnv.of_set_bot rfl hfresh_dup
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_dup (List.mem_of_find?_eq_some hA_dup)
  have ha_min' : ApplyReleaseAbsValsEnv (S_l.Ω.removeAbs A_dup.absId) A_dup.absId S_l.ρ p_min sp_min ρ'_min := by
    rwa [hrem_eq, hEq_id] at ha_min
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq₂ ha_min' ⟨x₀, b₀, hA_ρ, hA_ρ⟩
  have heq_mid : StateRelMEnv 0 (S_l.stepTo Ω'_min (ρ₁_l.erase (anonVar u_dup))) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hbot.preserves_wf hS₂_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u_dup σ₀).symm, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · exact h₁.trans h₂.symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u_dup B.absId).symm, ↓reduceIte] at hf₀
        rw [(hback_eq B.absId).1] at hf₀; rw [(hback_eq B.absId).2] at hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)
  exact ⟨_, .seq hend_l hend_shr, ((hbot.trans₀ heq_mid).trans₀ hrel_min).to_stateRelEnv⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.absEndSharedLoan` when `h.root.absId? = some A.absId`. -/
theorem endAbstraction_comm_absEndSharedLoan_eq {S_l : EnvState} {Ω_r Ω'_r : State}
    {h : Hole} {ℓ : Loan} {v : Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (_hinAbs : h.insideAbs = Bool.true)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd : S_l.Ω.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (_hne : h.root.absId? = some A.absId)
    (hA : (S_l.stepTo Ω_r S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo Ω_r S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l ((S_l.stepTo Ω_r S_l.ρ).stepTo Ω'_r ρ'_r) :=
  ⟨_,
    .seq (.endSharedLoan hlook hnoBor hupd (fun _ => hfreshLoan) huniq)
      (.endAbstraction (Or.inl rfl) hA hrel_vals happly huniqA),
    .refl _⟩

theorem MergeAbs.decompose_no_loanShr {A₀ A₁ A_m : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A_m)
    (hnoShr : ∀ ℓ v, .loanShr ℓ v ∉ A_m.vals) :
    ∃ (vals₀_kept vals₁_kept : List Val) (cancels : List (Loan × Ty × Ty)),
      A_m.vals = vals₀_kept ++ vals₁_kept ∧
      A₀.vals.Perm (vals₀_kept ++ cancels.map (fun p => .loanMut p.1 p.2.1)) ∧
      A₁.vals.Perm (vals₁_kept ++ cancels.map (fun p => .borrowMut p.1 (.ignored p.2.2))) ∧
      (∀ p ∈ cancels, p.2.2.sizeof = p.2.1.sizeof) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    exact ⟨B₀.vals, B₁.vals, [], rfl, by simp, by simp, by simp⟩
  | @sharedCancel _ _ _ ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge' _ =>
    exfalso
    exact hnoShr ℓ v (MergeAbs.loanShr_mem_right (MergeAbs.sharedCancel hloan hvals₁ hmerge') hloan)
  | @mutCancel B₀ B₁ _ ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    obtain ⟨v₀, v₁, cs, hm, hp₀, hp₁, hs⟩ := ih hnoShr
    refine ⟨v₀, v₁, (ℓ, τ, τ) :: cs, hm, ?_, ?_, ?_⟩
    · rw [hvals₀, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₀).trans List.perm_middle.symm)
    · rw [hvals₁, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans List.perm_middle.symm)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hs p hp'

/-- Same-type variant of `MergeAbs` where `mutCancel` cancels `.loanMut ℓ τ` with
    `.borrowMut ℓ (.ignored τ)` of the exact same type `τ`. -/
inductive MergeAbsSameTy : RegionAbs → RegionAbs → RegionAbs → Prop where
  | union (A₀ A₁ : RegionAbs) (absId : AbsId) :
      MergeAbsSameTy A₀ A₁
        { absId := absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
  | mutCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre₀ suf₀ pre₁ suf₁ : List Val}
      (hvals₀ : A₀.vals = pre₀ ++ [.loanMut ℓ τ] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁)
      (hmerge : MergeAbsSameTy { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsSameTy A₀ A₁ A
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ τ] ++ suf₁)
      (hmerge : MergeAbsSameTy A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsSameTy A₀ A₁ A

theorem MergeAbsSameTy.decompose {A₀ A₁ A_m : RegionAbs}
    (hmerge : MergeAbsSameTy A₀ A₁ A_m) :
    ∃ (vals₀_kept vals₁_kept : List Val) (shrCancels : List (Loan × Ty)) (mutCancels : List (Loan × Ty)),
      A_m.vals = vals₀_kept ++ vals₁_kept ∧
      A₀.vals.Perm (vals₀_kept ++ mutCancels.map (fun p => .loanMut p.1 p.2)) ∧
      A₁.vals.Perm (vals₁_kept ++ shrCancels.map (fun p => .borrowShr p.1 p.2) ++
        mutCancels.map (fun p => .borrowMut p.1 (.ignored p.2))) ∧
      (∀ p ∈ shrCancels, ∃ v, .loanShr p.1 v ∈ vals₀_kept) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    exact ⟨B₀.vals, B₁.vals, [], [], rfl, by simp, by simp, by simp⟩
  | @mutCancel B₀ B₁ _ ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := ih
    refine ⟨v₀, v₁, scs, (ℓ, τ) :: mcs, hm, ?_, ?_, hshr⟩
    · rw [hvals₀, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₀).trans List.perm_middle.symm)
    · rw [hvals₁, List.append_assoc]
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans List.perm_middle.symm)
  | @sharedCancel B₀ B₁ _ ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := ih
    have hv₀ : Val.loanShr ℓ v ∈ v₀ := by
      rcases List.mem_append.mp (hp₀.subset hloan) with h | h
      · exact h
      · obtain ⟨p, _, hp⟩ := List.mem_map.mp h; cases hp
    refine ⟨v₀, v₁, (ℓ, τ) :: scs, mcs, hm, hp₀, ?_, ?_⟩
    · rw [hvals₁, List.append_assoc]
      have hmid : (Val.borrowShr ℓ τ :: (v₁ ++ scs.map (fun p => .borrowShr p.1 p.2) ++
          mcs.map (fun p => .borrowMut p.1 (.ignored p.2)))).Perm
          (v₁ ++ ((ℓ, τ) :: scs).map (fun p => .borrowShr p.1 p.2) ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2))) := by
        simp only [List.map_cons, List.append_assoc]
        exact List.perm_middle.symm
      exact List.perm_middle.trans ((List.Perm.cons _ hp₁).trans hmid)
    · intro p' hp'
      rcases List.mem_cons.mp hp' with rfl | hp''
      · exact ⟨v, hv₀⟩
      · exact hshr p' hp''

theorem List.Perm.exists_getElem?_set {α : Type _} {l rest : List α} {x : α} (y : α)
    (hp : l.Perm (x :: rest)) :
    ∃ idx, l[idx]? = some x ∧ (l.set idx y).Perm (y :: rest) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr (.head rest))
  have htail : (pre ++ suf).Perm rest :=
    List.Perm.cons_inv (List.perm_middle.symm.trans hp)
  refine ⟨pre.length, ?_, ?_⟩
  · simp
  · rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
    exact List.perm_middle.trans (List.Perm.cons y htail)

def setMutCancelBor (Ω : State) (t : Unnamed × SymId × Loan × Ty) : State :=
  Ω.set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2))

theorem foldl_setMutCancelBor_abs (ts : List (Unnamed × SymId × Loan × Ty)) (Ω : State) :
    (ts.foldl setMutCancelBor Ω).abs = Ω.abs := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldl_setMutCancelBor_apply_not_mem (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ts.map (·.1)) :
    (ts.foldl setMutCancelBor Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed t.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]
    exact State.set_ne Ω _ hne

theorem foldl_setMutCancelBor_set_not_mem (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) {u : Unnamed} (w : Val) (hnot : u ∉ ts.map (·.1)) :
    (ts.foldl setMutCancelBor Ω).set (.unnamed u) w =
      ts.foldl setMutCancelBor (Ω.set (.unnamed u) w) := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e => hnot.1 (Ident.unnamed.inj e).symm
    simp only [List.foldl_cons, setMutCancelBor]
    rw [ih _ hnot.2, State.set_comm_of_ne Ω hne]

theorem foldl_setMutCancelBor_updateAbsVals (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) (a : AbsId) (vals' : List Val) :
    (ts.foldl setMutCancelBor Ω).updateAbsVals a vals' =
      ts.foldl setMutCancelBor (Ω.updateAbsVals a vals') := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, setMutCancelBor]
    have hcomm : (Ω.set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2))).updateAbsVals a vals' =
        (Ω.updateAbsVals a vals').set (.unnamed t.1) (.borrowMut t.2.2.1 (.sym t.2.1 t.2.2.2)) :=
      State.ext (fun _ => rfl) rfl
    rw [ih, hcomm]

theorem MergeAbsSameTy.to_mergeAbs {A₀ A₁ A_m : RegionAbs}
    (h : MergeAbsSameTy A₀ A₁ A_m) : MergeAbs A₀ A₁ A_m := by
  induction h with
  | union A₀ A₁ absId => exact .union A₀ A₁ absId
  | mutCancel hvals₀ hvals₁ _ ih => exact .mutCancel hvals₀ hvals₁ ih
  | sharedCancel hloan hvals₁ _ ih => exact .sharedCancel hloan hvals₁ ih

theorem ReleaseAbsValsHLLC.append_mutCancels {Ω₀ Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω₁ pairs shrPairs) (Ω_fin : State) (mcs : List (Loan × Ty)) :
    ∃ ts : List (Unnamed × SymId × Loan × Ty),
      ReleaseAbsValsHLLC Ω₀ (vs ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2)))
        (ts.foldl setMutCancelBor Ω₁) (pairs ++ ts.map (fun t => (t.1, t.2.1, t.2.2.2))) shrPairs ∧
      ts.map (fun t => (t.2.2.1, t.2.2.2)) = mcs ∧
      (ts.map (·.1)).Nodup ∧
      (∀ t ∈ ts, Ω₁ (.unnamed t.1) = Option.none ∧ Ω_fin (.unnamed t.1) = Option.none) := by
  induction mcs generalizing vs Ω₁ pairs with
  | nil =>
    exact ⟨[], by simpa using hrel, rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | cons p mcs ih =>
    rcases p with ⟨ℓ, τ⟩
    obtain ⟨u, hfresh₁, hfresh_fin⟩ := State.exists_common_fresh_unnamed Ω₁ Ω_fin
    obtain ⟨σ, _, hfreshSym⟩ := Ω₁.exists_fresh_sym_gt 0
    have hstep : ReleaseAbsValsHLLC Ω₀ (vs ++ [.borrowMut ℓ (.ignored τ)])
        (setMutCancelBor Ω₁ (u, σ, ℓ, τ)) (pairs ++ [(u, σ, τ)]) shrPairs :=
      hrel.snoc_mutBorrow hfresh₁ hfreshSym rfl rfl rfl
    obtain ⟨ts, hrel', hmap, hnodup, hfresh_ts⟩ := ih hstep
    have hu_not_mem : u ∉ ts.map (·.1) := by
      intro hmem
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      have hnone := (hfresh_ts t ht).1
      simp [setMutCancelBor] at hnone
    refine ⟨(u, σ, ℓ, τ) :: ts, ?_, ?_, List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩, ?_⟩
    · simpa [List.append_assoc] using hrel'
    · simp [hmap]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hfresh₁, hfresh_fin⟩
      · obtain ⟨hf₁, hff⟩ := hfresh_ts t ht'
        have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e =>
          hu_not_mem (Ident.unnamed.inj e ▸ List.mem_map_of_mem ht')
        rw [setMutCancelBor, State.set_ne Ω₁ _ hne] at hf₁
        exact ⟨hf₁, hff⟩

theorem Val.count_activeLoansMutTyped_fst (v : Val) (ℓ : Loan) :
    (v.activeLoansMutTyped.map Prod.fst).count ℓ = v.countLoanMut ℓ := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.activeLoansMutTyped, Val.countLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeLoansMutTyped, Val.countLoanMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeLoansMutTyped, Val.countLoanMut, List.count_append, ih₀, ih₁]
  | loanMut ℓ' τ =>
    simp only [Val.activeLoansMutTyped, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      Nat.zero_add, Val.countLoanMut]
    by_cases h : ℓ' = ℓ
    · subst h; simp
    · simp [h, Ne.symm h]

theorem Val.count_activeBorrowsMutTyped_fst_le (v : Val) (ℓ : Loan) :
    (v.activeBorrowsMutTyped.map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.activeBorrowsMutTyped, Val.countBorrowMut]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeBorrowsMutTyped, Val.countBorrowMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeBorrowsMutTyped, List.map_append, List.count_append, Val.countBorrowMut]
    omega
  | borrowMut ℓ' w _ =>
    simp only [Val.activeBorrowsMutTyped, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      Nat.zero_add, Val.countBorrowMut]
    by_cases h : ℓ' = ℓ
    · subst h; simp
    · simp [h]

theorem list_count_flatMap_le_sum {α : Type _} [BEq α] [LawfulBEq α]
    (vs : List Val) (f : Val → List (α × HLLC.Ty)) (cnt : Val → Nat) (x : α)
    (hle : ∀ v, ((f v).map Prod.fst).count x ≤ cnt v) :
    ((vs.flatMap f).map Prod.fst).count x ≤ (vs.map cnt).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
    have h₁ := hle v
    omega

theorem abs_sum_two_le (f : RegionAbs → Nat) {As : List RegionAbs} {A₀ A₁ : RegionAbs}
    (h₀ : A₀ ∈ As) (h₁ : A₁ ∈ As) (hne : A₀.absId ≠ A₁.absId) :
    f A₀ + f A₁ ≤ (As.map f).sum := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem h₀
  have hne_A : A₁ ≠ A₀ := fun e => hne (e ▸ rfl)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rcases List.mem_append.mp h₁ with h_pre | h_cs
  · have := list_le_sum_of_mem (List.mem_map_of_mem (f := f) h_pre); omega
  · rcases List.mem_cons.mp h_cs with rfl | h_suf
    · exact False.elim (hne_A rfl)
    · have := list_le_sum_of_mem (List.mem_map_of_mem (f := f) h_suf); omega

theorem State.WF.nodup_loansMutTyped {Ω : State} {A : RegionAbs}
    (hWF : Ω.WF) (hA : A ∈ Ω.abs) : (A.loansMutTyped.map Prod.fst).Nodup := by
  rw [List.nodup_iff_count]
  intro ℓ
  have hle₁ : (A.loansMutTyped.map Prod.fst).count ℓ ≤ A.countLoanMut ℓ :=
    list_count_flatMap_le_sum A.vals Val.activeLoansMutTyped (Val.countLoanMut ℓ) ℓ
      (fun v => Nat.le_of_eq (Val.count_activeLoansMutTyped_fst v ℓ))
  have hle₂ : A.countLoanMut ℓ ≤ Ω.absCountLoanMut ℓ :=
    list_le_sum_of_mem (List.mem_map_of_mem (f := RegionAbs.countLoanMut ℓ) hA)
  have hle₃ := (hWF.uniqueLoanMut ℓ).2.2.1
  omega

theorem State.WF.nodup_borrowsMutTyped {Ω : State} {A : RegionAbs}
    (hWF : Ω.WF) (hA : A ∈ Ω.abs) : (A.borrowsMutTyped.map Prod.fst).Nodup := by
  rw [List.nodup_iff_count]
  intro ℓ
  have hle₁ : (A.borrowsMutTyped.map Prod.fst).count ℓ ≤ A.countBorrowMut ℓ :=
    list_count_flatMap_le_sum A.vals Val.activeBorrowsMutTyped (Val.countBorrowMut ℓ) ℓ
      (fun v => Val.count_activeBorrowsMutTyped_fst_le v ℓ)
  have hle₂ : A.countBorrowMut ℓ ≤ Ω.absCountBorrowMut ℓ :=
    list_le_sum_of_mem (List.mem_map_of_mem (f := RegionAbs.countBorrowMut ℓ) hA)
  have hle₃ := (hWF.uniqueBorrowMut ℓ).2.2.1
  omega

theorem State.WF.nodup_borrowsMutTyped_append {Ω : State} {A₀ A₁ : RegionAbs}
    (hWF : Ω.WF) (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ((A₀.borrowsMutTyped ++ A₁.borrowsMutTyped).map Prod.fst).Nodup := by
  rw [List.nodup_iff_count]
  intro ℓ
  simp only [List.map_append, List.count_append]
  have hle₀ := list_count_flatMap_le_sum A₀.vals Val.activeBorrowsMutTyped (Val.countBorrowMut ℓ) ℓ
    (fun v => Val.count_activeBorrowsMutTyped_fst_le v ℓ)
  have hle₁ := list_count_flatMap_le_sum A₁.vals Val.activeBorrowsMutTyped (Val.countBorrowMut ℓ) ℓ
    (fun v => Val.count_activeBorrowsMutTyped_fst_le v ℓ)
  have hle₂ := abs_sum_two_le (RegionAbs.countBorrowMut ℓ) hA₀ hA₁ hne
  have hle₃ := (hWF.uniqueBorrowMut ℓ).2.2.1
  change (Ω.abs.map (RegionAbs.countBorrowMut ℓ)).sum ≤ 1 at hle₃
  dsimp only [RegionAbs.borrowsMutTyped, RegionAbs.countBorrowMut] at hle₂ ⊢
  omega

def lookupLoanVal (table : List ((Loan × HLLC.Ty) × HLLC.Val)) (p : Loan × HLLC.Ty) : HLLC.Val :=
  match table.findSome? (fun (q, w) => if q == p then some w else none) with
  | some w => w
  | none => defaultValOfHLLCTy p.2

theorem lookupLoanVal_cons_eq (p : Loan × HLLC.Ty) (w : HLLC.Val)
    (tl : List ((Loan × HLLC.Ty) × HLLC.Val)) :
    lookupLoanVal ((p, w) :: tl) p = w := by
  simp [lookupLoanVal]

theorem lookupLoanVal_cons_ne {q p : Loan × HLLC.Ty} (hne : q ≠ p) (w : HLLC.Val)
    (tl : List ((Loan × HLLC.Ty) × HLLC.Val)) :
    lookupLoanVal ((q, w) :: tl) p = lookupLoanVal tl p := by
  simp [lookupLoanVal, hne]

theorem lookupLoanVal_append_of_mem {t₁ t₂ : List ((Loan × HLLC.Ty) × HLLC.Val)} {p : Loan × HLLC.Ty}
    (hmem : p ∈ t₁.map Prod.fst) :
    lookupLoanVal (t₁ ++ t₂) p = lookupLoanVal t₁ p := by
  induction t₁ with
  | nil => cases hmem
  | cons qw tl ih =>
    rcases qw with ⟨q, w⟩
    by_cases hqp : q = p
    · subst hqp; simp [lookupLoanVal_cons_eq]
    · rcases List.mem_cons.mp hmem with hEq | htl
      · exact False.elim (hqp hEq.symm)
      · simp [lookupLoanVal_cons_ne hqp, ih htl]

theorem lookupLoanVal_append_of_not_mem {t₁ t₂ : List ((Loan × HLLC.Ty) × HLLC.Val)} {p : Loan × HLLC.Ty}
    (hnot : p.1 ∉ t₁.map (fun qw => qw.1.1)) :
    lookupLoanVal (t₁ ++ t₂) p = lookupLoanVal t₂ p := by
  induction t₁ with
  | nil => rfl
  | cons qw tl ih =>
    rcases qw with ⟨q, w⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hqp : q ≠ p := fun e => hnot.1 (congrArg Prod.fst e).symm
    simp [lookupLoanVal_cons_ne hqp, ih hnot.2]

theorem lookupLoanVal_zip_map {ps : List (Loan × HLLC.Ty)} (g : (Loan × HLLC.Ty) → HLLC.Val)
    {p : Loan × HLLC.Ty} (hnd : (ps.map Prod.fst).Nodup) (hp : p ∈ ps) :
    lookupLoanVal (ps.zip (ps.map g)) p = g p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact lookupLoanVal_cons_eq p (g p) _
    · have hqp : q ≠ p := fun e => hq_not (e ▸ List.mem_map_of_mem hp')
      simpa [lookupLoanVal_cons_ne hqp] using ih hnd' hp'

abbrev VarValTableAgree (ρ : HLLCEnv) :
    List ((Loan × HLLC.Ty) × Var) → List ((Loan × HLLC.Ty) × HLLC.Val) → Prop :=
  List.Forall₂ (fun qx qw => qx.1 = qw.1 ∧ ρ.lookup? qx.2 = some qw.2)

theorem VarValTableAgree.stepEval {ρ : HLLCEnv} {vt : List ((Loan × HLLC.Ty) × Var)}
    {wt : List ((Loan × HLLC.Ty) × HLLC.Val)}
    (h : VarValTableAgree ρ vt wt) (p : Loan × HLLC.Ty) :
    HLLC.StepEval [] 1 ((lookupLoanVarExpr vt p).substMany ρ) (.val (lookupLoanVal wt p)) := by
  unfold lookupLoanVarExpr lookupLoanExpr
  induction h with
  | nil => simp [lookupLoanVal, HLLC.Expr.substMany_val]; exact .val 0 _
  | @cons qx qw vt' wt' hhd _ ih =>
    rcases qx with ⟨q, x⟩; rcases qw with ⟨q', w⟩
    rcases hhd with ⟨rfl, hlk⟩
    by_cases hqp : q == p
    · cases eq_of_beq hqp
      simp only [List.map_cons, List.findSome?_cons, beq_self_eq_true, ↓reduceIte,
        lookupLoanVal_cons_eq, HLLC.Expr.substMany_var, hlk]
      exact .val 0 _
    · have hne : q ≠ p := fun e => by subst e; simp at hqp
      simp only [List.map_cons, List.findSome?_cons, hqp, Bool.false_eq_true, ↓reduceIte,
        lookupLoanVal_cons_ne hne]
      exact ih

theorem VarValTableAgree.of_setList_zip {loans : List (Loan × HLLC.Ty)} {xs : List Var}
    {vs : List HLLC.Val} (ρ₀ : HLLCEnv)
    (hnd : xs.Nodup) (hx : xs.length = loans.length) (hv : vs.length = loans.length) :
    VarValTableAgree (ρ₀.setList (xs.zip vs)) (loans.zip xs) (loans.zip vs) := by
  induction loans generalizing xs vs ρ₀ with
  | nil => cases xs <;> cases vs <;> simp at hx hv ⊢
  | cons q qs ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs' =>
      cases vs with
      | nil => simp at hv
      | cons v vs' =>
        have hnd' := (List.nodup_cons.mp hnd).2
        exact .cons ⟨rfl, HLLCEnv.lookup?_setList_zip_nodup ρ₀ hnd (.head _)⟩
          (ih (ρ₀.set x v) hnd' (Nat.succ.inj hx) (Nat.succ.inj hv))

theorem VarValTableAgree.setList_disjoint {ρ : HLLCEnv} {vt : List ((Loan × HLLC.Ty) × Var)}
    {wt : List ((Loan × HLLC.Ty) × HLLC.Val)} {xs : List Var} (vs : List HLLC.Val)
    (h : VarValTableAgree ρ vt wt) (hdisj : ∀ q x, (q, x) ∈ vt → x ∉ xs) :
    VarValTableAgree (ρ.setList (xs.zip vs)) vt wt := by
  induction h with
  | nil => exact .nil
  | @cons qx qw _ _ hhd _ ih =>
    rcases qx with ⟨q, x⟩
    refine .cons ⟨hhd.1, ?_⟩ (ih (fun q' x' hm => hdisj q' x' (.tail _ hm)))
    rw [HLLCEnv.lookup?_setList_of_not_mem _ _ (fun hz => by
      obtain ⟨⟨y, _⟩, hy, hEq⟩ := List.mem_map.mp hz
      dsimp at hEq; exact hdisj q x (.head _) (hEq ▸ (List.of_mem_zip hy).1)), hhd.2]

theorem mkTupleExpr_stepEval_map {α : Type _} (xs : List α) (f : α → HLLC.Expr) (g : α → HLLC.Val)
    {ρ : HLLCEnv}
    (h : ∀ a ∈ xs, HLLC.StepEval [] 1 ((f a).substMany ρ) (.val (g a))) :
    HLLC.StepEval [] 1 ((mkTupleExpr (xs.map f)).substMany ρ) (.val (mkTupleVal (xs.map g))) := by
  rw [substMany_mkTupleExpr, List.map_map]
  refine stepEval_mkTupleExpr ?_
  induction xs with
  | nil => exact .nil
  | cons a rest ih => exact .cons (h a (.head _)) (ih (fun b hb => h b (.tail _ hb)))

theorem lookupLoanVal_hasType {ps : List (Loan × HLLC.Ty)} {vs : List HLLC.Val}
    (hvt : List.Forall₂ (HLLC.ValHasType []) vs (ps.map Prod.snd)) (p : Loan × HLLC.Ty) :
    HLLC.ValHasType [] (lookupLoanVal (ps.zip vs) p) p.2 := by
  induction ps generalizing vs with
  | nil => simp [lookupLoanVal]; exact defaultValOfHLLCTy_hasType [] p.2
  | cons q qs ih =>
    cases hvt with
    | cons hv hvt' =>
      by_cases hqp : q = p
      · subst hqp; rw [List.zip_cons_cons, lookupLoanVal_cons_eq]; exact hv
      · rw [List.zip_cons_cons, lookupLoanVal_cons_ne hqp]; exact ih hvt'

theorem ReleaseAbsValsHLLC.pairs_length_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    pairs.length = (vs.flatMap Val.activeBorrowsMutTyped).length := by
  induction hrel with
  | nil _ => rfl
  | plain hp _ ih =>
    simp [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hp), ih]
  | sharedBorrow _ _ ih => simpa [Val.activeBorrowsMutTyped] using ih
  | mutBorrow _ _ _ _ _ _ ih => simpa [Val.activeBorrowsMutTyped] using congrArg Nat.succ ih

theorem ReleaseAbsValsHLLC.not_mem_pairs_of_get_containsSym {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {id : Ident} {w : Val} {σ₀ : SymId}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hget : Ω id = some w) (hcon : w.containsSym σ₀ = Bool.true) :
    ∀ u τ, (u, σ₀, τ) ∉ pairs := by
  induction hrel with
  | nil _ => intro _ _ hm; nomatch hm
  | plain _ _ ih => exact ih hget
  | sharedBorrow hf _ ih =>
    have hne : id ≠ .unnamed _ := fun e => by rw [← e, hget] at hf; cases hf
    exact ih (by rw [State.set_ne _ _ hne, hget])
  | @mutBorrow _ _ _ _ _ u' σ' τ' _ _ hfa hfs _ _ _ _ ih =>
    have hne_u : id ≠ .unnamed u' := fun e => by rw [← e, hget] at hfa; cases hfa
    have hne_σ : σ₀ ≠ σ' := fun e => hfs (Or.inl ⟨id, w, hget, e ▸ hcon⟩)
    intro u τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · rcases hEq with ⟨_, rfl, _⟩; exact hne_σ rfl
    · exact ih (by rw [State.set_ne _ _ hne_u, hget]) u τ htl

theorem bindReleaseTupleEnv_cons_mkTupleVal (ρ : HLLCEnv) (u : Unnamed) (σ : SymId) (τ : Ty)
    (pairs : List (Unnamed × SymId × Ty)) (v₀ : HLLC.Val) (outs : List HLLC.Val)
    (hlen : outs.length = pairs.length) :
    bindReleaseTupleEnv ρ ((u, σ, τ) :: pairs) (some (mkTupleVal (v₀ :: outs))) =
      bindReleaseTupleEnv ((ρ.set (symVar σ) v₀).set (anonVar u) v₀) pairs (some (mkTupleVal outs)) := by
  cases pairs with
  | nil => cases outs <;> simp at hlen ⊢; rfl
  | cons p₁ pr =>
    cases outs with
    | nil => simp at hlen
    | cons v₁ vr => rfl

theorem bindReleaseTupleEnv_lookup?_symVar_eq_lookupLoanVal {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ρ : HLLCEnv} {outs : List HLLC.Val} {u : Unnamed} {σ : SymId} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (hbmt_nd : ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup)
    (hlen : outs.length = pairs.length)
    (hm : (u, σ, τ) ∈ pairs) :
    ∃ ℓ, Ω' (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∧
      (ℓ, eraseTySharp τ) ∈ vs.flatMap Val.activeBorrowsMutTyped ∧
      (bindReleaseTupleEnv ρ pairs (some (mkTupleVal outs))).lookup? (symVar σ) =
        some (lookupLoanVal ((vs.flatMap Val.activeBorrowsMutTyped).zip outs) (ℓ, eraseTySharp τ)) := by
  induction hrel generalizing ρ outs with
  | nil _ => nomatch hm
  | plain hp _ ih =>
    have hnil := Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hp)
    simp only [List.flatMap_cons, hnil, List.nil_append] at hbmt_nd ⊢
    exact ih hbmt_nd hlen hm
  | sharedBorrow _ _ ih =>
    simp only [List.flatMap_cons, Val.activeBorrowsMutTyped, List.nil_append] at hbmt_nd ⊢
    exact ih hbmt_nd hlen hm
  | @mutBorrow Ω₀ vs' ℓ₀ v' Ω' u₀ σ₀ τ₀ pairs' _ hfa hfs hrest _ hty _ ih =>
    cases outs with
    | nil => simp at hlen
    | cons v₀ outs' =>
      have hlen' : outs'.length = pairs'.length := Nat.succ.inj hlen
      simp only [List.flatMap_cons, Val.activeBorrowsMutTyped, hty, List.singleton_append,
        List.map_cons, List.zip_cons_cons] at hbmt_nd ⊢
      obtain ⟨hℓ₀_not, hbmt_nd'⟩ := List.nodup_cons.mp hbmt_nd
      rw [bindReleaseTupleEnv_cons_mkTupleVal ρ u₀ σ₀ τ₀ pairs' v₀ outs' hlen']
      rcases List.mem_cons.mp hm with hEq | htl
      · rcases hEq with ⟨rfl, rfl, rfl⟩
        have hnot_p : ∀ u' τ', (u', σ, τ') ∉ pairs' :=
          hrest.not_mem_pairs_of_get_containsSym (State.set_self _ _ _) (by simp [Val.containsSym])
        refine ⟨ℓ₀, hrest.apply_of_set, .head _, ?_⟩
        rw [lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot_p, lookupLoanVal_cons_eq]
        simp [(anonVar_ne_symVar u σ).symm]
      · obtain ⟨ℓ, hget, hmem, hlk⟩ := ih hbmt_nd' hlen' htl
        have hne : (ℓ₀, eraseTySharp τ₀) ≠ (ℓ, eraseTySharp τ) := by
          intro e; have hℓ : ℓ₀ = ℓ := congrArg Prod.fst e
          exact hℓ₀_not (hℓ ▸ List.mem_map_of_mem hmem)
        exact ⟨ℓ, hget, .tail _ hmem, hlk.trans (congrArg some (lookupLoanVal_cons_ne hne _ _).symm)⟩

theorem evalPure_app_stepEval {f arg out : HLLC.Val} {e : HLLC.Expr} {m : Nat}
    (hpure : EvalPureHLLC (.app (.val f) (.val arg)) (some out))
    (he : HLLC.StepEval [] m e (.val arg)) :
    EvalPureHLLC (.app (.val f) e) (some out) := by
  cases hpure with | val hs_app =>
  cases hs_app with
  | appVal hs_fn hs_arg hs_body =>
    cases hs_fn; cases hs_arg
    have ⟨nf, hs_b⟩ : ∃ nf, HLLC.StepEval [] nf _ (.val out) := ⟨_, hs_body⟩
    exact .val (.appVal (n := m + nf) (.val _ _)
      (HLLC.StepEval.mono_fuel (by omega) he nofun)
      (HLLC.StepEval.mono_fuel (by omega) hs_b nofun))
  | appAbortFn hs_fn hab => cases hs_fn; cases hab
  | appAbortArg _ hs_arg hab => cases hs_arg; cases hab

theorem evalPure_app_letTuple_lam {param : Var} {xs : List Var} {lvs : List HLLC.Val}
    {body : HLLC.Expr} {tmpBase : Nat} {out : HLLC.Val}
    (hnolam : hllcValHasNoLam out = Bool.true)
    (hlen : xs.length = lvs.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_param : body.hasVar param = Bool.false)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (hpure : EvalPureHLLC (body.substMany (HLLCEnv.setList [] (xs.zip lvs))) (some out)) :
    EvalPureHLLC (.app (.val (.lam param (letTuple xs (.var param) body tmpBase))) (.val (mkTupleVal lvs)))
      (some out) := by
  have hsub_eq : (letTuple xs (.var param) body tmpBase).subst param (mkTupleVal lvs) =
      (letTuple xs (.var param) body tmpBase).substMany (HLLCEnv.set [] param (mkTupleVal lvs)) := rfl
  have heq₁ := EvalEquiv.substMany_letTuple (prog := []) xs lvs
    (e_tup := .var param) (body := body) (ρ := HLLCEnv.set [] param (mkTupleVal lvs)) (tmpBase := tmpBase)
    (by rw [HLLC.Expr.substMany_var, HLLCEnv.lookup?_set]; simp; exact .val 0 _) hlen hxs hbody_tmp
  have heq₂ : body.substMany (HLLCEnv.setList (HLLCEnv.set [] param (mkTupleVal lvs)) (xs.zip lvs)) =
      body.substMany (HLLCEnv.setList [] (xs.zip lvs)) := by
    refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
    have hyp : y ≠ param := fun h => by subst h; rw [hbody_param] at hy; cases hy
    rw [HLLCEnv.lookup?_set]; simp [hyp]
  rw [heq₂] at heq₁
  have hpure' := (heq₁.evalPureHLLC_some_iff_of_hasNoLam hnolam).mpr hpure
  cases hpure' with | @val m _ hstep =>
  rw [← hsub_eq] at hstep
  exact .val (.appVal (.val m _) (.val m _) hstep)

theorem evalPure_letTuple_exact {xs : List Var} {lvs : List HLLC.Val}
    {e_tup body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat} {out : HLLC.Val}
    (hnolam : hllcValHasNoLam out = Bool.true)
    (hlen : xs.length = lvs.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (htup : EvalPureHLLC (e_tup.substMany ρ) (some (mkTupleVal lvs)))
    (hbody : EvalPureHLLC (body.substMany (ρ.setList (xs.zip lvs))) (some out)) :
    EvalPureHLLC ((letTuple xs e_tup body tmpBase).substMany ρ) (some out) := by
  cases htup with | val hs_tup =>
  have heq := EvalEquiv.substMany_letTuple (prog := []) xs lvs hs_tup hlen hxs hbody_tmp
  exact (heq.evalPureHLLC_some_iff_of_hasNoLam hnolam).mpr hbody

theorem loansMutTyped_perm_set_sym {vals : List Val} {idx : Nat} {ℓ : Loan} {τ : Ty} {σ : SymId}
    (hget : vals[idx]? = some (.loanMut ℓ τ)) :
    (vals.flatMap Val.activeLoansMutTyped).Perm
      ((ℓ, eraseTySharp τ) :: (vals.set idx (.sym σ τ)).flatMap Val.activeLoansMutTyped) := by
  induction vals generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [Val.activeLoansMutTyped]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simpa [List.flatMap_cons] using
        (List.Perm.append_left hd.activeLoansMutTyped (ih hget)).trans List.perm_middle

theorem mkReorgEndMutClosureBody_eval_lookupLoanVal
    {T : List ((Loan × HLLC.Ty) × HLLC.Val)} {B₀ : RegionAbs} {idx : Nat}
    {ℓ : Loan} {τ : Ty} {σ : SymId} {ρ : HLLCEnv} {f_cur out : HLLC.Val} {τ_ret : HLLC.Ty}
    (hget : B₀.vals[idx]? = some (.loanMut ℓ τ))
    (hnd : (B₀.loansMutTyped.map Prod.fst).Nodup)
    (hnofn : hllcTyHasNoFn τ_ret = Bool.true)
    (hno : ρ.NoTmpVars)
    (hlk : ρ.lookup? (backVar B₀.absId) = some f_cur)
    (hf : ClosureSemWF (mkTupleTy B₀.loanMutTys) τ_ret f_cur)
    (hhv : HLLC.ValHasType [] (lookupLoanVal T (ℓ, eraseTySharp τ)) (eraseTySharp τ))
    (hout_ty : HLLC.ValHasType [] out τ_ret)
    (hev : EvalPureHLLC (.app (.val f_cur) (.val (mkTupleVal (B₀.loansMutTyped.map (lookupLoanVal T))))) (some out)) :
    let B₀' : RegionAbs := { B₀ with vals := B₀.vals.set idx (.sym σ τ) }
    let f_next := HLLC.Val.lam (tmpVar 0)
      ((mkReorgEndMutClosureBody B₀.absId B₀ B₀' ℓ τ (.val (lookupLoanVal T (ℓ, eraseTySharp τ)))).substMany ρ)
    ClosureSemWF (mkTupleTy B₀'.loanMutTys) τ_ret f_next ∧
      (B₀'.loansMutTyped.map Prod.fst).Nodup ∧
      EvalPureHLLC (.app (.val f_next) (.val (mkTupleVal (B₀'.loansMutTyped.map (lookupLoanVal T))))) (some out) := by
  intro B₀' f_next
  have hperm_lmt : B₀.loansMutTyped.Perm ((ℓ, eraseTySharp τ) :: B₀'.loansMutTyped) :=
    loansMutTyped_perm_set_sym hget
  obtain ⟨hℓ_not, hnd'⟩ := List.nodup_cons.mp ((hperm_lmt.map Prod.fst).nodup_iff.mp hnd)
  refine ⟨mkReorgEndMutClosureBody_closureSemWF hnofn hno hlk hf hhv, hnd', ?_⟩
  let hv := lookupLoanVal T (ℓ, eraseTySharp τ)
  let m' := B₀'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  let remTable := (B₀'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
  let fullTable := ((ℓ, eraseTySharp τ), HLLC.Expr.val hv) :: remTable
  let fullArgs := B₀.loansMutTyped.map (lookupLoanExpr fullTable)
  have hrem_tmp : ∀ x ∈ remVars, ∃ j, x = tmpVar j := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + j, rfl⟩
  have hft_sub : ∀ q e, (q, e) ∈ fullTable → e.substMany ρ = e := by
    intro q e hm; rcases List.mem_cons.mp hm with hEq | htl
    · injection hEq with _ he; subst he; exact HLLC.Expr.substMany_val hv ρ
    · obtain ⟨⟨_, x⟩, hxz, hEq⟩ := List.mem_map.mp htl; injection hEq with _ he; subst he
      obtain ⟨j, rfl⟩ := hrem_tmp x (List.of_mem_zip hxz).2
      rw [HLLC.Expr.substMany_var, hno j]
  have hbody_eq : (mkReorgEndMutClosureBody B₀.absId B₀ B₀' ℓ τ (.val hv)).substMany ρ =
      letTuple remVars (.var (tmpVar 0)) (.app (.val f_cur) (mkTupleExpr fullArgs)) (1 + m') := by
    unfold mkReorgEndMutClosureBody
    rw [substMany_letTuple_of_noTmpVars hno remVars _ _ (1 + m') hrem_tmp,
        HLLC.Expr.substMany_var, hno 0, HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hlk,
        substMany_mkTupleExpr, List.map_map]
    congr 2; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanExpr_eq hft_sub p)
  have hft_notmp : ∀ idx', (idx' = 0 ∨ 1 + m' ≤ idx') → ∀ q e, (q, e) ∈ fullTable → e.hasVar (tmpVar idx') = Bool.false := by
    intro idx' hidx' q e hm; rcases List.mem_cons.mp hm with hEq | htl
    · injection hEq with _ he; subst he; rfl
    · obtain ⟨⟨_, x⟩, hxz, hEq⟩ := List.mem_map.mp htl; injection hEq with _ he; subst he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2
      have := List.mem_range.mp hj; exact beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega)
  dsimp only [f_next]; rw [hbody_eq]
  refine evalPure_app_letTuple_lam (valHasType_hasNoLam_of_hasNoFn hout_ty hnofn) (by simp [remVars, m', RegionAbs.numLoansMut])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanExpr_false (hft_notmp 0 (.inl rfl)) p))
    (fun j hj => by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanExpr_false (hft_notmp j (.inr hj)) p)) ?_
  let lvs' := B₀'.loansMutTyped.map (lookupLoanVal T)
  let ρ_in := HLLCEnv.setList [] (remVars.zip lvs')
  have hvta := VarValTableAgree.of_setList_zip (loans := B₀'.loansMutTyped) (xs := remVars) (vs := lvs') []
    (nodup_map_tmpVar_range 1 m') (by simp [remVars, m', RegionAbs.numLoansMut]) (by simp [lvs'])
  have hs_tup : HLLC.StepEval [] 1 ((mkTupleExpr fullArgs).substMany ρ_in) (.val (mkTupleVal (B₀.loansMutTyped.map (lookupLoanVal T)))) := by
    refine mkTupleExpr_stepEval_map B₀.loansMutTyped (lookupLoanExpr fullTable) (lookupLoanVal T) (fun p hp => ?_)
    rcases List.mem_cons.mp (hperm_lmt.subset hp) with rfl | hp'
    · simp only [lookupLoanExpr, fullTable, List.findSome?_cons, beq_self_eq_true, ↓reduceIte, HLLC.Expr.substMany_val]
      exact .val 0 _
    · have hne : (ℓ, eraseTySharp τ) ≠ p :=
        fun e => hℓ_not (congrArg Prod.fst e ▸ List.mem_map_of_mem hp')
      have heq_lk : lookupLoanExpr fullTable p = lookupLoanVarExpr (B₀'.loansMutTyped.zip remVars) p := by
        simp [lookupLoanExpr, lookupLoanVarExpr, fullTable, remTable, hne]
      rw [heq_lk, ← lookupLoanVal_zip_map (lookupLoanVal T) hnd' hp']
      exact hvta.stepEval p
  rw [HLLC.Expr.substMany_app, HLLC.Expr.substMany_val]
  exact evalPure_app_stepEval hev hs_tup

theorem ReleaseAbsValsMin.pullback_set_unnamed {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {u₀ : Unnamed} {w₀ : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsMin bound (Ω.set (.unnamed u₀) w₀) vs Ω' pairs shrPairs)
    (hf : Ω (.unnamed u₀) = Option.none) :
    ∃ Ω₁, ReleaseAbsValsMin bound Ω vs Ω₁ pairs shrPairs ∧
      Ω₁ (.unnamed u₀) = Option.none ∧ Ω₁.set (.unnamed u₀) w₀ = Ω' ∧
      (∀ σ₀, Ω.FreshSym σ₀ → (∀ u τ, (u, σ₀, τ) ∉ pairs) → Ω₁.FreshSym σ₀) := by
  generalize hΩs : Ω.set (.unnamed u₀) w₀ = Ωs at h
  induction h generalizing Ω with
  | nil _ => subst hΩs; exact ⟨Ω, .nil Ω, hf, rfl, fun _ hfs _ => hfs⟩
  | plain hp _ ih =>
    obtain ⟨Ω₁, hr, hf₁, hs₁, hfs₁⟩ := ih hf hΩs
    exact ⟨Ω₁, .plain hp hr, hf₁, hs₁, hfs₁⟩
  | @sharedBorrow _ _ ℓ τ _ u _ _ hgt hfu _ ih =>
    subst hΩs
    have hne : Ident.unnamed u ≠ .unnamed u₀ := fun e => by rw [e, State.set_self] at hfu; cases hfu
    have hfu' : Ω (.unnamed u) = Option.none := by rwa [State.set_ne Ω _ hne] at hfu
    have hfu₀ : (Ω.set (.unnamed u) (.borrowShr ℓ τ)) (.unnamed u₀) = Option.none := by
      rw [State.set_ne Ω _ hne.symm, hf]
    obtain ⟨Ω₁, hr, hf₁, hs₁, hfs₁⟩ := ih hfu₀ (State.set_comm_of_ne Ω hne _ _)
    exact ⟨Ω₁, .sharedBorrow hgt hfu' hr, hf₁, hs₁, fun σ₀ hfs hnp =>
      hfs₁ σ₀ (State.FreshSym.of_update (h := .id _) hfs rfl rfl) hnp⟩
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ hgtu hgts hfa hfs _ hsize hty hv' ih =>
    subst hΩs
    have hne : Ident.unnamed u ≠ .unnamed u₀ := fun e => by rw [e, State.set_self] at hfa; cases hfa
    have hfa' : Ω (.unnamed u) = Option.none := by rwa [State.set_ne Ω _ hne] at hfa
    have hfs' : Ω.FreshSym σ := by
      rintro (⟨id', z, hg, hc⟩ | hA)
      · by_cases hid : id' = .unnamed u₀
        · subst hid; rw [hf] at hg; cases hg
        · exact hfs (Or.inl ⟨id', z, by rw [State.set_ne Ω _ hid, hg], hc⟩)
      · exact hfs (Or.inr hA)
    have hfu₀ : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) (.unnamed u₀) = Option.none := by
      rw [State.set_ne Ω _ hne.symm, hf]
    obtain ⟨Ω₁, hr, hf₁, hs₁, hfs₁⟩ := ih hfu₀ (State.set_comm_of_ne Ω hne _ _)
    exact ⟨Ω₁, .mutBorrow hgtu hgts hfa' hfs' hr hsize hty hv', hf₁, hs₁, fun σ₀ hfs₀ hnp =>
      hfs₁ σ₀ (State.FreshSym.of_update (h := .id _) hfs₀ rfl
        (by simp [Val.containsSym, show σ₀ ≠ σ from fun e => hnp u τ (e ▸ .head _)]))
        (fun u' τ' hm => hnp u' τ' (.tail _ hm))⟩

theorem ReleaseAbsValsMin.comm_append {bound : Nat} {Ω Ω_mid Ω' : State} {vs₀ vs₁ : List Val}
    {p₀ p₁ : List (Unnamed × SymId × Ty)} {sp₀ sp₁ : List (Unnamed × Loan × Ty)}
    (h₀ : ReleaseAbsValsMin bound Ω vs₀ Ω_mid p₀ sp₀)
    (h₁ : ReleaseAbsValsMin bound Ω_mid vs₁ Ω' p₁ sp₁) :
    ∃ Ω_mid', ReleaseAbsValsMin bound Ω vs₁ Ω_mid' p₁ sp₁ ∧
              ReleaseAbsValsMin bound Ω_mid' vs₀ Ω' p₀ sp₀ := by
  induction h₀ with
  | nil _ => exact ⟨Ω', h₁, .nil Ω'⟩
  | plain hp _ ih =>
    obtain ⟨Ω_m, h₁', h₀'⟩ := ih h₁
    exact ⟨Ω_m, h₁', .plain hp h₀'⟩
  | sharedBorrow hgt hf _ ih =>
    obtain ⟨Ω_m, h₁', h₀'⟩ := ih h₁
    obtain ⟨Ω₁, h₁_b, hf₁, hs₁, _⟩ := h₁'.pullback_set_unnamed hf
    rw [← hs₁] at h₀'
    exact ⟨Ω₁, h₁_b, .sharedBorrow hgt hf₁ h₀'⟩
  | @mutBorrow Ω_c _ ℓ v' _ u₀ σ₀ τ₀ _ _ hgtu hgts hfa hfs _ hsize hty hv' ih =>
    obtain ⟨Ω_m, h₁', h₀'⟩ := ih h₁
    have hnp : ∀ u τ, (u, σ₀, τ) ∉ p₁ :=
      h₁'.to_releaseAbsValsHLLC.not_mem_pairs_of_get_containsSym (State.set_self _ _ _) (by simp [Val.containsSym])
    obtain ⟨Ω₁, h₁_b, hfa₁, hs₁, hfs_imp⟩ := h₁'.pullback_set_unnamed hfa
    rw [← hs₁] at h₀'
    exact ⟨Ω₁, h₁_b, .mutBorrow hgtu hgts hfa₁ (hfs_imp σ₀ hfs hnp) h₀' hsize hty hv'⟩

theorem applyMergeAbsHLLC_eval_unit {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv} {f₀ f₁ : HLLC.Val}
    (hA_noLoans : A.loansMutTyped = [])
    (hA₁_noLoans : A₁.loansMutTyped = [])
    (hno : ρ.NoTmpVars)
    (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hf₀ : ClosureSemWF (mkTupleTy A₀.loanMutTys) (mkTupleTy A₀.borrowMutTys) f₀)
    (hf₁ : ClosureSemWF (mkTupleTy A₁.loanMutTys) (mkTupleTy A₁.borrowMutTys) f₁) :
    ∃ f_m bvs₁ bvs₀,
      (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) = some f_m ∧
      List.Forall₂ (HLLC.ValHasType []) bvs₁ A₁.borrowMutTys ∧
      List.Forall₂ (HLLC.ValHasType []) bvs₀ A₀.borrowMutTys ∧
      EvalPureHLLC (.app (.val f₁) (.val (.lit .unit))) (some (mkTupleVal bvs₁)) ∧
      EvalPureHLLC (.app (.val f₀) (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁))))))
        (some (mkTupleVal bvs₀)) ∧
      EvalPureHLLC (.app (.val f_m) (.val (.lit .unit)))
        (some (mkTupleVal (A.borrowsMutTyped.map (lookupLoanVal (A₀.borrowsMutTyped.zip bvs₀ ++ A₁.borrowsMutTyped.zip bvs₁))))) := by
  have hunit₁ : HLLC.ValHasType [] (.lit .unit) (mkTupleTy A₁.loanMutTys) := by
    simpa [RegionAbs.loanMutTys, hA₁_noLoans, mkTupleVal] using valHasType_mkTupleVal (prog := []) (vs := []) (τs := []) .nil
  obtain ⟨out₁, hp₁, hout₁_ty⟩ := hf₁.2 (.lit .unit) hunit₁
  obtain ⟨bvs₁, rfl, hbvs₁⟩ := exists_of_valHasType_mkTupleTy A₁.borrowMutTys hout₁_ty
  have hlvs₀_ty : List.Forall₂ (HLLC.ValHasType [])
      (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁))) A₀.loanMutTys := by
    dsimp only [RegionAbs.loanMutTys]
    clear hp₁ hout₁_ty
    induction A₀.loansMutTyped with
    | nil => exact .nil
    | cons p ps ih => exact .cons (lookupLoanVal_hasType hbvs₁ p) ih
  obtain ⟨out₀, hp₀, hout₀_ty⟩ := hf₀.2 _ (valHasType_mkTupleVal hlvs₀_ty)
  obtain ⟨bvs₀, rfl, hbvs₀⟩ := exists_of_valHasType_mkTupleTy A₀.borrowMutTys hout₀_ty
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
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let body := letTuple inVars (.var (tmpVar 0))
    (letTuple outVars₁ (.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
      (letTuple outVars₀ (.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
        (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
      (tmpScratch + inVars.length)) tmpScratch
  refine ⟨.lam (tmpVar 0) (body.substMany ρ), bvs₁, bvs₀,
    by dsimp only [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
    hbvs₁, hbvs₀, hp₁, hp₀, ?_⟩
  have hm_zero : m = 0 := by
    have : A.loanMutTys.length = m := by simp [m]
    simpa [RegionAbs.loanMutTys, hA_noLoans] using this.symm
  have hin_nil : inVars = [] := by simp [inVars, hm_zero]
  have hint_nil : inTable = [] := by simp [inTable, hA_noLoans]
  have ha₁_eq : mkTupleExpr argsFor₁ = .val (.lit .unit) := by simp [argsFor₁, hA₁_noLoans, mkTupleExpr]
  have ha₀_eq : argsFor₀ = A₀.loansMutTyped.map (lookupLoanVarExpr outTable₁) := by simp [argsFor₀, hint_nil]
  have ho₁_rng : ∀ q x, (q, x) ∈ outTable₁ → ∃ k, 1 + m ≤ k ∧ k < 1 + m + n₁ ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + m + i, by omega, by omega, rfl⟩
  have ho₀_rng : ∀ q x, (q, x) ∈ outTable₀ → ∃ k, 1 + m + n₁ ≤ k ∧ k < 1 + m + n₁ + n₀ ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + m + n₁ + i, by omega, by omega, rfl⟩
  have ha₀_sub : (mkTupleExpr argsFor₀).substMany ρ = mkTupleExpr argsFor₀ := by
    rw [ha₀_eq, substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by obtain ⟨k, _, _, hk⟩ := ho₁_rng q x h; exact ⟨k, hk⟩) p)
  have hm_sub : (mkTupleExpr mergedOutExprs).substMany ρ = mkTupleExpr mergedOutExprs := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by
      rcases List.mem_append.mp h with h₀ | h₁
      · obtain ⟨k, _, _, hk⟩ := ho₀_rng q x h₀; exact ⟨k, hk⟩
      · obtain ⟨k, _, _, hk⟩ := ho₁_rng q x h₁; exact ⟨k, hk⟩) p)
  have hsub : body.substMany ρ = letTuple [] (.var (tmpVar 0))
      (letTuple outVars₁ (.app (.val f₁) (.val (.lit .unit)))
        (letTuple outVars₀ (.app (.val f₀) (mkTupleExpr argsFor₀))
          (mkTupleExpr mergedOutExprs) (tmpScratch + 0 + outVars₁.length))
        (tmpScratch + 0)) tmpScratch := by
    dsimp only [body]; rw [hin_nil, ha₁_eq]
    rw [substMany_letTuple_of_noTmpVars hno [] _ _ _ (by simp),
        HLLC.Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars₁ _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + i, rfl⟩),
        HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hlk₁, HLLC.Expr.substMany_val,
        substMany_letTuple_of_noTmpVars hno outVars₀ _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + n₁ + i, rfl⟩),
        HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hlk₀, ha₀_sub, hm_sub]; rfl
  rw [hsub]
  let T_all := A₀.borrowsMutTyped.zip bvs₀ ++ A₁.borrowsMutTyped.zip bvs₁
  let out_m := mkTupleVal (A.borrowsMutTyped.map (lookupLoanVal T_all))
  have hout_m_ty : HLLC.ValHasType [] out_m (mkTupleTy A.borrowMutTys) := by
    refine valHasType_mkTupleVal ?_
    dsimp only [RegionAbs.borrowMutTys]
    have hall : List.Forall₂ (HLLC.ValHasType []) (bvs₀ ++ bvs₁) ((A₀.borrowsMutTyped ++ A₁.borrowsMutTyped).map Prod.snd) := by
      rw [List.map_append]; exact List.Forall₂.append hbvs₀ hbvs₁
    have hzip_eq : (A₀.borrowsMutTyped ++ A₁.borrowsMutTyped).zip (bvs₀ ++ bvs₁) = T_all :=
      List.zip_append (by simpa [RegionAbs.borrowMutTys] using hbvs₀.length_eq.symm)
    rw [← hzip_eq]
    clear hzip_eq
    induction A.borrowsMutTyped with
    | nil => exact .nil
    | cons p ps ih => exact .cons (lookupLoanVal_hasType hall p) ih
  have hnolam := valHasType_hasNoLam_of_hasNoFn hout_m_ty (borrowMutTys_hasNoFn A)
  have h_hv : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) →
      (mkTupleExpr argsFor₀).hasVar (tmpVar idx) = Bool.false ∧
      (mkTupleExpr mergedOutExprs).hasVar (tmpVar idx) = Bool.false := fun idx hidx => by
    refine ⟨?_, hasVar_mkTupleExpr_false (fun e he => ?_)⟩
    · rw [ha₀_eq]; refine hasVar_mkTupleExpr_false (fun e he => ?_)
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by obtain ⟨k, _, _, rfl⟩ := ho₁_rng q x h; have := tmpVar_inj.mp hE; omega) p
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by
        rcases List.mem_append.mp h with h₀ | h₁
        · obtain ⟨k, _, _, rfl⟩ := ho₀_rng q x h₀; have := tmpVar_inj.mp hE; omega
        · obtain ⟨k, _, _, rfl⟩ := ho₁_rng q x h₁; have := tmpVar_inj.mp hE; omega) p
  refine evalPure_app_letTuple_lam (lvs := []) hnolam rfl (by simp)
    (by obtain ⟨h₀, hm'⟩ := h_hv 0 (.inl rfl)
        exact hasVar_letTuple_false _ _ _ _ rfl (hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm'))
    (fun j hj => by obtain ⟨h₀, hm'⟩ := h_hv j (.inr hj)
                    exact hasVar_letTuple_false _ _ _ _ rfl (hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm')) ?_
  refine evalPure_letTuple_exact (lvs := bvs₁) hnolam
    (by have := hbvs₁.length_eq; simp [outVars₁, n₁, RegionAbs.borrowMutTys, RegionAbs.numBorrowsMut] at this ⊢; omega)
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => by obtain ⟨h₀, hm'⟩ := h_hv j (.inr (by omega)); exact hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm')
    (by simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_val]; exact hp₁) ?_
  let ρ₁ := (HLLCEnv.setList [] ([] : List (Var × HLLC.Val))).setList (outVars₁.zip bvs₁)
  have hvta₁ := VarValTableAgree.of_setList_zip (loans := A₁.borrowsMutTyped) (xs := outVars₁) (vs := bvs₁) []
    (nodup_map_tmpVar_range (1 + m) n₁) (by simp [outVars₁, n₁, RegionAbs.numBorrowsMut])
    (by simpa [RegionAbs.borrowMutTys] using hbvs₁.length_eq)
  have hs₀ : HLLC.StepEval [] 1 ((mkTupleExpr argsFor₀).substMany ρ₁)
      (.val (mkTupleVal (A₀.loansMutTyped.map (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁))))) := by
    rw [ha₀_eq]; exact mkTupleExpr_stepEval_map _ _ _ (fun p _ => hvta₁.stepEval p)
  refine evalPure_letTuple_exact (lvs := bvs₀) hnolam
    (by have := hbvs₀.length_eq; simp [outVars₀, n₀, RegionAbs.borrowMutTys, RegionAbs.numBorrowsMut] at this ⊢; omega)
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => (h_hv j (.inr (by omega))).2)
    (by rw [HLLC.Expr.substMany_app, HLLC.Expr.substMany_val]; exact evalPure_app_stepEval hp₀ hs₀) ?_
  have hvta₀ := VarValTableAgree.of_setList_zip (loans := A₀.borrowsMutTyped) (xs := outVars₀) (vs := bvs₀) ρ₁
    (nodup_map_tmpVar_range (1 + m + n₁) n₀) (by simp [outVars₀, n₀, RegionAbs.numBorrowsMut])
    (by simpa [RegionAbs.borrowMutTys] using hbvs₀.length_eq)
  have hvta₁' : VarValTableAgree (ρ₁.setList (outVars₀.zip bvs₀)) outTable₁ (A₁.borrowsMutTyped.zip bvs₁) :=
    hvta₁.setList_disjoint bvs₀ (fun q x hm hmem => by
      obtain ⟨k, _, hk, rfl⟩ := ho₁_rng q x hm
      obtain ⟨i, _, hE⟩ := List.mem_map.mp hmem; have := tmpVar_inj.mp hE; omega)
  exact .val (mkTupleExpr_stepEval_map _ _ _ (fun p _ => VarValTableAgree.stepEval (List.Forall₂.append hvta₀ hvta₁') p))

theorem EvalHoleOrVal.sym (Ω : State) (ρ : HLLCEnv) (h : Hole) (σ : SymId) (τ : Ty) :
    EvalHoleOrVal Ω ρ h (.sym σ τ) (ρ.lookup? (symVar σ)) := by
  cases hs : holeToExprStateHLLC Ω h with
  | some _ => exact .someHole hs (.sym σ τ _)
  | none => exact .noneHole hs (.sym σ τ)

def setMutCancelBot (Ω : State) (t : Unnamed × SymId × Loan × Ty) : State :=
  Ω.set (.unnamed t.1) (.bot (.refMut 0 t.2.2.2))

theorem foldl_setMutCancelBot_apply_not_mem (ts : List (Unnamed × SymId × Loan × Ty))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ts.map (·.1)) :
    (ts.foldl setMutCancelBot Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ts generalizing Ω with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed t.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]; exact State.set_ne Ω _ hne

theorem foldl_setMutCancelBor_apply_mem_nodup {ts : List (Unnamed × SymId × Loan × Ty)}
    (Ω : State) {u : Unnamed} {σ : SymId} {ℓ : Loan} {τ : Ty}
    (hnodup : (ts.map (·.1)).Nodup) (hm : (u, σ, ℓ, τ) ∈ ts) :
    (ts.foldl setMutCancelBor Ω) (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) := by
  induction ts generalizing Ω with
  | nil => nomatch hm
  | cons t ts ih =>
    obtain ⟨ht_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [List.foldl_cons, foldl_setMutCancelBor_apply_not_mem ts _ ht_not,
        setMutCancelBor, State.set_self]
    · exact ih _ hnodup' htl

theorem ReleaseAbsValsHLLC.apply_of_some {Ω Ω' : State} {vs : List Val} {id : Ident} {w : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hget : Ω id = some w) :
    Ω' id = some w := by
  induction hrel with
  | nil _ => exact hget
  | plain _ _ ih => exact ih hget
  | sharedBorrow hf _ ih =>
    have hne : id ≠ .unnamed _ := fun e => by rw [← e, hget] at hf; cases hf
    exact ih (by rw [State.set_ne _ _ hne, hget])
  | mutBorrow hfa _ _ _ _ _ ih =>
    have hne : id ≠ .unnamed _ := fun e => by rw [← e, hget] at hfa; cases hfa
    exact ih (by rw [State.set_ne _ _ hne, hget])

theorem ReleaseAbsValsHLLC.freshSym_of_mem_pairs {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {u : Unnamed} {σ : SymId} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hm : (u, σ, τ) ∈ pairs) :
    Ω.FreshSym σ := by
  induction hrel with
  | nil _ => nomatch hm
  | plain _ _ ih => exact ih hm
  | @sharedBorrow _ _ _ _ _ u₀ _ _ hf _ ih =>
    have hfs := ih hm
    rintro (⟨id, z, hg, hc⟩ | hA)
    · have hne : id ≠ .unnamed u₀ := fun e => by rw [← e, hg] at hf; cases hf
      exact hfs (Or.inl ⟨id, z, by rw [State.set_ne _ _ hne, hg], hc⟩)
    · exact hfs (Or.inr hA)
  | @mutBorrow _ _ _ _ _ u₀ _ _ _ _ hfa hfs₀ _ _ _ _ ih =>
    rcases List.mem_cons.mp hm with hEq | htl
    · rcases hEq with ⟨_, rfl, _⟩; exact hfs₀
    · have hfs := ih htl
      rintro (⟨id, z, hg, hc⟩ | hA)
      · have hne : id ≠ .unnamed u₀ := fun e => by rw [← e, hg] at hfa; cases hfa
        exact hfs (Or.inl ⟨id, z, by rw [State.set_ne _ _ hne, hg], hc⟩)
      · exact hfs (Or.inr hA)

theorem ApplyReleaseAbsValsEnv.eval_lookup_sym_back {Ω_rem : State} {absId : AbsId}
    {ρ ρ' : HLLCEnv} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {f : HLLC.Val} {outs : List HLLC.Val}
    (happly : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ')
    (hlk : ρ.lookup? (backVar absId) = some f)
    (hev : EvalPureHLLC (.app (.val f) (.val (.lit .unit))) (some (mkTupleVal outs))) :
    (∀ b, ρ'.lookup? (backVar b) = (ρ.erase (backVar absId)).lookup? (backVar b)) ∧
    (∀ σ, (∀ u τ, (u, σ, τ) ∉ pairs) → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
    (∀ {vs Ω' u σ τ}, ReleaseAbsValsHLLC Ω_rem vs Ω' pairs shrPairs →
      ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup →
      outs.length = (vs.flatMap Val.activeBorrowsMutTyped).length →
      (u, σ, τ) ∈ pairs →
      ∃ ℓ, Ω' (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∧
        (ℓ, eraseTySharp τ) ∈ vs.flatMap Val.activeBorrowsMutTyped ∧
        ρ'.lookup? (symVar σ) =
          some (lookupLoanVal ((vs.flatMap Val.activeBorrowsMutTyped).zip outs) (ℓ, eraseTySharp τ))) := by
  cases happly with | mk hev' hshr =>
  have heq_e : ((HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany ρ) =
      .app (.val f) (.val (.lit .unit)) := by
    simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hlk, HLLC.Expr.substMany_val]
  rw [heq_e] at hev'; cases hev'.det hev
  refine ⟨fun b => (hshr.lookup?_backVar b).trans (lookup?_backVar_bindReleaseTupleEnv _ _ _ b),
    fun σ hnot => ?_, fun {_ _ _ σ _} hrel hbmt_nd hlen hm => ?_⟩
  · rw [hshr.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnot]
    simp [symVar_ne_backVar σ absId]
  · obtain ⟨ℓ, hget, hmem, hlk_sym⟩ := bindReleaseTupleEnv_lookup?_symVar_eq_lookupLoanVal
      (ρ := ρ.erase (backVar absId)) hrel hbmt_nd (hlen.trans hrel.pairs_length_eq.symm) hm
    exact ⟨ℓ, hget, hmem, (hshr.lookup?_symVar σ).trans hlk_sym⟩

inductive IsEndMutBorrowSeq : EnvState → EnvState → Prop where
  | refl (S : EnvState) : IsEndMutBorrowSeq S S
  | step {S₀ S₁ S₂ : EnvState} :
      IsZeroOrOneEndMutBorrowEnv S₀ S₁ → IsEndMutBorrowSeq S₁ S₂ → IsEndMutBorrowSeq S₀ S₂

theorem IsEndMutBorrowSeq.toReorgEnv {S S' : EnvState}
    (h : IsEndMutBorrowSeq S S') : ReorgEnv .llbcPlus S S' := by
  induction h with
  | refl => exact .none
  | step h₁ _ ih => exact .seq h₁.toReorgEnv ih

theorem endMutCancelBors_loop {Ω_base Ω_rem_cur : State}
    {B₀ : RegionAbs} {rest : List Val} {ts : List (Unnamed × SymId × Loan × Ty)}
    {T₁ : List ((Loan × HLLC.Ty) × HLLC.Val)} {bvs₀ : List HLLC.Val}
    {ρ_cur : HLLCEnv} {f_cur : HLLC.Val}
    (hnodup : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hnd_lmt : (B₀.loansMutTyped.map Prod.fst).Nodup)
    (hno_tmp : ρ_cur.NoTmpVars)
    (hlk_cur : ρ_cur.lookup? (backVar B₀.absId) = some f_cur)
    (hf_cur : ClosureSemWF (mkTupleTy B₀.loanMutTys) (mkTupleTy B₀.borrowMutTys) f_cur)
    (hbvs₀ : List.Forall₂ (HLLC.ValHasType []) bvs₀ B₀.borrowMutTys)
    (hev_cur : EvalPureHLLC (.app (.val f_cur) (.val (mkTupleVal (B₀.loansMutTyped.map (lookupLoanVal T₁)))))
      (some (mkTupleVal bvs₀)))
    (hT₁_ty : ∀ t ∈ ts, HLLC.ValHasType [] (lookupLoanVal T₁ (t.2.2.1, eraseTySharp t.2.2.2)) (eraseTySharp t.2.2.2))
    (ht_sym : ∀ t ∈ ts, ρ_cur.lookup? (symVar t.2.1) = some (lookupLoanVal T₁ (t.2.2.1, eraseTySharp t.2.2.2))) :
    ∃ Ω_base_fin B₀_fin ρ_mid f_fin,
      IsEndMutBorrowSeq { Ω := ts.foldl setMutCancelBor Ω_base, ρ := ρ_cur }
        { Ω := Ω_base_fin, ρ := ρ_mid } ∧
      B₀_fin.absId = B₀.absId ∧
      B₀_fin.borrowsMutTyped = B₀.borrowsMutTyped ∧
      Ω_base_fin.findAbs? B₀.absId = some B₀_fin ∧
      Ω_base_fin.UniqueAbsAt B₀.absId ∧
      Ω_base_fin.removeAbs B₀.absId = ts.foldl setMutCancelBot Ω_rem_cur ∧
      B₀_fin.vals.Perm (rest ++ ts.map (fun t => .sym t.2.1 t.2.2.2)) ∧
      ρ_mid.NoTmpVars ∧
      ρ_mid.lookup? (backVar B₀.absId) = some f_fin ∧
      (∀ x, x ≠ backVar B₀.absId → ρ_mid.lookup? x = ρ_cur.lookup? x) ∧
      ClosureSemWF (mkTupleTy B₀_fin.loanMutTys) (mkTupleTy B₀.borrowMutTys) f_fin ∧
      EvalPureHLLC (.app (.val f_fin) (.val (mkTupleVal (B₀_fin.loansMutTyped.map (lookupLoanVal T₁)))))
        (some (mkTupleVal bvs₀)) := by
  induction ts generalizing Ω_base Ω_rem_cur B₀ rest ρ_cur f_cur with
  | nil =>
    exact ⟨Ω_base, B₀, ρ_cur, f_cur, .refl _, rfl, rfl, hB₀, huniq₀, hrem,
      by simpa using hperm, hno_tmp, hlk_cur, fun _ _ => rfl, hf_cur, hev_cur⟩
  | cons t ts ih =>
    rcases t with ⟨u, σ, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨idx, hget, hperm_set⟩ := List.Perm.exists_getElem?_set (.sym σ τ) hperm
    let Ω_cur := ((u, σ, ℓ, τ) :: ts).foldl setMutCancelBor Ω_base
    let vals' := B₀.vals.set idx (.sym σ τ)
    let B₀' : RegionAbs := { B₀ with vals := vals' }
    let Ω_base' := (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals'
    let Ω_next := ts.foldl setMutCancelBor Ω_base'
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setMutCancelBor_abs]; exact hB₀
    have hB₀' : Ω_base'.findAbs? B₀'.absId = some B₀' := State.findAbs?_updateAbsVals_self hB₀ vals'
    have hnext_abs : Ω_next.findAbs? B₀.absId = some B₀' := by
      simp only [State.findAbs?, Ω_next, foldl_setMutCancelBor_abs]; exact hB₀'
    have hbor_cur : Ω_cur.lookup (.id (.unnamed u)) = some (.borrowMut ℓ (.sym σ τ)) := by
      change Ω_cur (.unnamed u) = _
      simp only [Ω_cur, List.foldl_cons, foldl_setMutCancelBor_apply_not_mem ts _ hu_not, setMutCancelBor, State.set_self]
    let Ω₁_step := ts.foldl setMutCancelBor (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ)))
    have hupd₁ : Ω_cur.update (.id (.unnamed u)) (.bot (.refMut 0 (Val.sym σ τ).ty)) = some Ω₁_step := by
      simp only [State.update, Val.ty, Ω_cur, List.foldl_cons,
        foldl_setMutCancelBor_set_not_mem ts _ (.bot (.refMut 0 τ)) hu_not, setMutCancelBor, State.set_set_self, Ω₁_step]
    have hupd₂ : Ω₁_step.update (.abs B₀.absId idx) (.sym σ τ) = some Ω_next := by
      have h₁_abs : Ω₁_step.findAbs? B₀.absId = some B₀ := by
        simp only [State.findAbs?, Ω₁_step, foldl_setMutCancelBor_abs]; exact hB₀
      have hlt : idx < B₀.vals.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [State.update, h₁_abs, hlt, ↓reduceIte, Option.some.injEq, Ω₁_step, Ω_next]
      exact foldl_setMutCancelBor_updateAbsVals ts (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals'
    have heval_sym : EvalHoleOrVal Ω_cur ρ_cur (.id (.unnamed u)) (.sym σ τ)
        (some (lookupLoanVal T₁ (ℓ, eraseTySharp τ))) := by
      rw [← ht_sym (u, σ, ℓ, τ) (.head ts)]; exact EvalHoleOrVal.sym _ _ _ _ _
    obtain ⟨_, htr⟩ := heval_sym.toHoleOrValToExprHLLC
    have happly := ApplyReorgEndMutEnv.absSome (h_loan := .abs B₀.absId idx) (ℓ := ℓ) (τ := τ)
      rfl hcur_abs hnext_abs heval_sym htr
    let f_next := HLLC.Val.lam (tmpVar 0)
      ((mkReorgEndMutClosureBody B₀.absId B₀ B₀' ℓ τ (.val (lookupLoanVal T₁ (ℓ, eraseTySharp τ)))).substMany ρ_cur)
    let ρ_next := ρ_cur.set (backVar B₀.absId) f_next
    have hstep_mut : IsZeroOrOneEndMutBorrowEnv { Ω := Ω_cur, ρ := ρ_cur } { Ω := Ω_next, ρ := ρ_next } :=
      .inr ⟨Ω₁_step, Ω_next, .abs B₀.absId idx, .id (.unnamed u), ℓ, τ, .sym σ τ, ρ_next,
        by simp [EnvState.lookup, State.lookup, hcur_abs, hget], hbor_cur, rfl, rfl, rfl, hupd₁, hupd₂, happly,
        rfl, fun _ => by simp [Val.hasPlainTy],
        by simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt, Ω_cur, foldl_setMutCancelBor_abs]; exact huniq₀,
        eqUpToRegions_stateValTy_iff.mpr (.refl _), rfl⟩
    have hbmt_eq : B₀'.borrowsMutTyped = B₀.borrowsMutTyped :=
      List.flatMap_set_eq_of_eq Val.activeBorrowsMutTyped hget rfl
    have hbmt_tys_eq : B₀'.borrowMutTys = B₀.borrowMutTys := congrArg (List.map Prod.snd) hbmt_eq
    obtain ⟨hf_next, hnd_lmt', hev_next⟩ := mkReorgEndMutClosureBody_eval_lookupLoanVal (σ := σ)
      hget hnd_lmt (borrowMutTys_hasNoFn B₀) hno_tmp hlk_cur hf_cur
      (hT₁_ty (u, σ, ℓ, τ) (.head ts)) (valHasType_mkTupleVal hbvs₀) hev_cur
    have hperm' : B₀'.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ (rest ++ [.sym σ τ])) := by
      change (B₀.vals.set idx (.sym σ τ)).Perm _
      simpa only [List.append_eq, List.append_assoc] using hperm_set.trans (List.perm_append_singleton _ _).symm
    have hrem' : Ω_base'.removeAbs B₀'.absId = setMutCancelBot Ω_rem_cur (u, σ, ℓ, τ) := by
      change ((Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals').removeAbs B₀.absId = _
      rw [State.removeAbs_updateAbsVals_self, State.removeAbs_set, hrem]; rfl
    obtain ⟨Ω_fin, B_fin, ρ_mid, f_fin, hseq, hid, hbmt, hB_fin, huniq_fin, hrem_fin, hp_fin, hnt_mid, hlk_mid, hne_mid, hf_fin, hev_fin⟩ :=
      ih (ρ_cur := ρ_next) (f_cur := f_next) hnodup' hB₀'
        ((State.uniqueAbsAt_updateAbsVals (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals' B₀.absId).mpr huniq₀)
        hrem' hperm' hnd_lmt' (HLLCEnv.noTmpVars_set hno_tmp (backVar_ne_tmpVar _) _)
        (by simp [ρ_next, B₀']) (hbmt_tys_eq.symm ▸ hf_next) (hbmt_tys_eq.symm ▸ hbvs₀) hev_next
        (fun t' ht' => hT₁_ty t' (.tail _ ht'))
        (fun t' ht' => by simp [ρ_next, (symVar_ne_backVar t'.2.1 B₀.absId), ht_sym t' (.tail _ ht')])
    exact ⟨Ω_fin, B_fin, ρ_mid, f_fin, .step hstep_mut hseq, hid, hbmt.trans hbmt_eq, hB_fin, huniq_fin,
      hrem_fin, by simpa only [List.append_assoc, List.singleton_append, List.map_cons] using hp_fin, hnt_mid, hlk_mid,
      fun x hx => (hne_mid x hx).trans (by simp [ρ_next, hx]), hbmt_tys_eq ▸ hf_fin, hev_fin⟩

theorem Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false {v : Val}
    (h : ∀ ℓ, v.containsLoanMut ℓ = Bool.false) : v.activeLoansMutTyped = [] := by
  induction v with
  | loanMut ℓ _ => have := h ℓ; simp [Val.containsLoanMut] at this
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (fun ℓ => by simpa [Val.containsLoanMut] using h ℓ)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.activeLoansMutTyped,
      ih₀ (fun ℓ => ((Bool.or_eq_false_iff.mp (h ℓ)).1)),
      ih₁ (fun ℓ => ((Bool.or_eq_false_iff.mp (h ℓ)).2))]
  | _ => rfl

theorem ReleaseAbsValsHLLC.foldl_setMutCancelBot_snoc_sym {Ω_rem Ω_fin : State}
    {v₀ : List Val} {p₀ : List (Unnamed × SymId × Ty)} {sp₀ : List (Unnamed × Loan × Ty)}
    {ts : List (Unnamed × SymId × Loan × Ty)}
    (hnodup : (ts.map (·.1)).Nodup)
    (hfresh_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none)
    (hrel₀ : ReleaseAbsValsHLLC Ω_rem v₀ Ω_fin p₀ sp₀) :
    ReleaseAbsValsHLLC (ts.foldl setMutCancelBot Ω_rem)
      (v₀ ++ ts.map (fun t => .sym t.2.1 t.2.2.2)) (ts.foldl setMutCancelBot Ω_fin) p₀ sp₀ := by
  induction ts generalizing Ω_rem Ω_fin v₀ with
  | nil => simpa using hrel₀
  | cons t ts ih =>
    rcases t with ⟨u, σ, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hstep : ReleaseAbsValsHLLC (setMutCancelBot Ω_rem (u, σ, ℓ, τ)) (v₀ ++ [.sym σ τ])
        (setMutCancelBot Ω_fin (u, σ, ℓ, τ)) p₀ sp₀ :=
      (hrel₀.set_comm_of_target_none (hfresh_fin _ (.head ts)) (fun _ => rfl)).snoc_plain rfl
    have hfresh' : ∀ t' ∈ ts, (setMutCancelBot Ω_fin (u, σ, ℓ, τ)) (.unnamed t'.1) = Option.none := fun t' ht' => by
      have hne : Ident.unnamed t'.1 ≠ .unnamed u := fun e => by
        injection e with eu; dsimp only at hu_not
        exact hu_not (eu ▸ List.mem_map_of_mem (f := (·.1)) ht')
      rw [setMutCancelBot, State.set_ne Ω_fin _ hne]
      exact hfresh_fin t' (.tail _ ht')
    simpa only [List.foldl_cons, List.map_cons, List.append_assoc, List.singleton_append] using
      ih hnodup' hfresh' hstep

theorem stateRelMEnv_foldl_setMutCancelBot {Ω_fin : State}
    {ts : List (Unnamed × SymId × Loan × Ty)} (ρ : HLLCEnv)
    (hnodup : (ts.map (·.1)).Nodup)
    (hfresh_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ ρ_out,
      StateRelMEnv 0 { Ω := ts.foldl setMutCancelBot Ω_fin, ρ := ρ } { Ω := Ω_fin, ρ := ρ_out } ∧
      (∀ σ, ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
      (∀ b, ρ_out.lookup? (backVar b) = ρ.lookup? (backVar b)) := by
  induction ts generalizing Ω_fin with
  | nil => exact ⟨ρ, .refl _, fun _ => rfl, fun _ => rfl⟩
  | cons t ts ih =>
    rcases t with ⟨u, σ, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hfresh' : ∀ t' ∈ ts, (setMutCancelBot Ω_fin (u, σ, ℓ, τ)) (.unnamed t'.1) = Option.none := fun t' ht' => by
      have hne : Ident.unnamed t'.1 ≠ .unnamed u := fun e => by
        injection e with eu; dsimp only at hu_not
        exact hu_not (eu ▸ List.mem_map_of_mem (f := (·.1)) ht')
      rw [setMutCancelBot, State.set_ne Ω_fin _ hne]
      exact hfresh_fin t' (.tail _ ht')
    obtain ⟨ρ_mid, hrel₁, hsym₁, hback₁⟩ := ih hnodup' hfresh'
    have hbot := StateRelMEnv.of_set_bot (S := { Ω := setMutCancelBot Ω_fin (u, σ, ℓ, τ), ρ := ρ_mid })
      rfl (hfresh_fin _ (.head ts))
    exact ⟨ρ_mid.erase (anonVar u), hrel₁.trans₀ hbot,
      fun σ' => (by simp [(anonVar_ne_symVar u σ').symm] : (ρ_mid.erase (anonVar u)).lookup? (symVar σ') = _).trans (hsym₁ σ'),
      fun b => (by simp [(anonVar_ne_backVar u b).symm] : (ρ_mid.erase (anonVar u)).lookup? (backVar b) = _).trans (hback₁ b)⟩

theorem mergeAbs_reconcile_stateRelMEnv {bound : Nat} {Ω_rem Ω_mid_min Ω'_min : State}
    {v₀ vs_m : List Val} {p₀ p₁ : List (Unnamed × SymId × Ty)} {sp₀ sp₁ : List (Unnamed × Loan × Ty)}
    {A₀ A₁ A_m : RegionAbs} {ρ_base ρ₃_l ρ'_min : HLLCEnv} {bvs₀ bvs₁ : List HLLC.Val}
    (hmin₀ : ReleaseAbsValsMin bound Ω_mid_min v₀ Ω'_min p₀ sp₀)
    (hmin_all : ReleaseAbsValsMin bound Ω_rem vs_m Ω'_min (p₀ ++ p₁) (sp₀ ++ sp₁))
    (hwf_l : ({ Ω := Ω'_min, ρ := ρ₃_l } : EnvState).WF)
    (hwf_r : ({ Ω := Ω'_min, ρ := ρ'_min } : EnvState).WF)
    (hlen₀ : bvs₀.length = A₀.borrowsMutTyped.length)
    (hnd_m : (A_m.borrowsMutTyped.map Prod.fst).Nodup)
    (hnd_01 : ((A₀.borrowsMutTyped ++ A₁.borrowsMutTyped).map Prod.fst).Nodup)
    (hback : ∀ B ∈ Ω'_min.abs, ρ₃_l.lookup? (backVar B.absId) = ρ_base.lookup? (backVar B.absId) ∧
                               ρ'_min.lookup? (backVar B.absId) = ρ_base.lookup? (backVar B.absId))
    (hsym_r_not : ∀ σ, (∀ u τ, (u, σ, τ) ∉ p₀ ++ p₁) → ρ'_min.lookup? (symVar σ) = ρ_base.lookup? (symVar σ))
    (hsym_r_mem : ∀ u σ τ, (u, σ, τ) ∈ p₀ ++ p₁ →
      ∃ ℓ, Ω'_min (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∧
        (ℓ, eraseTySharp τ) ∈ A_m.borrowsMutTyped ∧
        ρ'_min.lookup? (symVar σ) = some (lookupLoanVal
          (A_m.borrowsMutTyped.zip (A_m.borrowsMutTyped.map (lookupLoanVal (A₀.borrowsMutTyped.zip bvs₀ ++ A₁.borrowsMutTyped.zip bvs₁))))
          (ℓ, eraseTySharp τ)))
    (hsym_l_p₀ : ∀ u σ τ, (u, σ, τ) ∈ p₀ →
      ∃ ℓ, Ω'_min (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∧
        (ℓ, eraseTySharp τ) ∈ A₀.borrowsMutTyped ∧
        ρ₃_l.lookup? (symVar σ) = some (lookupLoanVal (A₀.borrowsMutTyped.zip bvs₀) (ℓ, eraseTySharp τ)))
    (hsym_l_p₁ : ∀ u σ τ, (u, σ, τ) ∈ p₁ →
      ∃ ℓ, Ω_mid_min (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∧
        (ℓ, eraseTySharp τ) ∈ A₁.borrowsMutTyped ∧
        ρ₃_l.lookup? (symVar σ) = some (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁) (ℓ, eraseTySharp τ)))
    (hsym_l_rem : ∀ σ, Ω_rem.containsSym σ → ρ₃_l.lookup? (symVar σ) = ρ_base.lookup? (symVar σ)) :
    StateRelMEnv 0 { Ω := Ω'_min, ρ := ρ₃_l } { Ω := Ω'_min, ρ := ρ'_min } := by
  refine StateRelMEnv.of_wf_sym_abs rfl hwf_l hwf_r (fun σ hnot => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)
  · rcases hmin_all.to_releaseAbsValsHLLC.containsSym_inv (Classical.not_not.mp hnot) with hc_rem | ⟨u, τ, hm⟩
    · have hnp : ∀ u τ, (u, σ, τ) ∉ p₀ ++ p₁ := fun u τ h =>
        (hmin_all.to_releaseAbsValsHLLC.freshSym_of_mem_pairs h) hc_rem
      exact (hsym_l_rem σ hc_rem).trans (hsym_r_not σ hnp).symm
    · obtain ⟨ℓ_r, hget_r, hmem_m, hlk_r⟩ := hsym_r_mem u σ τ hm
      rw [lookupLoanVal_zip_map _ hnd_m hmem_m] at hlk_r
      have hfst₀ : (A₀.borrowsMutTyped.zip bvs₀).map Prod.fst = A₀.borrowsMutTyped :=
        List.map_fst_zip (Nat.le_of_eq hlen₀.symm)
      rcases List.mem_append.mp hm with hm₀ | hm₁
      · obtain ⟨ℓ_l, hget_l, hmem_0, hlk_l⟩ := hsym_l_p₀ u σ τ hm₀
        rw [hget_r] at hget_l; injection hget_l with hEq; cases hEq
        rw [lookupLoanVal_append_of_mem (hfst₀.symm ▸ hmem_0)] at hlk_r
        exact hlk_l.trans hlk_r.symm
      · obtain ⟨ℓ_l, hget_mid, hmem_1, hlk_l⟩ := hsym_l_p₁ u σ τ hm₁
        have hget_l := hmin₀.to_releaseAbsValsHLLC.apply_of_some hget_mid
        rw [hget_r] at hget_l; injection hget_l with hEq; cases hEq
        have hnot₀ : ℓ_r ∉ (A₀.borrowsMutTyped.zip bvs₀).map (fun qw => qw.1.1) := by
          have hmap_eq : (A₀.borrowsMutTyped.zip bvs₀).map (fun qw => qw.1.1) = A₀.borrowsMutTyped.map Prod.fst :=
            (List.map_map).symm.trans (congrArg (List.map Prod.fst) hfst₀)
          rw [hmap_eq]; intro hm_0
          rw [List.map_append, List.nodup_append] at hnd_01
          exact hnd_01.2.2 ℓ_r hm_0 ℓ_r (List.mem_map_of_mem hmem_1) rfl
        rw [lookupLoanVal_append_of_not_mem hnot₀] at hlk_r
        exact hlk_l.trans hlk_r.symm
  · dsimp only at hf₀ hf₁
    rw [(hback B hB).1] at hf₀; rw [(hback B hB).2] at hf₁
    rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

theorem ReleaseAbsValsHLLC.exists_borrowMut_of_mem_pairs {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {u : Unnamed} {σ : SymId} {τ : Ty}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hm : (u, σ, τ) ∈ pairs) :
    ∃ ℓ, Ω' (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) := by
  induction hrel with
  | nil _ => nomatch hm
  | plain _ _ ih | sharedBorrow _ _ ih => exact ih hm
  | @mutBorrow _ _ ℓ₀ _ _ _ _ _ _ _ _ _ hrest _ _ _ ih =>
    rcases List.mem_cons.mp hm with hEq | htl
    · rcases hEq with ⟨rfl, rfl, rfl⟩; exact ⟨ℓ₀, hrest.apply_of_set⟩
    · exact ih htl

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.mergeAbs` (with `MergeAbsSameTy`)
    when `A_step.absId = A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_same_ty {S_l : EnvState} {Ω'_r : State}
    {A₀ A₁ A_m A_step : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF [])
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsSameTy A₀ A₁ A_m)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : A_step.absId = A_m.absId)
    (hA : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsValsHLLC
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.absId (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ) pairs shrPairs ρ'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_l.stepTo Ω'_r ρ'_r) := by
  let Ω_rem := (S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId
  let S_r : EnvState := S_l.stepTo (Ω_rem.pushAbs A_m) (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ)
  have hS_r_wf : S_r.WF :=
    (StateRelEnv.mergeAbs hA₀ hA₁ hne (.mk hmerge.to_mergeAbs) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l.wf
  have hA_step_eq : A_step = A_m := by
    rw [hEq_m, State.findAbs?_pushAbs_self hfreshAbs] at hA; exact Option.some.inj hA.symm
  subst hA_step_eq
  have huniqA : (Ω_rem.pushAbs A_step).UniqueAbsAt A_step.absId := by
    have h0 : Ω_rem.abs.countP (fun B => B.absId == A_step.absId) = 0 :=
      List.countP_eq_zero.mpr (fun B hB hbeq => hfreshAbs ⟨B, hB, eq_of_beq hbeq⟩)
    simp [State.UniqueAbsAt, State.pushAbs, List.countP_append, h0]
  let bound := max (S_l.Ω.removeAbs A₁.absId).maxSym Ω_rem.maxSym
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin_push, happly_min_push, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r_wf hA huniqA hrel_vals happly bound
  have hrem_eq : (Ω_rem.pushAbs A_step).removeAbs A_step.absId = Ω_rem := State.removeAbs_pushAbs_self hfreshAbs
  dsimp only [S_r, EnvState.stepTo] at hmin_push happly_min_push hrel_min
  rw [hrem_eq] at hmin_push happly_min_push
  obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := hmerge.decompose
  have hscs : scs = [] := by
    cases scs with
    | nil => rfl
    | cons p _ =>
      obtain ⟨v, hv⟩ := hshr p (.head _)
      exact False.elim ((hm ▸ hmin_push.to_releaseAbsValsHLLC).not_loanShr_mem (List.mem_append_left v₁ hv))
  subst hscs
  obtain ⟨Ω_m0, p₀, p₁, sp₀, sp₁, hp_eq, hsp_eq, hmin₀_o, hmin₁_o⟩ :=
    ReleaseAbsValsMin.append_iff.mp (hm ▸ hmin_push)
  subst hp_eq; subst hsp_eq
  obtain ⟨Ω_mid_min, hmin₁, hmin₀⟩ := hmin₀_o.comm_append hmin₁_o
  let Ω_mid_l : State := { Ω_mid_min with abs := (S_l.Ω.removeAbs A₁.absId).abs }
  have hmin₁_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A₁.absId) v₁ Ω_mid_l p₁ sp₁ :=
    hmin₁.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  obtain ⟨ts, hrel₁_mcs, hmap_ts, hnodup_ts, hfresh_ts⟩ :=
    hmin₁_l.to_releaseAbsValsHLLC.append_mutCancels Ω'_min mcs
  have hp₁' : A₁.vals.Perm (v₁ ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2))) := by simpa using hp₁
  obtain ⟨p_A₁, sp_A₁, hp_A₁, _, hrel_A₁⟩ := ReleaseAbsValsHLLC.of_perm hp₁' hrel₁_mcs
  obtain ⟨ρ₁_l, happly_A₁⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l.wf hA₁ hrel_A₁
  have hreorg_A₁ : ReorgEnv .llbcPlus S_l (S_l.stepTo (ts.foldl setMutCancelBor Ω_mid_l) ρ₁_l) :=
    .endAbstraction (Or.inl rfl) hA₁ hrel_A₁ happly_A₁ huniq₁
  have hS₁_wf := hreorg_A₁.preserves_wf hS_l.wf
  have hAm_noLoans : A_step.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (hmin_push.to_releaseAbsValsHLLC.containsLoanMut_false hw))
  have hA₁_noLoans : A₁.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (hrel_A₁.containsLoanMut_false hw))
  obtain ⟨f₀, hlk₀, hf₀⟩ := hS_l.abs_wt A₀ (State.mem_abs_of_findAbs? hA₀).1
  obtain ⟨f₁, hlk₁, hf₁⟩ := hS_l.abs_wt A₁ (State.mem_abs_of_findAbs? hA₁).1
  obtain ⟨f_m, bvs₁, bvs₀, hlk_m, hbvs₁, hbvs₀, hp₁_ev, hp₀_ev, hfm_ev⟩ :=
    applyMergeAbsHLLC_eval_unit hAm_noLoans hA₁_noLoans hS_l.wf.no_tmp hlk₀ hlk₁ hf₀ hf₁
  obtain ⟨hback_A₁, hsym_A₁_not, hsym_A₁_mem⟩ := happly_A₁.eval_lookup_sym_back hlk₁ hp₁_ev
  obtain ⟨hback_r, hsym_r_not, hsym_r_mem⟩ := happly_min_push.eval_lookup_sym_back hlk_m hfm_ev
  have hA₀_mem := (State.mem_abs_of_findAbs? hA₀).1
  have hA₁_mem := (State.mem_abs_of_findAbs? hA₁).1
  have hB₀_mid : Ω_mid_l.findAbs? A₀.absId = some A₀ := by
    change (S_l.Ω.removeAbs A₁.absId).findAbs? A₀.absId = some A₀; rwa [State.findAbs?_removeAbs_ne S_l.Ω hne]
  have huniq₀_mid : Ω_mid_l.UniqueAbsAt A₀.absId := by
    have h := hS₁_wf.wf_Ω.allUniqueAbs.uniqueAbsAt A₀.absId
    simpa [EnvState.stepTo, State.UniqueAbsAt, foldl_setMutCancelBor_abs] using h
  have hlen₀ : bvs₀.length = A₀.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hbvs₀.length_eq
  have hlen₁ : bvs₁.length = A₁.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hbvs₁.length_eq
  have hrem_mid : Ω_mid_l.removeAbs A₀.absId = Ω_mid_min := State.ext (fun _ => rfl) (by
    change ((S_l.Ω.removeAbs A₁.absId).removeAbs A₀.absId).abs = _
    rw [State.removeAbs_comm]; exact hmin₁.to_releaseAbsValsHLLC.abs_eq.symm)
  have hp₀_ts : A₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ v₀) := by
    have h1 : mcs.map (fun p => Val.loanMut p.1 p.2) = ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) := by
      rw [← hmap_ts, List.map_map]; rfl
    exact (h1 ▸ hp₀).trans List.perm_append_comm
  have ht_sym : ∀ t ∈ ts, ρ₁_l.lookup? (symVar t.2.1) =
      some (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁) (t.2.2.1, eraseTySharp t.2.2.2)) := fun ⟨u, σ, ℓ, τ⟩ ht => by
    have hm_pA₁ : (u, σ, τ) ∈ p_A₁ := hp_A₁.mem_iff.mpr
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Unnamed × SymId × Loan × Ty => (t.1, t.2.1, t.2.2.2)) ht))
    obtain ⟨ℓ', hget', _, hlk'⟩ := hsym_A₁_mem hrel_A₁ (hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₁_mem) hlen₁ hm_pA₁
    have hget := foldl_setMutCancelBor_apply_mem_nodup Ω_mid_l hnodup_ts ht
    rw [hget] at hget'; injection hget' with hEq; cases hEq; exact hlk'
  obtain ⟨Ω_base_fin, A₀_fin, ρ_mid, f₀_fin, hseq_mut, hid_fin, hbmt_fin, hB_fin, huniq_fin, hrem_fin,
      hp_fin, _, hlk_mid, hne_mid, _, hev₀_fin⟩ :=
    endMutCancelBors_loop (ρ_cur := ρ₁_l) (f_cur := f₀) hnodup_ts hB₀_mid huniq₀_mid hrem_mid hp₀_ts
      (hS_l.wf.wf_Ω.nodup_loansMutTyped hA₀_mem) hS₁_wf.no_tmp
      ((hback_A₁ A₀.absId).trans (by simp [mt backVar_inj.mp hne, hlk₀])) hf₀ hbvs₀ hp₀_ev
      (fun _ _ => lookupLoanVal_hasType hbvs₁ _) ht_sym
  have hrel₀_bot := hmin₀.to_releaseAbsValsHLLC.foldl_setMutCancelBot_snoc_sym hnodup_ts (fun t ht => (hfresh_ts t ht).2)
  obtain ⟨p_A₀, sp_A₀, hp_A₀, _, hrel_A₀_bot⟩ := ReleaseAbsValsHLLC.of_perm hp_fin hrel₀_bot
  have hrel_A₀ : ReleaseAbsValsHLLC (Ω_base_fin.removeAbs A₀_fin.absId) A₀_fin.vals
      (ts.foldl setMutCancelBot Ω'_min) p_A₀ sp_A₀ := by rwa [hid_fin, hrem_fin]
  have hS_mid_wf := hseq_mut.toReorgEnv.preserves_wf hS₁_wf
  have hB_fin' : Ω_base_fin.findAbs? A₀_fin.absId = some A₀_fin := hid_fin ▸ hB_fin
  have huniq_fin' : Ω_base_fin.UniqueAbsAt A₀_fin.absId := hid_fin ▸ huniq_fin
  obtain ⟨ρ₂_l, happly_A₀⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_mid_wf hB_fin' hrel_A₀
  have hreorg_A₀ : ReorgEnv .llbcPlus { Ω := Ω_base_fin, ρ := ρ_mid } { Ω := ts.foldl setMutCancelBot Ω'_min, ρ := ρ₂_l } :=
    .endAbstraction (Or.inl rfl) hB_fin' hrel_A₀ happly_A₀ huniq_fin'
  have hA₀_fin_noLoans : A₀_fin.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (hrel_A₀.containsLoanMut_false hw))
  have hev₀_unit : EvalPureHLLC (.app (.val f₀_fin) (.val (.lit .unit))) (some (mkTupleVal bvs₀)) := by
    simpa [hA₀_fin_noLoans, mkTupleVal] using hev₀_fin
  obtain ⟨hback_A₀, hsym_A₀_not, hsym_A₀_mem⟩ := happly_A₀.eval_lookup_sym_back (hid_fin ▸ hlk_mid) hev₀_unit
  obtain ⟨ρ₃_l, hrel_bots, hsym_bots, hback_bots⟩ :=
    stateRelMEnv_foldl_setMutCancelBot ρ₂_l hnodup_ts (fun t ht => (hfresh_ts t ht).2)
  have hS₂_wf := hreorg_A₀.preserves_wf hS_mid_wf
  have hS₃_wf := hrel_bots.preserves_wf hS₂_wf
  have hS'_min_wf := (ReorgEnv.endAbstraction (m := .llbcPlus) (S := S_r) (Or.inl rfl) hA
    (by dsimp [S_r, EnvState.stepTo]; rw [hrem_eq]; exact hmin_push.to_releaseAbsValsHLLC)
    (by dsimp [S_r, EnvState.stepTo]; rwa [hrem_eq]) huniqA).preserves_wf hS_r_wf
  have heq_min : StateRelMEnv 0 { Ω := Ω'_min, ρ := ρ₃_l } { Ω := Ω'_min, ρ := ρ'_min } := by
    refine mergeAbs_reconcile_stateRelMEnv (ρ_base := S_l.ρ) (bvs₁ := bvs₁) hmin₀ (hm ▸ hmin_push) hS₃_wf hS'_min_wf hlen₀
      (hS_r_wf.wf_Ω.nodup_borrowsMutTyped (State.mem_abs_of_findAbs? hA).1)
      (hS_l.wf.wf_Ω.nodup_borrowsMutTyped_append hA₀_mem hA₁_mem hne) ?_ ?_ ?_ ?_ ?_ ?_
    · intro B hB
      have hB_rem : B ∈ Ω_rem.abs := hmin_push.to_releaseAbsValsHLLC.abs_eq ▸ hB
      have hne₀ : B.absId ≠ A₀.absId := fun e => by
        have h1 : B ∈ (S_l.Ω.removeAbs A₀.absId).abs := (List.mem_filter.mp hB_rem).1
        simp [State.removeAbs, e] at h1
      have hne₁ : B.absId ≠ A₁.absId := fun e => by simp [Ω_rem, State.removeAbs, e] at hB_rem
      have hne_m : B.absId ≠ A_step.absId := fun e => hfreshAbs ⟨B, hB_rem, e⟩
      refine ⟨?_, ?_⟩
      · rw [hback_bots, hback_A₀]
        simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp (hid_fin ▸ hne₀), ↓reduceIte]
        rw [hne_mid _ (mt backVar_inj.mp hne₀), hback_A₁]
        simp [mt backVar_inj.mp hne₁]
      · rw [hback_r]
        simp [applyMergeAbsHLLC, mt backVar_inj.mp hne_m, mt backVar_inj.mp hne₀, mt backVar_inj.mp hne₁]
    · intro σ hnot
      rw [hsym_r_not σ hnot]; simp [applyMergeAbsHLLC, symVar_ne_backVar]
    · intro u σ τ hm_all
      exact hsym_r_mem hmin_push.to_releaseAbsValsHLLC
        (hS_r_wf.wf_Ω.nodup_borrowsMutTyped (State.mem_abs_of_findAbs? hA).1) (by simp [RegionAbs.borrowsMutTyped]) hm_all
    · intro u σ τ hm₀
      have hm_pA₀ := hp_A₀.mem_iff.mpr hm₀
      obtain ⟨ℓ, hget_bot, hmem_fin, hlk₂⟩ := hsym_A₀_mem hrel_A₀
        (by change (A₀_fin.borrowsMutTyped.map Prod.fst).Nodup; rw [hbmt_fin]; exact hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₀_mem)
        (by change bvs₀.length = A₀_fin.borrowsMutTyped.length; rw [hbmt_fin]; exact hlen₀) hm_pA₀
      have hu_not_ts : u ∉ ts.map (·.1) := fun hmem => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨ℓ', hg'⟩ := hmin₀.to_releaseAbsValsHLLC.exists_borrowMut_of_mem_pairs hm₀
        rw [(hfresh_ts t ht).2] at hg'; cases hg'
      rw [foldl_setMutCancelBot_apply_not_mem ts _ hu_not_ts] at hget_bot
      exact ⟨ℓ, hget_bot, hbmt_fin ▸ (hmem_fin : _ ∈ A₀_fin.borrowsMutTyped),
        (hsym_bots σ).trans (by change _ = some (lookupLoanVal (A₀_fin.borrowsMutTyped.zip bvs₀) _) at hlk₂; rwa [hbmt_fin] at hlk₂)⟩
    · intro u σ τ hm₁
      have hm_pA₁ := hp_A₁.mem_iff.mpr (List.mem_append_left _ hm₁)
      obtain ⟨ℓ, hget_bor, hmem₁, hlk₁_sym⟩ := hsym_A₁_mem hrel_A₁
        (hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₁_mem) hlen₁ hm_pA₁
      have hu_not_ts : u ∉ ts.map (·.1) := fun hmem => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨ℓ', hg'⟩ := hmin₁_l.to_releaseAbsValsHLLC.exists_borrowMut_of_mem_pairs hm₁
        rw [(hfresh_ts t ht).1] at hg'; cases hg'
      rw [foldl_setMutCancelBor_apply_not_mem ts _ hu_not_ts] at hget_bor
      have hnp₀ : ∀ u' τ', (u', σ, τ') ∉ p_A₀ := fun u' τ' h => by
        have hm₀ := hp_A₀.mem_iff.mp h
        obtain ⟨ℓ', hg'⟩ := hmin₁_l.to_releaseAbsValsHLLC.exists_borrowMut_of_mem_pairs hm₁
        exact (hmin₀.to_releaseAbsValsHLLC.freshSym_of_mem_pairs hm₀)
          (Or.inl ⟨.unnamed u, _, hg', by simp [Val.containsSym]⟩)
      exact ⟨ℓ, hget_bor, hmem₁, (hsym_bots σ).trans ((hsym_A₀_not σ hnp₀).trans ((hne_mid _ (symVar_ne_backVar σ _)).trans hlk₁_sym))⟩
    · intro σ hc_rem
      have hnp₀ : ∀ u' τ', (u', σ, τ') ∉ p_A₀ := fun u' τ' h =>
        (hmin_push.to_releaseAbsValsHLLC.freshSym_of_mem_pairs (List.mem_append_left p₁ (hp_A₀.mem_iff.mp h))) hc_rem
      have hnp₁ : ∀ u' τ', (u', σ, τ') ∉ p_A₁ := fun u' τ' h => by
        rcases List.mem_append.mp (hp_A₁.mem_iff.mp h) with hm₁ | hm_ts
        · exact (hmin_push.to_releaseAbsValsHLLC.freshSym_of_mem_pairs (List.mem_append_right p₀ hm₁)) hc_rem
        · exact (hrel₁_mcs.freshSym_of_mem_pairs (List.mem_append_right _ hm_ts))
            (by rcases hc_rem with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
                · exact Or.inl ⟨id, z, hg, hc⟩
                · change B ∈ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs at hB
                  rw [State.removeAbs_comm] at hB
                  exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
      rw [hsym_bots, hsym_A₀_not σ hnp₀, hne_mid _ (symVar_ne_backVar σ _), hsym_A₁_not σ hnp₁]
  exact ⟨_, .seq hreorg_A₁ (.seq hseq_mut.toReorgEnv hreorg_A₀), ((hrel_bots.trans₀ heq_min).trans₀ hrel_min).to_stateRelEnv⟩

/-! ## `Val.stripLoansShr`, `IsEndAbsWithLoans`, and `CanEndAbsWithLoans` -/

/-- Recursively strip all `loan^s` wrappers throughout a value `v`. -/
def Val.stripLoansShr : Val → Val
  | .loanShr _ v => v.stripLoansShr
  | .pair v₀ v₁ => .pair v₀.stripLoansShr v₁.stripLoansShr
  | .left v τ => .left v.stripLoansShr τ
  | .right v τ => .right v.stripLoansShr τ
  | .borrowMut ℓ v => .borrowMut ℓ v.stripLoansShr
  | v => v

@[simp]
theorem Val.stripLoansShr_containsLoanShr (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoanShr]

@[simp]
theorem Val.stripLoansShr_allLoansShr (v : Val) :
    v.stripLoansShr.allLoansShr = [] := by
  induction v <;> simp_all [Val.stripLoansShr, Val.allLoansShr]

@[simp]
theorem Val.stripLoansShr_containsBorrowShrRes (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsBorrowShrRes]

@[simp]
theorem Val.stripLoansShr_containsLoanMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoanMut]

@[simp]
theorem Val.stripLoansShr_containsBorrowMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsBorrowMut]

@[simp]
theorem Val.stripLoansShr_containsSym (v : Val) (σ : SymId) :
    v.stripLoansShr.containsSym σ = v.containsSym σ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsSym]

@[simp]
theorem Val.stripLoansShr_sizeof (v : Val) :
    v.stripLoansShr.sizeof = v.sizeof := by
  induction v <;> simp_all [Val.stripLoansShr, Val.sizeof]

@[simp]
theorem Val.stripLoansShr_ty (v : Val) :
    v.stripLoansShr.ty = v.ty := by
  induction v <;> simp_all [Val.stripLoansShr, Val.ty]

@[simp]
theorem Val.stripLoansShr_hasNoBorrows (v : Val) :
    v.stripLoansShr.hasNoBorrows = v.hasNoBorrows := by
  induction v <;> simp_all [Val.stripLoansShr, Val.hasNoBorrows]

@[simp]
theorem Val.stripLoansShr_isEnvVal (v : Val) :
    v.stripLoansShr.isEnvVal = v.isEnvVal := by
  induction v <;> simp_all [Val.stripLoansShr, Val.isEnvVal]

theorem Val.containsLoan_eq_or_stripLoansShr (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = (v.containsLoanShr ℓ || v.stripLoansShr.containsLoan ℓ) := by
  induction v <;> simp_all [Val.stripLoansShr, Val.containsLoan, Val.containsLoanShr] <;> grind

theorem Val.stripLoansShr_eq_self_of_allLoansShr_nil {v : Val}
    (h : v.allLoansShr = []) : v.stripLoansShr = v := by
  induction v <;> simp_all [Val.stripLoansShr, Val.allLoansShr]

@[simp]
theorem Val.stripLoansShr_activeLoansMutTyped (v : Val) :
    v.stripLoansShr.activeLoansMutTyped = v.activeLoansMutTyped := by
  induction v <;> simp_all [Val.stripLoansShr, Val.activeLoansMutTyped]

@[simp]
theorem Val.stripLoansShr_activeBorrowsMutTyped (v : Val) :
    v.stripLoansShr.activeBorrowsMutTyped = v.activeBorrowsMutTyped := by
  induction v <;> simp_all [Val.stripLoansShr, Val.activeBorrowsMutTyped]

/-- Zero or more `ReorgEnv.endSharedLoan` steps inside abstraction `a`, followed by
    `ReorgEnv.endAbstraction` on `a`. -/
inductive IsEndAbsWithLoans (a : AbsId) : EnvState → EnvState → Prop where
  | endAbs {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
      (hA : S.findAbs? a = some A)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs a) A.vals Ω' pairs shrPairs)
      (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ pairs shrPairs ρ')
      (huniq : S.UniqueAbsAt a) :
      IsEndAbsWithLoans a S (S.stepTo Ω' ρ')
  | endLoan {S S' : EnvState} {Ω₁ : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hroot : h.root.absId? = some a)
      (hlook : S.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ)
      (hupd : S.Ω.update h v = some Ω₁)
      (hfresh : Ω₁.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S.Ω)
      (hrest : IsEndAbsWithLoans a (S.stepTo Ω₁ S.ρ) S') :
      IsEndAbsWithLoans a S S'

theorem IsEndAbsWithLoans.toReorg {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') : ReorgEnv .llbcPlus S S' := by
  induction h with
  | @endAbs _ _ A _ _ _ hA hrel happly huniq =>
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    exact .endAbstraction (Or.inl rfl) (hId ▸ hA) (hId ▸ hrel) (hId ▸ happly) (hId ▸ huniq)
  | endLoan _ hlook hnoBor hupd hfresh huniq _ ih =>
    exact .seq (.endSharedLoan hlook hnoBor hupd (fun _ => hfresh) huniq) ih

/-- Closed-form characterization of `IsEndAbsWithLoans a S S'`. -/
inductive CanEndAbsWithLoans (a : AbsId) : EnvState → EnvState → Prop where
  | mk {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
      (hA : S.findAbs? a = some A)
      (huniq : S.UniqueAbsAt a)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω' pairs shrPairs)
      (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ pairs shrPairs ρ')
      (hnodup : (A.vals.flatMap Val.allLoansShr).Nodup)
      (hfresh : ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (S.Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
      CanEndAbsWithLoans a S (S.stepTo Ω' ρ')

theorem Val.update_loanShr_invariants {w u w' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w.lookup vh = some (.loanShr ℓ u))
    (hupd : w.update vh u = some w') :
    w'.stripLoansShr = w.stripLoansShr ∧
    w.allLoansShr.Perm (ℓ :: w'.allLoansShr) := by
  induction w generalizing vh w' with
  | lit l =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | left v τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | right v τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | borrowMut ℓ₀ v ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨by simp [Val.stripLoansShr, hs], hp⟩
  | loanShr ℓ₀ v ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook
      rcases hlook with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact ⟨rfl, List.Perm.refl _⟩
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      rw [Val.update_prepend] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨v', hv', rfl⟩
      obtain ⟨hs, hp⟩ := ih hlook hv'
      exact ⟨hs, (List.Perm.cons ℓ₀ hp).trans (List.Perm.swap ℓ ℓ₀ _)⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
      · rw [Val.update_prepend] at hupd
        rcases Option.map_eq_some_iff.mp hupd with ⟨v₀', hv₀', rfl⟩
        obtain ⟨hs, hp⟩ := ih₀ hlook hv₀'
        exact ⟨by simp [Val.stripLoansShr, hs], hp.append_right _⟩
      · rw [Val.update_prepend] at hupd
        rcases Option.map_eq_some_iff.mp hupd with ⟨v₁', hv₁', rfl⟩
        obtain ⟨hs, hp⟩ := ih₁ hlook hv₁'
        refine ⟨by simp [Val.stripLoansShr, hs], ?_⟩
        exact (List.Perm.append_left v₀.allLoansShr hp).trans List.perm_middle

theorem Val.exists_lookup_loanShr_of_allLoansShr_ne_nil {w : Val}
    (hne : w.allLoansShr ≠ []) :
    ∃ vh ℓ u w', w.lookup vh = some (.loanShr ℓ u) ∧ w.update vh u = some w' := by
  induction w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.allLoansShr] at hne
  | loanShr ℓ u _ =>
    exact ⟨.here, ℓ, u, u, rfl, rfl⟩
  | left v τ ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .left vh, ℓ, u, .left v' τ,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | right v τ ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .right vh, ℓ, u, .right v' τ,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | borrowMut ℓ₀ v ih =>
    obtain ⟨vh, ℓ, u, v', hl, hu⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .borrowMut vh, ℓ, u, .borrowMut ℓ₀ v',
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    by_cases h₀ : v₀.allLoansShr = []
    · have h₁ : v₁.allLoansShr ≠ [] := by simpa [Val.allLoansShr, h₀] using hne
      obtain ⟨vh, ℓ, u, v₁', hl, hu⟩ := ih₁ h₁
      exact ⟨Hole.ValHole.prepend .snd vh, ℓ, u, .pair v₀ v₁',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu]⟩
    · obtain ⟨vh, ℓ, u, v₀', hl, hu⟩ := ih₀ h₀
      exact ⟨Hole.ValHole.prepend .fst vh, ℓ, u, .pair v₀' v₁,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu]⟩

theorem List.map_set_eq_of_eq {α β : Type _} (f : α → β) {l : List α} {idx : Nat} {w w' : α}
    (hget : l[idx]? = some w) (heq : f w' = f w) :
    (l.set idx w').map f = l.map f := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [heq]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih hget]

theorem List.flatMap_set_perm {α β : Type _} (f : α → List β) {l : List α} {idx : Nat}
    {w w' : α} {x : β}
    (hget : l[idx]? = some w) (hp : (f w).Perm (x :: f w')) :
    (l.flatMap f).Perm (x :: (l.set idx w').flatMap f) := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simpa [List.flatMap_cons] using hp.append_right (tl.flatMap f)
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simpa [List.flatMap_cons] using
        (List.Perm.append_left (f hd) (ih hget)).trans List.perm_middle

theorem IsEndAbsWithLoans.to_canEndAbsWithLoans {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') : CanEndAbsWithLoans a S S' := by
  induction h with
  | @endAbs S₀ Ω' A _ _ _ hA hrel happly huniq =>
    have hall_nil : A.vals.flatMap Val.allLoansShr = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro w hw
      cases hls : w.allLoansShr with
      | nil => rfl
      | cons ℓ _ =>
        obtain ⟨vh, _, u, _, hlook_vh, _⟩ :=
          Val.exists_lookup_loanShr_of_allLoansShr_ne_nil (w := w) (by simp [hls])
        exact False.elim (hrel.not_lookup_loanShr hw hlook_vh)
    have hmap_eq : A.vals.map Val.stripLoansShr = A.vals := by
      have hall := List.flatMap_eq_nil_iff.mp hall_nil
      clear hA hrel hall_nil
      revert hall
      induction A.vals with
      | nil => intro _; rfl
      | cons hd tl ih_l =>
        intro hall
        simp [Val.stripLoansShr_eq_self_of_allLoansShr_nil (hall hd (.head tl)),
          ih_l (fun z hz => hall z (.tail hd hz))]
    exact ⟨hA, huniq, hmap_eq.symm ▸ hrel, happly, by simp [hall_nil], by simp [hall_nil]⟩
  | @endLoan S₀ S' Ω₁ h_s ℓ v hroot hlook hnoBor hupd hfresh _ _ ih =>
    rcases ih with ⟨hA₁, huniq₁, hrel₁, happly₁, hnodup₁, hfresh₁⟩
    dsimp only [EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA₁ huniq₁ hrel₁ happly₁ hfresh₁
    change S₀.Ω.lookup h_s = _ at hlook
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
    cases hr : h_s.root with
    | id i => rw [hr] at hroot; simp [HoleRoot.absId?] at hroot
    | abs absId₀ idx =>
      rw [hr] at hroot h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at hroot
      rw [hroot] at h_eq
      simp only [Hole.ofRoot] at h_eq
      rw [h_eq] at hlook hupd
      cases hlook₀ : S₀.Ω.lookup (.abs a idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
      | some w =>
        rw [State.lookup_append hlook₀] at hlook
        obtain ⟨w', hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
        simp only [State.lookup] at hlook₀
        simp only [State.update] at hupd₀
        cases hA₀ : S₀.Ω.findAbs? a with
        | none => simp [hA₀] at hlook₀
        | some A₀ =>
          simp only [hA₀] at hlook₀ hupd₀
          have hlt : idx < A₀.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have hId₀ : A₀.absId = a :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA₀)
          have hfind' : (S₀.Ω.updateAbsVals a (A₀.vals.set idx w')).findAbs? a =
              some { A₀ with vals := A₀.vals.set idx w' } := by
            simpa [hId₀] using State.findAbs?_updateAbsVals_self hA₀ (A₀.vals.set idx w')
          rw [hfind'] at hA₁; injection hA₁ with hA₁_eq; subst hA₁_eq
          obtain ⟨hstrip_eq, hperm_w⟩ := Val.update_loanShr_invariants hlook hw_upd
          have hmap_eq := List.map_set_eq_of_eq Val.stripLoansShr hlook₀ hstrip_eq
          have hrem_eq := State.removeAbs_updateAbsVals_self S₀.Ω a (A₀.vals.set idx w')
          rw [hrem_eq, hmap_eq] at hrel₁
          rw [hrem_eq] at happly₁
          have huniq₀ : S₀.UniqueAbsAt a :=
            (State.uniqueAbsAt_updateAbsVals S₀.Ω a _ a).mp huniq₁
          have hperm_all := List.flatMap_set_perm Val.allLoansShr hlook₀ hperm_w
          have ⟨hA₁_mem, _⟩ := State.mem_abs_of_findAbs? hfind'
          have hℓ_not_in₁ : ℓ ∉ (A₀.vals.set idx w').flatMap Val.allLoansShr := by
            intro hmem
            obtain ⟨z, hz, hzl⟩ := List.mem_flatMap.mp hmem
            have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hzl)
            rw [State.FreshLoan.containsLoan_false_of_mem_abs' hfresh hA₁_mem hz] at hcon
            cases hcon
          have hnodup₀ : (A₀.vals.flatMap Val.allLoansShr).Nodup :=
            hperm_all.nodup_iff.mpr (List.nodup_cons.mpr ⟨hℓ_not_in₁, hnodup₁⟩)
          refine ⟨hA₀, huniq₀, hrel₁, happly₁, hnodup₀, ?_⟩
          intro ℓ' hℓ'
          rcases List.mem_cons.mp (hperm_all.subset hℓ') with rfl | hℓ''
          · refine ⟨by rw [← hrem_eq]; exact hfresh.of_removeAbs a, ?_⟩
            rw [← hmap_eq]
            intro z hz
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
            have hcon_y := State.FreshLoan.containsLoan_false_of_mem_abs' hfresh hA₁_mem hy
            rw [Val.containsLoan_eq_or_stripLoansShr] at hcon_y
            exact (Bool.or_eq_false_iff.mp hcon_y).2
          · obtain ⟨hf_rem, hf_strip⟩ := hfresh₁ ℓ' hℓ''
            rw [hrem_eq] at hf_rem; rw [hmap_eq] at hf_strip
            exact ⟨hf_rem, hf_strip⟩

theorem CanEndAbsWithLoans.to_isEndAbsWithLoans_aux (n : Nat) :
    ∀ {a : AbsId} {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv},
      (A.vals.flatMap Val.allLoansShr).length = n →
      S.findAbs? a = some A →
      S.UniqueAbsAt a →
      ReleaseAbsValsHLLC (S.Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω' pairs shrPairs →
      ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ pairs shrPairs ρ' →
      (A.vals.flatMap Val.allLoansShr).Nodup →
      (∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (S.Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) →
      IsEndAbsWithLoans a S (S.stepTo Ω' ρ') := by
  induction n with
  | zero =>
    intro a S Ω' A _ _ _ hlen hA huniq hrel happly _ _
    have hall_nil : A.vals.flatMap Val.allLoansShr = [] := List.eq_nil_of_length_eq_zero hlen
    have hall := List.flatMap_eq_nil_iff.mp hall_nil
    have hmap_eq : A.vals.map Val.stripLoansShr = A.vals := by
      clear hA hrel hall_nil hlen
      revert hall
      induction A.vals with
      | nil => intro _; rfl
      | cons hd tl ih_l =>
        intro hall
        simp [Val.stripLoansShr_eq_self_of_allLoansShr_nil (hall hd (.head tl)),
          ih_l (fun z hz => hall z (.tail hd hz))]
    rw [hmap_eq] at hrel
    exact .endAbs hA hrel happly huniq
  | succ n ih =>
    intro a S Ω' A _ _ _ hlen hA huniq hrel happly hnodup hfresh
    have hne_all : A.vals.flatMap Val.allLoansShr ≠ [] := by intro e; simp [e] at hlen
    have hex_w : ∃ w ∈ A.vals, w.allLoansShr ≠ [] := by
      apply Classical.byContradiction
      intro hno
      apply hne_all
      rw [List.flatMap_eq_nil_iff]
      intro w hw
      exact Classical.byContradiction fun hne => hno ⟨w, hw, hne⟩
    obtain ⟨w, hw_mem, hw_ne⟩ := hex_w
    obtain ⟨pre, suf, hvals_eq⟩ := List.append_of_mem hw_mem
    let idx := pre.length
    have hget : A.vals[idx]? = some w := by simp [hvals_eq, idx]
    obtain ⟨vh, ℓ, u, w', hlook_vh, hupd_vh⟩ :=
      Val.exists_lookup_loanShr_of_allLoansShr_ne_nil hw_ne
    obtain ⟨hstrip_eq, hperm_w⟩ := Val.update_loanShr_invariants hlook_vh hupd_vh
    have hperm_all := List.flatMap_set_perm Val.allLoansShr hget hperm_w
    have hℓ_mem : ℓ ∈ A.vals.flatMap Val.allLoansShr := hperm_all.mem_iff.mpr (.head _)
    obtain ⟨hf_rem_ℓ, hf_strip_ℓ⟩ := hfresh ℓ hℓ_mem
    obtain ⟨hℓ_not_rest, hnodup'⟩ := List.nodup_cons.mp (hperm_all.nodup_iff.mp hnodup)
    let h_s := (Hole.abs a idx).append vh
    have hroot : h_s.root.absId? = some a := by simp [h_s, Hole.root_append, Hole.root, HoleRoot.absId?]
    have hlook₀ : S.Ω.lookup (.abs a idx) = some w := by simp [State.lookup, EnvState.findAbs?] at hA ⊢; simp [hA, hget]
    have hlook : S.lookup h_s = some (.loanShr ℓ u) := by
      change S.Ω.lookup h_s = _
      rw [State.lookup_append hlook₀]; exact hlook_vh
    let vals' := A.vals.set idx w'
    let Ω₁ := S.Ω.updateAbsVals a vals'
    have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hget).1
    have hupd₀ : S.Ω.update (.abs a idx) w' = some Ω₁ := by
      simp [State.update, EnvState.findAbs?] at hA ⊢; simp [hA, hlt, Ω₁, vals']
    have hupd : S.Ω.update h_s u = some Ω₁ := by
      rw [State.update_append hlook₀ vh hupd_vh]; exact hupd₀
    have hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, Val.containsLoan_of_containsBorrowShrRes hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq hA _ hB heq
          subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rw [← Val.stripLoansShr_containsBorrowShrRes] at hzc
          have hcon := Val.containsLoan_of_containsBorrowShrRes hzc
          rw [hf_strip_ℓ z.stripLoansShr (List.mem_map_of_mem hz)] at hcon; cases hcon
        · exact hf_rem_ℓ (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩,
            by obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
               exact List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsBorrowShrRes hzc⟩⟩)
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hA₁ : Ω₁.findAbs? a = some { A with vals := vals' } := by
      simpa [hId] using State.findAbs?_updateAbsVals_self hA vals'
    have huniq₁ : Ω₁.UniqueAbsAt a :=
      (State.uniqueAbsAt_updateAbsVals S.Ω a vals' a).mpr huniq
    have hrem₁ : Ω₁.removeAbs a = S.Ω.removeAbs a :=
      State.removeAbs_updateAbsVals_self S.Ω a vals'
    have hmap_eq : vals'.map Val.stripLoansShr = A.vals.map Val.stripLoansShr :=
      List.map_set_eq_of_eq Val.stripLoansShr hget hstrip_eq
    have hfresh₁_ℓ : Ω₁.FreshLoan ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq₁ hA₁ B hB heq
          subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rw [Val.containsLoan_eq_or_stripLoansShr] at hzc
          rcases (Bool.or_eq_true _ _).mp hzc with hls | hst
          · exact hℓ_not_rest (List.mem_flatMap.mpr ⟨z, hz, Val.mem_allLoansShr_iff.mpr hls⟩)
          · have hst' := hf_strip_ℓ z.stripLoansShr (hmap_eq ▸ List.mem_map_of_mem hz)
            rw [hst'] at hst; cases hst
        · exact hf_rem_ℓ (Or.inr ⟨B, by rw [← hrem₁]; exact List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩)
    have hlen' : (vals'.flatMap Val.allLoansShr).length = n := by
      have hp_len : (A.vals.flatMap Val.allLoansShr).length =
          (ℓ :: vals'.flatMap Val.allLoansShr).length := hperm_all.length_eq
      simp only [List.length_cons, hlen] at hp_len
      omega
    have huniq_s : h_s.UniqueAbsIn S.Ω := by
      simp [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, hroot]; exact huniq
    refine .endLoan hroot hlook hnoBor hupd hfresh₁_ℓ huniq_s
      (ih (S := S.stepTo Ω₁ S.ρ) hlen' hA₁ huniq₁ (by dsimp [EnvState.stepTo]; rwa [hrem₁, hmap_eq])
        (by dsimp [EnvState.stepTo]; rwa [hrem₁]) hnodup' ?_)
    intro ℓ' hℓ'
    have hmem₀ : ℓ' ∈ A.vals.flatMap Val.allLoansShr := hperm_all.mem_iff.mpr (.tail _ hℓ')
    obtain ⟨hf_r, hf_s⟩ := hfresh ℓ' hmem₀
    exact ⟨by dsimp [EnvState.stepTo]; exact hrem₁.symm ▸ hf_r, hmap_eq.symm ▸ hf_s⟩

theorem CanEndAbsWithLoans.to_isEndAbsWithLoans {a : AbsId} {S S' : EnvState}
    (h : CanEndAbsWithLoans a S S') : IsEndAbsWithLoans a S S' := by
  rcases h with ⟨hA, huniq, hrel, happly, hnodup, hfresh⟩
  exact CanEndAbsWithLoans.to_isEndAbsWithLoans_aux _ rfl hA huniq hrel happly hnodup hfresh

end LeanDev.LLBCSharp
