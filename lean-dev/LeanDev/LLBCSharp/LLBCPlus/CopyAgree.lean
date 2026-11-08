import LeanDev.LLBCSharp.LLBCPlus.MatchBranch

/-!
# Runtime-environment bookkeeping for `copy_preserves_holds`

Setting a fresh program variable `x` to a copied value `v` modifies the HLLC environment at
`progVar x` and at the (fresh) symbolic variables of `v`.  `CopyAgree x v ρ_ref ρ_base ρ` says
that `ρ` agrees with the reference environment `ρ_ref` on those variables and with `ρ_base`
everywhere else.  This file provides the transport lemmas showing that every environment update
performed by a `StateRelEnv` constructor commutes with such a modification.
-/

namespace LeanDev.LLBCSharp

/-- The HLLC variables overridden when setting fresh `x` to the copy value `v`. -/
def CopyMod (x : Var) (v : Val) (z : Var) : Prop :=
  z = progVar x ∨ ∃ σ, v.containsSym σ = Bool.true ∧ z = symVar σ

/-- `ρ` agrees with `ρ_ref` on `CopyMod x v` and with `ρ_base` elsewhere. -/
def CopyAgree (x : Var) (v : Val) (ρ_ref ρ_base ρ : HLLCEnv) : Prop :=
  (∀ z, CopyMod x v z → ρ.lookup? z = ρ_ref.lookup? z) ∧
  (∀ z, ¬ CopyMod x v z → ρ.lookup? z = ρ_base.lookup? z)

namespace CopyMod

theorem not_backVar (x : Var) (v : Val) (a : AbsId) : ¬ CopyMod x v (backVar a) := by
  rintro (h | ⟨σ, _, h⟩)
  · exact progVar_ne_backVar x a h.symm
  · exact symVar_ne_backVar σ a h.symm

theorem not_anonVar (x : Var) (v : Val) (u : Unnamed) : ¬ CopyMod x v (anonVar u) := by
  rintro (h | ⟨σ, _, h⟩)
  · exact progVar_ne_anonVar x u h.symm
  · exact anonVar_ne_symVar u σ h

theorem not_tmpVar (x : Var) (v : Val) (i : Nat) : ¬ CopyMod x v (tmpVar i) := by
  rintro (h | ⟨σ, _, h⟩)
  · exact progVar_ne_tmpVar x i h.symm
  · exact symVar_ne_tmpVar σ i h.symm

theorem not_progVar_of_ne {x y : Var} (v : Val) (hne : y ≠ x) : ¬ CopyMod x v (progVar y) := by
  rintro (h | ⟨σ, _, h⟩)
  · exact hne (progVar_inj.mp h)
  · exact progVar_ne_symVar y σ h

theorem not_symVar_of_not_contains {x : Var} {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.false) : ¬ CopyMod x v (symVar σ) := by
  rintro (h' | ⟨σ', hσ', h'⟩)
  · exact progVar_ne_symVar x σ h'.symm
  · rw [symVar_inj.mp h'] at h; rw [h] at hσ'; cases hσ'

theorem not_identToHLLC_of_ne {x : Var} (v : Val) {id : Ident} (hne : id ≠ .var x) :
    ¬ CopyMod x v (identToHLLC id) := by
  cases id with
  | var y => exact not_progVar_of_ne v (fun e => hne (by rw [e]))
  | unnamed u => exact not_anonVar x v u

end CopyMod

namespace CopyAgree

variable {x : Var} {v : Val} {ρ_ref ρ_base ρ : HLLCEnv}

theorem lookup?_ne (h : CopyAgree x v ρ_ref ρ_base ρ) {z : Var} (hz : ¬ CopyMod x v z) :
    ρ.lookup? z = ρ_base.lookup? z := h.2 z hz

theorem lookup?_mod (h : CopyAgree x v ρ_ref ρ_base ρ) {z : Var} (hz : CopyMod x v z) :
    ρ.lookup? z = ρ_ref.lookup? z := h.1 z hz

theorem set_ne (h : CopyAgree x v ρ_ref ρ_base ρ) {z : Var} (hz : ¬ CopyMod x v z) (w : HLLC.Val) :
    CopyAgree x v ρ_ref (ρ_base.set z w) (ρ.set z w) := by
  refine ⟨fun z' hz' => ?_, fun z' hz' => ?_⟩
  · have hne : z' ≠ z := fun e => hz (e ▸ hz')
    rw [HLLCEnv.lookup?_set]
    simp only [hne, ↓reduceIte]
    exact h.1 z' hz'
  · rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]
    by_cases he : z' = z
    · simp [he]
    · simp only [he, ↓reduceIte]; exact h.2 z' hz'

theorem setOpt_ne (h : CopyAgree x v ρ_ref ρ_base ρ) {z : Var} (hz : ¬ CopyMod x v z)
    (w? : Option HLLC.Val) :
    CopyAgree x v ρ_ref (ρ_base.setOpt z w?) (ρ.setOpt z w?) := by
  cases w? with
  | none => exact h
  | some w => exact h.set_ne hz w

theorem erase_ne (h : CopyAgree x v ρ_ref ρ_base ρ) {z : Var} (hz : ¬ CopyMod x v z) :
    CopyAgree x v ρ_ref (ρ_base.erase z) (ρ.erase z) := by
  refine ⟨fun z' hz' => ?_, fun z' hz' => ?_⟩
  · have hne : z' ≠ z := fun e => hz (e ▸ hz')
    rw [HLLCEnv.lookup?_erase]
    simp only [hne, ↓reduceIte]
    exact h.1 z' hz'
  · rw [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    by_cases he : z' = z
    · simp [he]
    · simp only [he, ↓reduceIte]; exact h.2 z' hz'

theorem substMany_eq (h : CopyAgree x v ρ_ref ρ_base ρ) {e : HLLC.Expr}
    (he : ∀ z, CopyMod x v z → e.hasVar z = Bool.false) :
    e.substMany ρ = e.substMany ρ_base :=
  e.substMany_congr fun z hz => h.lookup?_ne fun hmod => by rw [he z hmod] at hz; cases hz

/-- Agreement on all symbolic variables that are not fresh in `Ω` (the modified symbolic
variables are all fresh in `Ω`). -/
theorem lookup?_symVar_of_not_fresh (h : CopyAgree x v ρ_ref ρ_base ρ) {Ω : State}
    (hfresh : ∀ σ, v.containsSym σ = Bool.true → Ω.FreshSym σ) {σ : SymId}
    (hσ : ¬ Ω.FreshSym σ) :
    ρ.lookup? (symVar σ) = ρ_base.lookup? (symVar σ) :=
  h.lookup?_ne (CopyMod.not_symVar_of_not_contains (by
    cases hc : v.containsSym σ
    · rfl
    · exact absurd (hfresh σ hc) hσ))

end CopyAgree

/-! ### Transport of evaluation judgments -/

/-- Context for setting the fresh variable `x` to the copy value `v` in `Ω`. -/
structure CopyCtx (x : Var) (v : Val) (Ω : State) : Prop where
  huniq : Ω.UniqueLoanShr
  hx : Ω (.var x) = none
  hnoLoan : ∀ ℓ, v.containsLoanShr ℓ = Bool.false
  hfresh : ∀ σ, v.containsSym σ = Bool.true → Ω.FreshSym σ

namespace CopyCtx

variable {x : Var} {v : Val} {Ω : State}

theorem findSharedLoanVal?_set (hc : CopyCtx x v Ω) (ℓ : Loan) :
    (Ω.set (.var x) v).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  State.findSharedLoanVal?_eq_of_set_no_loanShr (hc.huniq ℓ)
    (fun w hw => by rw [hc.hx] at hw; cases hw) (hc.hnoLoan ℓ)

theorem lookup_set {h : Hole} (hroot : h.root ≠ .id (.var x)) :
    (Ω.set (.var x) v).lookup h = Ω.lookup h :=
  State.lookup_set_ne_root Ω v hroot

theorem evalVal (hc : CopyCtx x v Ω) {ρ_ref ρ_base ρ : HLLCEnv}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) {w : Val} {hw? : Option HLLC.Val}
    (hev : EvalVal Ω ρ_base w hw?) (hw_in : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ) :
    EvalVal (Ω.set (.var x) v) ρ w hw? :=
  hev.congr_find_and_sym hc.findSharedLoanVal?_set
    (fun σ hσ => hag.lookup?_symVar_of_not_fresh hc.hfresh (hw_in σ hσ))
    (fun _ _ _ hf hσ => hag.lookup?_symVar_of_not_fresh hc.hfresh
      (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hσ)))

theorem evalValWithPrev (hc : CopyCtx x v Ω) {ρ_ref ρ_base ρ : HLLCEnv}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) {w : Val} {prev? hw? : Option HLLC.Val}
    (hev : EvalValWithPrev Ω ρ_base w prev? hw?)
    (hw_in : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ) :
    EvalValWithPrev (Ω.set (.var x) v) ρ w prev? hw? :=
  hev.congr_find_and_sym hc.findSharedLoanVal?_set
    (fun σ hσ => hag.lookup?_symVar_of_not_fresh hc.hfresh (hw_in σ hσ))
    (fun _ _ _ hf hσ => hag.lookup?_symVar_of_not_fresh hc.hfresh
      (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hσ)))

private theorem evalValDefault_congr {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val}
    {hw? : Option HLLC.Val} (h : EvalValDefault Ω₁ ρ₁ w hw?)
    (hf : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hs : ∀ σ, w.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hshr : ∀ ℓ w' σ, Ω₁.findSharedLoanVal? ℓ = some w' → w'.containsSym σ = Bool.true →
      ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValDefault Ω₂ ρ₂ w hw? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ (by simp [Val.containsSym])]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ hσ => hs σ (by simp [Val.containsSym, hσ]))
      (ih₁ fun σ hσ => hs σ (by simp [Val.containsSym, hσ]))
  | left τ _ ih => exact .left τ (ih fun σ hσ => hs σ (by simpa [Val.containsSym] using hσ))
  | right τ _ ih => exact .right τ (ih fun σ hσ => hs σ (by simpa [Val.containsSym] using hσ))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun σ hσ => hs σ (by simpa [Val.containsSym] using hσ))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun σ hσ => hs σ (by simpa [Val.containsSym] using hσ))
  | borrowShr τ hfind _ ih => exact .borrowShr τ ((hf _).trans hfind) (ih fun σ hσ => hshr _ _ σ hfind hσ)
  | borrowRes τ hfind _ ih => exact .borrowRes τ ((hf _).trans hfind) (ih fun σ hσ => hshr _ _ σ hfind hσ)
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem evalValDefault (hc : CopyCtx x v Ω) {ρ_ref ρ_base ρ : HLLCEnv}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) {w : Val} {hw? : Option HLLC.Val}
    (hev : EvalValDefault Ω ρ_base w hw?)
    (hw_no : ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.false) :
    EvalValDefault (Ω.set (.var x) v) ρ w hw? :=
  evalValDefault_congr hev hc.findSharedLoanVal?_set
    (fun σ hσ => hag.lookup?_ne (CopyMod.not_symVar_of_not_contains (hw_no σ hσ)))
    (fun _ _ _ hf hσ => hag.lookup?_symVar_of_not_fresh hc.hfresh
      (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hσ)))

theorem evalHolePrev?_eq {ρ_ref ρ_base ρ : HLLCEnv} (hag : CopyAgree x v ρ_ref ρ_base ρ) :
    ∀ {h : Hole}, h.root ≠ .id (.var x) → evalHolePrev? ρ h = evalHolePrev? ρ_base h
  | .id id₀, hr =>
    hag.lookup?_ne (CopyMod.not_identToHLLC_of_ne v (fun e => hr (by simp [Hole.root, e])))
  | .abs _ _, _ => rfl
  | .step h' δ, hr => by
    have ih := evalHolePrev?_eq hag (h := h') (by simpa [Hole.root] using hr)
    cases δ <;> simp [evalHolePrev?, ih]

theorem holeToExprStateHLLC_set {h : Hole} (hroot : h.root ≠ .id (.var x)) :
    holeToExprStateHLLC (Ω.set (.var x) v) h = holeToExprStateHLLC Ω h := by
  simp [holeToExprStateHLLC, State.lookup_set_ne_root Ω v hroot]

theorem evalHoleOrVal (hc : CopyCtx x v Ω) {ρ_ref ρ_base ρ : HLLCEnv}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) {h : Hole} {w : Val} {hw? : Option HLLC.Val}
    (hroot : h.root ≠ .id (.var x))
    (hev : EvalHoleOrVal Ω ρ_base h w hw?)
    (hw_in : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ) :
    EvalHoleOrVal (Ω.set (.var x) v) ρ h w hw? := by
  cases hev with
  | someHole hs hevp =>
    refine .someHole ((holeToExprStateHLLC_set hroot).trans hs) ?_
    rw [evalHolePrev?_eq hag hroot]
    exact hc.evalValWithPrev hag hevp hw_in
  | noneHole hn hevd =>
    refine .noneHole ((holeToExprStateHLLC_set hroot).trans hn) (hc.evalValDefault hag hevd fun σ hσ => ?_)
    cases hvc : v.containsSym σ
    · rfl
    · exact absurd (hc.hfresh σ hvc) (hw_in σ hσ)

end CopyCtx

/-! ### Expression `hasVar` helpers for `ToAbsEnv`, `MergeAbsEnv`, `applyAbsPermHLLC` -/

private theorem lookupLoanVarExpr_hasVar_false {z : Var}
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

private theorem mkTupleExpr_hasVar_false {z : Var} :
    ∀ (es : List HLLC.Expr), (∀ e ∈ es, e.hasVar z = Bool.false) → (mkTupleExpr es).hasVar z = Bool.false
  | [], _ => rfl
  | [e], h => h e (.head _)
  | e :: e' :: es, h => by
    simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _),
      mkTupleExpr_hasVar_false (e' :: es) fun a ha => h a (.tail _ ha)]

private theorem letTuple_hasVar_false {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [_], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | _ :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

private theorem zip_tmpVars_ne {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  exact hi ▸ (hz_tmp (f i)).symm

private theorem projectExpr_hasVar_false {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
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
  have hfst : (HLLC.Expr.fst e).hasVar z = Bool.false := he
  have hsnd : (HLLC.Expr.snd e).hasVar z = Bool.false := he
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
    | val v => cases v <;> first | rfl | exact hfst
    | pair _ _ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.1
    | _ => exact hfst
  · cases e with
    | val v => cases v <;> first | rfl | exact hsnd
    | pair _ _ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact hsnd ▸ he.2
    | _ => exact hsnd

private theorem mergeAbsBody_hasVar_false (A₀ A₁ A : RegionAbs) {z : Var}
    (hz_tmp : ∀ idx, z ≠ tmpVar idx) (hz_back : ∀ a, z ≠ backVar a) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr inTable)))
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))))
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀ (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))))
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)) tmpScratch).hasVar z = Bool.false := by
  dsimp only
  have hin := zip_tmpVars_ne hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
  have hout₁ := zip_tmpVars_ne hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
  have hout₀ := zip_tmpVars_ne hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
  apply letTuple_hasVar_false hz_tmp
  · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
  · apply letTuple_hasVar_false hz_tmp
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false _ hin k
    · apply letTuple_hasVar_false hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he
          exact hk ▸ lookupLoanVarExpr_hasVar_false _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he
          exact hk ▸ lookupLoanVarExpr_hasVar_false _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k

/-! ### Transport of `RefreshHoleRootEnv`, `initFreshMutLoanRootEnv`, `bindValSymsOptEnv` -/

theorem Hole.ne_var_of_root_ne {x : Var} {h : Hole} {id₀ : Ident}
    (hr : h.root ≠ .id (.var x)) (hi : h.rootIdent? = some id₀) : id₀ ≠ .var x := by
  induction h with
  | id _ => cases hi; exact fun he => hr (by simp [Hole.root, he])
  | abs _ _ => cases hi
  | step _ _ ih => exact ih (by simpa [Hole.root] using hr) hi

theorem RefreshHoleRootEnv.copyAgree {x : Var} {v : Val} {Ω_upd : State}
    (hc : CopyCtx x v Ω_upd) {h : Hole} {ρ_ref ρ_base ρ'_base ρ : HLLCEnv}
    (hroot : h.root ≠ .id (.var x)) (hag : CopyAgree x v ρ_ref ρ_base ρ)
    (href : RefreshHoleRootEnv Ω_upd h ρ_base ρ'_base) :
    ∃ ρ', RefreshHoleRootEnv (Ω_upd.set (.var x) v) h ρ ρ' ∧ CopyAgree x v ρ_ref ρ'_base ρ' := by
  cases href with
  | noneRoot hr => exact ⟨ρ, .noneRoot hr, hag⟩
  | someRoot hr href_id =>
    have hne_id := Hole.ne_var_of_root_ne hroot hr
    have hnot_mod := CopyMod.not_identToHLLC_of_ne v hne_id
    cases href_id with
    | @active w hw? hlook hnb heval =>
      refine ⟨ρ.setOpt (identToHLLC _) hw?,
        .someRoot hr (.active ((State.set_ne _ _ hne_id).trans hlook) hnb ?_),
        hag.setOpt_ne hnot_mod hw?⟩
      rw [hag.lookup?_ne hnot_mod]
      exact hc.evalValWithPrev hag heval fun σ hσ hfr =>
        hfr (State.containsSym_of_lookup_any (h := .id _) hlook hσ)
    | inactive hinact =>
      refine ⟨ρ, .someRoot hr (.inactive ?_), hag⟩
      rcases hinact with hn | ⟨w, hl, hb⟩
      · exact .inl ((State.set_ne _ _ hne_id).trans hn)
      · exact .inr ⟨w, (State.set_ne _ _ hne_id).trans hl, hb⟩

theorem initFreshMutLoanRootEnv_copyAgree {h : Hole} (w : Val) (τ : Ty)
    {x : Var} {v : Val} {ρ_ref ρ_base ρ : HLLCEnv}
    (hroot : h.root ≠ .id (.var x)) (hag : CopyAgree x v ρ_ref ρ_base ρ) :
    CopyAgree x v ρ_ref (initFreshMutLoanRootEnv h w τ ρ_base) (initFreshMutLoanRootEnv h w τ ρ) := by
  cases h with
  | id id₀ =>
    have hne : id₀ ≠ .var x := fun e => hroot (by simp [Hole.root, e])
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot <;> first | exact hag | exact hag.set_ne (CopyMod.not_identToHLLC_of_ne v hne) _
  | abs _ _ | step _ _ => exact hag

theorem bindValSymsEnv_copyAgree {x : Var} {v : Val} (w : Val) (hw : HLLC.Val)
    {ρ_ref ρ_base ρ : HLLCEnv}
    (hno : ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.false)
    (hag : CopyAgree x v ρ_ref ρ_base ρ) :
    CopyAgree x v ρ_ref (bindValSymsEnv w hw ρ_base) (bindValSymsEnv w hw ρ) := by
  induction w generalizing hw ρ_base ρ with
  | sym σ _ =>
    exact hag.set_ne (CopyMod.not_symVar_of_not_contains (hno σ (by simp [Val.containsSym]))) hw
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ σ, v₀.containsSym σ = Bool.true → v.containsSym σ = Bool.false :=
      fun σ hσ => hno σ (by simp [Val.containsSym, hσ])
    have h₁ : ∀ σ, v₁.containsSym σ = Bool.true → v.containsSym σ = Bool.false :=
      fun σ hσ => hno σ (by simp [Val.containsSym, hσ])
    cases hw <;> exact ih₁ _ h₁ (ih₀ _ h₀ hag)
  | left u _ ih | right u _ ih =>
    cases hw <;> exact ih _ (fun σ hσ => hno σ (by simpa [Val.containsSym] using hσ)) hag
  | borrowMut _ u ih | loanShr _ u ih =>
    exact ih hw (fun σ hσ => hno σ (by simpa [Val.containsSym] using hσ)) hag
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact hag

theorem bindValSymsOptEnv_copyAgree {x : Var} {v : Val} (w : Val) (hw? : Option HLLC.Val)
    {ρ_ref ρ_base ρ : HLLCEnv}
    (hno : ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.false)
    (hag : CopyAgree x v ρ_ref ρ_base ρ) :
    CopyAgree x v ρ_ref (bindValSymsOptEnv w hw? ρ_base) (bindValSymsOptEnv w hw? ρ) :=
  bindValSymsEnv_copyAgree w (hw?.getD (defaultHLLCVal w.ty)) hno hag

/-! ### Transport of `ToAbsSourceExpr`, `ToAbsEnv`, `MergeAbsEnv`, `applyAbsPermHLLC` -/

private theorem CopyMod.ne_tmpVar {x : Var} {v : Val} {z : Var} (hz : CopyMod x v z) (idx : Nat) :
    z ≠ tmpVar idx := fun e => CopyMod.not_tmpVar x v idx (e ▸ hz)

private theorem CopyMod.ne_backVar {x : Var} {v : Val} {z : Var} (hz : CopyMod x v z) (a : AbsId) :
    z ≠ backVar a := fun e => CopyMod.not_backVar x v a (e ▸ hz)

theorem ToAbsSourceExpr.copyAgree {x : Var} {v : Val} {Ω : State} {ρ_ref ρ_base ρ : HLLCEnv}
    {u₀ : Unnamed} {w : Val} {e_src : HLLC.Expr}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) (hsrc : ToAbsSourceExpr Ω ρ_base u₀ w e_src) :
    ToAbsSourceExpr (Ω.set (.var x) v) ρ u₀ w e_src ∧
    (∀ z, CopyMod x v z → e_src.hasVar z = Bool.false) := by
  cases hsrc with
  | bound hl => exact ⟨.bound ((hag.lookup?_ne (CopyMod.not_anonVar x v u₀)).trans hl), fun _ _ => rfl⟩
  | unbound hb hl => exact ⟨.unbound hb ((hag.lookup?_ne (CopyMod.not_anonVar x v u₀)).trans hl), fun _ _ => rfl⟩

theorem ToAbsEnv.copyAgree {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ_ref ρ_base ρ_out₁ ρ : HLLCEnv} {idx : Nat} {x : Var} {v : Val}
    (he : ∀ z, CopyMod x v z → e_u.hasVar z = Bool.false)
    (hag : CopyAgree x v ρ_ref ρ_base ρ)
    (hto : ToAbsEnv e_u w As ρ_base idx ρ_out₁) :
    ∃ ρ_out₂, ToAbsEnv e_u w As ρ idx ρ_out₂ ∧ CopyAgree x v ρ_ref ρ_out₁ ρ_out₂ := by
  induction hto generalizing ρ with
  | empty hp => exact ⟨ρ, .empty hp, hag⟩
  | plain a r hp => exact ⟨_, .plain a r hp, hag.set_ne (CopyMod.not_backVar x v a) _⟩
  | sharedBorrow a r ℓ τ => exact ⟨_, .sharedBorrow a r ℓ τ, hag.set_ne (CopyMod.not_backVar x v a) _⟩
  | mutLoan a r ℓ τ => exact ⟨_, .mutLoan a r ℓ τ, hag.set_ne (CopyMod.not_backVar x v a) _⟩
  | sharedLoan a r ℓ v₀ =>
    refine ⟨_, .sharedLoan a r ℓ v₀, ?_⟩
    unfold applyToAbsSharedLoanEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (CopyMod.not_backVar x v a) _
  | mutBorrow a r hnb hin hnm hs ht =>
    refine ⟨_, .mutBorrow a r hnb hin hnm hs ht, ?_⟩
    unfold applyToAbsMutBorrowEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (CopyMod.not_backVar x v a) _
  | @sumLeft _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (fun z hz => (projectExpr_hasVar_false (CopyMod.ne_tmpVar hz) (he z hz) idx₀).1) hag
    exact ⟨ρ', .sumLeft h', ha'⟩
  | @sumRight _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (fun z hz => (projectExpr_hasVar_false (CopyMod.ne_tmpVar hz) (he z hz) idx₀).2.1) hag
    exact ⟨ρ', .sumRight h', ha'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_m, hl, hal⟩ := ihl (fun z hz => (projectExpr_hasVar_false (CopyMod.ne_tmpVar hz) (he z hz) 0).2.2.1) hag
    obtain ⟨ρ_o, hr, har⟩ := ihr (fun z hz => (projectExpr_hasVar_false (CopyMod.ne_tmpVar hz) (he z hz) 0).2.2.2) hal
    exact ⟨ρ_o, .pair hl hr hdisj, har⟩

theorem MergeAbsEnv.copyAgree {A₀ A₁ A : RegionAbs} {ρ_ref ρ_base ρ_out₁ ρ : HLLCEnv}
    {x : Var} {v : Val} (hag : CopyAgree x v ρ_ref ρ_base ρ)
    (hm : MergeAbsEnv A₀ A₁ A ρ_base ρ_out₁) :
    ∃ ρ_out₂, MergeAbsEnv A₀ A₁ A ρ ρ_out₂ ∧ CopyAgree x v ρ_ref ρ_out₁ ρ_out₂ := by
  cases hm with
  | mk hmg =>
    refine ⟨_, .mk hmg, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    rw [hag.substMany_eq fun z hz => mergeAbsBody_hasVar_false A₀ A₁ A (CopyMod.ne_tmpVar hz) (CopyMod.ne_backVar hz)]
    exact ((hag.erase_ne (CopyMod.not_backVar x v _)).erase_ne (CopyMod.not_backVar x v _)).set_ne
      (CopyMod.not_backVar x v _) _

theorem applyAbsPermHLLC_copyAgree (A : RegionAbs) (vals' : List Val)
    {x : Var} {v : Val} {ρ_ref ρ_base ρ : HLLCEnv}
    (hag : CopyAgree x v ρ_ref ρ_base ρ) :
    CopyAgree x v ρ_ref (applyAbsPermHLLC A vals' ρ_base) (applyAbsPermHLLC A vals' ρ) := by
  unfold applyAbsPermHLLC; dsimp only
  rw [hag.substMany_eq fun z hz => by
    have hin := zip_tmpVars_ne (CopyMod.ne_tmpVar hz) ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne (CopyMod.ne_tmpVar hz) A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false (CopyMod.ne_tmpVar hz)
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (CopyMod.ne_tmpVar hz 0).symm]
    · apply letTuple_hasVar_false (CopyMod.ne_tmpVar hz)
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (CopyMod.ne_backVar hz A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false _ hin k
      · exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; exact hk ▸ lookupLoanVarExpr_hasVar_false _ hout k]
  exact hag.set_ne (CopyMod.not_backVar x v A.absId) _

end LeanDev.LLBCSharp
