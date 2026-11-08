/-
  `EnvState`-level bookkeeping toolkit for lifting the shared / reserved borrow preservation
  proofs (`LLBCPlus/ReservedBorrow.lean`, `LLBCPlus/SharedBorrow/*`) from the old
  `StateRel` / `ValStateRel` to `StateRelEnv` / `ValStateRelEnv`.

  Contents:
  1. `AgreeExceptVar`: two HLLC environments agreeing everywhere except at one `progVar x`,
     and its preservation through every environment transformer used by `StateRelEnv`.
  2. Evaluation transport (`EvalHoleOrVal` / `EvalVal` congruence under state modifications that
     preserve lookups and shared-loan contents).
  3. Closing lemma `StateRelEnv.close_except_var`: a `StateRelEnv` step whose output environment
     agrees with the target except at `progVar x` can be re-targeted using `StateRelEnv.of_wf_sym_abs`.
  4. `EnvState.WF.set_fresh_mkBor`: well-formedness of binding a fresh program variable to a
     shared / reserved borrow.
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrow
import LeanDev.LLBCSharp.Reorg.Base

namespace LeanDev.LLBCSharp

/-! ## 1. `AgreeExceptVar` -/

/-- `ρ_mod` agrees with `ρ_orig.setOpt (progVar x) hv?` everywhere. -/
def AgreeExceptVar (x : Var) (hv? : Option HLLC.Val) (ρ_orig ρ_mod : HLLCEnv) : Prop :=
  ∀ z, ρ_mod.lookup? z = (ρ_orig.setOpt (progVar x) hv?).lookup? z

theorem AgreeExceptVar.refl (x : Var) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    AgreeExceptVar x hv? ρ (ρ.setOpt (progVar x) hv?) :=
  fun _ => rfl

theorem AgreeExceptVar.lookup?_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) {z : Var} (hz : z ≠ progVar x) :
    ρ₂.lookup? z = ρ₁.lookup? z :=
  (h z).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hz hv?)

theorem AgreeExceptVar.lookup?_symVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) (σ : SymId) :
    ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
  h.lookup?_ne (progVar_ne_symVar x σ).symm

theorem AgreeExceptVar.lookup?_backVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) (a : AbsId) :
    ρ₂.lookup? (backVar a) = ρ₁.lookup? (backVar a) :=
  h.lookup?_ne (progVar_ne_backVar x a).symm

theorem AgreeExceptVar.set_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w : HLLC.Val) :
    AgreeExceptVar x hv? (ρ₁.set k w) (ρ₂.set k w) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_set, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, hz]

theorem AgreeExceptVar.setOpt_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w? : Option HLLC.Val) :
    AgreeExceptVar x hv? (ρ₁.setOpt k w?) (ρ₂.setOpt k w?) := by
  cases w? with | none => exact h | some w => exact h.set_ne hk w

theorem AgreeExceptVar.erase_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) :
    AgreeExceptVar x hv? (ρ₁.erase k) (ρ₂.erase k) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_erase, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_erase, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hz]

theorem AgreeExceptVar.substMany_eq {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) {e : HLLC.Expr} (he : e.hasVar (progVar x) = Bool.false) :
    e.substMany ρ₂ = e.substMany ρ₁ :=
  e.substMany_congr fun z hz => h.lookup?_ne fun hzx => by rw [hzx, he] at hz; cases hz

/-- An environment agreeing with the target except at `progVar x` agrees with the target on all
symbolic variables and backward closures (the only data inspected by `StateRelEnv.of_wf_sym_abs`). -/
theorem AgreeExceptVar.lookup?_symVar_setOpt {x : Var} {hv? hv'? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) (σ : SymId) :
    ρ₂.lookup? (symVar σ) = (ρ₁.setOpt (progVar x) hv'?).lookup? (symVar σ) := by
  rw [h.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]

theorem AgreeExceptVar.lookup?_backVar_setOpt {x : Var} {hv? hv'? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) (a : AbsId) :
    ρ₂.lookup? (backVar a) = (ρ₁.setOpt (progVar x) hv'?).lookup? (backVar a) := by
  rw [h.lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm]

/-! ## 2. Evaluation Transport -/

theorem EvalVal.congr_find_sym' {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalVal Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.congr_find_sym' {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (h : EvalValWithPrev Ω₁ ρ₁ v prev? hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValWithPrev Ω₂ ρ₂ v prev? hv? := by
  induction h with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hs σ]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hfind hev => exact .borrowShr τ p (hf _ _ hfind) (hev.congr_find_sym' hf hs)
  | borrowRes τ p hfind hev => exact .borrowRes τ p (hf _ _ hfind) (hev.congr_find_sym' hf hs)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem EvalValDefault.congr_find_sym' {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalValDefault Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValDefault Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

/-- `holeToExprHLLC` is invariant under inserting a transparent `.loanShr` step. -/
theorem holeToExprHLLC_step_loanShr_append (h : Hole) (vh : ValHole) :
    holeToExprHLLC ((h.step .loanShr).append vh) = holeToExprHLLC (h.append vh) := by
  induction vh with
  | here => rfl
  | step vh' δ ih =>
    cases δ <;> simp [Hole.append, holeToExprHLLC, ih]

theorem evalHolePrev?_step_loanShr_append (ρ : HLLCEnv) (h : Hole) (vh : ValHole) :
    evalHolePrev? ρ ((h.step .loanShr).append vh) = evalHolePrev? ρ (h.append vh) := by
  induction vh with
  | here => rfl
  | step vh' δ ih =>
    cases δ <;> simp [Hole.append, evalHolePrev?, ih]

/-- `evalHolePrev?` only inspects the binding of the root identifier of the hole. -/
theorem evalHolePrev?_congr_root {ρ₁ ρ₂ : HLLCEnv} :
    ∀ {h : Hole}, (∀ id, h.root = .id id → ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id)) →
      evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h
  | .id id₀, hr => hr id₀ rfl
  | .abs _ _, _ => rfl
  | .step h' δ, hr => by
    have ih := evalHolePrev?_congr_root (h := h') (fun id hid => hr id (by simpa [Hole.root] using hid))
    cases δ <;> simp [evalHolePrev?, ih]

theorem evalHolePrev?_agreeExceptVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂) {h : Hole} (hroot : h.root ≠ .id (.var x)) :
    evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h :=
  evalHolePrev?_congr_root fun id hid => hag.lookup?_ne fun e =>
    hroot (by rw [hid, (identToHLLC_inj (id₁ := id) (id₂ := .var x)).mp e])

/-- General transport of `EvalHoleOrVal` across a change of state, hole, and environment that
preserves the looked-up value, the syntactic hole expression, the root binding, shared-loan contents,
and symbolic bindings. -/
theorem EvalHoleOrVal.transport {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {h₁ h₂ : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω₁ ρ₁ h₁ v hv?)
    (hlook : Ω₂.lookup h₂ = Ω₁.lookup h₁)
    (hhole : holeToExprHLLC h₂ = holeToExprHLLC h₁)
    (hprev : evalHolePrev? ρ₂ h₂ = evalHolePrev? ρ₁ h₁)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalHoleOrVal Ω₂ ρ₂ h₂ v hv? := by
  have he_eq : holeToExprStateHLLC Ω₂ h₂ = holeToExprStateHLLC Ω₁ h₁ := by
    unfold holeToExprStateHLLC; rw [hlook, hhole]
  cases hev with
  | someHole hs₁ hev₁ =>
    exact .someHole (he_eq.trans hs₁) (hprev ▸ hev₁.congr_find_sym' hf hs)
  | noneHole hn₁ hev₁ =>
    exact .noneHole (he_eq.trans hn₁) (hev₁.congr_find_sym' hf hs)

/-- Transport of `EvalHoleOrVal` to a state obtained by setting a fresh program variable `x`
(whose value is loan-free) and binding `progVar x` in the environment. -/
theorem EvalHoleOrVal.set_fresh_var {Ω : State} {ρ₁ ρ₂ : HLLCEnv} {h : Hole} {v w : Val}
    {hw? hv? : Option HLLC.Val} {x : Var}
    (hev : EvalHoleOrVal Ω ρ₁ h w hw?)
    (hroot : h.root ≠ .id (.var x))
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂)
    (hf : ∀ ℓ w', Ω.findSharedLoanVal? ℓ = some w' → (Ω.set (.var x) v).findSharedLoanVal? ℓ = some w') :
    EvalHoleOrVal (Ω.set (.var x) v) ρ₂ h w hw? :=
  hev.transport (State.lookup_set_ne_root Ω v hroot) rfl (evalHolePrev?_agreeExceptVar hag hroot)
    hf hag.lookup?_symVar

/-! ## 2b. `hasVar` helpers for synthesized closure bodies -/

theorem lookupLoanVarExpr_hasVar_false_bor {z : Var}
    (table : List ((Loan × HLLC.Ty) × Var)) (hnot : ∀ p ∈ table, p.2 ≠ z) (k : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table k).hasVar z = Bool.false := by
  unfold lookupLoanVarExpr lookupLoanExpr
  induction table with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hq : q.1 == k
    · simp [hq, HLLC.Expr.hasVar, beq_false_of_ne (hnot q (.head _))]
    · simp only [hq]
      exact ih fun p hp => hnot p (.tail _ hp)

theorem mkTupleExpr_hasVar_false_bor {z : Var} :
    ∀ (es : List HLLC.Expr), (∀ e ∈ es, e.hasVar z = Bool.false) → (mkTupleExpr es).hasVar z = Bool.false
  | [], _ => rfl
  | [e], h => h e (.head _)
  | e :: e' :: es, h => by
    simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _),
      mkTupleExpr_hasVar_false_bor (e' :: es) fun a ha => h a (.tail _ ha)]

theorem letTuple_hasVar_false_bor {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [y], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | y :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false_bor hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

theorem zip_tmpVars_ne_bor {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  have hm := List.of_mem_zip hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm.2
  rw [← hi]
  exact (hz_tmp (f i)).symm

theorem projectExpr_hasVar_false_bor {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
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
    | inl e' => exact he
    | _ => exact hml
  · cases e with
    | val v => cases v <;> first | rfl | exact hmr
    | inr e' => exact he
    | _ => exact hmr
  · cases e with
    | val v => cases v <;> first | rfl | exact hfst
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.1
    | _ => exact hfst
  · cases e with
    | val v => cases v <;> first | rfl | exact hsnd
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.2
    | _ => exact hsnd

theorem mergeAbsBody_hasVar_false_bor (A₀ A₁ A : RegionAbs) {z : Var}
    (hz_tmp : ∀ idx, z ≠ tmpVar idx) (hz_back : ∀ a, z ≠ backVar a) :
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
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)) tmpScratch).hasVar z = Bool.false := by
  dsimp only
  have hin := zip_tmpVars_ne_bor hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
  have hout₁ := zip_tmpVars_ne_bor hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
  have hout₀ := zip_tmpVars_ne_bor hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
  apply letTuple_hasVar_false_bor hz_tmp
  · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
  · apply letTuple_hasVar_false_bor hz_tmp
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false_bor _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
        exact lookupLoanVarExpr_hasVar_false_bor _ hin k
    · apply letTuple_hasVar_false_bor hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_bor _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_bor _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false_bor _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_bor _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k

/-! ## 2c. `AgreeExceptVar` through the environment transformers of `StateRelEnv` -/

theorem Hole.rootIdent?_ne_var_of_root_ne {x : Var} {h : Hole} {id₀ : Ident}
    (hr : h.root ≠ .id (.var x)) (hi : h.rootIdent? = some id₀) : id₀ ≠ .var x := by
  induction h with
  | id i => cases hi; exact fun he => hr (by simp [Hole.root, he])
  | abs _ _ => cases hi
  | step h' _ ih => exact ih (by simpa [Hole.root] using hr) hi

theorem RefreshHoleRootEnv.agreeExceptVar {Ω₁ Ω₂ : State} {h : Hole}
    {ρ₁ ρ'₁ ρ₂ : HLLCEnv} {x : Var} {hv? : Option HLLC.Val}
    (hroot : h.root ≠ .id (.var x))
    (hΩ : ∀ id, h.rootIdent? = some id → Ω₂ id = Ω₁ id)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂)
    (href : RefreshHoleRootEnv Ω₁ h ρ₁ ρ'₁) :
    ∃ ρ'₂, RefreshHoleRootEnv Ω₂ h ρ₂ ρ'₂ ∧ AgreeExceptVar x hv? ρ'₁ ρ'₂ := by
  cases href with
  | noneRoot hr => exact ⟨ρ₂, .noneRoot hr, hag⟩
  | someRoot hr href_id =>
    have hne_id := Hole.rootIdent?_ne_var_of_root_ne hroot hr
    have hne_hllc : identToHLLC _ ≠ progVar x :=
      fun e => hne_id ((identToHLLC_inj (id₁ := _) (id₂ := .var x)).mp e)
    have hΩ_id := hΩ _ hr
    cases href_id with
    | @active w hw? hlook hnb heval =>
      refine ⟨ρ₂.setOpt (identToHLLC _) hw?,
        .someRoot hr (.active (by rw [hΩ_id, hlook]) hnb ?_), hag.setOpt_ne hne_hllc hw?⟩
      rw [hag.lookup?_ne hne_hllc]
      exact heval.congr_find_sym' hf hag.lookup?_symVar
    | inactive hinact =>
      refine ⟨ρ₂, .someRoot hr (.inactive ?_), hag⟩
      rcases hinact with hn | ⟨w, hl, hb⟩
      · exact .inl (by rw [hΩ_id, hn])
      · exact .inr ⟨w, by rw [hΩ_id, hl], hb⟩

theorem initFreshMutLoanRootEnv_agreeExceptVar {h : Hole} (w : Val) (τ : Ty)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hroot : h.root ≠ .id (.var x)) (hag : AgreeExceptVar x hv? ρ₁ ρ₂) :
    AgreeExceptVar x hv? (initFreshMutLoanRootEnv h w τ ρ₁) (initFreshMutLoanRootEnv h w τ ρ₂) := by
  cases h with
  | id id₀ =>
    have hne : identToHLLC id₀ ≠ progVar x :=
      fun e => hroot (by have := (identToHLLC_inj (id₁ := id₀) (id₂ := .var x)).mp e; simp [Hole.root, this])
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot <;> first | exact hag | exact hag.set_ne hne _
  | abs _ _ | step _ _ => exact hag

theorem bindValSymsEnv_agreeExceptVar {x : Var} {hv? : Option HLLC.Val}
    (w : Val) (hw : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂) :
    AgreeExceptVar x hv? (bindValSymsEnv w hw ρ₁) (bindValSymsEnv w hw ρ₂) := by
  induction w generalizing hw ρ₁ ρ₂ with
  | sym σ _ => exact hag.set_ne (progVar_ne_symVar x σ).symm hw
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hw <;> exact ih₁ _ (ih₀ _ hag)
  | left v _ ih | right v _ ih =>
    cases hw <;> exact ih _ hag
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hw hag
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact hag

theorem bindValSymsOptEnv_agreeExceptVar {x : Var} {hv? : Option HLLC.Val}
    (w : Val) (hw? : Option HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂) :
    AgreeExceptVar x hv? (bindValSymsOptEnv w hw? ρ₁) (bindValSymsOptEnv w hw? ρ₂) :=
  bindValSymsEnv_agreeExceptVar w _ hag

theorem ToAbsEnv.agreeExceptVar {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ₁ ρ_out₁ ρ₂ : HLLCEnv} {idx : Nat} {x : Var} {hv? : Option HLLC.Val}
    (he : e_u.hasVar (progVar x) = Bool.false) (hag : AgreeExceptVar x hv? ρ₁ ρ₂)
    (hto : ToAbsEnv e_u w As ρ₁ idx ρ_out₁) :
    ∃ ρ_out₂, ToAbsEnv e_u w As ρ₂ idx ρ_out₂ ∧ AgreeExceptVar x hv? ρ_out₁ ρ_out₂ := by
  induction hto generalizing ρ₂ with
  | empty hp => exact ⟨ρ₂, .empty hp, hag⟩
  | plain a r hp => exact ⟨_, .plain a r hp, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedBorrow a r ℓ τ => exact ⟨_, .sharedBorrow a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | mutLoan a r ℓ τ => exact ⟨_, .mutLoan a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedLoan a r ℓ v₀ =>
    refine ⟨_, .sharedLoan a r ℓ v₀, ?_⟩
    unfold applyToAbsSharedLoanEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | mutBorrow a r hnb hin hnm hs ht =>
    refine ⟨_, .mutBorrow a r hnb hin hnm hs ht, ?_⟩
    unfold applyToAbsMutBorrowEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | @sumLeft _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_bor (progVar_ne_tmpVar x) he idx₀).1 hag
    exact ⟨ρ', .sumLeft h', ha'⟩
  | @sumRight _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_bor (progVar_ne_tmpVar x) he idx₀).2.1 hag
    exact ⟨ρ', .sumRight h', ha'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_m, hl, hal⟩ := ihl (projectExpr_hasVar_false_bor (progVar_ne_tmpVar x) he 0).2.2.1 hag
    obtain ⟨ρ_o, hr, har⟩ := ihr (projectExpr_hasVar_false_bor (progVar_ne_tmpVar x) he 0).2.2.2 hal
    exact ⟨ρ_o, .pair hl hr hdisj, har⟩

theorem MergeAbsEnv.agreeExceptVar {A₀ A₁ A : RegionAbs} {ρ₁ ρ_out₁ ρ₂ : HLLCEnv}
    {x : Var} {hv? : Option HLLC.Val} (hag : AgreeExceptVar x hv? ρ₁ ρ₂)
    (hm : MergeAbsEnv A₀ A₁ A ρ₁ ρ_out₁) :
    ∃ ρ_out₂, MergeAbsEnv A₀ A₁ A ρ₂ ρ_out₂ ∧ AgreeExceptVar x hv? ρ_out₁ ρ_out₂ := by
  cases hm with
  | mk hmg =>
    refine ⟨_, .mk hmg, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    rw [hag.substMany_eq (mergeAbsBody_hasVar_false_bor A₀ A₁ A (progVar_ne_tmpVar x) (progVar_ne_backVar x))]
    exact ((hag.erase_ne (progVar_ne_backVar x _).symm).erase_ne (progVar_ne_backVar x _).symm).set_ne
      (progVar_ne_backVar x _).symm _

theorem applyAbsPermHLLC_agreeExceptVar (A : RegionAbs) (vals' : List Val)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptVar x hv? ρ₁ ρ₂) :
    AgreeExceptVar x hv? (applyAbsPermHLLC A vals' ρ₁) (applyAbsPermHLLC A vals' ρ₂) := by
  unfold applyAbsPermHLLC; dsimp only
  have hb :
      (let A' : RegionAbs := { A with vals := vals' }
       let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
       let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
       let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
       let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
       let callA := HLLC.Expr.app (.var (backVar A.absId))
         (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr inTable')))
       let tmpScratch := 1 + m' + n + 1
       letTuple inVars' (.var (tmpVar 0))
         (letTuple outVars callA (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)))
           (tmpScratch + inVars'.length)) tmpScratch).hasVar (progVar x) = Bool.false := by
    dsimp only
    have hin := zip_tmpVars_ne_bor (progVar_ne_tmpVar x) ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne_bor (progVar_ne_tmpVar x) A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false_bor (progVar_ne_tmpVar x)
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_tmpVar x 0).symm]
    · apply letTuple_hasVar_false_bor (progVar_ne_tmpVar x)
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_backVar x A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_bor _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_bor _ hin k
      · exact mkTupleExpr_hasVar_false_bor _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_bor _ hout k
  rw [hag.substMany_eq hb]
  exact hag.set_ne (progVar_ne_backVar x A.absId).symm _

/-! ## 3. `mkBor` facts and well-formedness of binding a fresh variable to a borrow -/

theorem findSharedLoan?_contains_and_ty_bor {r₁ w₀ : Val} {ℓ : Loan}
    (hfr : r₁.findSharedLoan? ℓ = some w₀) :
    r₁.containsLoanShr ℓ = Bool.true ∧
      ∀ τ_ref, r₁.badLoanShrTy ℓ τ_ref = 0 → EqUpToRegions w₀.ty τ_ref := by
  induction r₁ with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hfr
    by_cases h : ℓ' == ℓ
    · simp only [h, ↓reduceIte, Option.some.injEq] at hfr; subst hfr
      have heq := eq_of_beq h; subst heq
      refine ⟨by simp [Val.containsLoanShr], fun τ_ref hz => ?_⟩
      simp only [Val.badLoanShrTy, beq_self_eq_true, Bool.true_and] at hz
      exact Classical.byContradiction fun hnot => by simp [hnot] at hz
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfr
      obtain ⟨hc, hty⟩ := ih hfr
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfr
    cases ha : a.findSharedLoan? ℓ with
    | some z =>
      rw [ha] at hfr; injection hfr with hw; subst hw
      obtain ⟨hc, hty⟩ := iha ha
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
    | none =>
      rw [ha] at hfr
      obtain ⟨hc, hty⟩ := ihb hfr
      exact ⟨by simp [Val.containsLoanShr, hc], fun τ_ref hz =>
        hty τ_ref (by simp only [Val.badLoanShrTy] at hz; omega)⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    obtain ⟨hc, hty⟩ := ih (by simpa [Val.findSharedLoan?] using hfr)
    exact ⟨by simpa [Val.containsLoanShr] using hc,
      fun τ_ref hz => hty τ_ref (by simpa [Val.badLoanShrTy] using hz)⟩
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfr

@[simp] theorem mkBor_isBot (isShr : Bool) (ℓ : Loan) (τ : Ty) : (mkBor isShr ℓ τ).isBot = Bool.false := by
  cases isShr <;> rfl

theorem mkBor_treeSum_fLoanShr (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).treeSum (fLoanShr ℓ') = 0 := by cases isShr <;> rfl

theorem mkBor_treeSum_fLoanMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).treeSum (fLoanMut ℓ') = 0 := by cases isShr <;> rfl

theorem mkBor_treeSum_fBorMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).treeSum (fBorMut ℓ') = 0 := by cases isShr <;> rfl

theorem mkBor_countSym (isShr : Bool) (ℓ : Loan) (τ : Ty) (σ : SymId) :
    (mkBor isShr ℓ τ).countSym σ = 0 := by cases isShr <;> rfl

theorem mkBor_countLoanMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).countLoanMut ℓ' = 0 := by cases isShr <;> rfl

theorem mkBor_countBorrowMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).countBorrowMut ℓ' = 0 := by cases isShr <;> rfl

theorem mkBor_countLoanShr (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).countLoanShr ℓ' = 0 := by cases isShr <;> rfl

theorem mkBor_isEnvVal (isShr : Bool) (ℓ : Loan) (τ : Ty) :
    (mkBor isShr ℓ τ).isEnvVal = Bool.true := by cases isShr <;> rfl

theorem mkBor_treeSum_fBorShrRes_pos (isShr : Bool) {ℓ ℓ' : Loan} (τ : Ty)
    (h : 1 ≤ (mkBor isShr ℓ τ).treeSum (fBorShrRes ℓ')) : ℓ' = ℓ := by
  cases isShr <;> simp only [Val.treeSum, fBorShrRes] at h <;>
    (by_cases he : ℓ' == ℓ
     · exact eq_of_beq he
     · simp [he] at h)

theorem mkBor_badBorrowShrResTy (isShr : Bool) {ℓ : Loan} {τ τ_ref : Ty} (ℓ' : Loan)
    (hty : ℓ' = ℓ → EqUpToRegions τ τ_ref) :
    (mkBor isShr ℓ τ).badBorrowShrResTy ℓ' τ_ref = 0 := by
  cases isShr <;> simp only [Val.badBorrowShrResTy] <;>
    (by_cases he : ℓ' == ℓ
     · simp [hty (eq_of_beq he)]
     · simp [he])

theorem EvalVal.mkBor_inv {Ω : State} {ρ : HLLCEnv} {isShr : Bool} {ℓ : Loan} {τ : Ty}
    {hv? : Option HLLC.Val} (hev : EvalVal Ω ρ (mkBor isShr ℓ τ) hv?) :
    ∃ w, Ω.findSharedLoanVal? ℓ = some w ∧ EvalVal Ω ρ w hv? := by
  cases isShr <;> simp only [mkBor] at hev <;> cases hev <;> exact ⟨_, ‹_›, ‹_›⟩

theorem EvalVal.mkBor_of_find {Ω : State} {ρ : HLLCEnv} (isShr : Bool) {ℓ : Loan} (τ : Ty)
    {w : Val} {hv? : Option HLLC.Val} (hfind : Ω.findSharedLoanVal? ℓ = some w)
    (hev : EvalVal Ω ρ w hv?) :
    EvalVal Ω ρ (mkBor isShr ℓ τ) hv? := by
  cases isShr
  · exact .borrowRes τ hfind hev
  · exact .borrowShr τ hfind hev

/-- Setting a fresh program variable to a loan-free value does not change shared-loan contents. -/
theorem State.findSharedLoanVal?_set_fresh_of_countLoanShr_zero {Ω : State} {x : Var} {v : Val}
    (huniq : Ω.UniqueLoanShr) (hx : Ω (.var x) = none)
    (hv : ∀ ℓ, v.containsLoanShr ℓ = Bool.false) (ℓ : Loan) :
    (Ω.set (.var x) v).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq ℓ)
    (fun _ hw => by rw [hx] at hw; cases hw) (hv ℓ)

theorem State.findSharedLoanVal?_set_mkBor {Ω : State} {x : Var} (isShr : Bool) (ℓ₀ : Loan) (τ : Ty)
    (huniq : Ω.UniqueLoanShr) (hx : Ω (.var x) = none) (ℓ : Loan) :
    (Ω.set (.var x) (mkBor isShr ℓ₀ τ)).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  State.findSharedLoanVal?_set_fresh_of_countLoanShr_zero huniq hx (fun _ => mkBor_containsLoanShr _ _ _ _) ℓ

/-- Well-formedness of binding a fresh program variable `x` to a shared / reserved borrow of an
existing shared loan `ℓ` (value `w₀`), with the evaluation of the borrow bound at `progVar x`. -/
theorem EnvState.WF.set_fresh_mkBor {S : EnvState} {x : Var} (isShr : Bool) {ℓ : Loan} {τ : Ty}
    {w₀ : Val} {hv? : Option HLLC.Val}
    (hS : S.WF) (hx : S.Ω (.var x) = none)
    (hfind : S.Ω.findSharedLoanVal? ℓ = some w₀)
    (hty : EqUpToRegions τ w₀.ty)
    (hev : EvalVal S.Ω S.ρ (mkBor isShr ℓ τ) hv?) :
    (S.stepTo (S.Ω.set (.var x) (mkBor isShr ℓ τ)) (S.ρ.setOpt (progVar x) hv?)).WF := by
  obtain ⟨w₀', hfind', hev_w⟩ := hev.mkBor_inv
  rw [hfind] at hfind'; cases hfind'
  obtain ⟨hv₀, hev₀⟩ := hS.evalVal_of_findSharedLoanVal? hfind
  have hv_eq : hv? = some hv₀ := hev_w.det hev₀
  subst hv_eq
  have hf_eq : ∀ ℓ', (S.Ω.set (.var x) (mkBor isShr ℓ τ)).findSharedLoanVal? ℓ' = S.Ω.findSharedLoanVal? ℓ' :=
    State.findSharedLoanVal?_set_mkBor isShr ℓ τ hS.uniqueLoanShr hx
  have hcon_ty : S.Ω.containsLoanShr ℓ ∧
      ∀ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) S.Ω → EqUpToRegions w₀.ty τ_ref := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hS.uniqueLoanShr ℓ)).mp hfind with
      ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
    · obtain ⟨hc, hty'⟩ := findSharedLoan?_contains_and_ty_bor hfr
      exact ⟨.inl ⟨id', r₁, hid', hc⟩, fun τ_ref hz => hty' τ_ref (hz.1 id' r₁ hid')⟩
    · obtain ⟨hc, hty'⟩ := findSharedLoan?_contains_and_ty_bor hfr
      exact ⟨.inr ⟨B, hB, List.any_eq_true.mpr ⟨r₁, hr₁, hc⟩⟩, fun τ_ref hz => by
        have hBz := list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
        exact hty' τ_ref (list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hr₁))⟩
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hS.toRhoWF.no_tmp (progVar_ne_tmpVar x) hv₀ },
    hS.wf_Ω.set_of_zero_counts (.var x) (fun _ hw => by rw [hx] at hw; cases hw)
      (fun _ => mkBor_treeSum_fLoanShr _ _ _ _) (fun _ => mkBor_treeSum_fLoanMut _ _ _ _)
      (fun _ => mkBor_treeSum_fBorMut _ _ _ _)
      (fun ℓ' hp => (mkBor_treeSum_fBorShrRes_pos isShr τ hp) ▸ hcon_ty.1)
      (fun _ => mkBor_countSym _ _ _ _) (fun _ => mkBor_countLoanMut _ _ _ _)
      (fun _ => mkBor_countBorrowMut _ _ _ _) (mkBor_isEnvVal _ _ _)
      (fun ℓ' τ_ref hz_l _ => mkBor_badBorrowShrResTy isShr ℓ'
        (fun he => by subst he; exact hty.trans (hcon_ty.2 τ_ref hz_l))),
    fun ℓ' => (hS.uniqueLoanShr ℓ').of_set_zero_general (.var x) (mkBor_countLoanShr _ _ _ _),
    hS.loanShrClean.of_set_zero_general (.var x) (by cases isShr <;> rfl),
    EnvState.ValCoherent.set_ident (hv₀? := some hv₀) hS.val_coherent (fun ℓ' _ => hf_eq ℓ') fun _ =>
      ⟨hv₀, rfl, ?_⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hc | hΩ
    · rw [mkBor_containsSym] at hc; cases hc
    · exact hS.toRhoWF.sym_bound σ (fun hf => hf hΩ)
  · dsimp only [EnvState.stepTo] at hA ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
    exact hS.toRhoWF.abs_bound A hA
  · have hev₀' : EvalVal (S.Ω.set (.var x) (mkBor isShr ℓ τ)) S.ρ w₀ (some hv₀) :=
      hev₀.congr_findSharedLoanVal?_eq hf_eq
    cases isShr
    · exact .borrowRes τ (some hv₀) ((hf_eq ℓ).trans hfind) hev₀'
    · exact .borrowShr τ (some hv₀) ((hf_eq ℓ).trans hfind) hev₀'

/-! ## 4. Closing a bottom-edge `StateRelEnv` step against the target environment -/

/-- Two environments agreeing on all symbolic variables and backward closures (the only data
inspected by `StateRelEnv.of_wf_sym_abs`; identifier bindings are reconciled by `ValCoherent`). -/
def AgreeSymBack (ρ_tgt ρ_res : HLLCEnv) : Prop :=
  (∀ σ, ρ_res.lookup? (symVar σ) = ρ_tgt.lookup? (symVar σ)) ∧
  (∀ a, ρ_res.lookup? (backVar a) = ρ_tgt.lookup? (backVar a))

theorem AgreeSymBack.refl (ρ : HLLCEnv) : AgreeSymBack ρ ρ := ⟨fun _ => rfl, fun _ => rfl⟩

theorem AgreeSymBack.trans {ρ₁ ρ₂ ρ₃ : HLLCEnv} (h₁ : AgreeSymBack ρ₁ ρ₂) (h₂ : AgreeSymBack ρ₂ ρ₃) :
    AgreeSymBack ρ₁ ρ₃ :=
  ⟨fun σ => (h₂.1 σ).trans (h₁.1 σ), fun a => (h₂.2 a).trans (h₁.2 a)⟩

theorem AgreeSymBack.symm {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack ρ₁ ρ₂) : AgreeSymBack ρ₂ ρ₁ :=
  ⟨fun σ => (h.1 σ).symm, fun a => (h.2 a).symm⟩

theorem AgreeExceptVar.toAgreeSymBack {x : Var} {hv? hv'? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptVar x hv? ρ₁ ρ₂) :
    AgreeSymBack (ρ₁.setOpt (progVar x) hv'?) ρ₂ :=
  ⟨fun σ => h.lookup?_symVar_setOpt σ, fun a => h.lookup?_backVar_setOpt a⟩

theorem AgreeSymBack.setOpt_progVar (ρ : HLLCEnv) (x : Var) (hv? : Option HLLC.Val) :
    AgreeSymBack ρ (ρ.setOpt (progVar x) hv?) :=
  ⟨fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ (progVar_ne_symVar x σ).symm hv?,
   fun a => HLLCEnv.lookup?_setOpt_of_ne ρ (progVar_ne_backVar x a).symm hv?⟩

theorem AgreeSymBack.setOpt_ident {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack ρ₁ ρ₂) (id : Ident)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack (ρ₁.setOpt (identToHLLC id) hv₁?) (ρ₂.setOpt (identToHLLC id) hv₂?) :=
  ⟨fun σ => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm]; exact h.1 σ,
   fun a => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm]; exact h.2 a⟩

theorem AgreeSymBack.setOpt_anonVar {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack ρ₁ ρ₂) (u : Unnamed)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack (ρ₁.setOpt (anonVar u) hv₁?) (ρ₂.setOpt (anonVar u) hv₂?) :=
  h.setOpt_ident (.unnamed u) hv₁? hv₂?

theorem AgreeSymBack.refresh_holeRoot {Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {ρ₁ ρ'₁ ρ₂ ρ'₂ : HLLCEnv}
    (h : AgreeSymBack ρ₁ ρ₂)
    (href₁ : RefreshHoleRootEnv Ω₁ h₁ ρ₁ ρ'₁) (href₂ : RefreshHoleRootEnv Ω₂ h₂ ρ₂ ρ'₂) :
    AgreeSymBack ρ'₁ ρ'₂ :=
  ⟨fun σ => by rw [href₁.lookup?_symVar, href₂.lookup?_symVar]; exact h.1 σ,
   fun a => by rw [href₁.lookup?_backVar, href₂.lookup?_backVar]; exact h.2 a⟩

theorem AgreeSymBack.init_freshMutLoanRoot {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack ρ₁ ρ₂)
    (h₀ : Hole) (w : Val) (τ : Ty) :
    AgreeSymBack (initFreshMutLoanRootEnv h₀ w τ ρ₁) (initFreshMutLoanRootEnv h₀ w τ ρ₂) := by
  cases h₀ with
  | id id₀ =>
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot
    · exact h
    · exact h.setOpt_ident id₀ (some _) (some _)
  | abs _ _ | step _ _ => exact h

/-- Re-target a `StateRelEnv` step whose output environment agrees with the target environment
on symbolic variables and backward closures (identifier bindings are reconciled by `ValCoherent`
through `StateRelEnv.of_wf_sym_abs`). -/
theorem StateRelEnv.close_sym_back {S : EnvState} {Ω_b : State} {ρ_res ρ_tgt : HLLCEnv}
    (hrel : StateRelEnv S { Ω := Ω_b, ρ := ρ_res })
    (hwf_S : S.WF)
    (hwf_target : EnvState.WF { Ω := Ω_b, ρ := ρ_tgt })
    (hag : AgreeSymBack ρ_tgt ρ_res) :
    StateRelEnv S { Ω := Ω_b, ρ := ρ_tgt } :=
  hrel.trans (StateRelEnv.of_wf_sym_abs rfl (hrel.preserves_wf hwf_S) hwf_target
    (fun σ _ => hag.1 σ)
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp only at hf₀ hf₁
      rw [hag.2 B.absId, hf₁] at hf₀
      injection hf₀ with e; subst e; exact .refl _))

/-- Re-target a `StateRelEnv` step whose output environment `ρ_res` agrees with
`ρ_b.setOpt (progVar x) hv_a?` everywhere, to the environment `ρ_b.setOpt (progVar x) hv_b?`. -/
theorem StateRelEnv.close_except_var {S : EnvState} {Ω_b : State} {ρ_res ρ_b : HLLCEnv}
    {x : Var} {hv_a? hv_b? : Option HLLC.Val}
    (hrel : StateRelEnv S { Ω := Ω_b, ρ := ρ_res })
    (hwf_S : S.WF)
    (hwf_target : EnvState.WF { Ω := Ω_b, ρ := ρ_b.setOpt (progVar x) hv_b? })
    (hag : AgreeExceptVar x hv_a? ρ_b ρ_res) :
    StateRelEnv S { Ω := Ω_b, ρ := ρ_b.setOpt (progVar x) hv_b? } :=
  hrel.close_sym_back hwf_S hwf_target hag.toAgreeSymBack

end LeanDev.LLBCSharp
