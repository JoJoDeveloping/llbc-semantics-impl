import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.StateRelHLLC
import LeanDev.LLBCSharp.HLLC.TypingHLLC
import LeanDev.HLLC.Simplifier
import LeanDev.HLLC.Simplifier.Typing
import LeanDev.HLLC.Iris.Tactics

/-!
# Executable HLLC Functional Translation (`translateFunDecl?`, `translateProg?`)

This file mirrors the executable borrow checker of `LeanDev.Examples.Utils.EvalStmt`
(`evalStmtAutoCore?`) while synthesizing the HLLC functional translation
alongside symbolic execution, and proves the result sound against the relational judgments
`SymEvalStmtHLLC` and `BorrowChecksHLLC` of `LeanDev.LLBCSharp.HLLC.Basic.Semantics`:

* `stepAssignHLLC?` / `stepCallHLLC?`: HLLC-tracking `assign` and `callSymbolic` steps;
* `evalStmtAutoHLLC?`: multi-path symbolic evaluator returning the branch list together with a
  continuation assembler `F : List HLLC.Expr → Option HLLC.Expr` (one post-continuation per branch);
* `synthesizeFunDeclHLLC?` / `translateFunDecl?` / `translateProg?`: function and program translation,
  with `borrowChecksHLLC_of_translateFunDecl?` establishing `BorrowChecksHLLC`.

Symbolic branches (`.ite` / `.matchSum` on a symbolic scrutinee) without early exits are joined
(`joinBranchesHLLC`, sound via `SymEvalStmtHLLC.postReorg` and `SymEvalStmtHLLC.join`): the `.unit`
branches are post-reorganized, joined with `joinStateList?`, and each is related to the joined state by
`stateRelToTargetHLLC?`, whose continuation transformer maps the single post-continuation of the joined
branch back into that branch. If any of these steps fails, the branches are kept separate (continuations
are duplicated into each branch, as in `SymEvalStmtHLLC.ifSymbolic`).
-/

namespace LeanDev.LLBCSharp

/-! ## Typing Helper Lemmas -/

theorem eraseTySharp_stripRefs' (τ : Ty) : eraseTySharp τ.stripRefs = eraseTySharp τ := by
  induction τ <;> simp [Ty.stripRefs, eraseTySharp, *]

theorem eraseTySharp_eq_of_stripRefs_eq {τ₁ τ₂ : Ty} (h : τ₁.stripRefs = τ₂.stripRefs) :
    eraseTySharp τ₁ = eraseTySharp τ₂ := by
  rw [← eraseTySharp_stripRefs' τ₁, ← eraseTySharp_stripRefs' τ₂, h]

/-- Continuation assembler for a multi-branch evaluation: given one post-continuation per branch,
produce the translated expression (or fail on a continuation-count mismatch). -/
abbrev BranchCont := List HLLC.Expr → Option HLLC.Expr

/-! ## HLLC-Tracking Assignment and Call Steps -/

/-- HLLC-tracking single-step assignment (mirrors `stepAssign?` check-for-check). -/
def stepAssignHLLC? (Ω : State) (p : Place) (rv : Rval) : Option (State × ContT) :=
  withNat Ω.nextLoan fun ℓ =>
  withNat Ω.nextSym fun σ =>
  match evalRval? Ω ℓ σ rv with
  | some (v, Ω') =>
    match resolvePlace? Ω' .mut p with
    | some h =>
      match Ω'.lookup h, Ω'.update h v with
      | some v_p, some Ω'' =>
        withNat Ω''.nextUnnamed fun u =>
        if v_p.canOverwriteInAssign && (Ω'' (.unnamed u)).isNone &&
           decide (v_p.sizeof = p.ty.sizeof) && decide (v.sizeof = p.ty.sizeof) &&
           Ω.envTypesPreserved Ω' &&
           decide (EqUpToRegions (stateValTy Ω' v) p.ty) &&
           checkAssignTyP Ω' v_p h p.ty &&
           checkAssignTyBor h v v_p then
          some (Ω''.set (.unnamed u) v_p, fun k => applyAssignHLLC Ω p rv v v_p u k)
        else none
      | _, _ => none
    | none => none
  | none => none

theorem symEvalStmtHLLC_assign_of_stepAssignHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {K : ContT}
    (h : stepAssignHLLC? Ω p rv = some (Ω', K)) (k : HLLC.Expr) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω')] [k] (K k) := by
  simp only [stepAssignHLLC?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩, htys⟩, hty_v⟩, hty_p⟩, hty_bor⟩
  injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v htys hty_v
    (fun hprem => eraseTySharp_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem))
    (eqUpToRegions_of_checkAssignTyBor hty_bor)

/-- HLLC-tracking modular call step (mirrors `stepCall?` check-for-check). -/
def stepCallHLLC? (prog : Prog) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand) :
    Option (State × ContT) :=
  match prog.findFun? fnName with
  | some fd =>
    match evalArgs? Ω₀ args with
    | some (argVals, Ω_n) =>
      let paramTys := fd.params.map Prod.snd
      withNat Ω_n.nextAbsId fun baseAbsId =>
      withNat Ω_n.nextSym fun σ₀ =>
      withNat (argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan) fun ℓ₀ =>
      let absIds := List.range' baseAbsId fd.regions.length
      match projOutputVal? Ω_n σ₀ ℓ₀ fd.retTy with
      | some v_out =>
        if absIds.all (fun id => !Ω_n.hasAbsId id) &&
           wellTypedArgs? Ω_n fd.regions argVals paramTys &&
           fd.regions.all (fun ρ => (projInputs? ρ argVals paramTys).isSome) &&
           argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
           argVals.all (fun v => v_out.disjointLoans v) &&
           Ω₀.envTypesPreserved Ω_n &&
           decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) &&
           (fd.params.any (fun (_, τ) => τ.hasMutBorrows) || !fd.retTy.hasMutBorrows) then
          let A_in := projInputsMap argVals paramTys
          let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
          let As := (absIds.zip fd.regions).map (fun (id, ρ) =>
            { absId := id
              regions := [ρ]
              vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
          let Ω_abs := Ω_n.pushAbsList As
          match resolvePlace? Ω_abs .mut dest with
          | some h =>
            match Ω_abs.lookup h, Ω_abs.update h v_out with
            | some v_p, some Ω' =>
              withNat Ω'.nextUnnamed fun u =>
              if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                 decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) &&
                 decide (EqUpToRegions (stateValTy Ω_abs v_out) dest.ty) &&
                 checkAssignTyP Ω_abs v_p h dest.ty &&
                 checkAssignTyBor h v_out v_p then
                some (Ω'.set (.unnamed u) v_p,
                  fun k => applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k)
              else none
            | _, _ => none
          | none => none
        else none
      | none => none
    | none => none
  | none => none

private theorem imp_false_of_or_not' {a b : Bool} (hc : (a || !b) = Bool.true) :
    a = Bool.false → b = Bool.false := by
  intro ha
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc with h | h
  · rw [ha] at h; cases h
  · exact h

theorem symEvalStmtHLLC_call_of_stepCallHLLC? {prog : Prog} {prog_hllc : HLLC.Prog} {Ω₀ Ω_post : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {K : ContT}
    (h : stepCallHLLC? prog Ω₀ dest fnName args = some (Ω_post, K)) (k : HLLC.Expr) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω_post)] [k] (K k) := by
  simp only [stepCallHLLC?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i fd hfd
  split at h <;> try contradiction
  rename_i argVals Ω_n hargs
  split at h <;> try contradiction
  rename_i v_out hout
  split at h <;> try contradiction
  rename_i hcond₁
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond₁
  rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨hfreshAbs, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩, htys_args⟩, hret_regs⟩, hret_noMut⟩
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω' hlook hupd
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨⟨⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩, hty_out⟩, hty_p⟩, hty_bor⟩
  injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
  let paramTys := fd.params.map Prod.snd
  let absIds := List.range' Ω_n.nextAbsId fd.regions.length
  let σ₀ := Ω_n.nextSym
  let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
  let A_in := projInputsMap argVals paramTys
  let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
  let As : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
  have hinst : InstSig Ω_n fd.regions paramTys argVals fd.retTy As v_out := by
    refine .mk (List.length_range') (List.nodup_range')
      (fun id hid => State.freshAbsId_of_hasAbsId_false (hfreshAbs id hid))
      (wellTypedArgs_of_wellTypedArgs? htyped)
      (fun ρ hρ => ?_)
      (projOutput_of_projOutputVal? hout)
      (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
      (fun v hv _ hout_l => Val.containsLoan_false_of_disjointLoans (hdisjOut v hv) hout_l)
    · obtain ⟨vs', hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      change ProjInputs ρ argVals (fd.params.map Prod.snd) ((projInputs? ρ argVals (fd.params.map Prod.snd)).getD [])
      rw [hvs']
      exact projInputs_of_projInputs? hvs'
  exact .callSymbolic hfd (evalArgs_of_evalArgs? hargs) hinst rfl
    (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v htys_args hret_regs
    (imp_false_of_or_not' hret_noMut) hty_out
    (fun hprem => eraseTySharp_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem))
    (eqUpToRegions_of_checkAssignTyBor hty_bor)

/-! ## Sequential and Loop Continuation Helpers -/

/-- HLLC-tracking sequential continuation (mirrors `evalContAuto?`): evaluates `s₁` on every `.unit`
branch of `S₀` and returns the resulting branches together with the assembler mapping the
post-continuations of the result branches to the per-branch continuations `K₀` of `S₀`. -/
def evalContAutoHLLC? (eval : State → Option (List (Outcome × State) × BranchCont)) :
    List (Outcome × State) → Option (List (Outcome × State) × (List HLLC.Expr → Option (List HLLC.Expr)))
  | [] => some ([], fun K => match K with | [] => some [] | _ => none)
  | (r, Ω) :: rest =>
    if r == .unit then
      match eval Ω, evalContAutoHLLC? eval rest with
      | some (S₁, F₁), some (S_rest, F_rest) =>
        some (S₁ ++ S_rest, fun K =>
          match F₁ (K.take S₁.length) with
          | some k_unit =>
            match F_rest (K.drop S₁.length) with
            | some K₀_rest => some (k_unit :: K₀_rest)
            | none => none
          | none => none)
      | _, _ => none
    else
      match evalContAutoHLLC? eval rest with
      | some (S_rest, F_rest) =>
        some ((r, Ω) :: S_rest, fun K =>
          match K with
          | k :: ks => (F_rest ks).map (fun K₀_rest => k :: K₀_rest)
          | [] => none)
      | none => none

theorem symEvalContHLLC_of_evalContAutoHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {eval : State → Option (List (Outcome × State) × BranchCont)} {s₁ : Stmt}
    (heval : ∀ Ω S₁ F₁ K₁ k, eval Ω = some (S₁, F₁) → F₁ K₁ = some k →
      SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k)
    {S₀ S : List (Outcome × State)} {F : List HLLC.Expr → Option (List HLLC.Expr)}
    {K K₀ : List HLLC.Expr}
    (h : evalContAutoHLLC? eval S₀ = some (S, F)) (hF : F K = some K₀) :
    SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ := by
  induction S₀ generalizing S F K K₀ with
  | nil =>
    simp only [evalContAutoHLLC?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases K with
    | nil => injection hF with hEq; subst hEq; exact .nil s₁
    | cons _ _ => simp at hF
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAutoHLLC?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr
      subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ F₁ S_rest F_rest h₁ hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      simp only at hF
      split at hF <;> try contradiction
      rename_i k_unit hk
      split at hF <;> try contradiction
      rename_i K₀_rest hK₀
      injection hF with hEq; subst hEq
      have hK : K = (K.take S₁.length) ++ (K.drop S₁.length) := (List.take_append_drop S₁.length K).symm
      rw [hK]
      exact .consUnit (heval Ω S₁ F₁ _ k_unit h₁ hk) (ih hrest hK₀)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      split at h <;> try contradiction
      rename_i S_rest F_rest hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      cases K with
      | nil => simp at hF
      | cons k ks =>
        simp only [Option.map_eq_some_iff] at hF
        obtain ⟨K₀_rest, hK₀, rfl⟩ := hF
        exact .consNonUnit hr_ne (ih hrest hK₀)

/-- `evalLoopContAuto?` lifts to `SymEvalLoopContHLLC` with identical pre- and post-continuations
on every exit branch (`S_exit` contains no `.cont 0` outcome). -/
theorem symEvalLoopContHLLC_of_evalLoopContAuto? {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K : List HLLC.Expr}
    (h : evalLoopContAuto? S_exit = some S) (hlen : K.length = S_exit.length) :
    SymEvalLoopContHLLC prog prog_hllc S_exit s S K K := by
  induction S_exit generalizing S K with
  | nil =>
    cases K with
    | nil =>
      simp only [evalLoopContAuto?, Option.some.injEq] at h
      subst h
      exact .nil s
    | cons _ _ => simp at hlen
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases K with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases r with
      | brk i =>
        cases i with
        | zero =>
          simp only [evalLoopContAuto?] at h
          split at h <;> try contradiction
          rename_i S_rest hrest
          injection h with hEq; subst hEq
          exact .consBreakInner (ih hrest hlen)
        | succ i =>
          simp only [evalLoopContAuto?] at h
          split at h <;> try contradiction
          rename_i S_rest hrest
          injection h with hEq; subst hEq
          exact .consBreakOuter (ih hrest hlen)
      | cont i =>
        cases i with
        | zero => simp [evalLoopContAuto?] at h
        | succ i =>
          simp only [evalLoopContAuto?] at h
          split at h <;> try contradiction
          rename_i S_rest hrest
          injection h with hEq; subst hEq
          exact .consContinueOuter (ih hrest hlen)
      | panic =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consPanic (ih hrest hlen)
      | ret =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consReturn (ih hrest hlen)
      | unit => simp [evalLoopContAuto?] at h

/-! ## Post-Reorganization of Branch Lists with HLLC Tracking -/

/-- Pointwise post-reorganization `g` of every branch of `S₀` (`SymEvalStmtHLLC.postReorg`):
the pre-reorg continuation of branch `i` is `(g r Ω).2` applied to its post-continuation `K[i]`. -/
theorem symEvalStmtHLLC_postReorg_map {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S₀ : List (Outcome × State)} {g : Outcome → State → State × ContT}
    (hg : ∀ r Ω k, ReorgHLLC Ω (g r Ω).1 k ((g r Ω).2 k))
    {K : List HLLC.Expr} {e : HLLC.Expr}
    (hlenK : K.length = S₀.length)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀
      (List.zipWith (fun (p : Outcome × State) k => (g p.1 p.2).2 k) S₀ K) e) :
    SymEvalStmtHLLC prog prog_hllc Ω s (S₀.map (fun p => (p.1, (g p.1 p.2).1))) K e := by
  have hlen₀ : S₀.length = (List.zipWith (fun (p : Outcome × State) k => (g p.1 p.2).2 k) S₀ K).length := by
    simp [List.length_zipWith, hlenK]
  refine .postReorg heval hlen₀ (by simp [hlenK]) ?_ ?_
  · intro i hi
    refine ⟨i, by simpa using hi, ?_, ?_⟩
    · simp
    · simp only [List.getElem_map, List.getElem_zipWith]
      exact hg _ _ _
  · intro r Ω₁ hmem
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hmem
    rcases p with ⟨r', Ω₀'⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨Ω₀', .panic, _, hp, hg r' Ω₀' .panic⟩

/-- HLLC-tracking `postReorgForLoopBody`: post-reorganize every `.cont 0` branch. -/
def postReorgLoopBranchHLLC (fixedAbs : List AbsId) (Ω₀ : State) (r : Outcome) (Ω : State) :
    State × ContT :=
  let botVars := Ω₀.botVars
  let keepLoans := Ω₀.allLoansInNamedVars.filter (fun ℓ => !Ω₀.hasBorrowShrRes ℓ)
  if r == Outcome.cont 0 then
    runPostReorgLoopHLLC (pickPostReorgStep? fixedAbs botVars keepLoans) 10 Ω
  else (Ω, fun k => k)

theorem reorgHLLC_postReorgLoopBranchHLLC (fixedAbs : List AbsId) (Ω₀ : State) (r : Outcome) (Ω : State)
    (k : HLLC.Expr) :
    ReorgHLLC Ω (postReorgLoopBranchHLLC fixedAbs Ω₀ r Ω).1 k ((postReorgLoopBranchHLLC fixedAbs Ω₀ r Ω).2 k) := by
  unfold postReorgLoopBranchHLLC
  split
  · exact reorgHLLC_runPostReorgLoopHLLC _ 10 Ω k
  · exact .none

/-- Whether a loop-body branch exits the loop (any outcome other than `continue 0`). -/
def isExitBranch (p : Outcome × State) : Bool := p.1 != Outcome.cont 0

/-- Body continuations of `SymEvalStmtHLLC.loopFixpoint`: `.cont 0` branches refine the invariant
`Ω_inv` (via `relCont`) and feed `inl (accumulators)`; the `j`-th exit branch feeds
`inr (sumInj j m (its own accumulators))`. -/
def loopBodyContsHLLC (Ω_inv : State) (m : Nat) (relCont : State → Option ContT) :
    List (Outcome × State) → Nat → Option (List HLLC.Expr)
  | [], _ => some []
  | (r, Ω_b) :: rest, j =>
    if r == Outcome.cont 0 then
      match relCont Ω_b, loopBodyContsHLLC Ω_inv m relCont rest j with
      | some K_c, some ks => some (K_c (.inl (accTupleExpr Ω_inv.loopAccVars)) :: ks)
      | _, _ => none
    else
      (loopBodyContsHLLC Ω_inv m relCont rest (j + 1)).map
        (fun ks => .inr (sumInj j m (accTupleExpr Ω_b.loopAccVars)) :: ks)

theorem loopBodyContsHLLC_length {Ω_inv : State} {m : Nat} {relCont : State → Option ContT}
    {S_body : List (Outcome × State)} {j : Nat} {K_body : List HLLC.Expr}
    (h : loopBodyContsHLLC Ω_inv m relCont S_body j = some K_body) :
    K_body.length = S_body.length := by
  induction S_body generalizing j K_body with
  | nil => simp only [loopBodyContsHLLC, Option.some.injEq] at h; subst h; rfl
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsHLLC] at h
    split at h
    · split at h <;> try contradiction
      rename_i K_c ks _ hrest
      injection h with hEq; subst hEq
      simp [ih hrest]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks, hrest, rfl⟩ := h
      simp [ih hrest]

theorem loopBodyContsHLLC_spec {Ω_inv : State} {m : Nat} {relCont : State → Option ContT}
    (hrel : ∀ Ω_b K_c, relCont Ω_b = some K_c → ∀ k, StateRelHLLC Ω_b Ω_inv k (K_c k))
    {S_body : List (Outcome × State)} {j : Nat} {K_body : List HLLC.Expr}
    (h : loopBodyContsHLLC Ω_inv m relCont S_body j = some K_body)
    (pre : List (Outcome × State)) (hpre : pre.length = j)
    (S_exit : List (Outcome × State)) (hS_exit : S_exit = pre ++ S_body.filter isExitBranch) :
    ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars))
          (K_body[i]'(by rw [loopBodyContsHLLC_length h]; exact hi))) ∨
      (∃ (j' : Nat) (hj' : j' < S_exit.length),
        S_body[i]'hi = S_exit[j']'hj' ∧
        K_body[i]'(by rw [loopBodyContsHLLC_length h]; exact hi) =
          .inr (sumInj j' m (accTupleExpr (S_exit[j']'hj').2.loopAccVars))) := by
  induction S_body generalizing j K_body pre S_exit with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsHLLC] at h
    split at h
    · rename_i hr
      have hr_eq : r = .cont 0 := eq_of_beq hr
      split at h <;> try contradiction
      rename_i K_c ks hKc hrest
      injection h with hEq; subst hEq
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = rest.filter isExitBranch :=
        List.filter_cons_of_neg (by simp [isExitBranch, hr_eq])
      rw [hfilt] at hS_exit
      intro i hi
      cases i with
      | zero => exact Or.inl ⟨hr_eq, hrel Ω_b K_c hKc _⟩
      | succ i' =>
        have := ih hrest pre hpre S_exit hS_exit i' (by simpa using hi)
        simpa using this
    · rename_i hr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks, hrest, rfl⟩ := h
      have hexit : isExitBranch (r, Ω_b) = Bool.true := by
        simp only [isExitBranch, bne_iff_ne, ne_eq]
        intro hEq; subst hEq; simp at hr
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = (r, Ω_b) :: rest.filter isExitBranch :=
        List.filter_cons_of_pos hexit
      rw [hfilt] at hS_exit
      subst hS_exit
      intro i hi
      cases i with
      | zero =>
        refine Or.inr ⟨pre.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_refl _)]
          simp
        · rw [List.getElem_append_right (Nat.le_refl _)]
          simp [hpre]
      | succ i' =>
        have := ih hrest (pre ++ [(r, Ω_b)]) (by simp [hpre]) (pre ++ (r, Ω_b) :: rest.filter isExitBranch)
          (by simp) i' (by simpa using hi)
        simpa using this

/-! ## Branch Joins with HLLC Tracking (`SymEvalStmtHLLC.join`) -/

/-- Whether any branch exits early or jumps (`brk`, `cont`, `ret`); such branch lists are not joined
(matching Aeneas `InterpStatements.ml`). -/
def hasEarlyExitOrJump (S : List (Outcome × State)) : Bool :=
  S.any (fun (r, _) => match r with | .brk _ | .cont _ | .ret => Bool.true | _ => Bool.false)

/-- Whether a branch has a non-`.unit` outcome (kept separate by joins). -/
def isNonUnitBranch (p : Outcome × State) : Bool := p.1 != Outcome.unit

/-- Variables that are `.bot` in some `.unit` branch of `S`: their borrows are dead after the join. -/
def joinBotVars (S : List (Outcome × State)) : List Var :=
  (S.filter (fun p => p.1 == Outcome.unit)).flatMap (fun p => p.2.botVars)

/-- Loans held by named variables of the first `.unit` branch of `S` that are loaned (and not shared or reserved borrowed) in every `.unit` branch: these are kept by the post-reorganization. -/
def joinKeepLoans (S : List (Outcome × State)) : List Loan :=
  let uStates := (S.filter (fun p => p.1 == Outcome.unit)).map Prod.snd
  let firstLoans := match uStates with | Ω₀ :: _ => Ω₀.allLoansInNamedVars | [] => []
  firstLoans.filter (fun ℓ => uStates.all (fun Ω_u => Ω_u.hasLoan ℓ && !Ω_u.hasBorrowShrRes ℓ))

/-- HLLC-tracking `postReorgForJoin`: post-reorganize every `.unit` branch of `S` before joining
(ending borrows held by variables that are dead in some branch, anonymous shared/reserved borrows
and orphaned shared loans). -/
def postReorgJoinBranchHLLC (fixedAbs : List AbsId) (S : List (Outcome × State)) (r : Outcome)
    (Ω : State) : State × ContT :=
  if r == Outcome.unit then
    runPostReorgLoopHLLC (pickPostReorgStep? fixedAbs (joinBotVars S) (joinKeepLoans S)) 10 Ω
  else (Ω, fun k => k)

theorem reorgHLLC_postReorgJoinBranchHLLC (fixedAbs : List AbsId) (S : List (Outcome × State))
    (r : Outcome) (Ω : State) (k : HLLC.Expr) :
    ReorgHLLC Ω (postReorgJoinBranchHLLC fixedAbs S r Ω).1 k ((postReorgJoinBranchHLLC fixedAbs S r Ω).2 k) := by
  unfold postReorgJoinBranchHLLC
  split
  · exact reorgHLLC_runPostReorgLoopHLLC _ 10 Ω k
  · exact .none

/-- Post-reorganized branch list (`postReorgJoinBranchHLLC` pointwise). -/
def postReorgJoinBranches (fixedAbs : List AbsId) (S : List (Outcome × State)) : List (Outcome × State) :=
  S.map (fun p => (p.1, (postReorgJoinBranchHLLC fixedAbs S p.1 p.2).1))

/-- HLLC-tracking `checkStateRelWithJoin`: `StateRel Ω Ω_target` either directly via
`solveStateRelSteps`, or after first clearing the variables that are `.bot` in `Ω_target`. -/
def stateRelWithJoinHLLC? (Ω Ω_target : State) : Option ContT :=
  (stateRelToTargetHLLC? Ω (solveStateRelSteps Ω Ω_target) Ω_target).orElse fun _ =>
    stateRelToTargetHLLC? Ω (clearVarsToTargetBotSteps Ω_target Ω ++
      solveStateRelSteps (clearVarsToTargetBot Ω_target Ω) Ω_target) Ω_target

theorem stateRelHLLC_of_stateRelWithJoinHLLC? {Ω Ω_target : State} {K : ContT}
    (h : stateRelWithJoinHLLC? Ω Ω_target = some K) (k : HLLC.Expr) :
    StateRelHLLC Ω Ω_target k (K k) := by
  unfold stateRelWithJoinHLLC? at h
  cases h₁ : stateRelToTargetHLLC? Ω (solveStateRelSteps Ω Ω_target) Ω_target with
  | some K' =>
    rw [h₁] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    exact stateRelHLLC_of_stateRelToTargetHLLC? h₁ k
  | none =>
    rw [h₁] at h
    simp only [Option.orElse] at h
    exact stateRelHLLC_of_stateRelToTargetHLLC? h k

/-- States of the `.unit` branches of `S`. -/
def unitStates (S : List (Outcome × State)) : List State :=
  S.filterMap (fun p => if p.1 == Outcome.unit then some p.2 else none)

theorem mem_of_mem_unitStates {S : List (Outcome × State)} {Ω : State} (h : Ω ∈ unitStates S) :
    (Outcome.unit, Ω) ∈ S := by
  unfold unitStates at h
  obtain ⟨⟨r, Ω'⟩, hmem, hEq⟩ := List.mem_filterMap.mp h
  simp only at hEq
  split at hEq
  · rename_i hr
    injection hEq with hEq; subst hEq
    rw [eq_of_beq hr] at hmem
    exact hmem
  · contradiction

/-- Per-branch continuation transformers into the joined state `Ω_J`: `StateRel` (via
`stateRelWithJoinHLLC?`) for `.unit` branches, the identity for the other branches. -/
def joinRelConts? (Ω_J : State) : List (Outcome × State) → Option (List ContT)
  | [] => some []
  | (r, Ω) :: rest =>
    if r == Outcome.unit then
      match stateRelWithJoinHLLC? Ω Ω_J, joinRelConts? Ω_J rest with
      | some K, some Ks => some (K :: Ks)
      | _, _ => none
    else (joinRelConts? Ω_J rest).map (fun Ks => (fun k => k) :: Ks)

theorem joinRelConts?_spec {Ω_J : State} {S : List (Outcome × State)} {Ks : List ContT}
    (h : joinRelConts? Ω_J S = some Ks) :
    ∃ (hlen : Ks.length = S.length), ∀ (i : Nat) (hi : i < S.length), (S[i]'hi).1 = .unit →
      ∀ k, StateRelHLLC (S[i]'hi).2 Ω_J k ((Ks[i]'(by omega)) k) := by
  induction S generalizing Ks with
  | nil =>
    simp only [joinRelConts?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [joinRelConts?] at h
    split at h
    · split at h <;> try contradiction
      rename_i K Ks' hK hKs'
      injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hKs'
      refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
      cases i with
      | zero => exact stateRelHLLC_of_stateRelWithJoinHLLC? hK k
      | succ i' => exact hrest i' (by simpa using hi) hu k
    · rename_i hr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Ks', hKs', rfl⟩ := h
      obtain ⟨hlen, hrest⟩ := ih hKs'
      refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hu; subst hu; simp at hr
      | succ i' => exact hrest i' (by simpa using hi) hu k

/-- Pre-continuations of a join: the `.unit` branch `i` gets `Ks[i] k` (with `k` the continuation
of the joined branch), each non-`.unit` branch consumes the next continuation of `ks`. -/
def assembleJoinConts (k : HLLC.Expr) :
    List (Outcome × State) → List ContT → List HLLC.Expr → Option (List HLLC.Expr)
  | [], [], [] => some []
  | (r, _) :: S, K_i :: Ks, ks =>
    if r == Outcome.unit then
      (assembleJoinConts k S Ks ks).map (fun K₀ => K_i k :: K₀)
    else
      match ks with
      | k' :: ks' => (assembleJoinConts k S Ks ks').map (fun K₀ => k' :: K₀)
      | [] => none
  | _, _, _ => none

theorem assembleJoinConts_length {k : HLLC.Expr} {S : List (Outcome × State)} {Ks : List ContT}
    {ks K₀ : List HLLC.Expr} (h : assembleJoinConts k S Ks ks = some K₀) :
    K₀.length = S.length ∧ Ks.length = S.length ∧ ks.length = (S.filter isNonUnitBranch).length := by
  induction S generalizing Ks ks K₀ with
  | nil =>
    cases Ks with
    | cons _ _ => simp [assembleJoinConts] at h
    | nil =>
      cases ks with
      | cons _ _ => simp [assembleJoinConts] at h
      | nil => simp only [assembleJoinConts, Option.some.injEq] at h; subst h; simp
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases Ks with
    | nil => simp [assembleJoinConts] at h
    | cons K_i Ks =>
      simp only [assembleJoinConts] at h
      split at h
      · rename_i hr
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨K₀', h', rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih h'
        have hf : ((r, Ω) :: rest).filter isNonUnitBranch = rest.filter isNonUnitBranch :=
          List.filter_cons_of_neg (by simp [isNonUnitBranch, eq_of_beq hr])
        exact ⟨by simp [h1], by simp [h2], by rw [hf]; exact h3⟩
      · rename_i hr
        cases ks with
        | nil => simp at h
        | cons k' ks' =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨K₀', h', rfl⟩ := h
          obtain ⟨h1, h2, h3⟩ := ih h'
          have hf : ((r, Ω) :: rest).filter isNonUnitBranch = (r, Ω) :: rest.filter isNonUnitBranch :=
            List.filter_cons_of_pos (by simpa [isNonUnitBranch] using hr)
          exact ⟨by simp [h1], by simp [h2], by rw [hf]; simp [h3]⟩

theorem assembleJoinConts_spec {k : HLLC.Expr} {S : List (Outcome × State)} {Ks : List ContT}
    {ks K₀ : List HLLC.Expr} (h : assembleJoinConts k S Ks ks = some K₀)
    (preS : List (Outcome × State)) (preK : List HLLC.Expr) (hpre : preS.length = preK.length) :
    ∀ (i : Nat) (hi : i < S.length) (hi₀ : i < K₀.length) (hiK : i < Ks.length),
      ((S[i]'hi).1 = .unit ∧ K₀[i]'hi₀ = (Ks[i]'hiK) k) ∨
      (∃ (j : Nat) (hj : j < (preS ++ S.filter isNonUnitBranch).length) (hj' : j < (preK ++ ks).length),
        S[i]'hi = (preS ++ S.filter isNonUnitBranch)[j]'hj ∧ K₀[i]'hi₀ = (preK ++ ks)[j]'hj') := by
  induction S generalizing Ks ks K₀ preS preK with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases Ks with
    | nil => simp [assembleJoinConts] at h
    | cons K_i Ks =>
      simp only [assembleJoinConts] at h
      split at h
      · rename_i hr
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨K₀', h', rfl⟩ := h
        have hf : ((r, Ω) :: rest).filter isNonUnitBranch = rest.filter isNonUnitBranch :=
          List.filter_cons_of_neg (by simp [isNonUnitBranch, eq_of_beq hr])
        intro i hi hi₀ hiK
        cases i with
        | zero => exact Or.inl ⟨eq_of_beq hr, rfl⟩
        | succ i' =>
          have := ih h' preS preK hpre i' (by simpa using hi) (by simpa using hi₀) (by simpa using hiK)
          simpa [hf] using this
      · rename_i hr
        cases ks with
        | nil => simp at h
        | cons k' ks' =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨K₀', h', rfl⟩ := h
          have hf : ((r, Ω) :: rest).filter isNonUnitBranch = (r, Ω) :: rest.filter isNonUnitBranch :=
            List.filter_cons_of_pos (by simpa [isNonUnitBranch] using hr)
          intro i hi hi₀ hiK
          cases i with
          | zero =>
            refine Or.inr ⟨preS.length, by simp [hf], by simp [hpre], ?_, ?_⟩
            · simp only [hf]
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp
            · rw [List.getElem_append_right (by omega)]
              simp [hpre]
          | succ i' =>
            have := ih h' (preS ++ [(r, Ω)]) (preK ++ [k']) (by simp [hpre]) i'
              (by simpa using hi) (by simpa using hi₀) (by simpa using hiK)
            simpa [hf] using this

/-- Soundness of an assembled join (`SymEvalStmtHLLC.join`): all `.unit` branches of `S₀` are
related to the joined state `Ω_J`; the non-`.unit` branches are kept unchanged. -/
theorem symEvalStmtHLLC_join_of_assembleJoinConts {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State}
    {s : Stmt} {S₀ : List (Outcome × State)} {K₀ : List HLLC.Expr} {e : HLLC.Expr} {Ω_J : State}
    {Ks : List ContT} {k : HLLC.Expr} {ks : List HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
    (hKs : joinRelConts? Ω_J S₀ = some Ks)
    (hasm : assembleJoinConts k S₀ Ks ks = some K₀)
    (hunit : ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S₀) :
    SymEvalStmtHLLC prog prog_hllc Ω s ((.unit, Ω_J) :: S₀.filter isNonUnitBranch) (k :: ks) e := by
  obtain ⟨hlenKs, hrel⟩ := joinRelConts?_spec hKs
  obtain ⟨hlen₀, -, hlenks⟩ := assembleJoinConts_length hasm
  have hspec := assembleJoinConts_spec hasm [(.unit, Ω_J)] [k] rfl
  refine .join heval hlen₀.symm (by simp [hlenks]) ?_ ?_
  · intro i hi
    rcases hspec i hi (by omega) (by omega) with ⟨hu, hK⟩ | ⟨j, hj, hj', hS, hK⟩
    · refine ⟨0, by simp, by simp [hu], ?_⟩
      simp only [List.getElem_cons_zero]
      rw [hK]
      exact hrel i hi hu k
    · have hj₁ : j < ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch).length := hj
      have e₁ : ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch)[j]'hj₁ = S₀[i]'hi := by
        rw [hS]; rfl
      have e₂ : (k :: ks)[j]'(by simpa using hj') = K₀[i]'(by omega) := by
        rw [hK]; rfl
      refine ⟨j, hj₁, by rw [e₁], ?_⟩
      rw [e₁, e₂]
      exact .refl _ _
  · intro r Ω₁ hmem
    rcases List.mem_cons.mp hmem with hhd | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
      obtain ⟨Ω_u, hu⟩ := hunit
      obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hu
      have hu' : (S₀[i]'hi).1 = .unit := by rw [hiEq]
      have hr := hrel i hi hu' k
      rw [hiEq] at hr
      exact ⟨Ω_u, k, _, hu, hr⟩
    · exact ⟨Ω₁, k, k, (List.mem_filter.mp htl).1, .refl Ω₁ k⟩

/-- Joined state and per-branch continuation transformers for a branch list with at least two
`.unit` branches (`joinStateList?` over the `.unit` states, then `joinRelConts?`). -/
def joinPlanHLLC? (S : List (Outcome × State)) : Option (State × List ContT) :=
  match unitStates S with
  | Ω₀ :: Ω₁ :: rest =>
    match joinStateList? Ω₀ (Ω₁ :: rest) with
    | some Ω_J => (joinRelConts? Ω_J S).map (fun Ks => (Ω_J, Ks))
    | none => none
  | _ => none

theorem joinPlanHLLC?_spec {S : List (Outcome × State)} {Ω_J : State} {Ks : List ContT}
    (h : joinPlanHLLC? S = some (Ω_J, Ks)) :
    joinRelConts? Ω_J S = some Ks ∧ ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S := by
  unfold joinPlanHLLC? at h
  split at h <;> try contradiction
  rename_i Ω₀ Ω₁ rest hu
  split at h <;> try contradiction
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨Ks', hKs', rfl, rfl⟩ := h
  exact ⟨hKs', Ω₀, mem_of_mem_unitStates (by rw [hu]; exact List.mem_cons_self)⟩

/-- HLLC-tracking `joinBranchesIfNoExit`: when no branch of `S` exits early or jumps, post-reorganize
the `.unit` branches (`postReorgJoinBranchHLLC`) and join them into a single `.unit` branch (the first
result branch; non-`.unit` branches follow unchanged). The assembler maps the continuation `k` of
the joined branch to `K_i k` on every `.unit` branch `i` (`StateRelHLLC Ω_i Ω_J k (K_i k)`), then
through the post-reorganization transformers into `F`. Falls back to `(S, F)` if the join fails. -/
def joinBranchesHLLC (fixedAbs : List AbsId) (S : List (Outcome × State)) (F : BranchCont) :
    List (Outcome × State) × BranchCont :=
  if hasEarlyExitOrJump S then (S, F)
  else
    match joinPlanHLLC? (postReorgJoinBranches fixedAbs S) with
    | some (Ω_J, Ks) =>
      ((.unit, Ω_J) :: (postReorgJoinBranches fixedAbs S).filter isNonUnitBranch, fun K =>
        match K with
        | k :: ks =>
          match assembleJoinConts k (postReorgJoinBranches fixedAbs S) Ks ks with
          | some K₀ =>
            F (List.zipWith (fun (p : Outcome × State) k => (postReorgJoinBranchHLLC fixedAbs S p.1 p.2).2 k) S K₀)
          | none => none
        | [] => none)
    | none => (S, F)

theorem symEvalStmtHLLC_of_joinBranchesHLLC {prog : Prog} {prog_hllc : HLLC.Prog} {fixedAbs : List AbsId}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {F : BranchCont} {K : List HLLC.Expr}
    {e : HLLC.Expr}
    (heval : ∀ K e, F K = some e → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (hF : (joinBranchesHLLC fixedAbs S F).2 K = some e) :
    SymEvalStmtHLLC prog prog_hllc Ω s (joinBranchesHLLC fixedAbs S F).1 K e := by
  unfold joinBranchesHLLC at hF ⊢
  by_cases hx : hasEarlyExitOrJump S = Bool.true
  · simp only [hx, ↓reduceIte] at hF ⊢
    exact heval K e hF
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hF ⊢
    cases hp : joinPlanHLLC? (postReorgJoinBranches fixedAbs S) with
    | none =>
      simp only [hp] at hF ⊢
      exact heval K e hF
    | some plan =>
      obtain ⟨Ω_J, Ks⟩ := plan
      simp only [hp] at hF ⊢
      obtain ⟨hKs, hunit⟩ := joinPlanHLLC?_spec hp
      cases K with
      | nil => simp at hF
      | cons k ks =>
        simp only at hF
        split at hF <;> try contradiction
        rename_i K₀ hasm
        have hlen := (assembleJoinConts_length hasm).1
        have h₂ := symEvalStmtHLLC_postReorg_map (prog_hllc := prog_hllc)
          (reorgHLLC_postReorgJoinBranchHLLC fixedAbs S)
          (by rw [hlen]; simp [postReorgJoinBranches]) (heval _ e hF)
        exact symEvalStmtHLLC_join_of_assembleJoinConts h₂ hKs hasm hunit

/-! ## Multi-Path Evaluator with HLLC Translation (`evalStmtAutoHLLC?`) -/

/-- Single-branch continuation assembler: exactly one post-continuation, transformed by `K₁`. -/
def singleCont (K₁ : ContT) : BranchCont :=
  fun K => match K with | [k] => some (K₁ k) | _ => none

/-- Wrap the assembler of a reorganized evaluation with the reorganization transformer `K_r`. -/
def reorgCont (K_r : ContT) (F : BranchCont) : BranchCont :=
  fun K => (F K).map K_r

/-- Multi-path symbolic statement evaluator (mirroring `evalStmtAutoCore?`, with branch
joins) computing the HLLC translation alongside the branch list: returns the branches `S` together
with the assembler `F` mapping one post-continuation per branch to the translated expression. -/
def evalStmtAutoHLLC? (fixedAbs : List AbsId) :
    Nat → Prog → State → Stmt → Var → Option (List (Outcome × State) × BranchCont)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, Ω, s, retVar =>
    match s with
    | .skip => some ([(.unit, Ω)], singleCont (fun k => k))
    | .panic => some ([(.panic, Ω)], singleCont (fun _ => .panic))
    | .brk i => some ([(.brk i, Ω)], singleCont (fun k => k))
    | .cont i => some ([(.cont i, Ω)], singleCont (fun k => k))
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret retVar with
      | some step =>
        match runReorgStepHLLC? Ω step with
        | some (Ω₁, K_r) =>
          match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ .ret retVar with
          | some (S', F') => some (S', reorgCont K_r F')
          | none => none
        | none => some ([(.ret, Ω)], singleCont (fun k => k))
      | none => some ([(.ret, Ω)], singleCont (fun k => k))
    | .seq s₀ s₁ =>
      match evalStmtAutoHLLC? fixedAbs fuel prog Ω s₀ retVar with
      | some (S₀, F₀) =>
        match evalContAutoHLLC? (fun Ω' => evalStmtAutoHLLC? fixedAbs fuel prog Ω' s₁ retVar) S₀ with
        | some (S, Fc) =>
          some (S, fun K => match Fc K with | some K₀ => F₀ K₀ | none => none)
        | none => none
      | none => none
    | .assign p rv =>
      match stepAssignHLLC? Ω p rv with
      | some (Ω', K_a) => some ([(.unit, Ω')], singleCont K_a)
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.assign p rv) retVar with
        | some step =>
          match runReorgStepHLLC? Ω step with
          | some (Ω₁, K_r) =>
            match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.assign p rv) retVar with
            | some (S', F') => some (S', reorgCont K_r F')
            | none => none
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some ([(.unit, Ω')], singleCont (fun k => k))
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.output p) retVar with
        | some step =>
          match runReorgStepHLLC? Ω step with
          | some (Ω₁, K_r) =>
            match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.output p) retVar with
            | some (S', F') => some (S', reorgCont K_r F')
            | none => none
          | none => none
        | none => none
    | .call dest fnName args =>
      match stepCallHLLC? prog Ω dest fnName args with
      | some (Ω', K_c) => some ([(.unit, Ω')], singleCont K_c)
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) retVar with
        | some step =>
          match runReorgStepHLLC? Ω step with
          | some (Ω₁, K_r) =>
            match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.call dest fnName args) retVar with
            | some (S', F') => some (S', reorgCont K_r F')
            | none => none
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      withNat Ω.nextSym fun σ_next =>
      match evalOp? Ω σ_next cond with
      | some (v, Ω') =>
        if Ω.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) => evalStmtAutoHLLC? fixedAbs fuel prog Ω' s₀ retVar
          | .lit (.bool Bool.false) => evalStmtAutoHLLC? fixedAbs fuel prog Ω' s₁ retVar
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              withNat σ fun σ =>
              match evalStmtAutoHLLC? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀ retVar,
                    evalStmtAutoHLLC? fixedAbs fuel prog (Ω'.substSymFast σ .false) s₁ retVar with
              | some (S₀, F₀), some (S₁, F₁) =>
                some (joinBranchesHLLC fixedAbs (S₀ ++ S₁) fun K =>
                  match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                  | some e₀, some e₁ => some (.ite (translateOperand Ω cond) e₀ e₁)
                  | _, _ => none)
              | _, _ => none
            | _ => none
        else none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) retVar with
        | some step =>
          match runReorgStepHLLC? Ω step with
          | some (Ω₁, K_r) =>
            match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.ite cond s₀ s₁) retVar with
            | some (S', F') => some (S', reorgCont K_r F')
            | none => none
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtAutoHLLC? fixedAbs fuel prog Ω s₀ retVar
        | .right _ _ => evalStmtAutoHLLC? fixedAbs fuel prog Ω s₁ retVar
        | .sym σ (.sum τ₀ τ₁) =>
          withNat σ fun σ =>
          withNat Ω.nextSym fun σ₀ =>
          withNat (σ₀ + 1) fun σ₁ =>
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAutoHLLC? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ retVar,
                  evalStmtAutoHLLC? fixedAbs fuel prog (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ retVar with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (joinBranchesHLLC fixedAbs (S₀ ++ S₁) fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some e₀, some e₁ =>
                  some (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁)
                | _, _ => none)
            | _, _ => none
          else none
        | _ =>
          match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) retVar with
          | some step =>
            match runReorgStepHLLC? Ω step with
            | some (Ω₁, K_r) =>
              match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁) retVar with
              | some (S', F') => some (S', reorgCont K_r F')
              | none => none
            | none => none
          | none => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) retVar with
        | some step =>
          match runReorgStepHLLC? Ω step with
          | some (Ω₁, K_r) =>
            match evalStmtAutoHLLC? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁) retVar with
            | some (S', F') => some (S', reorgCont K_r F')
            | none => none
          | none => none
        | none => none
    | .loop body =>
      match synthesizeLoopInvariant? fixedAbs
              (fun Ω_c => (evalStmtAutoHLLC? fixedAbs fuel prog Ω_c body retVar).map
                (fun (S_b, _) => S_b.map (fun p => (p.1, (postReorgLoopBranchHLLC fixedAbs Ω p.1 p.2).1)))) Ω with
      | some (Ω_inv, steps_init) =>
        match stateRelToTargetHLLC? Ω steps_init Ω_inv with
        | some K_init =>
          match evalStmtAutoHLLC? fixedAbs fuel prog Ω_inv body retVar with
          | some (S_body_raw, F_body) =>
            let S_body := S_body_raw.map (fun p => (p.1, (postReorgLoopBranchHLLC fixedAbs Ω p.1 p.2).1))
            let exit_branches := S_body.filter isExitBranch
            let relCont : State → Option ContT := fun Ω_body =>
              stateRelToTargetHLLC? Ω_body
                (solveLoopContSteps Ω_inv Ω_body (fastLoopContSteps fixedAbs Ω Ω_inv Ω_body)) Ω_inv
            match loopBodyContsHLLC Ω_inv exit_branches.length relCont S_body 0 with
            | some K_body =>
              match evalLoopContAuto? exit_branches with
              | some S =>
                some (S, fun K =>
                  if K.length == exit_branches.length then
                    match F_body (List.zipWith
                        (fun (p : Outcome × State) k => (postReorgLoopBranchHLLC fixedAbs Ω p.1 p.2).2 k)
                        S_body_raw K_body) with
                    | some e_body =>
                      some (K_init (buildLoopExpr Ω_inv.loopAccVars
                        (exit_branches.map (fun p => p.2.loopAccVars)) e_body K))
                    | none => none
                  else none)
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none

/-! ## Soundness of `evalStmtAutoHLLC?` against `SymEvalStmtHLLC` -/

theorem singleCont_eq_some {K₁ : ContT} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : singleCont K₁ K = some e) : ∃ k, K = [k] ∧ e = K₁ k := by
  unfold singleCont at h
  split at h <;> try contradiction
  rename_i k
  injection h with hEq
  exact ⟨k, rfl, hEq.symm⟩

theorem symEvalStmtHLLC_reorgCont {prog : Prog} {prog_hllc : HLLC.Prog} {Ω Ω₁ : State}
    {step : ReorgStep} {K_r : ContT} {s : Stmt} {S : List (Outcome × State)} {F' : BranchCont}
    {K : List HLLC.Expr} {e : HLLC.Expr}
    (hstep : runReorgStepHLLC? Ω step = some (Ω₁, K_r))
    (heval : ∀ e', F' K = some e' → SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e')
    (hF : reorgCont K_r F' K = some e) :
    SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  simp only [reorgCont, Option.map_eq_some_iff] at hF
  obtain ⟨e', he', rfl⟩ := hF
  exact .reorg (reorgHLLC_of_runReorgStepHLLC? hstep e') (heval e' he')

theorem symEvalStmtHLLC_output_of_stepOutput? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} (h : stepOutput? Ω p = some Ω') (k : HLLC.Expr) :
    SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω')] [k] k := by
  simp only [stepOutput?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)

theorem symEvalStmtHLLC_ite_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hcond : EvalOp .llbcSharp Ω op v Ω')
    (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ (K.drop n) e₁)
    (htys : Ω.envTypesPreserved Ω' = Bool.true) :
    SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) K
      (.ite (translateOperand Ω op) e₀ e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  rw [hK]
  exact .ifSymbolic hcond hsym heval₀ heval₁ htys

theorem symEvalStmtHLLC_matchSum_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hread : ReadPlace Ω .imm p v)
    (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ (K.drop n) e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K
      (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  rw [hK]
  exact .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁

/-- Soundness of `evalStmtAutoHLLC?`: every assembled translation is derivable in `SymEvalStmtHLLC`. -/
theorem symEvalStmtHLLC_of_evalStmtAutoHLLC? {fixedAbs : List AbsId} {fuel : Nat} {prog : Prog}
    {prog_hllc : HLLC.Prog} {retVar : Var} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    {F : BranchCont} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : evalStmtAutoHLLC? fixedAbs fuel prog Ω s retVar = some (S, F)) (hF : F K = some e) :
    SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  induction fuel generalizing Ω s S F K e with
  | zero => simp [evalStmtAutoHLLC?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAutoHLLC?] at h
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
      exact .skip Ω k
    | panic =>
      simp only [evalStmtAutoHLLC?] at h
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
      exact .panic Ω k
    | brk i =>
      simp only [evalStmtAutoHLLC?] at h
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
      exact .brk Ω i k
    | cont i =>
      simp only [evalStmtAutoHLLC?] at h
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
      exact .cont Ω i k
    | ret =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ K_r hstep
          split at h <;> try contradiction
          rename_i S' F' hnext
          injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
          exact symEvalStmtHLLC_reorgCont hstep (fun e' he' => ih hnext he') hF
        · injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
          obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
          exact .ret Ω k
      · injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
        exact .ret Ω k
    | seq s₀ s₁ =>
      simp only [evalStmtAutoHLLC?] at h
      split at h <;> try contradiction
      rename_i S₀ F₀ hs₀
      split at h <;> try contradiction
      rename_i S' Fc hcont
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      simp only at hF
      split at hF <;> try contradiction
      rename_i K₀ hK₀
      exact .seq (ih hs₀ hF)
        (symEvalContHLLC_of_evalContAutoHLLC? (fun _ _ _ _ _ h₁ hk => ih h₁ hk) hcont hK₀)
    | assign p rv =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' K_a hstep
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
        exact symEvalStmtHLLC_assign_of_stepAssignHLLC? hstep k
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ K_r hreorg
        split at h <;> try contradiction
        rename_i S' F' hnext
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
    | output p =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
        exact symEvalStmtHLLC_output_of_stepOutput? hstep k
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ K_r hreorg
        split at h <;> try contradiction
        rename_i S' F' hnext
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
    | call dest fnName args =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' K_c hstep
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        obtain ⟨k, rfl, he⟩ := singleCont_eq_some hF; rw [he]
        exact symEvalStmtHLLC_call_of_stepCallHLLC? hstep k
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ K_r hreorg
        split at h <;> try contradiction
        rename_i S' F' hnext
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
    | ite cond s₀ s₁ =>
      simp only [evalStmtAutoHLLC?, withNat_eq] at h
      split at h
      · rename_i v Ω' hcond
        split at h <;> try contradiction
        rename_i htys
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h hF) htys
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h hF) htys
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtHLLC_of_joinBranchesHLLC (fun K e hF => ?_) hF
          split at hF <;> try contradiction
          rename_i e₀ e₁ he₀ he₁
          injection hF with hEq; subst hEq
          have hs₀' := ih hs₀ he₀
          have hs₁' := ih hs₁ he₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_ite_symbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ K_r hreorg
        split at h <;> try contradiction
        rename_i S' F' hnext
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
    | matchSum p s₀ s₁ =>
      simp only [evalStmtAutoHLLC?, withNat_eq] at h
      split at h
      · rename_i v hrd
        split at h
        · rename_i v' τ₁ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h hF)
        · rename_i v' τ₀ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h hF)
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i hfresh
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtHLLC_of_joinBranchesHLLC (fun K e hF => ?_) hF
          split at hF <;> try contradiction
          rename_i e₀ e₁ he₀ he₁
          injection hF with hEq; subst hEq
          have hs₀' := ih hs₀ he₀
          have hs₁' := ih hs₁ he₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2)
            hs₀' hs₁'
        · split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i Ω₁ K_r hreorg
          split at h <;> try contradiction
          rename_i S' F' hnext
          injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
          exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ K_r hreorg
        split at h <;> try contradiction
        rename_i S' F' hnext
        injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
        exact symEvalStmtHLLC_reorgCont hreorg (fun e' he' => ih hnext he') hF
    | loop body =>
      simp only [evalStmtAutoHLLC?] at h
      split at h <;> try contradiction
      rename_i Ω_inv steps_init _
      split at h <;> try contradiction
      rename_i K_init hinit
      split at h <;> try contradiction
      rename_i S_body_raw F_body hbody
      split at h <;> try contradiction
      rename_i K_body hK_body
      split at h <;> try contradiction
      rename_i S_out hloopCont
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      simp only at hF
      split at hF <;> try contradiction
      rename_i hlenK
      split at hF <;> try contradiction
      rename_i e_body he_body
      injection hF with hEq; subst hEq
      simp only [beq_iff_eq] at hlenK
      have hbody' := symEvalStmtHLLC_postReorg_map (prog_hllc := prog_hllc)
        (reorgHLLC_postReorgLoopBranchHLLC fixedAbs Ω)
        (by rw [loopBodyContsHLLC_length hK_body]; simp) (ih hbody he_body)
      exact .loopFixpoint
        (stateRelHLLC_of_stateRelToTargetHLLC? hinit _)
        hbody'
        (loopBodyContsHLLC_length hK_body).symm
        (loopBodyContsHLLC_spec (fun _ _ hc k => stateRelHLLC_of_stateRelToTargetHLLC? hc k)
          hK_body [] rfl _ rfl)
        (fun _ _ hmem => (List.mem_filter.mp hmem).1)
        (symEvalLoopContHLLC_of_evalLoopContAuto? hloopCont hlenK)

/-! ## Function-Level Translation (`BorrowChecksHLLC`) -/

/-- Universal HLLC branch checker (mirrors `checkBranch`): returns the HLLC continuation of a
`panic` (`.panic`) or `return` branch (the `finalContHLLC` return expression transformed along
the `StateRel` steps found by `solveStateRelSteps` from `Ω'` to the final target state `Ω₁`). -/
def checkBranchHLLC? (fd : FunDecl) (Ω₀ : State) : Outcome × State → Option HLLC.Expr
  | (.panic, _) => some .panic
  | (.ret, Ω') =>
    withNat (max Ω₀.nextSym Ω'.nextSym) fun σ₀ =>
    withNat (max Ω₀.nextLoan Ω'.nextLoan) fun ℓ₀ =>
    match projOutputVal? Ω₀ σ₀ ℓ₀ fd.retTy, projOutputVal? Ω' σ₀ ℓ₀ fd.retTy with
    | some v_out, some v_out' =>
      if v_out == v_out' then
        let A_out_ret := projOutputAbs σ₀ ℓ₀ fd.retTy
        let A_sig : List RegionAbs :=
          (fd.regions.zip fd.regions).map (fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := A_out_ret ρ ++ fd.extAbs ρ })
        let Ω₁ := fd.finalSymState v_out A_sig
        match stateRelToTargetHLLC? Ω' (solveStateRelSteps Ω' Ω₁) Ω₁ with
        | some K => some (K (finalContHLLC fd fd.regions))
        | none => none
      else none
    | _, _ => none
  | _ => none

theorem branch_ok_of_checkBranchHLLC? {fd : FunDecl} {Ω₀ : State} {res : Outcome × State} {k : HLLC.Expr}
    (h : checkBranchHLLC? fd Ω₀ res = some k) :
    (∃ Ω', res = (.panic, Ω') ∧ k = .panic) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
      StateRelHLLC Ω' Ω₁ (finalContHLLC fd fd.regions) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchHLLC?] at h
  | panic =>
    simp only [checkBranchHLLC?, Option.some.injEq] at h
    exact Or.inl ⟨Ω', rfl, h.symm⟩
  | ret =>
    simp only [checkBranchHLLC?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v_out v_out' hout₀ hout'
    split at h <;> try contradiction
    rename_i hbeq
    have hv_eq : v_out = v_out' := eq_of_beq hbeq
    subst hv_eq
    split at h <;> try contradiction
    rename_i K hrel
    injection h with hEq; subst hEq
    exact Or.inr ⟨Ω', _, rfl,
      .mk (projOutput_of_projOutputVal? hout₀) (projOutput_of_projOutputVal? hout') rfl,
      stateRelHLLC_of_stateRelToTargetHLLC? hrel _⟩

/-- HLLC continuations for every branch of a function body (`checkBranchHLLC?` pointwise). -/
def finalContsHLLC? (fd : FunDecl) (Ω₀ : State) : List (Outcome × State) → Option (List HLLC.Expr)
  | [] => some []
  | res :: rest =>
    match checkBranchHLLC? fd Ω₀ res, finalContsHLLC? fd Ω₀ rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsHLLC?_spec {fd : FunDecl} {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr}
    (h : finalContsHLLC? fd Ω₀ S = some K) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω', S[i]'hi = (.panic, Ω') ∧ K[i]'(by omega) = .panic) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd fd.regions) (K[i]'(by omega))) := by
  induction S generalizing K with
  | nil =>
    simp only [finalContsHLLC?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    simp only [finalContsHLLC?] at h
    split at h <;> try contradiction
    rename_i k ks hk hks
    injection h with hEq; subst hEq
    obtain ⟨hlen, hrest⟩ := ih hks
    refine ⟨by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero =>
      rcases branch_ok_of_checkBranchHLLC? hk with ⟨Ω', hres, hk_eq⟩ | ⟨Ω', Ω₁, hres, hfinal, hrel⟩
      · exact Or.inl ⟨Ω', hres, hk_eq⟩
      · exact Or.inr ⟨Ω', Ω₁, hres, hfinal, hrel⟩
    | succ i' =>
      have := hrest i' (by simpa using hi)
      simpa using this

/-- Synthesize the translated HLLC function declaration for `fd`: symbolic execution from the
universal initial state (`fd.initStateAuto?`), per-branch final continuations (`finalContsHLLC?`),
entry wrapper `initSymWrapHLLC`, erased parameter types and `eraseReturnTy`. -/
def synthesizeFunDeclHLLC? (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Option HLLC.FunDecl :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if decide (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) &&
       decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) then
      match evalStmtAutoHLLC? fd.regions fuel prog Ω₀ fd.body fd.retVar with
      | some (S, F) =>
        match finalContsHLLC? fd Ω₀ S with
        | some K =>
          match F K with
          | some e_body =>
            some { name := fd.name
                   params := fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ))
                   retTy := eraseReturnTy fd
                   body := initSymWrapHLLC fd fd.regions paramVals Ω₀.abs e_body }
          | none => none
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksHLLC_of_synthesizeFunDeclHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {fuel : Nat}
    (h : synthesizeFunDeclHLLC? prog fd fuel = some fd_hllc) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclHLLC?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hregs
  split at h <;> try contradiction
  rename_i S F heval
  split at h <;> try contradiction
  rename_i K hK
  split at h <;> try contradiction
  rename_i e_body hF
  injection h with hEq; subst hEq
  obtain ⟨hlen, hbranches⟩ := finalContsHLLC?_spec hK
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀, S, K, e_body,
    initSym_of_initStateAuto? hinit,
    symEvalStmtHLLC_of_evalStmtAutoHLLC? heval hF,
    hlen, hregs.1, hregs.2, rfl, rfl, rfl, rfl, hbranches⟩

/-- Translate a single function declaration (the `_prog_hllc` argument is only a placeholder for
the program environment of the `BorrowChecksHLLC` judgment; the translation does not depend on it). -/
def translateFunDecl? (prog : Prog) (_prog_hllc : HLLC.Prog := []) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  synthesizeFunDeclHLLC? prog fd fuel

theorem borrowChecksHLLC_of_translateFunDecl? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDecl? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc :=
  borrowChecksHLLC_of_synthesizeFunDeclHLLC? h

/-- Helper to translate a list of function declarations from `fullProg`. -/
def translateProgAux? (fullProg : Prog) (prog_hllc : HLLC.Prog) (fuel : Nat) : Prog → Option HLLC.Prog
  | [] => some []
  | fd :: fds =>
    match translateFunDecl? fullProg prog_hllc fd fuel with
    | some fd_hllc =>
      match translateProgAux? fullProg prog_hllc fuel fds with
      | some fds_hllc => some (fd_hllc :: fds_hllc)
      | none => none
    | none => none

/-- Translate an entire LLBC program into an unsimplified HLLC program. -/
def translateProgRaw? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fuel : Nat := 200) : Option HLLC.Prog :=
  translateProgAux? prog prog_hllc fuel prog

/-- Translate an entire LLBC program into a simplified HLLC program. -/
def translateProg? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fuel : Nat := 200) : Option HLLC.Prog :=
  (translateProgRaw? prog prog_hllc fuel).map HLLC.simplifyProg

theorem borrowChecksProgHLLC_singleton {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC [fd] [fd_hllc] fd fd_hllc) :
    ∀ fd' ∈ [fd], ∃ fd'_hllc ∈ [fd_hllc], BorrowChecksHLLC [fd] [fd_hllc] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact ⟨fd_hllc, List.mem_singleton_self _, hbc⟩

theorem borrowChecksProgHLLC_pair {fd₁ fd₂ : FunDecl} {fd_hllc₁ fd_hllc₂ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₂ fd_hllc₂) :
    ∀ fd' ∈ [fd₁, fd₂], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂], BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩

theorem borrowChecksProgHLLC_triple {fd₁ fd₂ fd₃ : FunDecl} {fd_hllc₁ fd_hllc₂ fd_hllc₃ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₂ fd_hllc₂)
    (h₃ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₃ fd_hllc₃) :
    ∀ fd' ∈ [fd₁, fd₂, fd₃], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂, fd_hllc₃],
      BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩
  · exact ⟨fd_hllc₃, by simp, h₃⟩

theorem forall₂_borrowChecksHLLC_of_translateProgAux? {fullProg : Prog} {p_env : HLLC.Prog} {fuel : Nat}
    {fds : Prog} {fds_hllc : HLLC.Prog}
    (h : translateProgAux? fullProg p_env fuel fds = some fds_hllc) :
    List.Forall₂ (BorrowChecksHLLC fullProg p_env) fds fds_hllc := by
  induction fds generalizing fds_hllc with
  | nil =>
    simp only [translateProgAux?] at h
    injection h with hEq; subst hEq
    exact .nil
  | cons hd tl ih =>
    simp only [translateProgAux?] at h
    split at h <;> try contradiction
    rename_i hd_hllc hhd
    split at h <;> try contradiction
    rename_i tl_hllc htl
    injection h with hEq; subst hEq
    exact .cons (borrowChecksHLLC_of_translateFunDecl? fuel hhd) (ih htl)

theorem forall₂_borrowChecksHLLC_of_translateProgRaw? {prog : Prog} {prog_hllc_raw : HLLC.Prog} {fuel : Nat}
    (h : translateProgRaw? prog prog_hllc_raw fuel = some prog_hllc_raw) :
    List.Forall₂ (BorrowChecksHLLC prog prog_hllc_raw) prog prog_hllc_raw :=
  forall₂_borrowChecksHLLC_of_translateProgAux? h

/-- Top-level theorem establishing that any unsimplified HLLC program produced by `translateProgRaw?`
is unconditionally well-typed (`HLLC.ProgWellTyped`). -/
theorem progWellTyped_of_translateProgRaw? (prog : Prog) {prog_hllc_raw : HLLC.Prog} (fuel : Nat := 200)
    (h : translateProgRaw? prog prog_hllc_raw fuel = some prog_hllc_raw := by rfl) :
    HLLC.ProgWellTyped prog_hllc_raw :=
  progWellTyped_of_borrowChecksHLLC (forall₂_borrowChecksHLLC_of_translateProgRaw? h)

/-- Top-level theorem establishing that any simplified HLLC program produced by `translateProg?`
is unconditionally well-typed (`HLLC.ProgWellTyped`). -/
theorem progWellTyped_of_translateProg? (prog : Prog) {prog_hllc : HLLC.Prog} {prog_hllc_raw : HLLC.Prog}
    (fuel : Nat := 200)
    (hraw : translateProgRaw? prog prog_hllc_raw fuel = some prog_hllc_raw := by rfl)
    (hsimp : prog_hllc = HLLC.simplifyProg prog_hllc_raw := by rfl) :
    HLLC.ProgWellTyped prog_hllc := by
  subst hsimp
  exact HLLC.simplifyProg_wellTyped (progWellTyped_of_translateProgRaw? prog (fuel := fuel) hraw)

end LeanDev.LLBCSharp
