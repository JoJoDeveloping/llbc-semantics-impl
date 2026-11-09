/-
  Core infrastructure for the HLLC-tracking call-framed forward simulation
  (`LLBC# → LLBC+` with typed HLLC expression equivalence, Lemma D.5 + §5.1 evaluation clauses):
  1. `FramedHLLCCtx`: bundled call-framed simulation context.
  2. `FwdSimHLLCGoal` / `FwdSimHLLCContGoal`: the statement and continuation motives.
  3. Combinators on `FramedSimStepOutcomeHLLC` (`map_stmt`, `of_reorgStar`, `map_expr`, `map_index`, ...).
  4. Leaf-typing (`ContsWellTyped`) and `SynthCont` list helpers.
-/
import LeanDev.LLBCSharp.Reorg.Preservation
import LeanDev.LLBCSharp.CallFraming.IfSymbolic
import LeanDev.LLBCSharp.HLLC.BridgeCallSim
import LeanDev.LLBCSharp.HLLC.SimulationHLLCCont

namespace LeanDev.LLBCSharp

/-! ## 1. Call-framed HLLC simulation context -/

/-- Call-framed HLLC-tracking simulation context: the concrete `LLBC+` state `S_l` is related to the
    HLLC-tracked state `S_fr` whose symbolic state is the frame `Ω_f` joined with `Ω_r[sub]`. -/
structure FramedHLLCCtx (prog_hllc : HLLC.Prog) (Ω_f Ω_init : State) (sub : IdSubst)
    (S_l S_fr : EnvState) (Ω_r : State) : Prop where
  conc : S_l.isConcrete
  wf : S_l.WF
  dom : ∀ x : Var, Ω_r (.var x) = none ↔ Ω_init (.var x) = none
  inv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_r
  Ω_eq : S_fr.Ω = Ω_f.union (Ω_r.applySubst sub)
  sem : S_fr.TypedSemWF prog_hllc
  rel : StateRelEnv S_l S_fr

/-- Statement motive of the HLLC-tracking forward simulation. -/
def FwdSimHLLCGoal (prog : Prog) (prog_hllc : HLLC.Prog) (n : Nat) (Ω_f Ω_init : State) (sub : IdSubst)
    (Ω_r : State) (s : Stmt) (S : List (Outcome × State)) (K : List HLLC.Expr) (e : HLLC.Expr) : Prop :=
  ∀ (τ_out : HLLC.Ty) (S_l S_fr : EnvState), FramedHLLCCtx prog_hllc Ω_f Ω_init sub S_l S_fr Ω_r →
    ContsWellTyped prog_hllc S K τ_out → (∀ k ∈ K, SynthCont k) →
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S K e τ_out

/-- Continuation motive of the HLLC-tracking forward simulation (`SymEvalContHLLC S₀ s₁ S K K₀`):
    branch `i` of `S₀` either runs `s₁` (if `.unit`) or passes through to `S`/`K` with its continuation. -/
def FwdSimHLLCContGoal (prog : Prog) (prog_hllc : HLLC.Prog) (n : Nat) (Ω_f Ω_init : State) (sub : IdSubst)
    (S₀ : List (Outcome × State)) (s₁ : Stmt) (S : List (Outcome × State)) (K K₀ : List HLLC.Expr) : Prop :=
  ∀ (i : Nat) (hi : i < S₀.length) (hiK : i < K₀.length) (τ_out : HLLC.Ty) (S₁_l S₁_fr : EnvState),
    FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr (S₀[i]'hi).2 →
    ContsWellTyped prog_hllc S K τ_out → (∀ k ∈ K, SynthCont k) →
    ((S₀[i]'hi).1 = .unit →
      FramedSimStepOutcomeHLLC prog prog_hllc n S₁_l S₁_fr Ω_f sub s₁ S K (K₀[i]'hiK) τ_out) ∧
    ((S₀[i]'hi).1 ≠ .unit → ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = S₀[i]'hi ∧ K[j]'hjK = K₀[i]'hiK)

/-- Fuel induction hypothesis: the full simulation statement at fuel `k`, for every call frame. -/
def FwdSimHLLCFuelIH (prog : Prog) (prog_hllc : HLLC.Prog) (k : Nat) : Prop :=
  ∀ {Ω_f Ω_init : State} {sub : IdSubst}, CallFrameSubst sub Ω_init Ω_f → sub.OrderPreserving →
    ∀ {Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr},
      SymEvalStmtHLLC prog prog_hllc Ω_r s S K e → FwdSimHLLCGoal prog prog_hllc k Ω_f Ω_init sub Ω_r s S K e

/-! ## 2. Context helpers -/

theorem FramedHLLCCtx.of_done {prog : Prog} {prog_hllc : HLLC.Prog} {Ω_f Ω_init Ω₀ Ω₁ : State} {sub : IdSubst}
    {S_l S_fr S₁_l S₁_fr : EnvState} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {r : Outcome} (hctx : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S_l S_fr Ω₀)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω₀ s S K e) (hmem : (r, Ω₁) ∈ S)
    (hS₁_l : S₁_l.isConcrete) (hS₁_wf : S₁_l.WF) (hΩ : S₁_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S₁_fr.TypedSemWF prog_hllc) (hrel : StateRelEnv S₁_l S₁_fr) :
    FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr Ω₁ :=
  ⟨hS₁_l, hS₁_wf, fun x => (heval.var_none_iff hmem x).trans (hctx.dom x),
   fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval (hctx.inv ℓ hnf) hmem, hΩ, hsem, hrel⟩

/-- Root continuation typing from leaf typing. -/
theorem contWellTyped_of_contsWellTyped {prog : Prog} {prog_hllc : HLLC.Prog} (hsig : ProgSigsMatch prog prog_hllc)
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ_out : HLLC.Ty}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) (hK : ContsWellTyped prog_hllc S K τ_out) :
    ContWellTyped prog_hllc Ω e τ_out :=
  fun _ hw => symEvalStmtHLLC_hasType hsig heval hK hw

/-- Framed root continuation typing at the HLLC-tracked state of a context. -/
theorem FramedHLLCCtx.contWellTyped_fr {prog : Prog} {prog_hllc : HLLC.Prog} {Ω_f Ω_init Ω_r : State} {sub : IdSubst}
    {S_l S_fr : EnvState} (hctx : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S_l S_fr Ω_r) (hinj : sub.Injective)
    (hsig : ProgSigsMatch prog prog_hllc) {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {τ_out : HLLC.Ty} (heval : SymEvalStmtHLLC prog prog_hllc Ω_r s S K e) (hK : ContsWellTyped prog_hllc S K τ_out) :
    ContWellTyped prog_hllc S_fr.Ω (e.applySubst sub) τ_out := by
  rw [hctx.Ω_eq]; exact (contWellTyped_of_contsWellTyped hsig heval hK).frame_applySubst hinj Ω_f

/-! ## 3. Combinators on `FramedSimStepOutcomeHLLC` -/

theorem FramedSimStepOutcomeHLLC.map_stmt {prog : Prog} {prog_hllc : HLLC.Prog} {n n' : Nat}
    {S_l S'_l S_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s s' : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S'_l S_fr Ω_f sub s S K e τ)
    (hmap : ∀ res, StepEvalStmtEnv .llbcPlus prog n S'_l s res → StepEvalStmtEnv .llbcPlus prog n' S_l s' res) :
    FramedSimStepOutcomeHLLC prog prog_hllc n' S_l S_fr Ω_f sub s' S K e τ := by
  rcases h with hdiv | ⟨⟨S₁_l, hpanic⟩, hp⟩ | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval, hrest⟩
  · exact Or.inl (hmap _ hdiv)
  · exact Or.inr (Or.inl ⟨⟨S₁_l, hmap _ hpanic⟩, hp⟩)
  · exact Or.inr (Or.inr ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, hmap _ heval, hrest⟩)

theorem FramedSimStepOutcomeHLLC.of_reorgStar {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {S₀_l S₁_l S_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hreorg : ReorgStarEnv .llbcPlus S₀_l S₁_l)
    (h : FramedSimStepOutcomeHLLC prog prog_hllc (k + 1) S₁_l S_fr Ω_f sub s S K e τ) :
    FramedSimStepOutcomeHLLC prog prog_hllc (k + 1) S₀_l S_fr Ω_f sub s S K e τ :=
  h.map_stmt fun _ heval => heval.reorgStar hreorg

theorem FramedSimStepOutcomeHLLC.map_expr {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {S_l S_fr S'_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e e' : HLLC.Expr} {τ : HLLC.Ty}
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S_l S'_fr Ω_f sub s S K e' τ)
    (hteq : TypedEvalEquiv prog_hllc τ ((e.applySubst sub).substMany S_fr.ρ) ((e'.applySubst sub).substMany S'_fr.ρ))
    (hback : ∀ B ∈ Ω_f.abs, S'_fr.ρ.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId)) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S K e τ := by
  rcases h with hdiv | ⟨hpanic, hp⟩ | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval, hΩ, hsem, hrel, hb, hteq'⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl ⟨hpanic, hteq.panic_iff.mpr hp⟩)
  · exact Or.inr (Or.inr ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval, hΩ, hsem, hrel,
      fun B hB => (hb B hB).trans (hback B hB), hteq.trans hteq'⟩)

theorem FramedSimStepOutcomeHLLC.map_index {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {S_l S_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s : Stmt}
    {S S' : List (Outcome × State)} {K K' : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S K e τ)
    (hmap : ∀ (i : Nat) (hi : i < S.length) (hiK : i < K.length),
      ∃ (j : Nat) (hj : j < S'.length) (hjK : j < K'.length), S'[j]'hj = S[i]'hi ∧ K'[j]'hjK = K[i]'hiK) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S' K' e τ := by
  rcases h with hdiv | hpanic | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval, hΩ, hsem, hrel, hb, hteq⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · obtain ⟨j, hj, hjK, hS, hK⟩ := hmap i hi hiK
    exact Or.inr (Or.inr ⟨r, S₁_l, j, hj, hjK, S₁_fr, hr, by rw [hS]; exact hri, heval, by rw [hS]; exact hΩ,
      hsem, hrel, hb, by rw [hK]; exact hteq⟩)

theorem FramedSimStepOutcomeHLLC.append_left {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {S_l S_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S₀ K₀ e τ) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s (S₀ ++ S₁) (K₀ ++ K₁) e τ :=
  h.map_index fun i hi hiK => ⟨i, by simp; omega, by simp; omega,
    by simp [List.getElem_append_left hi], by simp [List.getElem_append_left hiK]⟩

theorem FramedSimStepOutcomeHLLC.append_right {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {S_l S_fr : EnvState} {Ω_f : State} {sub : IdSubst} {s : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hlen : S₀.length = K₀.length)
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S₁ K₁ e τ) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s (S₀ ++ S₁) (K₀ ++ K₁) e τ :=
  h.map_index fun i hi hiK => ⟨S₀.length + i, by simp; omega, by simp; omega,
    by simp [List.getElem_append_right (Nat.le_add_right S₀.length i)],
    by simp [hlen, List.getElem_append_right (Nat.le_add_right K₀.length i)]⟩

/-- Typed self-equivalence of a continuation across two environments agreeing on its live variables. -/
theorem typedEvalEquiv_of_substMany_eq {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc, (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S'_fr : EnvState} {ρ : HLLCEnv} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hsem : S'_fr.TypedSemWF prog_hllc) (hk : SynthCont k) (hwt : ContWellTyped prog_hllc S'_fr.Ω k τ)
    (heq : k.substMany ρ = k.substMany S'_fr.ρ) :
    TypedEvalEquiv prog_hllc τ (k.substMany ρ) (k.substMany S'_fr.ρ) := by
  rw [heq]; exact hsem.typedEvalEquiv_refl hprog hprog_fo hk hwt

/-- Transport an outcome across an HLLC environment step `S_fr → S'_fr` that preserves all live
    variable bindings of the (unchanged) continuation `e`. -/
theorem FramedSimStepOutcomeHLLC.map_env {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc, (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S_l S_fr S'_fr : EnvState} {Ω_f : State} {sub : IdSubst} (hinj : sub.Injective) {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    (h : FramedSimStepOutcomeHLLC prog prog_hllc n S_l S'_fr Ω_f sub s S K e τ)
    (hsem' : S'_fr.TypedSemWF prog_hllc) (hk : SynthCont e) (hwt : ContWellTyped prog_hllc S'_fr.Ω (e.applySubst sub) τ)
    (hid : ∀ id, S'_fr.ρ.lookup? (identToHLLC id) = S_fr.ρ.lookup? (identToHLLC id))
    (hsym : ∀ σ, ¬ S'_fr.Ω.FreshSym σ → S'_fr.ρ.lookup? (symVar σ) = S_fr.ρ.lookup? (symVar σ))
    (hback : ∀ b, S'_fr.ρ.lookup? (backVar b) = S_fr.ρ.lookup? (backVar b)) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s S K e τ :=
  h.map_expr (typedEvalEquiv_of_substMany_eq hprog hprog_fo hsem' (hk.applySubst hinj) hwt
      (hwt.substMany_eq_of_live_eq hsem'.wf.wf_Ω (fun id _ _ _ => (hid id).symm) (fun σ hnf => (hsym σ hnf).symm)
        (fun A _ => (hback A.absId).symm)))
    (fun B _ => hback B.absId)

/-- Single-branch terminal outcome with unchanged HLLC-tracked state (`skip`, `ret`, `brk`, `cont`, `output`). -/
theorem FramedSimStepOutcomeHLLC.single {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc, (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S_l S₁_l S_fr : EnvState} {Ω_f Ω_init Ω_r : State} {sub : IdSubst} (hinj : sub.Injective) {s : Stmt}
    {r : Outcome} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hctx : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S_fr Ω_r) (hr : r ≠ .panic)
    (heval : StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l))
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω_r k τ) :
    FramedSimStepOutcomeHLLC prog prog_hllc n S_l S_fr Ω_f sub s [(r, Ω_r)] [k] k τ :=
  Or.inr (Or.inr ⟨r, S₁_l, 0, by simp, by simp, S_fr, hr, rfl, heval, hctx.Ω_eq, hctx.sem, hctx.rel, fun _ _ => rfl,
    hctx.sem.typedEvalEquiv_refl hprog hprog_fo (hk.applySubst hinj)
      (by rw [hctx.Ω_eq]; exact hwt.frame_applySubst hinj Ω_f)⟩)

/-! ## 4. Leaf typing and synthesis list helpers -/

theorem ContsWellTyped.head' {prog_hllc : HLLC.Prog} {r : Outcome} {Ω : State}
    {S : List (Outcome × State)} {k : HLLC.Expr} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc ((r, Ω) :: S) (k :: K) τ_out) : ContWellTyped prog_hllc Ω k τ_out :=
  h 0 (by simp) (by simp)

theorem ContsWellTyped.tail' {prog_hllc : HLLC.Prog} {p : Outcome × State}
    {S : List (Outcome × State)} {k : HLLC.Expr} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc (p :: S) (k :: K) τ_out) : ContsWellTyped prog_hllc S K τ_out :=
  fun i hi hiK => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hiK)

theorem ContsWellTyped.append_left' {prog_hllc : HLLC.Prog}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc (S₀ ++ S₁) (K₀ ++ K₁) τ_out) : ContsWellTyped prog_hllc S₀ K₀ τ_out := by
  intro i hi hiK Γ_i hw_i
  have h0 := h i (by simp; omega) (by simp; omega) Γ_i (by simpa [List.getElem_append_left hi] using hw_i)
  simpa [List.getElem_append_left hiK] using h0

theorem ContsWellTyped.append_right' {prog_hllc : HLLC.Prog}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc (S₀ ++ S₁) (K₀ ++ K₁) τ_out) (hlen₀ : S₀.length = K₀.length) :
    ContsWellTyped prog_hllc S₁ K₁ τ_out := by
  intro i hi hiK Γ_i hw_i
  have hS : (S₀ ++ S₁)[S₀.length + i]'(by simp; omega) = S₁[i]'hi := by
    rw [List.getElem_append_right (by omega)]; simp
  have hK : (K₀ ++ K₁)[S₀.length + i]'(by simp [hlen₀]; omega) = K₁[i]'hiK := by
    rw [List.getElem_append_right (by omega)]; simp [hlen₀]
  have h0 := h (S₀.length + i) (by simp; omega) (by simp [hlen₀]; omega) Γ_i (by rwa [hS])
  rwa [hK] at h0

/-- Leaf typing at an index, as a `ContWellTyped` fact. -/
theorem ContsWellTyped.at {prog_hllc : HLLC.Prog} {S : List (Outcome × State)} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc S K τ_out) (i : Nat) (hi : i < S.length) (hiK : i < K.length) :
    ContWellTyped prog_hllc (S[i]'hi).2 (K[i]'hiK) τ_out :=
  h i hi hiK

theorem synthConts_append_left {K₀ K₁ : List HLLC.Expr} (h : ∀ k ∈ K₀ ++ K₁, SynthCont k) : ∀ k ∈ K₀, SynthCont k :=
  fun k hk => h k (List.mem_append_left K₁ hk)

theorem synthConts_append_right {K₀ K₁ : List HLLC.Expr} (h : ∀ k ∈ K₀ ++ K₁, SynthCont k) : ∀ k ∈ K₁, SynthCont k :=
  fun k hk => h k (List.mem_append_right K₀ hk)

theorem synthConts_tail {k₀ : HLLC.Expr} {K : List HLLC.Expr} (h : ∀ k ∈ k₀ :: K, SynthCont k) : ∀ k ∈ K, SynthCont k :=
  fun k hk => h k (List.mem_cons_of_mem k₀ hk)

theorem synthConts_at {K : List HLLC.Expr} (h : ∀ k ∈ K, SynthCont k) (i : Nat) (hi : i < K.length) :
    SynthCont (K[i]'hi) :=
  h _ (List.getElem_mem hi)

end LeanDev.LLBCSharp
