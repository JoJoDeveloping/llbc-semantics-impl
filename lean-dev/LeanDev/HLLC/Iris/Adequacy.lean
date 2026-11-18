/-
  Adequacy of the Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC`
  with respect to `HLLC.StepEval` (`LeanDev/HLLC/Iris/Adequacy.lean`), plus End-to-End Examples.

  Proves:
  1. **Internal `IProp GF` Big-Step Inversion (`wp_stepEval`)**: for any `[InvGS_gen hlc GF]`
     and mask `E : CoPset`, if `StepEval prog n e res` terminates with `RtVal.ofResult? res = some r`,
     then `wp E prog e Φ ⊢ |={E}=> Φ r`.
  2. **Stuck-Freedom & Partial Correctness Adequacy (`wp_adequacy_safe_gen`, `wp_adequacy_gen`,
     `wp_adequacy_val_gen`, `wp_adequacy_safe`, `wp_adequacy`, `wp_adequacy_val`)**: lifts closed
     `IProp GF` proofs of `wp E prog e` (under `[InvGpreS GF]`, specialized to `InvGF` at `E := ⊤`)
     to pure meta-level properties of `StepEval prog n e` via `Iris.fupd_soundness` +
     `UPred.pure_soundness`.
  3. **Concrete Examples** (using the stepping tactics `wp_pures`, `wp_bind`, `wp_call`, `wp_apply`
     from `LeanDev.HLLC.Iris.Tactics`): straight-line substitution, panic bubbling, a countdown
     `loop` verified via `wp_loop_pure_inv` / `wp_loop_inv'` (no `▷`), recursive `sumTo` verified
     via `wp_call_coind` (no `▷`), spec chaining through `let` and evaluation contexts, and
     mid-step `imod` on `|={E}=>` / `|==>` with `∅ ⊆ E` mask lifting.
-/
import LeanDev.HLLC.Iris.WeakestPre
import LeanDev.HLLC.Iris.Tactics
import Iris.Algebra
import Iris.Instances.UPred
import Iris.Instances.IProp
import Iris.Instances.Lib.FUpd

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Pure Helpers on `StepEvalArgs` and `RtVal.ofResult?` -/

theorem stepEvalArgs_inl_isAbort {prog : Prog} {n : Nat} {es : List Expr} {res : Result}
    (h : StepEvalArgs prog n es (.inl res)) : res.isAbort := by
  induction es with
  | nil => cases h
  | cons _ _ ih =>
    cases h with
    | consAbortHead _ habort => exact habort
    | consAbortTail _ hrest => exact ih hrest

theorem ofResult?_of_isAbort {res : Result} {r : RtVal}
    (habort : res.isAbort) (hr : RtVal.ofResult? res = some r) :
    res = .panic ∧ r = .panic := by
  cases res with
  | val _ => cases habort
  | div => cases hr
  | panic => cases hr; exact ⟨rfl, rfl⟩

/-! ## 2. Internal `IProp GF` Big-Step Inversion (`wp_stepEval` & `wpArgs_stepEvalArgs`) -/

section BigStepInversion

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset} {prog : Prog}

/-- Opaque Prop wrapper around `P ⊢ Q` so Lean's mutual well-founded equation compiler never
    runs `whnf` on `BIBase.Entails` over `IProp GF`. -/
private structure Hold (P Q : IProp GF) : Prop where
  out : P ⊢ Q

private def HoldArgs (E : CoPset) (prog : Prog) (es : List Expr) (out : Result ⊕ List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : Prop :=
  match out with
  | .inr vs => Hold (wpArgs E prog es Φ_panic K_vals) iprop(|={E}=> K_vals vs)
  | .inl res =>
      RtVal.ofResult? res = some .panic →
        Hold (wpArgs E prog es Φ_panic K_vals) iprop(|={E}=> Φ_panic .panic)

mutual
  private theorem wp_stepEval_succ {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {r : RtVal} (Φ : Post GF),
        StepEval prog m e res → RtVal.ofResult? res = some r → wp E prog e Φ ⊢ |={E}=> Φ r)
      {e : Expr} {res : Result} {r : RtVal}
      (heval : StepEval prog (m + 1) e res)
      (Φ : Post GF) (hr : RtVal.ofResult? res = some r) :
      Hold (wp E prog e Φ) iprop(|={E}=> Φ r) := by
    match heval with
    | .val _ v =>
        cases hr; refine ⟨?_⟩; rw [wp_val]
    | .lam _ x body =>
        cases hr; refine ⟨?_⟩; rw [wp_lam]
    | .panic _ =>
        cases hr; refine ⟨?_⟩; rw [wp_panic]
    | .unopVal he hop =>
        cases hr; refine ⟨?_⟩; rw [wp_unop]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        simp only [bindVal_val, hop, fupd_idem_eq]
        exact .rfl
    | .unopAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_unop]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .binopVal he₀ he₁ hop =>
        cases hr; refine ⟨?_⟩; rw [wp_binop]
        refine (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        refine (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans ?_
        simp only [bindVal_val, hop, fupd_idem_eq]
        exact .rfl
    | .binopAbortLeft he₀ habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_binop]
        exact (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans .rfl
    | .binopAbortRight he₀ he₁ habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_binop]
        refine (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans .rfl
    | .pairVal he₀ he₁ =>
        cases hr; refine ⟨?_⟩; rw [wp_pair]
        refine (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        refine (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .pairAbortLeft he₀ habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_pair]
        exact (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans .rfl
    | .pairAbortRight he₀ he₁ habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_pair]
        refine (wp_stepEval_succ ih_fuel he₀ _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans .rfl
    | .fstVal he =>
        cases hr; refine ⟨?_⟩; rw [wp_fst]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .fstAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_fst]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .sndVal he =>
        cases hr; refine ⟨?_⟩; rw [wp_snd]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .sndAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_snd]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .inlVal he =>
        cases hr; refine ⟨?_⟩; rw [wp_inl]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .inlAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_inl]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .inrVal he =>
        cases hr; refine ⟨?_⟩; rw [wp_inr]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .inrAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_inr]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .matchInl he hbranch =>
        refine ⟨?_⟩; rw [wp_matchSum]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel hbranch Φ hr).out
    | .matchInr he hbranch =>
        refine ⟨?_⟩; rw [wp_matchSum]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel hbranch Φ hr).out
    | .matchAbort he habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_matchSum]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .iteTrue hc ht =>
        refine ⟨?_⟩; rw [wp_ite]
        refine (wp_stepEval_succ ih_fuel hc _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel ht Φ hr).out
    | .iteFalse hc he =>
        refine ⟨?_⟩; rw [wp_ite]
        refine (wp_stepEval_succ ih_fuel hc _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel he Φ hr).out
    | .iteAbort hc habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_ite]
        exact (wp_stepEval_succ ih_fuel hc _ rfl).out.trans .rfl
    | .letVal he₁ he₂ =>
        refine ⟨?_⟩; rw [wp_letIn]
        refine (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel he₂ Φ hr).out
    | .letAbort he₁ habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_letIn]
        exact (wp_stepEval_succ ih_fuel he₁ _ rfl).out.trans .rfl
    | .appVal hef hea hbody =>
        refine ⟨?_⟩; rw [wp_app]
        refine (wp_stepEval_succ ih_fuel hef _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        refine (wp_stepEval_succ ih_fuel hea _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact ih_fuel Φ hbody hr
    | .appAbortFn hef habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_app]
        exact (wp_stepEval_succ ih_fuel hef _ rfl).out.trans .rfl
    | .appAbortArg hef hea habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_app]
        refine (wp_stepEval_succ ih_fuel hef _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel hea _ rfl).out.trans .rfl
    | .callVal hargs hfind hlen hbody =>
        refine ⟨?_⟩; rw [wp_call]
        refine (wpArgs_stepEvalArgs_succ ih_fuel hargs Φ _).out.trans ?_
        simp only [hfind, hlen, ↓reduceIte, fupd_wp]
        exact ih_fuel Φ hbody hr
    | .callAbortArgs hargs =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort (stepEvalArgs_inl_isAbort hargs) hr
        refine ⟨?_⟩; rw [wp_call]
        exact (wpArgs_stepEvalArgs_succ ih_fuel hargs Φ _ rfl).out
    | .loopBreak hinit hbody =>
        cases hr; refine ⟨?_⟩; rw [wp_loop]
        refine (wp_stepEval_succ ih_fuel hinit _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        refine (wp_stepEval_succ ih_fuel hbody _ rfl).out.trans ?_
        simp only [bindVal_val, fupd_idem_eq]
        exact .rfl
    | .loopContinue hinit hbody hrest =>
        refine ⟨?_⟩; rw [wp_loop]
        refine (wp_stepEval_succ ih_fuel hinit _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        refine (wp_stepEval_succ ih_fuel hbody _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact ih_fuel Φ hrest hr
    | .loopInitAbort hinit habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_loop]
        exact (wp_stepEval_succ ih_fuel hinit _ rfl).out.trans .rfl
    | .loopBodyAbort hinit hbody habort =>
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wp_loop]
        refine (wp_stepEval_succ ih_fuel hinit _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wp]
        exact (wp_stepEval_succ ih_fuel hbody _ rfl).out.trans .rfl
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wpArgs_stepEvalArgs_succ {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {r : RtVal} (Φ : Post GF),
        StepEval prog m e res → RtVal.ofResult? res = some r → wp E prog e Φ ⊢ |={E}=> Φ r)
      {es : List Expr} {out : Result ⊕ List Val}
      (heval : StepEvalArgs prog (m + 1) es out)
      (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      HoldArgs E prog es out Φ_panic K_vals := by
    match heval with
    | .nil _ =>
        refine ⟨?_⟩; rw [wpArgs_nil]
    | .consVal he hes =>
        refine ⟨?_⟩; rw [wpArgs_cons]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wpArgs]
        exact (wpArgs_stepEvalArgs_succ ih_fuel hes Φ_panic _).out
    | .consAbortHead he habort =>
        intro hr
        obtain ⟨rfl, _⟩ := ofResult?_of_isAbort habort hr
        refine ⟨?_⟩; rw [wpArgs_cons]
        exact (wp_stepEval_succ ih_fuel he _ rfl).out.trans .rfl
    | .consAbortTail he hes =>
        intro hr
        obtain ⟨rfl, _⟩ := ofResult?_of_isAbort (stepEvalArgs_inl_isAbort hes) hr
        refine ⟨?_⟩; rw [wpArgs_cons]
        refine (wp_stepEval_succ ih_fuel he _ rfl).out.trans ?_
        dsimp only [bindVal]; rw [fupd_wpArgs]
        exact (wpArgs_stepEvalArgs_succ ih_fuel hes Φ_panic _ rfl).out
  termination_by synSizeList es
  decreasing_by
    all_goals
      simp_wf
      simp only [synSizeList]
      omega
end

/-- **Internal `IProp GF` Big-Step Soundness (`wp_stepEval`)**:
    if `StepEval prog n e res` terminates with `RtVal.ofResult? res = some r`,
    then `wp E prog e Φ ⊢ |={E}=> Φ r`. -/
theorem wp_stepEval {n : Nat} {e : Expr} {res : Result} (heval : StepEval prog n e res) :
    ∀ {r : RtVal} (Φ : Post GF), RtVal.ofResult? res = some r →
      wp E prog e Φ ⊢ |={E}=> Φ r := by
  induction n generalizing e res with
  | zero =>
    cases heval
    intro _ _ hr; cases hr
  | succ m ih =>
    intro r Φ hr
    exact (wp_stepEval_succ (fun Ψ he hres => ih he Ψ hres) heval Φ hr).out

/-- Companion big-step inversion lemma for `StepEvalArgs`. -/
theorem wpArgs_stepEvalArgs {n : Nat} {es : List Expr} {out : Result ⊕ List Val}
    (heval : StepEvalArgs prog n es out)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    match out with
    | .inr vs => wpArgs E prog es Φ_panic K_vals ⊢ |={E}=> K_vals vs
    | .inl res =>
        RtVal.ofResult? res = some .panic →
          wpArgs E prog es Φ_panic K_vals ⊢ |={E}=> Φ_panic .panic := by
  cases n with
  | zero => cases heval
  | succ m =>
    have h := wpArgs_stepEvalArgs_succ (E := E)
      (fun Ψ he hres => wp_stepEval (E := E) he Ψ hres) heval Φ_panic K_vals
    cases out with
    | inr vs => exact h.out
    | inl res => intro hr; exact (h hr).out

theorem wp_stepEval_toResult {n : Nat} {e : Expr} {r : RtVal} (Φ : Post GF)
    (heval : StepEval prog n e r.toResult) :
    wp E prog e Φ ⊢ |={E}=> Φ r :=
  wp_stepEval heval Φ (RtVal.ofResult?_toResult r)

theorem wp_stepEval_val {n : Nat} {e : Expr} {v : Val} (Φ : Post GF)
    (heval : StepEval prog n e (.val v)) :
    wp E prog e Φ ⊢ |={E}=> Φ (.val v) :=
  wp_stepEval heval Φ rfl

theorem wp_stepEval_panic {n : Nat} {e : Expr} (Φ : Post GF)
    (heval : StepEval prog n e .panic) :
    wp E prog e Φ ⊢ |={E}=> Φ .panic :=
  wp_stepEval heval Φ rfl

end BigStepInversion

/-! ## 3. Stuck-Freedom & Adequacy in `IProp GF` via `Iris.fupd_soundness` -/

section AdequacyIProp

/-- **Pure Soundness of `|={E}=> ⌜φ⌝` in `IProp GF`**:
    combines `Iris.fupd_soundness` (under `[InvGpreS GF]`) with `UPred.pure_soundness`. -/
theorem fupd_pure_soundness {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {φ : Prop}
    (h : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} iprop(|={E}=> ⌜φ⌝)) : φ := by
  have hpure : ⊢@{IProp GF} iprop(⌜φ⌝) := by
    refine Iris.fupd_soundness hlc 0 (E1 := E) (E2 := E) (P := iprop(⌜φ⌝)) fun inst => ?_
    letI := inst
    exact wand_intro (affine.trans h)
  exact UPred.pure_soundness hpure

private theorem fupd_false_soundness {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset}
    (h : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} iprop(|={E}=> False)) : False :=
  fupd_pure_soundness (hlc := hlc) GF (E := E) (φ := False) h

private theorem valid_trans {PROP : Type _} [BI PROP] {P Q : PROP}
    (h₁ : ⊢ P) (h₂ : P ⊢ Q) : ⊢ Q :=
  BI.Entails.trans h₁ h₂

section SafeInd

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGpreS GF] {E : CoPset}

set_option linter.unusedSectionVars false in
mutual
  private theorem wp_safe_succ_expr {prog : Prog} {m : Nat}
      (ih_fuel : ∀ (e : Expr) {Φ : ∀ [InvGS_gen hlc GF], Post GF},
        (∀ [inst : InvGS_gen hlc GF], ⊢@{IProp GF} @wp hlc GF inst E prog e (@Φ inst)) →
        ∃ res, StepEval prog m e res)
      (e : Expr) {Φ : ∀ [InvGS_gen hlc GF], Post GF}
      (hwp : ∀ [inst : InvGS_gen hlc GF], ⊢@{IProp GF} @wp hlc GF inst E prog e (@Φ inst)) :
      ∃ res, StepEval prog (m + 1) e res := by
    match e with
    | .val v =>
        exact ⟨.val v, .val m v⟩
    | .lam x body =>
        exact ⟨.val (.lam x body), .lam m x body⟩
    | .panic =>
        exact ⟨.panic, .panic m⟩
    | .var x =>
        refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
        intro inst; letI := inst
        have h := @hwp inst
        rwa [wp_var] at h
    | .unop op e₀ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v =>
              match evalUnOp op v with
              | some v' => iprop(|={E}=> @Φ inst (.val v'))
              | none => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_unop] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .unopAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .unopAbort he₀ trivial⟩
        | val v =>
          cases hop : evalUnOp op v with
          | some v' => exact ⟨.val v', .unopVal he₀ hop⟩
          | none =>
            refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
            intro inst; letI := inst
            have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rw [bindVal_val, hop] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .binop op e₀ e₁ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v₀ =>
              wp E prog e₁ (bindVal (@Φ inst) fun v₁ =>
                match evalBinOp op v₀ v₁ with
                | some v' => iprop(|={E}=> @Φ inst (.val v'))
                | none => iprop(|={E}=> False))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_binop] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .binopAbortLeft he₀ trivial⟩
        | panic => exact ⟨.panic, .binopAbortLeft he₀ trivial⟩
        | val v₀ =>
          have hwp₁ : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wp E prog e₁ (bindVal (@Φ inst) fun v₁ =>
                match evalBinOp op v₀ v₁ with
                | some v' => iprop(|={E}=> @Φ inst (.val v'))
                | none => iprop(|={E}=> False)) := by
            intro inst; letI := inst
            have h := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rwa [bindVal_val, fupd_wp] at h
          obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp₁
          cases res₁ with
          | div => exact ⟨.div, .binopAbortRight he₀ he₁ trivial⟩
          | panic => exact ⟨.panic, .binopAbortRight he₀ he₁ trivial⟩
          | val v₁ =>
            cases hop : evalBinOp op v₀ v₁ with
            | some v' => exact ⟨.val v', .binopVal he₀ he₁ hop⟩
            | none =>
              refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
              intro inst; letI := inst
              have hv := valid_trans (@hwp₁ inst) (wp_stepEval_val _ he₁)
              rw [bindVal_val, hop] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .pair e₀ e₁ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v₀ =>
              wp E prog e₁ (bindVal (@Φ inst) fun v₁ =>
                iprop(|={E}=> @Φ inst (.val (.pair v₀ v₁))))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_pair] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .pairAbortLeft he₀ trivial⟩
        | panic => exact ⟨.panic, .pairAbortLeft he₀ trivial⟩
        | val v₀ =>
          have hwp₁ : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wp E prog e₁ (bindVal (@Φ inst) fun v₁ =>
                iprop(|={E}=> @Φ inst (.val (.pair v₀ v₁)))) := by
            intro inst; letI := inst
            have h := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rwa [bindVal_val, fupd_wp] at h
          obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp₁
          cases res₁ with
          | div => exact ⟨.div, .pairAbortRight he₀ he₁ trivial⟩
          | panic => exact ⟨.panic, .pairAbortRight he₀ he₁ trivial⟩
          | val v₁ => exact ⟨.val (.pair v₀ v₁), .pairVal he₀ he₁⟩
    | .fst e₀ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v =>
              match v with
              | .pair v₀ _ => iprop(|={E}=> @Φ inst (.val v₀))
              | _ => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_fst] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .fstAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .fstAbort he₀ trivial⟩
        | val v =>
          cases v with
          | pair v₀ v₁ => exact ⟨.val v₀, .fstVal he₀⟩
          | _ =>
            refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
            intro inst; letI := inst
            have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .snd e₀ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v =>
              match v with
              | .pair _ v₁ => iprop(|={E}=> @Φ inst (.val v₁))
              | _ => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_snd] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .sndAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .sndAbort he₀ trivial⟩
        | val v =>
          cases v with
          | pair v₀ v₁ => exact ⟨.val v₁, .sndVal he₀⟩
          | _ =>
            refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
            intro inst; letI := inst
            have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .inl e₀ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v => iprop(|={E}=> @Φ inst (.val (.inl v)))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_inl] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .inlAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .inlAbort he₀ trivial⟩
        | val v => exact ⟨.val (.inl v), .inlVal he₀⟩
    | .inr e₀ =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v => iprop(|={E}=> @Φ inst (.val (.inr v)))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_inr] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .inrAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .inrAbort he₀ trivial⟩
        | val v => exact ⟨.val (.inr v), .inrVal he₀⟩
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        have hwp₀ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₀ (bindVal (@Φ inst) fun v =>
              match v with
              | .inl v₀ => wp E prog (e_inl.subst x₀ v₀) (@Φ inst)
              | .inr v₁ => wp E prog (e_inr.subst x₁ v₁) (@Φ inst)
              | _ => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_matchSum] at h
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp₀
        cases res₀ with
        | div => exact ⟨.div, .matchAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .matchAbort he₀ trivial⟩
        | val v =>
          cases v with
          | inl v₀ =>
            have hwp_b : ∀ [inst : InvGS_gen hlc GF],
                ⊢@{IProp GF} wp E prog (e_inl.subst x₀ v₀) (@Φ inst) := by
              intro inst; letI := inst
              have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
              rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
            obtain ⟨res_b, hb⟩ := wp_safe_succ_expr ih_fuel (e_inl.subst x₀ v₀) hwp_b
            exact ⟨res_b, .matchInl he₀ hb⟩
          | inr v₁ =>
            have hwp_b : ∀ [inst : InvGS_gen hlc GF],
                ⊢@{IProp GF} wp E prog (e_inr.subst x₁ v₁) (@Φ inst) := by
              intro inst; letI := inst
              have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
              rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
            obtain ⟨res_b, hb⟩ := wp_safe_succ_expr ih_fuel (e_inr.subst x₁ v₁) hwp_b
            exact ⟨res_b, .matchInr he₀ hb⟩
          | _ =>
            refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
            intro inst; letI := inst
            have hv := valid_trans (@hwp₀ inst) (wp_stepEval_val _ he₀)
            rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .ite ec et ee =>
        have hwpc : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog ec (bindVal (@Φ inst) fun v =>
              match v with
              | .lit (.bool Bool.true) => wp E prog et (@Φ inst)
              | .lit (.bool Bool.false) => wp E prog ee (@Φ inst)
              | _ => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_ite] at h
        obtain ⟨resc, hc⟩ := wp_safe_succ_expr ih_fuel ec hwpc
        cases resc with
        | div => exact ⟨.div, .iteAbort hc trivial⟩
        | panic => exact ⟨.panic, .iteAbort hc trivial⟩
        | val v =>
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true =>
                have hwpt : ∀ [inst : InvGS_gen hlc GF], ⊢@{IProp GF} wp E prog et (@Φ inst) := by
                  intro inst; letI := inst
                  have hv := valid_trans (@hwpc inst) (wp_stepEval_val _ hc)
                  rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
                obtain ⟨res_t, ht⟩ := wp_safe_succ_expr ih_fuel et hwpt
                exact ⟨res_t, .iteTrue hc ht⟩
              | false =>
                have hwpe : ∀ [inst : InvGS_gen hlc GF], ⊢@{IProp GF} wp E prog ee (@Φ inst) := by
                  intro inst; letI := inst
                  have hv := valid_trans (@hwpc inst) (wp_stepEval_val _ hc)
                  rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
                obtain ⟨res_e, he⟩ := wp_safe_succ_expr ih_fuel ee hwpe
                exact ⟨res_e, .iteFalse hc he⟩
            | _ =>
              refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
              intro inst; letI := inst
              have hv := valid_trans (@hwpc inst) (wp_stepEval_val _ hc)
              rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
          | _ =>
            refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
            intro inst; letI := inst
            have hv := valid_trans (@hwpc inst) (wp_stepEval_val _ hc)
            rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .letIn x e₁ e₂ =>
        have hwp₁ : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e₁ (bindVal (@Φ inst) fun v₁ =>
              wp E prog (e₂.subst x v₁) (@Φ inst)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_letIn] at h
        obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp₁
        cases res₁ with
        | div => exact ⟨.div, .letAbort he₁ trivial⟩
        | panic => exact ⟨.panic, .letAbort he₁ trivial⟩
        | val v₁ =>
          have hwp₂ : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wp E prog (e₂.subst x v₁) (@Φ inst) := by
            intro inst; letI := inst
            have hv := valid_trans (@hwp₁ inst) (wp_stepEval_val _ he₁)
            rwa [bindVal_val, fupd_wp] at hv
          obtain ⟨res₂, he₂⟩ := wp_safe_succ_expr ih_fuel (e₂.subst x v₁) hwp₂
          exact ⟨res₂, .letVal he₁ he₂⟩
    | .app ef ea =>
        have hwpf : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog ef (bindVal (@Φ inst) fun vf =>
              wp E prog ea (bindVal (@Φ inst) fun va =>
                match vf with
                | .lam x body => wp E prog (body.subst x va) (@Φ inst)
                | _ => iprop(|={E}=> False))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_app] at h
        obtain ⟨resf, hef⟩ := wp_safe_succ_expr ih_fuel ef hwpf
        cases resf with
        | div => exact ⟨.div, .appAbortFn hef trivial⟩
        | panic => exact ⟨.panic, .appAbortFn hef trivial⟩
        | val vf =>
          have hwpa : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wp E prog ea (bindVal (@Φ inst) fun va =>
                match (generalizing := false) vf with
                | .lam x body => wp E prog (body.subst x va) (@Φ inst)
                | _ => iprop(|={E}=> False)) := by
            intro inst; letI := inst
            have hv := valid_trans (@hwpf inst) (wp_stepEval_val _ hef)
            rwa [bindVal_val, fupd_wp] at hv
          obtain ⟨resa, hea⟩ := wp_safe_succ_expr ih_fuel ea hwpa
          cases resa with
          | div => exact ⟨.div, .appAbortArg hef hea trivial⟩
          | panic => exact ⟨.panic, .appAbortArg hef hea trivial⟩
          | val va =>
            cases vf with
            | lam x body =>
              have hwpb : ∀ [inst : InvGS_gen hlc GF],
                  ⊢@{IProp GF} wp E prog (body.subst x va) (@Φ inst) := by
                intro inst; letI := inst
                have hv := valid_trans (@hwpa inst) (wp_stepEval_val _ hea)
                rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
              obtain ⟨res_b, hbody⟩ := ih_fuel (body.subst x va) hwpb
              exact ⟨res_b, .appVal hef hea hbody⟩
            | _ =>
              refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
              intro inst; letI := inst
              have hv := valid_trans (@hwpa inst) (wp_stepEval_val _ hea)
              rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
    | .call fn args =>
        have hwp_args : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wpArgs E prog args (@Φ inst) (fun vs =>
              match prog.findFun? fn with
              | some fd =>
                  if fd.params.length = vs.length then
                    wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (@Φ inst)
                  else
                    iprop(|={E}=> False)
              | none => iprop(|={E}=> False)) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_call] at h
        obtain ⟨out, hargs⟩ := wp_safe_succ_args ih_fuel args hwp_args
        cases out with
        | inl res =>
            exact ⟨res, .callAbortArgs hargs⟩
        | inr vs =>
            cases hfind : prog.findFun? fn with
            | none =>
                refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
                intro inst; letI := inst
                have hcall := valid_trans (@hwp_args inst) (wpArgs_stepEvalArgs hargs (@Φ inst) _)
                rw [hfind] at hcall; dsimp only [] at hcall; rwa [fupd_idem_eq] at hcall
            | some fd =>
                by_cases hlen : fd.params.length = vs.length
                · have hwp_b : ∀ [inst : InvGS_gen hlc GF],
                      ⊢@{IProp GF} wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (@Φ inst) := by
                    intro inst; letI := inst
                    have hcall := valid_trans (@hwp_args inst) (wpArgs_stepEvalArgs hargs (@Φ inst) _)
                    simp only [hfind, hlen, ↓reduceIte, fupd_wp] at hcall
                    exact hcall
                  obtain ⟨res_b, hbody⟩ :=
                    ih_fuel (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) hwp_b
                  exact ⟨res_b, .callVal hargs hfind hlen hbody⟩
                · refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
                  intro inst; letI := inst
                  have hcall := valid_trans (@hwp_args inst) (wpArgs_stepEvalArgs hargs (@Φ inst) _)
                  simp only [hfind, hlen, ↓reduceIte, fupd_idem_eq] at hcall
                  exact hcall
    | .loop e_init x_acc e_body =>
        have hwp_i : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e_init (bindVal (@Φ inst) fun v_init =>
              wp E prog (e_body.subst x_acc v_init) (bindVal (@Φ inst) fun v_step =>
                match v_step with
                | .inr v_out => iprop(|={E}=> @Φ inst (.val v_out))
                | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) (@Φ inst)
                | _ => iprop(|={E}=> False))) := by
          intro inst; letI := inst
          have h := @hwp inst
          rwa [wp_loop] at h
        obtain ⟨res_i, hinit⟩ := wp_safe_succ_expr ih_fuel e_init hwp_i
        cases res_i with
        | div => exact ⟨.div, .loopInitAbort hinit trivial⟩
        | panic => exact ⟨.panic, .loopInitAbort hinit trivial⟩
        | val v_init =>
          have hwp_b : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wp E prog (e_body.subst x_acc v_init) (bindVal (@Φ inst) fun v_step =>
                match v_step with
                | .inr v_out => iprop(|={E}=> @Φ inst (.val v_out))
                | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) (@Φ inst)
                | _ => iprop(|={E}=> False)) := by
            intro inst; letI := inst
            have hv := valid_trans (@hwp_i inst) (wp_stepEval_val _ hinit)
            rwa [bindVal_val, fupd_wp] at hv
          obtain ⟨res_b, hbody⟩ := wp_safe_succ_expr ih_fuel (e_body.subst x_acc v_init) hwp_b
          cases res_b with
          | div => exact ⟨.div, .loopBodyAbort hinit hbody trivial⟩
          | panic => exact ⟨.panic, .loopBodyAbort hinit hbody trivial⟩
          | val v_step =>
            cases v_step with
            | inr v_out => exact ⟨.val v_out, .loopBreak hinit hbody⟩
            | inl v_next =>
              have hwp_r : ∀ [inst : InvGS_gen hlc GF],
                  ⊢@{IProp GF} wp E prog (.loop (.val v_next) x_acc e_body) (@Φ inst) := by
                intro inst; letI := inst
                have hv := valid_trans (@hwp_b inst) (wp_stepEval_val _ hbody)
                rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_wp] at hv
              obtain ⟨res_rest, hrest⟩ := ih_fuel (.loop (.val v_next) x_acc e_body) hwp_r
              exact ⟨res_rest, .loopContinue hinit hbody hrest⟩
            | _ =>
              refine (fupd_false_soundness (hlc := hlc) GF (E := E) ?_).elim
              intro inst; letI := inst
              have hv := valid_trans (@hwp_b inst) (wp_stepEval_val _ hbody)
              rw [bindVal_val] at hv; dsimp only [] at hv; rwa [fupd_idem_eq] at hv
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wp_safe_succ_args {prog : Prog} {m : Nat}
      (ih_fuel : ∀ (e : Expr) {Φ : ∀ [InvGS_gen hlc GF], Post GF},
        (∀ [inst : InvGS_gen hlc GF], ⊢@{IProp GF} @wp hlc GF inst E prog e (@Φ inst)) →
        ∃ res, StepEval prog m e res)
      (es : List Expr)
      {Φ_panic : ∀ [InvGS_gen hlc GF], Post GF}
      {K_vals : ∀ [InvGS_gen hlc GF], List Val → IProp GF}
      (hargs : ∀ [inst : InvGS_gen hlc GF],
        ⊢@{IProp GF} @wpArgs hlc GF inst E prog es (@Φ_panic inst) (@K_vals inst)) :
      ∃ out, StepEvalArgs prog (m + 1) es out := by
    match es with
    | [] =>
        exact ⟨.inr [], .nil m⟩
    | e :: rest =>
        have hwp_e : ∀ [inst : InvGS_gen hlc GF],
            ⊢@{IProp GF} wp E prog e (bindVal (@Φ_panic inst) fun v =>
              wpArgs E prog rest (@Φ_panic inst) fun vs => @K_vals inst (v :: vs)) := by
          intro inst; letI := inst
          have h := @hargs inst
          rwa [wpArgs_cons] at h
        obtain ⟨res, he⟩ := wp_safe_succ_expr ih_fuel e hwp_e
        cases res with
        | div => exact ⟨.inl .div, .consAbortHead he trivial⟩
        | panic => exact ⟨.inl .panic, .consAbortHead he trivial⟩
        | val v =>
          have hrest : ∀ [inst : InvGS_gen hlc GF],
              ⊢@{IProp GF} wpArgs E prog rest (@Φ_panic inst) (fun vs => @K_vals inst (v :: vs)) := by
            intro inst; letI := inst
            have hv := valid_trans (@hwp_e inst) (wp_stepEval_val _ he)
            rwa [bindVal_val, fupd_wpArgs] at hv
          obtain ⟨out, hes⟩ := wp_safe_succ_args ih_fuel rest hrest
          cases out with
          | inl res' => exact ⟨.inl res', .consAbortTail he hes⟩
          | inr vs => exact ⟨.inr (v :: vs), .consVal he hes⟩
  termination_by synSizeList es
  decreasing_by
    all_goals
      simp_wf
      simp only [synSizeList]
      omega
end

end SafeInd

/-- **General Stuck-Freedom Adequacy (`wp_adequacy_safe_gen`)**:
    under `[InvGpreS GF]`, if `∀ [InvGS_gen hlc GF], ⊢ wp E prog e Φ`, then at every fuel `n`
    evaluation produces a well-defined `Result` (`val`, `panic`, or `div`) and never gets stuck. -/
theorem wp_adequacy_safe_gen {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} {Φ : ∀ [InvGS_gen hlc GF], Post GF}
    (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp E prog e Φ) :
    ∀ n, ∃ res, StepEval prog n e res := by
  intro n
  induction n generalizing e Φ with
  | zero => exact ⟨.div, .zero e⟩
  | succ m ih => exact wp_safe_succ_expr (fun e' {Ψ} h' => @ih e' Ψ h') e hwp

/-- **General Stuck-Freedom & Partial Correctness Adequacy (`wp_adequacy_gen`)**:
    under `[InvGpreS GF]`, if `∀ [InvGS_gen hlc GF], ⊢ HLLC_WP[prog] e @ E {{ r, ⌜φ r⌝ }}`, then:
    1. `e` never gets stuck (`∀ n, ∃ res, StepEval prog n e res`), and
    2. every terminating outcome `RtVal.ofResult? res = some r` satisfies `φ r`. -/
theorem wp_adequacy_gen {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} {φ : RtVal → Prop}
    (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜φ r⌝ }}) :
    (∀ n, ∃ res, StepEval prog n e res) ∧
    (∀ {n res r}, StepEval prog n e res → RtVal.ofResult? res = some r → φ r) := by
  refine ⟨wp_adequacy_safe_gen (hlc := hlc) GF (E := E) hwp, ?_⟩
  intro n res r heval hr
  refine fupd_pure_soundness (hlc := hlc) GF (E := E) ?_
  intro inst
  exact (@hwp inst).trans (wp_stepEval heval _ hr)

/-- **General Value & Panic-Freedom Adequacy (`wp_adequacy_val_gen`)**:
    under `[InvGpreS GF]`, if `∀ [InvGS_gen hlc GF], ⊢ HLLC_WP[prog] e @ E {{ r, ⌜∃ v, r = .val v ∧ ψ v⌝ }}`,
    then `e` never gets stuck, never panics, and every terminating value satisfies `ψ`. -/
theorem wp_adequacy_val_gen {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} {ψ : Val → Prop}
    (hwp : ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜∃ v, r = .val v ∧ ψ v⌝ }}) :
    (∀ n, ∃ res, StepEval prog n e res) ∧
    (∀ n, ¬ StepEval prog n e .panic) ∧
    (∀ n v, StepEval prog n e (.val v) → ψ v) := by
  have ⟨hsafe, hpost⟩ := wp_adequacy_gen (hlc := hlc) GF (E := E) hwp
  refine ⟨hsafe, ?_, ?_⟩
  · intro n hpanic
    obtain ⟨v, hcontra, _⟩ := hpost hpanic (r := .panic) rfl
    cases hcontra
  · intro n v hval
    obtain ⟨v', hv, hψ⟩ := hpost hval (r := .val v) rfl
    cases hv
    exact hψ

/-- **Canonical Stuck-Freedom Adequacy (`wp_adequacy_safe`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_adequacy_safe {prog : Prog} {e : Expr}
    {Φ : ∀ [InvGS_gen .hasLC InvGF], Post InvGF}
    (hwp : ∀ [InvGS_gen .hasLC InvGF], ⊢@{IProp InvGF} HLLC_WP[prog] e {{ Φ }}) :
    ∀ n, ∃ res, StepEval prog n e res :=
  wp_adequacy_safe_gen (hlc := .hasLC) InvGF (E := ⊤) hwp

/-- **Canonical Adequacy (`wp_adequacy`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_adequacy {prog : Prog} {e : Expr} {φ : RtVal → Prop}
    (hwp : ∀ [InvGS_gen .hasLC InvGF], ⊢@{IProp InvGF} HLLC_WP[prog] e {{ r, ⌜φ r⌝ }}) :
    (∀ n, ∃ res, StepEval prog n e res) ∧
    (∀ {n res r}, StepEval prog n e res → RtVal.ofResult? res = some r → φ r) :=
  wp_adequacy_gen (hlc := .hasLC) InvGF (E := ⊤) hwp

/-- **Canonical Value & Panic-Freedom Adequacy (`wp_adequacy_val`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_adequacy_val {prog : Prog} {e : Expr} {ψ : Val → Prop}
    (hwp : ∀ [InvGS_gen .hasLC InvGF], ⊢@{IProp InvGF} HLLC_WP[prog] e {{ r, ⌜∃ v, r = .val v ∧ ψ v⌝ }}) :
    (∀ n, ∃ res, StepEval prog n e res) ∧
    (∀ n, ¬ StepEval prog n e .panic) ∧
    (∀ n v, StepEval prog n e (.val v) → ψ v) :=
  wp_adequacy_val_gen (hlc := .hasLC) InvGF (E := ⊤) hwp

end AdequacyIProp

/-! ## 4. End-to-End Verification Examples -/

section Examples

/-! ### Example 1: Straight-Line Substitution & Binary Operators -/

/-- `let x := 20 + 1 in x + x` evaluates syntactically to `42`. -/
def exLetExpr : Expr :=
  .letIn "x" (.binop .add (.int 20) (.int 1))
    (.binop .add (.var "x") (.var "x"))

theorem wp_exLetExpr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] exLetExpr {{ r, ⌜r = .int 42⌝ }} := by
  unfold exLetExpr
  wp_pures

/-- The same proof, one `wp_pure` step at a time (`20 + 1 ↦ 21`, `let x := 21 ↦ 21 + 21`,
    `21 + 21 ↦ 42`), finishing with `wp_val`. -/
theorem wp_exLetExpr_steps {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] exLetExpr {{ r, ⌜r = .int 42⌝ }} := by
  unfold exLetExpr
  wp_pure
  wp_pure
  wp_pure
  wp_val

theorem exLetExpr_adequate {n : Nat} {v : Val}
    (h : StepEval [] n exLetExpr (.val v)) : v = .int 42 := by
  have had := (wp_adequacy (fun [_] => wp_exLetExpr [])).2 h (r := .val v) rfl
  cases had
  rfl

/-! ### Example 2: Panic Bubbling Through Enclosing Contexts (`WP-bind`) -/

/-- `10 + (if false then 1 else panic)` bubbles `.panic` out of the addition context. -/
def exPanicExpr : Expr :=
  .binop .add (.int 10) (.ite (.bool Bool.false) (.int 1) .panic)

theorem wp_exPanicExpr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] exPanicExpr {{ r, ⌜r = .panic⌝ }} := by
  unfold exPanicExpr
  wp_bind
  wp_pures

/-- Manual `WP-bind` via the function-level evaluation context `fun e => 10 + e` (`IsEctx`). -/
theorem wp_exPanicExpr_ctx {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] exPanicExpr {{ r, ⌜r = .panic⌝ }} := by
  unfold exPanicExpr
  rw [wp_bind_ctx_eq (fun e => Expr.binop .add (.int 10) e)]
  wp_pures

/-! ### Example 3: Countdown Loop Verified via `wp_loop_inv'` (No `▷` Needed) -/

/-- `loop n (acc => if acc <= 0 then inr acc else inl (acc - 1))` counts down to `0` for `n ≥ 0`. -/
def countdownLoop (n : Int) : Expr :=
  .loop (.int n) "acc"
    (.ite (.binop .le (.var "acc") (.int 0))
      (.inr (.var "acc"))
      (.inl (.binop .sub (.var "acc") (.int 1))))

theorem wp_countdownLoop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (prog : Prog) (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[prog] (countdownLoop n) {{ r, ⌜r = .int 0⌝ }} := by
  unfold countdownLoop
  refine wp_loop_pure_inv (fun v => ∃ k : Int, 0 ≤ k ∧ v = .int k) ⟨n, hn, rfl⟩ ?_
  rintro v ⟨k, hk0, rfl⟩
  wp_pures
  by_cases hle : k ≤ 0
  · have hk_zero : k = 0 := by omega
    subst hk_zero
    wp_pures
  · rw [decide_eq_false hle]
    wp_pures
    refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro
    exact ⟨k - 1, by omega, rfl⟩

/-- The same loop verified with the spatial invariant rule `wp_loop_inv'`. -/
theorem wp_countdownLoop_inv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (prog : Prog) (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[prog] (countdownLoop n) {{ r, ⌜r = .int 0⌝ }} := by
  let Inv : Val → IProp GF := fun v => iprop(∃ k : Int, ⌜0 ≤ k ∧ v = .int k⌝)
  dsimp only [countdownLoop]
  iapply (wp_loop_inv' Inv "acc" _ _) $$ [] %(.int n)
  · iintro !> %v ⟨%k, %hk⟩
    rcases hk with ⟨hk0, rfl⟩
    wp_pures
    by_cases hle : k ≤ 0
    · have hk_zero : k = 0 := by omega
      subst hk_zero
      wp_pures
      imodintro
      ipureintro
      rfl
    · rw [decide_eq_false hle]
      wp_pures
      imodintro
      iexists (k - 1)
      ipureintro
      exact ⟨by omega, rfl⟩
  · iexists n
    ipureintro
    exact ⟨hn, rfl⟩

/-- A loop bound by `let`: `let r := countdown n in r + 1` evaluates to `1` (`wp_letIn_loop_inv`). -/
theorem wp_countdownLoop_letIn {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (prog : Prog) (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[prog] (.letIn "r" (countdownLoop n) (.binop .add (.var "r") (.int 1)))
      {{ r, ⌜r = .int 1⌝ }} := by
  unfold countdownLoop
  refine wp_letIn_loop_inv (fun v => ∃ k : Int, 0 ≤ k ∧ v = .int k) (fun v => v = .int 0)
    ⟨n, hn, rfl⟩ ?_ ?_
  · rintro v ⟨k, hk0, rfl⟩
    wp_pures
    by_cases hle : k ≤ 0
    · have hk_zero : k = 0 := by omega
      subst hk_zero
      wp_pures
    · rw [decide_eq_false hle]
      wp_pures
      refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro
      exact ⟨k - 1, by omega, rfl⟩
  · rintro v rfl
    wp_pures

theorem countdownLoop_adequate (n : Int) (hn : 0 ≤ n) :
    (∀ fuel, ∃ res, StepEval [] fuel (countdownLoop n) res) ∧
    (∀ fuel, ¬ StepEval [] fuel (countdownLoop n) .panic) ∧
    (∀ fuel v, StepEval [] fuel (countdownLoop n) (.val v) → v = .int 0) := by
  refine wp_adequacy_val fun [_] => ?_
  ihave Hloop := wp_countdownLoop (GF := InvGF) [] n hn
  iapply wp_wand $$ [] Hloop
  iintro %r %hr
  subst hr
  ipureintro
  exact ⟨.int 0, rfl, rfl⟩


/-! ### Example 4: Recursive Function `sumTo` Verified via `wp_call_coind` (No `▷` Needed) -/

/-- `fn sumTo(n: int) -> int { if n <= 0 then 0 else n + sumTo(n - 1) }`. -/
def sumToDecl : FunDecl where
  name := "sumTo"
  params := [("n", .int)]
  retTy := .int
  body :=
    .ite (.binop .le (.var "n") (.int 0))
      (.int 0)
      (.binop .add (.var "n") (.call "sumTo" [.binop .sub (.var "n") (.int 1)]))

def sumToProg : Prog := [sumToDecl]

/-- Coinductive verification of recursive `sumTo`: `2 * sumTo(n) = n * (n + 1)` for all `n ≥ 0`,
    proved directly via `wp_call_coind` with zero `▷` (later) steps. -/
theorem wp_sumTo {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[sumToProg] (.call "sumTo" [.int n])
      {{ r, ⌜∃ s : Int, r = .int s ∧ 2 * s = n * (n + 1)⌝ }} := by
  let Pre : List Val → IProp GF := fun vs => iprop(⌜∃ k : Int, 0 ≤ k ∧ vs = [.int k]⌝)
  let PostSpec : List Val → Post GF := fun vs r =>
    iprop(⌜∀ k : Int, vs = [.int k] → ∃ s : Int, r = .int s ∧ 2 * s = k * (k + 1)⌝)
  have hfind : sumToProg.findFun? "sumTo" = some sumToDecl := rfl
  ihave Hcoind : (∀ vs (_ : sumToDecl.params.length = vs.length),
      Pre vs -∗ wp ⊤ sumToProg (.call "sumTo" (EctxItem.valExprs vs)) (PostSpec vs)) $$ []
  · iapply (wp_call_coind hfind Pre PostSpec)
    iintro !> %rec_k %_ #_ #Hrec %vs %_ %hvs
    rcases hvs with ⟨k, hk0, rfl⟩
    have hbody : sumToDecl.body.substMany ((sumToDecl.params.map Prod.fst).zip [.int k]) =
        .ite (.binop .le (.int k) (.int 0))
          (.int 0)
          (.binop .add (.int k) (.call "sumTo" [.binop .sub (.int k) (.int 1)])) := rfl
    rw [hbody]
    by_cases hle : k ≤ 0
    · have hk_zero : k = 0 := by omega
      subst hk_zero
      have h0 : decide ((0 : Int) ≤ 0) = Bool.true := rfl
      simp only [wpStep_ite, wpStep_binop, wpStep_val, bindVal_val, fupd_wpStep,
        evalBinOp, h0, fupd_idem_eq]
      imodintro
      ipureintro
      intro k' hk'
      injection hk' with hk'
      cases hk'
      exact ⟨0, rfl, by omega⟩
    · simp only [wpStep_ite, wpStep_binop, wpStep_val, bindVal_val,
        evalBinOp, decide_eq_false hle, wpStep_call, wpStepArgs_cons, wpStepArgs_nil,
        sumToProg, Prog.findFun?, List.find?, sumToDecl, beq_self_eq_true, List.length_cons,
        List.length_nil, ↓reduceIte, fupd_idem_eq]
      imodintro
      iapply Hrec $$ %([.int (k - 1)]) %rfl [] []
      · ipureintro
        exact ⟨k - 1, by omega, rfl⟩
      · iintro %r %hr
        obtain ⟨s, rfl, hs⟩ := hr (k - 1) rfl
        dsimp only [bindVal, evalBinOp]
        imodintro
        ipureintro
        intro k' hk'
        injection hk' with hk'
        cases hk'
        refine ⟨k + s, rfl, ?_⟩
        have h1 : k - 1 + 1 = k := by omega
        rw [h1] at hs
        calc
          2 * (k + s) = 2 * k + 2 * s := Int.mul_add 2 k s
          _ = 2 * k + (k - 1) * k := by rw [hs]
          _ = (2 + (k - 1)) * k := (Int.add_mul 2 (k - 1) k).symm
          _ = (k + 1) * k := by congr 1; omega
          _ = k * (k + 1) := Int.mul_comm (k + 1) k
  ihave Hcall : wp ⊤ sumToProg (.call "sumTo" [.int n]) (PostSpec [.int n]) $$ [Hcoind]
  · have hargs : ([.int n] : List Expr) = EctxItem.valExprs [.int n] := rfl
    rw [hargs]
    iapply Hcoind $$ %([.int n]) %rfl
    ipureintro
    exact ⟨n, hn, rfl⟩
  iapply wp_wand $$ [] Hcall
  iintro %r %hr
  ipureintro
  exact hr n rfl

theorem sumTo_adequate (n : Int) (hn : 0 ≤ n) {fuel : Nat} {v : Val}
    (heval : StepEval sumToProg fuel (.call "sumTo" [.int n]) (.val v)) :
    ∃ s : Int, v = .int s ∧ 2 * s = n * (n + 1) := by
  obtain ⟨s, hs, hsum⟩ :=
    (wp_adequacy (fun [_] => wp_sumTo n hn)).2 heval (r := .val v) rfl
  cases hs
  exact ⟨s, rfl, hsum⟩

/-! ### Example 5: Modular Spec Chaining (`wp_apply` & `wp_let`) -/

/-- Calling `sumTo 3` inside `sumTo(3) + 1` via `wp_apply`: `sumTo 3 = 6`, so `6 + 1 = 7`. -/
theorem wp_sumTo_three {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[sumToProg] (.binop .add (.call "sumTo" [.int 3]) (.int 1))
      {{ r, ⌜r = .int 7⌝ }} := by
  wp_apply (wp_sumTo 3 (by decide))
  rcases hv with ⟨s, hval, hsum⟩
  injection hval with hv'
  subst hv'
  have hs6 : s = 6 := by omega
  subst hs6
  wp_pures

/-- Calling `sumTo n` in a `let`-binding (`let s := sumTo n in 2 * s`) via `wp_apply`. -/
theorem wp_sumTo_letIn {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[sumToProg]
      (.letIn "s" (.call "sumTo" [.int n]) (.binop .mul (.int 2) (.var "s")))
      {{ r, ⌜r = .int (n * (n + 1))⌝ }} := by
  wp_apply (wp_sumTo n hn)
  rcases hv with ⟨s, hval, hsum⟩
  injection hval with hv'
  subst hv'
  wp_pures
  refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro
  exact congrArg RtVal.int hsum

/-- Calling `sumTo n` inside an arithmetic evaluation context (`1 + 2 * sumTo n`) via `wp_apply`. -/
theorem wp_sumTo_ctx {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (n : Int) (hn : 0 ≤ n) :
    ⊢@{IProp GF} HLLC_WP[sumToProg]
      (.binop .add (.int 1) (.binop .mul (.int 2) (.call "sumTo" [.int n])))
      {{ r, ⌜r = .int (1 + n * (n + 1))⌝ }} := by
  wp_apply (wp_sumTo n hn)
  rcases hv with ⟨s, hval, hsum⟩
  injection hval with hv'
  subst hv'
  wp_pures
  refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro
  exact congrArg RtVal.int (by omega)

/-- Framing an arbitrary separation-logic resource `P` across `wp_apply (wp_sumTo 3 _)`. -/
theorem wp_sumTo_three_frame {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    iprop(P ⊢ HLLC_WP[sumToProg] (.binop .add (.call "sumTo" [.int 3]) (.int 1))
      {{ r, ⌜r = .int 7⌝ ∗ P }}) := by
  iintro HP
  wp_apply (wp_sumTo 3 (by decide))
  rcases hv with ⟨s, hval, hsum⟩
  injection hval with hv'
  subst hv'
  have hs6 : s = 6 := by omega
  subst hs6
  wp_pures
  imodintro
  iframe HP
  ipureintro
  rfl

/-! ### Example 6: Mid-Step Fancy/Basic Updates (`imod`) & Mask Lifting (`wp_apply`) -/

def incDecl : FunDecl where
  name := "inc"
  params := [("x", .int)]
  retTy := .int
  body := .binop .add (.var "x") (.int 1)

def incProg : Prog := [incDecl]

/-- Pure specification for `inc` at the empty mask `∅`: can be lifted into any mask `E` by `wp_apply`. -/
theorem wp_inc_pure {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} HLLC_WP[incProg] (.call "inc" [.int n]) @ ∅ {{ r, ⌜r = .int (n + 1)⌝ }} := by
  wp_call
  wp_pures

/-- Effectful/spatial specification for `inc` at mask `E`: allocates `S` via `hS : ⊢ |={E}=> S`. -/
theorem wp_inc_alloc {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) {S : IProp GF} (hS : ⊢@{IProp GF} |={E}=> S) (n : Int) :
    ⊢@{IProp GF} HLLC_WP[incProg] (.call "inc" [.int n]) @ E
      {{ r, S ∗ ⌜r = .int (n + 1)⌝ }} := by
  wp_call
  wp_pures
  ihave HS : (|={E}=> S) $$ []
  · exact hS
  imod HS
  imodintro
  iframe HS
  ipureintro
  rfl

/-- Combined regression test on the single `wp`:
    1. `wp_apply (wp_inc_pure 5)` automatically lifts `@ ∅` into `@ E` via `wp_mask_mono`;
    2. `wp_bind` + `wp_pures` steps under evaluation contexts with zero extra `|={E}=>` wrappers
       thanks to `fupd_wp`;
    3. Mid-step `imod` eliminates both fancy updates `|={E}=> Q` (`elimModalFupdWp`) and basic
       updates `|==> R` (`elimModalBupdWp`) directly into the `wp E` goal;
    4. `wp_apply (wp_inc_alloc E hS 10)` chains a spatial/ghost specification and discharges the
       panic obligation automatically. -/
theorem wp_mid_updates_and_chaining {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (P Q R S : IProp GF)
    (hPQ : iprop(P ⊢ |={E}=> Q))
    (hQR : iprop(Q ⊢ |==> R))
    (hS : ⊢@{IProp GF} |={E}=> S) :
    iprop(P ⊢ HLLC_WP[incProg]
      (.letIn "a" (.call "inc" [.int 5])
        (.letIn "b" (.binop .add (.var "a") (.int 4))
          (.letIn "c" (.call "inc" [.var "b"])
            (.binop .mul (.var "c") (.int 2))))) @ E
      {{ r, R ∗ S ∗ ⌜r = .int 22⌝ }}) := by
  iintro HP
  -- 1. Automatic mask lifting `@ ∅` -> `@ E` in `wp_apply`
  wp_apply (wp_inc_pure 5)
  -- 2. Mid-step fancy update `|={E}=> Q` eliminated into `wp E` via `elimModalFupdWp`
  ihave HQ : (|={E}=> Q) $$ [HP]
  · exact hPQ
  imod HQ
  -- 3. `wp_bind` + `wp_pures` collapses `|={E}=> wp E ...` via `fupd_wp`
  wp_bind
  wp_pures
  wp_pure
  -- 4. Mid-step basic update `|==> R` eliminated into `wp E` via `elimModalBupdWp`
  ihave HR : (|==> R) $$ [HQ]
  · exact hQR
  imod HR
  -- 5. Spatial/ghost `wp_apply` at mask `@ E`
  wp_apply (wp_inc_alloc E hS 10)
  iintro %v ⟨HS, %hv⟩
  cases hv
  wp_pures
  imodintro
  iframe HR HS
  ipureintro
  rfl

end Examples

end LeanDev.HLLC.Iris
