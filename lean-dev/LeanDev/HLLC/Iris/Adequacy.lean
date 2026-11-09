/-
  Adequacy of the Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC`
  with respect to `HLLC.StepEval` (`LeanDev/HLLC/Iris/Adequacy.lean`), plus End-to-End Examples.

  Proves:
  1. **Internal BI Big-Step Soundness (`wp_stepEval`)**: in *any* separation logic `[BI PROP]`,
     if `StepEval prog n e r.toResult` holds (for `r : RtVal`, i.e. `.val v` or `.panic`),
     then `wp prog e Φ ⊢ Φ r`.
  2. **Stuck-Freedom (`wp_adequacy_safe`)**: if `⊢@{IProp GF} wp prog e Φ` holds, then `e` never
     gets stuck at any fuel `n` (`∀ n, ∃ res, StepEval prog n e res`).
  3. **Partial Correctness & Panic-Freedom (`wp_adequacy`, `wp_adequacy_val`)**: lifts `IProp GF`
     proofs of `wp prog e` to pure meta-level properties of `StepEval prog n e`.
  4. **Concrete Examples** (using the stepping tactics `wp_pures`, `wp_bind`, `wp_call`, `wp_apply`
     from `LeanDev.HLLC.Iris.Tactics`): straight-line substitution, panic bubbling, a countdown
     `loop` verified via `wp_loop_pure_inv` / `wp_loop_inv` (no `▷`), spec chaining through `let`
     and evaluation contexts, and a recursive `sumTo` function verified via `wp_call_coind` (no `▷`).
-/
import LeanDev.HLLC.Iris.WeakestPre
import LeanDev.HLLC.Iris.Tactics
import Iris.Algebra
import Iris.Instances.UPred
import Iris.Instances.IProp

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode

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

/-! ## 2. Internal BI Big-Step Inversion (`wp_stepEval` & `wpArgs_stepEvalArgs`) -/

section BigStepInversion

variable {PROP : Type u} [BI PROP]

mutual
  private theorem wp_stepEval_succ {prog : Prog} {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {r : RtVal} (Φ : Post PROP),
        StepEval prog m e res → RtVal.ofResult? res = some r → wp prog e Φ ⊢ Φ r)
      {e : Expr} {res : Result}
      (heval : StepEval prog (m + 1) e res) :
      ∀ {r : RtVal} (Φ : Post PROP), RtVal.ofResult? res = some r →
        wp prog e Φ ⊢ Φ r := by
    match heval with
    | .val _ v =>
        intro _ Φ hr; cases hr; rw [wp_val]
    | .lam _ x body =>
        intro _ Φ hr; cases hr; rw [wp_lam]
    | .panic _ =>
        intro _ Φ hr; cases hr; rw [wp_panic]
    | .unopVal he hop =>
        intro _ Φ hr; cases hr
        rw [wp_unop]
        refine (wp_stepEval_succ ih_fuel he _ rfl).trans ?_
        simp only [bindVal_val, hop]
        exact .rfl
    | .unopAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_unop]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .binopVal he₀ he₁ hop =>
        intro _ Φ hr; cases hr
        rw [wp_binop]
        refine (wp_stepEval_succ ih_fuel he₀ _ rfl).trans ?_
        dsimp only [bindVal]
        refine (wp_stepEval_succ ih_fuel he₁ _ rfl).trans ?_
        simp only [bindVal_val, hop]
        exact .rfl
    | .binopAbortLeft he₀ habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_binop]
        exact wp_stepEval_succ ih_fuel he₀ _ rfl
    | .binopAbortRight he₀ he₁ habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_binop]
        exact (wp_stepEval_succ ih_fuel he₀ _ rfl).trans (wp_stepEval_succ ih_fuel he₁ _ rfl)
    | .pairVal he₀ he₁ =>
        intro _ Φ hr; cases hr
        rw [wp_pair]
        exact (wp_stepEval_succ ih_fuel he₀ _ rfl).trans (wp_stepEval_succ ih_fuel he₁ _ rfl)
    | .pairAbortLeft he₀ habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_pair]
        exact wp_stepEval_succ ih_fuel he₀ _ rfl
    | .pairAbortRight he₀ he₁ habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_pair]
        exact (wp_stepEval_succ ih_fuel he₀ _ rfl).trans (wp_stepEval_succ ih_fuel he₁ _ rfl)
    | .fstVal he =>
        intro _ Φ hr; cases hr
        rw [wp_fst]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .fstAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_fst]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .sndVal he =>
        intro _ Φ hr; cases hr
        rw [wp_snd]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .sndAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_snd]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .inlVal he =>
        intro _ Φ hr; cases hr
        rw [wp_inl]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .inlAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_inl]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .inrVal he =>
        intro _ Φ hr; cases hr
        rw [wp_inr]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .inrAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_inr]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .matchInl he hbranch =>
        intro _ Φ hr
        rw [wp_matchSum]
        exact (wp_stepEval_succ ih_fuel he _ rfl).trans (wp_stepEval_succ ih_fuel hbranch Φ hr)
    | .matchInr he hbranch =>
        intro _ Φ hr
        rw [wp_matchSum]
        exact (wp_stepEval_succ ih_fuel he _ rfl).trans (wp_stepEval_succ ih_fuel hbranch Φ hr)
    | .matchAbort he habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_matchSum]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .iteTrue hc ht =>
        intro _ Φ hr
        rw [wp_ite]
        exact (wp_stepEval_succ ih_fuel hc _ rfl).trans (wp_stepEval_succ ih_fuel ht Φ hr)
    | .iteFalse hc he =>
        intro _ Φ hr
        rw [wp_ite]
        exact (wp_stepEval_succ ih_fuel hc _ rfl).trans (wp_stepEval_succ ih_fuel he Φ hr)
    | .iteAbort hc habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_ite]
        exact wp_stepEval_succ ih_fuel hc _ rfl
    | .letVal he₁ he₂ =>
        intro _ Φ hr
        rw [wp_letIn]
        exact (wp_stepEval_succ ih_fuel he₁ _ rfl).trans (wp_stepEval_succ ih_fuel he₂ Φ hr)
    | .letAbort he₁ habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_letIn]
        exact wp_stepEval_succ ih_fuel he₁ _ rfl
    | .appVal hef hea hbody =>
        intro _ Φ hr
        rw [wp_app]
        refine (wp_stepEval_succ ih_fuel hef _ rfl).trans ?_
        dsimp only [bindVal]
        refine (wp_stepEval_succ ih_fuel hea _ rfl).trans ?_
        dsimp only [bindVal]
        exact ih_fuel Φ hbody hr
    | .appAbortFn hef habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_app]
        exact wp_stepEval_succ ih_fuel hef _ rfl
    | .appAbortArg hef hea habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_app]
        exact (wp_stepEval_succ ih_fuel hef _ rfl).trans (wp_stepEval_succ ih_fuel hea _ rfl)
    | .callVal hargs hfind hlen hbody =>
        intro _ Φ hr
        rw [wp_call]
        refine (wpArgs_stepEvalArgs_succ ih_fuel hargs Φ _).trans ?_
        simp only [hfind, hlen, ↓reduceIte]
        exact ih_fuel Φ hbody hr
    | .callAbortArgs hargs =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort (stepEvalArgs_inl_isAbort hargs) hr
        rw [wp_call]
        exact wpArgs_stepEvalArgs_succ ih_fuel hargs Φ _ rfl
    | .loopBreak hinit hbody =>
        intro _ Φ hr; cases hr
        rw [wp_loop]
        exact (wp_stepEval_succ ih_fuel hinit _ rfl).trans (wp_stepEval_succ ih_fuel hbody _ rfl)
    | .loopContinue hinit hbody hrest =>
        intro _ Φ hr
        rw [wp_loop]
        refine (wp_stepEval_succ ih_fuel hinit _ rfl).trans ?_
        dsimp only [bindVal]
        refine (wp_stepEval_succ ih_fuel hbody _ rfl).trans ?_
        dsimp only [bindVal]
        exact ih_fuel Φ hrest hr
    | .loopInitAbort hinit habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_loop]
        exact wp_stepEval_succ ih_fuel hinit _ rfl
    | .loopBodyAbort hinit hbody habort =>
        intro r Φ hr
        obtain ⟨rfl, rfl⟩ := ofResult?_of_isAbort habort hr
        rw [wp_loop]
        exact (wp_stepEval_succ ih_fuel hinit _ rfl).trans (wp_stepEval_succ ih_fuel hbody _ rfl)
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wpArgs_stepEvalArgs_succ {prog : Prog} {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {r : RtVal} (Φ : Post PROP),
        StepEval prog m e res → RtVal.ofResult? res = some r → wp prog e Φ ⊢ Φ r)
      {es : List Expr} {out : Result ⊕ List Val}
      (heval : StepEvalArgs prog (m + 1) es out)
      (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
      match out with
      | .inr vs => wpArgs prog es Φ_panic K_vals ⊢ K_vals vs
      | .inl res =>
          RtVal.ofResult? res = some .panic →
            wpArgs prog es Φ_panic K_vals ⊢ Φ_panic .panic := by
    match heval with
    | .nil _ =>
        rw [wpArgs_nil]
    | .consVal he hes =>
        rw [wpArgs_cons]
        exact (wp_stepEval_succ ih_fuel he _ rfl).trans
          (wpArgs_stepEvalArgs_succ ih_fuel hes Φ_panic _)
    | .consAbortHead he habort =>
        intro hr
        obtain ⟨rfl, _⟩ := ofResult?_of_isAbort habort hr
        rw [wpArgs_cons]
        exact wp_stepEval_succ ih_fuel he _ rfl
    | .consAbortTail he hes =>
        intro hr
        obtain ⟨rfl, _⟩ := ofResult?_of_isAbort (stepEvalArgs_inl_isAbort hes) hr
        rw [wpArgs_cons]
        exact (wp_stepEval_succ ih_fuel he _ rfl).trans
          (wpArgs_stepEvalArgs_succ ih_fuel hes Φ_panic _ rfl)
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- In any separation logic `[BI PROP]`, if `StepEval prog n e res` terminates with a
    non-diverging outcome `RtVal.ofResult? res = some r` (`r = .val v` or `r = .panic`),
    then `wp prog e Φ` entails `Φ r`. -/
theorem wp_stepEval {prog : Prog} {n : Nat} {e : Expr} {res : Result}
    (heval : StepEval prog n e res) :
    ∀ {r : RtVal} (Φ : Post PROP), RtVal.ofResult? res = some r →
      wp prog e Φ ⊢ Φ r := by
  induction n generalizing e res with
  | zero =>
    cases heval
    intro _ _ hr; cases hr
  | succ m ih =>
    intro r Φ hr
    exact wp_stepEval_succ (fun Ψ he hres => ih he Ψ hres) heval Φ hr

/-- Companion inversion lemma for `StepEvalArgs`. -/
theorem wpArgs_stepEvalArgs {prog : Prog} {n : Nat} {es : List Expr} {out : Result ⊕ List Val}
    (heval : StepEvalArgs prog n es out)
    (Φ_panic : Post PROP) (K_vals : List Val → PROP) :
    match out with
    | .inr vs => wpArgs prog es Φ_panic K_vals ⊢ K_vals vs
    | .inl res =>
        RtVal.ofResult? res = some .panic →
          wpArgs prog es Φ_panic K_vals ⊢ Φ_panic .panic := by
  cases n with
  | zero => cases heval
  | succ m =>
    have h := wpArgs_stepEvalArgs_succ
      (fun Ψ he hres => wp_stepEval he Ψ hres) heval Φ_panic K_vals
    cases out with
    | inr vs => exact h
    | inl res => exact h

/-- Specialization of `wp_stepEval` to any terminating `r : RtVal`. -/
theorem wp_stepEval_toResult {prog : Prog} {n : Nat} {e : Expr} {r : RtVal} (Φ : Post PROP)
    (heval : StepEval prog n e r.toResult) :
    wp prog e Φ ⊢ Φ r :=
  wp_stepEval heval Φ (RtVal.ofResult?_toResult r)

/-- Specialization of `wp_stepEval` to normal value termination `StepEval prog n e (.val v)`. -/
theorem wp_stepEval_val {prog : Prog} {n : Nat} {e : Expr} {v : Val} (Φ : Post PROP)
    (heval : StepEval prog n e (.val v)) :
    wp prog e Φ ⊢ Φ (.val v) :=
  wp_stepEval heval Φ rfl

/-- Specialization of `wp_stepEval` to panic termination `StepEval prog n e .panic`. -/
theorem wp_stepEval_panic {prog : Prog} {n : Nat} {e : Expr} (Φ : Post PROP)
    (heval : StepEval prog n e .panic) :
    wp prog e Φ ⊢ Φ .panic :=
  wp_stepEval heval Φ rfl

end BigStepInversion

/-! ## 3. Stuck-Freedom & Adequacy in `UPred M` and `IProp GF` -/

section AdequacyUPred

variable {M : Type u} [UORA M]

mutual
  private theorem wp_safe_succ_expr {prog : Prog} {m : Nat}
      (ih_fuel : ∀ (e : Expr) {Φ : Post (UPred M)},
        (⊢@{UPred M} wp prog e Φ) → ∃ res, StepEval prog m e res)
      (e : Expr) {Φ : Post (UPred M)}
      (hwp : ⊢@{UPred M} wp prog e Φ) :
      ∃ res, StepEval prog (m + 1) e res := by
    match e with
    | .val v =>
        exact ⟨.val v, .val m v⟩
    | .lam x body =>
        exact ⟨.val (.lam x body), .lam m x body⟩
    | .panic =>
        exact ⟨.panic, .panic m⟩
    | .var x =>
        rw [wp_var] at hwp
        exact (UPred.consistency hwp).elim
    | .unop op e₀ =>
        rw [wp_unop] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .unopAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .unopAbort he₀ trivial⟩
        | val v =>
          have hv := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hv
          cases hop : evalUnOp op v with
          | some v' => exact ⟨.val v', .unopVal he₀ hop⟩
          | none => rw [hop] at hv; exact (UPred.consistency hv).elim
    | .binop op e₀ e₁ =>
        rw [wp_binop] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .binopAbortLeft he₀ trivial⟩
        | panic => exact ⟨.panic, .binopAbortLeft he₀ trivial⟩
        | val v₀ =>
          have hwp₁ := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hwp₁
          obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp₁
          cases res₁ with
          | div => exact ⟨.div, .binopAbortRight he₀ he₁ trivial⟩
          | panic => exact ⟨.panic, .binopAbortRight he₀ he₁ trivial⟩
          | val v₁ =>
            have hv := hwp₁.trans (wp_stepEval_val _ he₁)
            dsimp only [bindVal] at hv
            cases hop : evalBinOp op v₀ v₁ with
            | some v' => exact ⟨.val v', .binopVal he₀ he₁ hop⟩
            | none => rw [hop] at hv; exact (UPred.consistency hv).elim
    | .pair e₀ e₁ =>
        rw [wp_pair] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .pairAbortLeft he₀ trivial⟩
        | panic => exact ⟨.panic, .pairAbortLeft he₀ trivial⟩
        | val v₀ =>
          have hwp₁ := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hwp₁
          obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp₁
          cases res₁ with
          | div => exact ⟨.div, .pairAbortRight he₀ he₁ trivial⟩
          | panic => exact ⟨.panic, .pairAbortRight he₀ he₁ trivial⟩
          | val v₁ => exact ⟨.val (.pair v₀ v₁), .pairVal he₀ he₁⟩
    | .fst e₀ =>
        rw [wp_fst] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .fstAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .fstAbort he₀ trivial⟩
        | val v =>
          have hv := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hv
          cases v with
          | pair v₀ v₁ => exact ⟨.val v₀, .fstVal he₀⟩
          | _ => exact (UPred.consistency hv).elim
    | .snd e₀ =>
        rw [wp_snd] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .sndAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .sndAbort he₀ trivial⟩
        | val v =>
          have hv := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hv
          cases v with
          | pair v₀ v₁ => exact ⟨.val v₁, .sndVal he₀⟩
          | _ => exact (UPred.consistency hv).elim
    | .inl e₀ =>
        rw [wp_inl] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .inlAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .inlAbort he₀ trivial⟩
        | val v => exact ⟨.val (.inl v), .inlVal he₀⟩
    | .inr e₀ =>
        rw [wp_inr] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .inrAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .inrAbort he₀ trivial⟩
        | val v => exact ⟨.val (.inr v), .inrVal he₀⟩
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        rw [wp_matchSum] at hwp
        obtain ⟨res₀, he₀⟩ := wp_safe_succ_expr ih_fuel e₀ hwp
        cases res₀ with
        | div => exact ⟨.div, .matchAbort he₀ trivial⟩
        | panic => exact ⟨.panic, .matchAbort he₀ trivial⟩
        | val v =>
          have hv := hwp.trans (wp_stepEval_val _ he₀)
          dsimp only [bindVal] at hv
          cases v with
          | inl v₀ =>
            obtain ⟨res_b, hb⟩ := wp_safe_succ_expr ih_fuel (e_inl.subst x₀ v₀) hv
            exact ⟨res_b, .matchInl he₀ hb⟩
          | inr v₁ =>
            obtain ⟨res_b, hb⟩ := wp_safe_succ_expr ih_fuel (e_inr.subst x₁ v₁) hv
            exact ⟨res_b, .matchInr he₀ hb⟩
          | _ => exact (UPred.consistency hv).elim
    | .ite ec et ee =>
        rw [wp_ite] at hwp
        obtain ⟨resc, hc⟩ := wp_safe_succ_expr ih_fuel ec hwp
        cases resc with
        | div => exact ⟨.div, .iteAbort hc trivial⟩
        | panic => exact ⟨.panic, .iteAbort hc trivial⟩
        | val v =>
          have hv := hwp.trans (wp_stepEval_val _ hc)
          dsimp only [bindVal] at hv
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true =>
                obtain ⟨res_t, ht⟩ := wp_safe_succ_expr ih_fuel et hv
                exact ⟨res_t, .iteTrue hc ht⟩
              | false =>
                obtain ⟨res_e, he⟩ := wp_safe_succ_expr ih_fuel ee hv
                exact ⟨res_e, .iteFalse hc he⟩
            | _ => exact (UPred.consistency hv).elim
          | _ => exact (UPred.consistency hv).elim
    | .letIn x e₁ e₂ =>
        rw [wp_letIn] at hwp
        obtain ⟨res₁, he₁⟩ := wp_safe_succ_expr ih_fuel e₁ hwp
        cases res₁ with
        | div => exact ⟨.div, .letAbort he₁ trivial⟩
        | panic => exact ⟨.panic, .letAbort he₁ trivial⟩
        | val v₁ =>
          have hwp₂ := hwp.trans (wp_stepEval_val _ he₁)
          dsimp only [bindVal] at hwp₂
          obtain ⟨res₂, he₂⟩ := wp_safe_succ_expr ih_fuel (e₂.subst x v₁) hwp₂
          exact ⟨res₂, .letVal he₁ he₂⟩
    | .app ef ea =>
        rw [wp_app] at hwp
        obtain ⟨resf, hef⟩ := wp_safe_succ_expr ih_fuel ef hwp
        cases resf with
        | div => exact ⟨.div, .appAbortFn hef trivial⟩
        | panic => exact ⟨.panic, .appAbortFn hef trivial⟩
        | val vf =>
          have hwpa := hwp.trans (wp_stepEval_val _ hef)
          dsimp only [bindVal] at hwpa
          obtain ⟨resa, hea⟩ := wp_safe_succ_expr ih_fuel ea hwpa
          cases resa with
          | div => exact ⟨.div, .appAbortArg hef hea trivial⟩
          | panic => exact ⟨.panic, .appAbortArg hef hea trivial⟩
          | val va =>
            have hv := hwpa.trans (wp_stepEval_val _ hea)
            dsimp only [bindVal] at hv
            cases vf with
            | lam x body =>
              obtain ⟨res_b, hbody⟩ := ih_fuel (body.subst x va) hv
              exact ⟨res_b, .appVal hef hea hbody⟩
            | _ => exact (UPred.consistency hv).elim
    | .call fn args =>
        rw [wp_call] at hwp
        obtain ⟨out, hargs⟩ := wp_safe_succ_args ih_fuel args hwp
        cases out with
        | inl res =>
            exact ⟨res, .callAbortArgs hargs⟩
        | inr vs =>
            have hcall := hwp.trans (wpArgs_stepEvalArgs hargs Φ _)
            cases hfind : prog.findFun? fn with
            | none =>
                rw [hfind] at hcall
                exact (UPred.consistency hcall).elim
            | some fd =>
                rw [hfind] at hcall
                by_cases hlen : fd.params.length = vs.length
                · simp only [hlen, ↓reduceIte] at hcall
                  obtain ⟨res_b, hbody⟩ :=
                    ih_fuel (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) hcall
                  exact ⟨res_b, .callVal hargs hfind hlen hbody⟩
                · simp only [hlen, ↓reduceIte] at hcall
                  exact (UPred.consistency hcall).elim
    | .loop e_init x_acc e_body =>
        rw [wp_loop] at hwp
        obtain ⟨res_i, hinit⟩ := wp_safe_succ_expr ih_fuel e_init hwp
        cases res_i with
        | div => exact ⟨.div, .loopInitAbort hinit trivial⟩
        | panic => exact ⟨.panic, .loopInitAbort hinit trivial⟩
        | val v_init =>
          have hwp_b := hwp.trans (wp_stepEval_val _ hinit)
          dsimp only [bindVal] at hwp_b
          obtain ⟨res_b, hbody⟩ := wp_safe_succ_expr ih_fuel (e_body.subst x_acc v_init) hwp_b
          cases res_b with
          | div => exact ⟨.div, .loopBodyAbort hinit hbody trivial⟩
          | panic => exact ⟨.panic, .loopBodyAbort hinit hbody trivial⟩
          | val v_step =>
            have hv := hwp_b.trans (wp_stepEval_val _ hbody)
            dsimp only [bindVal] at hv
            cases v_step with
            | inr v_out => exact ⟨.val v_out, .loopBreak hinit hbody⟩
            | inl v_next =>
              obtain ⟨res_rest, hrest⟩ := ih_fuel (.loop (.val v_next) x_acc e_body) hv
              exact ⟨res_rest, .loopContinue hinit hbody hrest⟩
            | _ => exact (UPred.consistency hv).elim
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wp_safe_succ_args {prog : Prog} {m : Nat}
      (ih_fuel : ∀ (e : Expr) {Φ : Post (UPred M)},
        (⊢@{UPred M} wp prog e Φ) → ∃ res, StepEval prog m e res)
      (es : List Expr) {Φ_panic : Post (UPred M)} {K_vals : List Val → UPred M}
      (hargs : ⊢@{UPred M} wpArgs prog es Φ_panic K_vals) :
      ∃ out, StepEvalArgs prog (m + 1) es out := by
    match es with
    | [] =>
        exact ⟨.inr [], .nil m⟩
    | e :: rest =>
        rw [wpArgs_cons] at hargs
        obtain ⟨res, he⟩ := wp_safe_succ_expr ih_fuel e hargs
        cases res with
        | div => exact ⟨.inl .div, .consAbortHead he trivial⟩
        | panic => exact ⟨.inl .panic, .consAbortHead he trivial⟩
        | val v =>
          have hrest := hargs.trans (wp_stepEval_val _ he)
          dsimp only [bindVal] at hrest
          obtain ⟨out, hes⟩ := wp_safe_succ_args ih_fuel rest hrest
          cases out with
          | inl res' => exact ⟨.inl res', .consAbortTail he hes⟩
          | inr vs => exact ⟨.inr (v :: vs), .consVal he hes⟩
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- **Stuck-Freedom (`wp_adequacy_safe_uPred`)**:
    if `⊢@{UPred M} wp prog e Φ`, then at every fuel `n` evaluation produces a well-defined
    `Result` (`val`, `panic`, or `div`) and never gets stuck on a type/scope/arity error. -/
theorem wp_adequacy_safe_uPred {prog : Prog} {e : Expr} {Φ : Post (UPred M)}
    (hwp : ⊢@{UPred M} wp prog e Φ) (n : Nat) :
    ∃ res, StepEval prog n e res := by
  induction n generalizing e Φ with
  | zero => exact ⟨.div, .zero e⟩
  | succ m ih => exact wp_safe_succ_expr (fun e' {Ψ} h' => @ih e' Ψ h') e hwp

/-- **Partial Correctness Adequacy (`wp_adequacy_uPred`)**:
    if `⊢@{UPred M} wp prog e (fun r => iprop(⌜φ r⌝))`, then any terminating evaluation
    `StepEval prog n e r.toResult` satisfies the pure postcondition `φ r`. -/
theorem wp_adequacy_uPred {prog : Prog} {e : Expr} {φ : RtVal → Prop}
    (hwp : ⊢@{UPred M} wp prog e (fun r => iprop(⌜φ r⌝)))
    {n : Nat} {r : RtVal} (heval : StepEval prog n e r.toResult) :
    φ r :=
  UPred.pure_soundness (hwp.trans (wp_stepEval_toResult _ heval))

end AdequacyUPred

section AdequacyIProp

/-- **Adequacy for `IProp GF`**: pure postcondition soundness w.r.t. `StepEval`. -/
theorem wp_adequacy (GF : BundledGFunctors) {prog : Prog} {e : Expr} {φ : RtVal → Prop}
    (hwp : ⊢@{IProp GF} wp prog e (fun r => iprop(⌜φ r⌝)))
    {n : Nat} {r : RtVal} (heval : StepEval prog n e r.toResult) :
    φ r :=
  wp_adequacy_uPred hwp heval

/-- **Stuck-Freedom for `IProp GF`**: `⊢@{IProp GF} wp prog e Φ` implies `e` never gets stuck. -/
theorem wp_adequacy_safe (GF : BundledGFunctors) {prog : Prog} {e : Expr} {Φ : Post (IProp GF)}
    (hwp : ⊢@{IProp GF} wp prog e Φ) (n : Nat) :
    ∃ res, StepEval prog n e res :=
  wp_adequacy_safe_uPred hwp n

/-- **Combined Value & Panic-Freedom Adequacy (`wp_adequacy_val`)**:
    if `⊢@{IProp GF} wp prog e (fun r => iprop(⌜∃ v, r = .val v ∧ ψ v⌝))`, then:
    1. `e` never gets stuck (`∀ n, ∃ res, StepEval prog n e res`),
    2. `e` never panics (`∀ n, ¬ StepEval prog n e .panic`), and
    3. every terminating value `v` satisfies `ψ v` (`StepEval prog n e (.val v) → ψ v`). -/
theorem wp_adequacy_val (GF : BundledGFunctors) {prog : Prog} {e : Expr} {ψ : Val → Prop}
    (hwp : ⊢@{IProp GF} wp prog e (fun r => iprop(⌜∃ v, r = .val v ∧ ψ v⌝))) :
    (∀ n, ∃ res, StepEval prog n e res) ∧
    (∀ n, ¬ StepEval prog n e .panic) ∧
    (∀ n v, StepEval prog n e (.val v) → ψ v) := by
  refine ⟨wp_adequacy_safe GF hwp, ?_, ?_⟩
  · intro n hpanic
    obtain ⟨v, hcontra, _⟩ := wp_adequacy GF hwp (r := .panic) hpanic
    cases hcontra
  · intro n v hval
    obtain ⟨v', hv, hψ⟩ := wp_adequacy GF hwp (r := .val v) hval
    cases hv
    exact hψ

end AdequacyIProp

/-! ## 4. End-to-End Verification Examples -/

section Examples

/-- Empty Ghost Functor bundle for pure `IProp` adequacy instantiations. -/
def EmptyGF : BundledGFunctors := fun _ => ⟨constOF Unit⟩

/-! ### Example 1: Straight-Line Substitution & Binary Operators -/

/-- `let x := 20 + 1 in x + x` evaluates syntactically to `42`. -/
def exLetExpr : Expr :=
  .letIn "x" (.binop .add (.int 20) (.int 1))
    (.binop .add (.var "x") (.var "x"))

theorem wp_exLetExpr {PROP : Type u} [BI PROP] (prog : Prog) :
    ⊢@{PROP} HLLC_WP[prog] exLetExpr {{ r, ⌜r = .int 42⌝ }} := by
  unfold exLetExpr
  wp_pures

/-- The same proof, one `wp_pure` step at a time (`20 + 1 ↦ 21`, `let x := 21 ↦ 21 + 21`,
    `21 + 21 ↦ 42`), finishing with `wp_val`. -/
theorem wp_exLetExpr_steps {PROP : Type u} [BI PROP] (prog : Prog) :
    ⊢@{PROP} HLLC_WP[prog] exLetExpr {{ r, ⌜r = .int 42⌝ }} := by
  unfold exLetExpr
  wp_pure
  wp_pure
  wp_pure
  wp_val

theorem exLetExpr_adequate {n : Nat} {v : Val}
    (h : StepEval [] n exLetExpr (.val v)) : v = .int 42 := by
  have had := wp_adequacy EmptyGF (wp_exLetExpr (PROP := IProp EmptyGF) []) (r := .val v) h
  cases had
  rfl

/-! ### Example 2: Panic Bubbling Through Enclosing Contexts (`WP-bind`) -/

/-- `10 + (if false then 1 else panic)` bubbles `.panic` out of the addition context. -/
def exPanicExpr : Expr :=
  .binop .add (.int 10) (.ite (.bool Bool.false) (.int 1) .panic)

theorem wp_exPanicExpr {PROP : Type u} [BI PROP] (prog : Prog) :
    ⊢@{PROP} HLLC_WP[prog] exPanicExpr {{ r, ⌜r = .panic⌝ }} := by
  unfold exPanicExpr
  -- focus on the active redex `if false then 1 else panic` (`WP-bind`), reduce it to `panic`,
  -- and let the panic bubble out of the enclosing addition
  wp_bind
  wp_pures

/-- Manual `WP-bind` via the function-level evaluation context `fun e => 10 + e` (`IsEctx`). -/
theorem wp_exPanicExpr_ctx {PROP : Type u} [BI PROP] (prog : Prog) :
    ⊢@{PROP} HLLC_WP[prog] exPanicExpr {{ r, ⌜r = .panic⌝ }} := by
  unfold exPanicExpr
  rw [wp_bind_ctx_eq (fun e => Expr.binop .add (.int 10) e)]
  wp_pures

/-! ### Example 3: Countdown Loop Verified via `wp_loop_inv` (No `▷` Needed) -/

/-- `loop n (acc => if acc <= 0 then inr acc else inl (acc - 1))` counts down to `0` for `n ≥ 0`. -/
def countdownLoop (n : Int) : Expr :=
  .loop (.int n) "acc"
    (.ite (.binop .le (.var "acc") (.int 0))
      (.inr (.var "acc"))
      (.inl (.binop .sub (.var "acc") (.int 1))))

theorem wp_countdownLoop {PROP : Type u} [BI PROP] [BIAffine PROP] (prog : Prog) (n : Int)
    (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[prog] (countdownLoop n) {{ r, ⌜r = .int 0⌝ }} := by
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
    exact ⟨k - 1, by omega, rfl⟩

/-- The same loop verified with the general (spatial) invariant rule `wp_loop_inv` in an
    arbitrary (possibly non-affine) BI, using `<affine> ⌜_⌝` as the invariant. -/
theorem wp_countdownLoop_inv {PROP : Type u} [BI PROP] (prog : Prog) (n : Int) (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[prog] (countdownLoop n) {{ r, ⌜r = .int 0⌝ }} := by
  let Inv : Val → PROP := fun v => iprop(∃ k : Int, <affine> ⌜0 ≤ k ∧ v = .int k⌝)
  dsimp only [countdownLoop]
  iapply (wp_loop_inv Inv "acc" _ _) $$ [] %(.int n)
  · iintro !> %v ⟨%k, %hk⟩
    rcases hk with ⟨hk0, rfl⟩
    wp_pures
    by_cases hle : k ≤ 0
    · have hk_zero : k = 0 := by omega
      subst hk_zero
      wp_pures
    · rw [decide_eq_false hle]
      wp_pures
      iexists (k - 1)
      iintro !%
      exact ⟨by omega, rfl⟩
  · iexists n
    iintro !%
    exact ⟨hn, rfl⟩

/-- A loop bound by `let`: `let r := countdown n in r + 1` evaluates to `1` (`wp_letIn_loop_inv`). -/
theorem wp_countdownLoop_letIn {PROP : Type u} [BI PROP] [BIAffine PROP] (prog : Prog) (n : Int)
    (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[prog] (.letIn "r" (countdownLoop n) (.binop .add (.var "r") (.int 1)))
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
      exact ⟨k - 1, by omega, rfl⟩
  · rintro v rfl
    wp_pures

theorem countdownLoop_adequate (n : Int) (hn : 0 ≤ n) :
    (∀ fuel, ∃ res, StepEval [] fuel (countdownLoop n) res) ∧
    (∀ fuel, ¬ StepEval [] fuel (countdownLoop n) .panic) ∧
    (∀ fuel v, StepEval [] fuel (countdownLoop n) (.val v) → v = .int 0) := by
  have hwp : ⊢@{IProp EmptyGF} wp [] (countdownLoop n)
      (fun r => iprop(⌜∃ v, r = .val v ∧ v = .int 0⌝)) := by
    ihave Hloop := wp_countdownLoop (PROP := IProp EmptyGF) [] n hn
    iapply wp_wand $$ [] Hloop
    iintro %r %hr
    subst hr
    iintro !%
    exact ⟨.int 0, rfl, rfl⟩
  exact wp_adequacy_val EmptyGF hwp

/-! ### Example 4: Recursive `sumTo` Function Verified via `wp_call_coind` (No `▷` Needed) -/

/-- `fn sumTo(n: int) -> int { if n <= 0 then 0 else n + sumTo(n - 1) }` -/
def sumToDecl : FunDecl where
  name := "sumTo"
  params := [("n", .int)]
  retTy := .int
  body :=
    .ite (.binop .le (.var "n") (.int 0))
      (.int 0)
      (.binop .add (.var "n") (.call "sumTo" [.binop .sub (.var "n") (.int 1)]))

def sumToProg : Prog := [sumToDecl]

theorem wp_sumTo {PROP : Type u} [BI PROP] (n : Int) (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[sumToProg] (.call "sumTo" [.int n]) {{ r,
      ⌜∃ s : Int, r = .int s ∧ 2 * s = n * (n + 1)⌝ }} := by
  let Pre : List Val → PROP := fun vs =>
    iprop(∃ k : Int, <affine> ⌜0 ≤ k ∧ vs = [.int k]⌝)
  let PostSpec : List Val → Post PROP := fun vs r =>
    iprop(<affine> ⌜∃ k s : Int, vs = [.int k] ∧ r = .int s ∧ 2 * s = k * (k + 1)⌝)
  have hfind : sumToProg.findFun? "sumTo" = some sumToDecl := rfl
  have hcall : ⊢@{PROP}
      wp sumToProg (.call "sumTo" (EctxItem.valExprs [.int n])) (PostSpec [.int n]) := by
    iapply (wp_call_coind (PROP := PROP) (prog := sumToProg) hfind Pre PostSpec) $$ [] %([.int n]) %rfl
    · iintro !> %rec_k %hrec_wand #Hlift #Hrec %vs %hlen ⟨%k, %hk⟩
      rcases hk with ⟨hk0, rfl⟩
      simp only [sumToDecl, List.map, List.zip_cons_cons, List.zip_nil_right,
        Expr.substMany, List.foldl, Expr.subst, Expr.substList,
        beq_self_eq_true, ↓reduceIte]
      rw [wpStep_ite]
      simp only [wpStep_binop, wpStep_val, evalBinOp, bindVal_val]
      by_cases hle : k ≤ 0
      · have hk_zero : k = 0 := by omega
        subst hk_zero
        have hdec : decide ((0 : Int) ≤ 0) = Bool.true := rfl
        rw [hdec]
        simp only [PostSpec]
        iintro !%
        exact ⟨0, 0, rfl, rfl, rfl⟩
      · have hdec : decide (k ≤ 0) = Bool.false := decide_eq_false hle
        rw [hdec]
        simp only [wpStep_binop, wpStep_val, bindVal_val, wpStep_call,
          wpStepArgs_cons, wpStepArgs_nil, evalBinOp, hfind]
        have hlen1 : sumToDecl.params.length = [Val.int (k - 1)].length := rfl
        simp only [hlen1, ↓reduceIte]
        dsimp only [sumToDecl, Expr.substMany, List.map]
        iapply Hrec $$ %([Val.int (k - 1)]) %hlen1
        · dsimp only [Pre]
          iexists (k - 1)
          iintro !%
          exact ⟨by omega, rfl⟩
        · iintro %r_rec %hr_rec
          rcases hr_rec with ⟨k', s, hvs_eq, rfl, hs⟩
          injection hvs_eq with hhead
          injection hhead with hlit
          injection hlit with hk'
          subst hk'
          simp only [bindVal_val, PostSpec]
          iintro !%
          refine ⟨k, k + s, rfl, rfl, ?_⟩
          have hk1 : k - 1 + 1 = k := by omega
          calc
            2 * (k + s) = 2 * k + 2 * s := Int.mul_add 2 k s
            _ = 2 * k + (k - 1) * k := by rw [hs, hk1]
            _ = k * (k + 1) := by
              rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
              omega
    · dsimp only [Pre]
      iexists n
      iintro !%
      exact ⟨hn, rfl⟩
  dsimp only [EctxItem.valExprs, List.map] at hcall
  ihave Hcall := hcall
  iapply wp_wand $$ [] Hcall
  iintro %r %hr
  rcases hr with ⟨k, s, hvs, rfl, hs⟩
  injection hvs with hhead
  injection hhead with hlit
  injection hlit with hk
  subst hk
  iintro !%
  exact ⟨s, rfl, hs⟩

theorem sumTo_adequate (n : Int) (hn : 0 ≤ n) {fuel : Nat} {v : Val}
    (heval : StepEval sumToProg fuel (.call "sumTo" [.int n]) (.val v)) :
    ∃ s : Int, v = .int s ∧ 2 * s = n * (n + 1) := by
  have had := wp_adequacy EmptyGF (wp_sumTo (PROP := IProp EmptyGF) n hn) (r := .val v) heval
  rcases had with ⟨s, hv, hs⟩
  cases hv
  exact ⟨s, rfl, hs⟩

/-! ### Example 5: Unfolding Calls (`wp_call`) and Chaining Specifications (`wp_apply`) -/

/-- Unfolding `sumTo 3` symbolically with `wp_call` + `wp_pures` (four recursive calls). -/
theorem wp_sumTo_three {PROP : Type u} [BI PROP] :
    ⊢@{PROP} HLLC_WP[sumToProg] (.call "sumTo" [.int 3]) {{ r, ⌜r = .int 6⌝ }} := by
  wp_call; wp_pures
  wp_call; wp_pures
  wp_call; wp_pures
  wp_call; wp_pures

/-- Chaining the specification `wp_sumTo` through `let s := sumTo n in s * 2` (`wp_apply`). -/
theorem wp_sumTo_letIn {PROP : Type u} [BI PROP] [BIAffine PROP] (n : Int) (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[sumToProg] (.letIn "s" (.call "sumTo" [.int n]) (.binop .mul (.var "s") (.int 2)))
      {{ r, ⌜r = .int (n * (n + 1))⌝ }} := by
  wp_apply (wp_sumTo n hn)
  obtain ⟨s, hs, hsum⟩ := hv
  cases hs
  wp_pures
  simp only [Val.int, RtVal.int, RtVal.val.injEq, Val.lit.injEq, Lit.int.injEq]
  omega

/-- Chaining a specification into a non-`let` evaluation context: `1 + sumTo n` (`wp_apply`). -/
theorem wp_sumTo_ctx {PROP : Type u} [BI PROP] [BIAffine PROP] (n : Int) (hn : 0 ≤ n) :
    ⊢@{PROP} HLLC_WP[sumToProg] (.binop .add (.int 1) (.call "sumTo" [.int n]))
      {{ r, ⌜∃ s : Int, r = .int (1 + s) ∧ 2 * s = n * (n + 1)⌝ }} := by
  wp_apply (wp_sumTo n hn)
  obtain ⟨s, hs, hsum⟩ := hv
  cases hs
  wp_pures
  exact ⟨s, rfl, hsum⟩

/-- Chaining an exact-value specification (`wp_letIn_eq_val`) from inside the Iris proof mode,
    keeping a spatial resource `P` across the call. -/
theorem wp_sumTo_three_frame {PROP : Type u} [BI PROP] [BIAffine PROP] (P : PROP) :
    P ⊢ HLLC_WP[sumToProg] (.letIn "s" (.call "sumTo" [.int 3]) (.binop .add (.var "s") (.int 1)))
      {{ r, ⌜r = .int 7⌝ ∗ P }} := by
  iintro HP
  wp_apply wp_sumTo_three
  wp_pures
  isplit
  · iintro !%; trivial
  · iexact HP

end Examples

end LeanDev.HLLC.Iris
