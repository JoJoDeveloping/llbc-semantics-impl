import LeanDev.HLLC.Semantics

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## Helper Lemmas on Results and Aborts -/

theorem Result.isAbort_iff (r : Result) : r.isAbort ↔ r = .panic ∨ r = .div := by
  cases r <;> simp [Result.isAbort]

theorem Result.val_ne_panic (v : Val) : Result.val v ≠ Result.panic := by
  intro h; cases h

theorem Result.val_ne_div (v : Val) : Result.val v ≠ Result.div := by
  intro h; cases h

theorem Result.panic_ne_val (v : Val) : Result.panic ≠ Result.val v := by
  intro h; cases h

theorem Result.div_ne_val (v : Val) : Result.div ≠ Result.val v := by
  intro h; cases h

theorem Result.no_val_abort {v : Val} {r : Result} (hv : r = Result.val v) (ha : r.isAbort) : False := by
  subst hv
  cases ha

/-! ## Determinism of Evaluation -/

mutual
  theorem StepEval.deterministic {prog : Prog} {n : Nat} {e : Expr} {r₁ r₂ : Result}
      (h₁ : StepEval prog n e r₁) (h₂ : StepEval prog n e r₂) : r₁ = r₂ := match h₁ with
    | .zero _ => by cases h₂; rfl
    | .val _ _ => by cases h₂; rfl
    | .lam _ _ _ => by cases h₂; rfl
    | .panic _ => by cases h₂; rfl
    | .unopVal he₁ hop₁ => by
        cases h₂ with
        | unopVal he₂ hop₂ =>
            have := StepEval.deterministic he₁ he₂
            injection this with this; subst this
            rw [hop₁] at hop₂; injection hop₂ with hop₂; subst hop₂; rfl
        | unopAbort he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
    | .unopAbort he₁ habort₁ => by
        cases h₂ with
        | unopVal he₂ hop₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | unopAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .binopVal he₀₁ he₁₁ hop₁ => by
        cases h₂ with
        | binopVal he₀₂ he₁₂ hop₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            injection h₀ with h₀; subst h₀
            injection h₁ with h₁; subst h₁
            rw [hop₁] at hop₂; injection hop₂ with hop₂; subst hop₂; rfl
        | binopAbortLeft he₀₂ habort =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort
        | binopAbortRight he₀₂ he₁₂ habort =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort
    | .binopAbortLeft he₀₁ habort₁ => by
        cases h₂ with
        | binopVal he₀₂ he₁₂ hop₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₁
        | binopAbortLeft he₀₂ habort₂ =>
            exact StepEval.deterministic he₀₁ he₀₂
        | binopAbortRight he₀₂ he₁₂ habort₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₁
    | .binopAbortRight he₀₁ he₁₁ habort₁ => by
        cases h₂ with
        | binopVal he₀₂ he₁₂ hop₂ =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort₁
        | binopAbortLeft he₀₂ habort₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₂
        | binopAbortRight he₀₂ he₁₂ habort₂ =>
            exact StepEval.deterministic he₁₁ he₁₂
    | .pairVal he₀₁ he₁₁ => by
        cases h₂ with
        | pairVal he₀₂ he₁₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            injection h₀ with h₀; subst h₀
            injection h₁ with h₁; subst h₁
            rfl
        | pairAbortLeft he₀₂ habort =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort
        | pairAbortRight he₀₂ he₁₂ habort =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort
    | .pairAbortLeft he₀₁ habort₁ => by
        cases h₂ with
        | pairVal he₀₂ he₁₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₁
        | pairAbortLeft he₀₂ habort₂ =>
            exact StepEval.deterministic he₀₁ he₀₂
        | pairAbortRight he₀₂ he₁₂ habort₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₁
    | .pairAbortRight he₀₁ he₁₁ habort₁ => by
        cases h₂ with
        | pairVal he₀₂ he₁₂ =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort₁
        | pairAbortLeft he₀₂ habort₂ =>
            have h₀ := StepEval.deterministic he₀₁ he₀₂
            subst h₀; cases habort₂
        | pairAbortRight he₀₂ he₁₂ habort₂ =>
            exact StepEval.deterministic he₁₁ he₁₂
    | .fstVal he₁ => by
        cases h₂ with
        | fstVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            injection this with this; injection this with this; subst this; rfl
        | fstAbort he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
    | .fstAbort he₁ habort₁ => by
        cases h₂ with
        | fstVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | fstAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .sndVal he₁ => by
        cases h₂ with
        | sndVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            injection this with this; injection this with _ h; subst h; rfl
        | sndAbort he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
    | .sndAbort he₁ habort₁ => by
        cases h₂ with
        | sndVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | sndAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .inlVal he₁ => by
        cases h₂ with
        | inlVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            injection this with this; subst this; rfl
        | inlAbort he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
    | .inlAbort he₁ habort₁ => by
        cases h₂ with
        | inlVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | inlAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .inrVal he₁ => by
        cases h₂ with
        | inrVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            injection this with this; subst this; rfl
        | inrAbort he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
    | .inrAbort he₁ habort₁ => by
        cases h₂ with
        | inrVal he₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | inrAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .matchInl he₁ hbr₁ => by
        cases h₂ with
        | matchInl he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            injection he_eq with he_eq; injection he_eq with he_eq; subst he_eq
            exact StepEval.deterministic hbr₁ hbr₂
        | matchInr he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            injection he_eq with he_eq; contradiction
        | matchAbort he₂ habort =>
            have he_eq := StepEval.deterministic he₁ he₂
            subst he_eq; cases habort
    | .matchInr he₁ hbr₁ => by
        cases h₂ with
        | matchInl he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            injection he_eq with he_eq; contradiction
        | matchInr he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            injection he_eq with he_eq; injection he_eq with he_eq; subst he_eq
            exact StepEval.deterministic hbr₁ hbr₂
        | matchAbort he₂ habort =>
            have he_eq := StepEval.deterministic he₁ he₂
            subst he_eq; cases habort
    | .matchAbort he₁ habort₁ => by
        cases h₂ with
        | matchInl he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            subst he_eq; cases habort₁
        | matchInr he₂ hbr₂ =>
            have he_eq := StepEval.deterministic he₁ he₂
            subst he_eq; cases habort₁
        | matchAbort he₂ habort₂ =>
            exact StepEval.deterministic he₁ he₂
    | .iteTrue hc₁ ht₁ => by
        cases h₂ with
        | iteTrue hc₂ ht₂ =>
            exact StepEval.deterministic ht₁ ht₂
        | iteFalse hc₂ he₂ =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            injection hc_eq with hc_eq; injection hc_eq with hc_eq; contradiction
        | iteAbort hc₂ habort =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            subst hc_eq; cases habort
    | .iteFalse hc₁ he₁ => by
        cases h₂ with
        | iteTrue hc₂ ht₂ =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            injection hc_eq with hc_eq; injection hc_eq with hc_eq; contradiction
        | iteFalse hc₂ he₂ =>
            exact StepEval.deterministic he₁ he₂
        | iteAbort hc₂ habort =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            subst hc_eq; cases habort
    | .iteAbort hc₁ habort₁ => by
        cases h₂ with
        | iteTrue hc₂ ht₂ =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            subst hc_eq; cases habort₁
        | iteFalse hc₂ he₂ =>
            have hc_eq := StepEval.deterministic hc₁ hc₂
            subst hc_eq; cases habort₁
        | iteAbort hc₂ habort₂ =>
            exact StepEval.deterministic hc₁ hc₂
    | .letVal he₁₁ he₂₁ => by
        cases h₂ with
        | letVal he₁₂ he₂₂ =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            injection h₁ with h₁; subst h₁
            exact StepEval.deterministic he₂₁ he₂₂
        | letAbort he₁₂ habort =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort
    | .letAbort he₁₁ habort₁ => by
        cases h₂ with
        | letVal he₁₂ he₂₂ =>
            have h₁ := StepEval.deterministic he₁₁ he₁₂
            subst h₁; cases habort₁
        | letAbort he₁₂ habort₂ =>
            exact StepEval.deterministic he₁₁ he₁₂
    | .appVal hef₁ hea₁ hbody₁ => by
        cases h₂ with
        | appVal hef₂ hea₂ hbody₂ =>
            have hf := StepEval.deterministic hef₁ hef₂
            injection hf with hf; injection hf with hx hb; subst hx; subst hb
            have ha := StepEval.deterministic hea₁ hea₂
            injection ha with ha; subst ha
            exact StepEval.deterministic hbody₁ hbody₂
        | appAbortFn hef₂ habort =>
            have hf := StepEval.deterministic hef₁ hef₂
            subst hf; cases habort
        | appAbortArg hef₂ hea₂ habort =>
            have ha := StepEval.deterministic hea₁ hea₂
            subst ha; cases habort
    | .appAbortFn hef₁ habort₁ => by
        cases h₂ with
        | appVal hef₂ hea₂ hbody₂ =>
            have hf := StepEval.deterministic hef₁ hef₂
            subst hf; cases habort₁
        | appAbortFn hef₂ habort₂ =>
            exact StepEval.deterministic hef₁ hef₂
        | appAbortArg hef₂ hea₂ habort₂ =>
            have hf := StepEval.deterministic hef₁ hef₂
            subst hf; cases habort₁
    | .appAbortArg hef₁ hea₁ habort₁ => by
        cases h₂ with
        | appVal hef₂ hea₂ hbody₂ =>
            have ha := StepEval.deterministic hea₁ hea₂
            subst ha; cases habort₁
        | appAbortFn hef₂ habort₂ =>
            have hf := StepEval.deterministic hef₁ hef₂
            subst hf; cases habort₂
        | appAbortArg hef₂ hea₂ habort₂ =>
            exact StepEval.deterministic hea₁ hea₂
    | .callVal hargs₁ hfind₁ hlen₁ hbody₁ => by
        cases h₂ with
        | callVal hargs₂ hfind₂ hlen₂ hbody₂ =>
            have hargs := StepEvalArgs.deterministic hargs₁ hargs₂
            injection hargs with hargs; subst hargs
            rw [hfind₁] at hfind₂
            injection hfind₂ with hfind₂; subst hfind₂
            exact StepEval.deterministic hbody₁ hbody₂
        | callAbortArgs hargs₂ =>
            have hargs := StepEvalArgs.deterministic hargs₁ hargs₂
            contradiction
    | .callAbortArgs hargs₁ => by
        cases h₂ with
        | callVal hargs₂ hfind₂ hlen₂ hbody₂ =>
            have hargs := StepEvalArgs.deterministic hargs₁ hargs₂
            contradiction
        | callAbortArgs hargs₂ =>
            have hargs := StepEvalArgs.deterministic hargs₁ hargs₂
            injection hargs
    | .loopBreak hinit₁ hbody₁ => by
        cases h₂ with
        | loopBreak hinit₂ hbody₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            injection hb with hb; injection hb with hb; subst hb; rfl
        | loopContinue hinit₂ hbody₂ hrest₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            injection hb with hb; contradiction
        | loopInitAbort hinit₂ habort =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort
        | loopBodyAbort hinit₂ hbody₂ habort =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            subst hb; cases habort
    | .loopContinue hinit₁ hbody₁ hrest₁ => by
        cases h₂ with
        | loopBreak hinit₂ hbody₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            injection hb with hb; contradiction
        | loopContinue hinit₂ hbody₂ hrest₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            injection hb with hb; injection hb with hb; subst hb
            exact StepEval.deterministic hrest₁ hrest₂
        | loopInitAbort hinit₂ habort =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort
        | loopBodyAbort hinit₂ hbody₂ habort =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            subst hb; cases habort
    | .loopInitAbort hinit₁ habort₁ => by
        cases h₂ with
        | loopBreak hinit₂ hbody₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort₁
        | loopContinue hinit₂ hbody₂ hrest₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort₁
        | loopInitAbort hinit₂ habort₂ =>
            exact StepEval.deterministic hinit₁ hinit₂
        | loopBodyAbort hinit₂ hbody₂ habort₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort₁
    | .loopBodyAbort hinit₁ hbody₁ habort₁ => by
        cases h₂ with
        | loopBreak hinit₂ hbody₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            subst hb; cases habort₁
        | loopContinue hinit₂ hbody₂ hrest₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            have hb := StepEval.deterministic hbody₁ hbody₂
            subst hb; cases habort₁
        | loopInitAbort hinit₂ habort₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            subst hi; cases habort₂
        | loopBodyAbort hinit₂ hbody₂ habort₂ =>
            have hi := StepEval.deterministic hinit₁ hinit₂
            injection hi with hi; subst hi
            exact StepEval.deterministic hbody₁ hbody₂

  theorem StepEvalArgs.deterministic {prog : Prog} {n : Nat} {es : List Expr}
      {r₁ r₂ : Result ⊕ List Val}
      (h₁ : StepEvalArgs prog n es r₁) (h₂ : StepEvalArgs prog n es r₂) : r₁ = r₂ := match h₁ with
    | .nil _ => by cases h₂; rfl
    | .consVal he₁ hes₁ => by
        cases h₂ with
        | consVal he₂ hes₂ =>
            have h_e := StepEval.deterministic he₁ he₂
            have h_es := StepEvalArgs.deterministic hes₁ hes₂
            injection h_e with h_e
            injection h_es with h_es
            subst h_e; subst h_es
            rfl
        | consAbortHead he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
        | consAbortTail he₂ hes₂ =>
            have := StepEvalArgs.deterministic hes₁ hes₂
            contradiction
    | .consAbortHead he₁ habort₁ => by
        cases h₂ with
        | consVal he₂ hes₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
        | consAbortHead he₂ habort₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; rfl
        | consAbortTail he₂ hes₂ =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort₁
    | .consAbortTail he₁ hes₁ => by
        cases h₂ with
        | consVal he₂ hes₂ =>
            have := StepEvalArgs.deterministic hes₁ hes₂
            contradiction
        | consAbortHead he₂ habort =>
            have := StepEval.deterministic he₁ he₂
            subst this; cases habort
        | consAbortTail he₂ hes₂ =>
            have := StepEvalArgs.deterministic hes₁ hes₂
            exact this
end

end LeanDev.HLLC
