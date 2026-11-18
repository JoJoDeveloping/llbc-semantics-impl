/-
  Completeness of the Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC`
  (`LeanDev/HLLC/Iris/Completeness.lean`).

  Proves that `wp` on `IProp GF` is both sound and **complete** with respect to the step-indexed
  big-step semantics `HLLC.StepEval`, giving exact `↔` converses of the adequacy theorems:

  1. **Downward Fuel Reduction (`StepEval.of_le`)**: if `StepEval prog n e res` holds and `k ≤ n`,
     then at fuel `k` evaluation either yields the same `res` or runs out of fuel (`.div`).
  2. **Internal `IProp GF` Completeness & Exact Characterization (`wp_complete_wand`,
     `wp_eq_of_semSafe`)**: for any `[InvGS_gen hlc GF]` and mask `E : CoPset`, if `SemSafe prog e`
     (`∀ n, ∃ res, StepEval prog n e res`), then for *any* postcondition `Φ : Post GF`,
     `wp E prog e Φ = iprop(∀ n r, ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r)`.
  3. **Canonical Strongest-Postcondition Completeness (`wp_complete_semPost`)**:
     `SemSafe prog e → ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜∃ n, StepEval prog n e r.toResult⌝ }}`.
  4. **Exact Converses of Adequacy (`wp_safe_gen_iff`, `wp_adequacy_gen_iff`,
     `wp_adequacy_val_gen_iff`, `wp_safe_iff`, `wp_semPost_iff`, `wp_adequacy_iff`,
     `wp_adequacy_val_iff`)**: exact `↔` characterizations under `[InvGpreS GF]` (and specialized
     to `InvGF` at `E := ⊤`).
  5. **Type-Safety Corollary (`wp_semPost_of_hasType`)**: every well-typed closed `HLLC` expression
     automatically satisfies `HLLC_WP[prog] e @ E {{ r, ⌜ResultHasType prog r.toResult τ ∧ ...⌝ }}`.
-/
import LeanDev.HLLC.Determinism
import LeanDev.HLLC.Typing
import LeanDev.HLLC.Iris.Adequacy
import LeanDev.HLLC.Iris.LogicalRelation

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.OFE _root_.Iris.ProofMode

/-! ## 1. Downward Fuel Reduction (`StepEval.of_le` & `StepEvalArgs.of_le`) -/

section FuelReduction

mutual
  private theorem stepEval_of_le_succ {prog : Prog} {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {k : Nat},
        k ≤ m → StepEval prog m e res → StepEval prog k e res ∨ StepEval prog k e .div)
      {e : Expr} {res : Result} {k : Nat}
      (hle : k ≤ m) (heval : StepEval prog (m + 1) e res) :
      StepEval prog (k + 1) e res ∨ StepEval prog (k + 1) e .div := by
    match heval with
    | .val _ v => exact Or.inl (.val k v)
    | .lam _ x body => exact Or.inl (.lam k x body)
    | .panic _ => exact Or.inl (.panic k)
    | .unopVal he hop =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.unopVal he' hop)
        · exact Or.inr (.unopAbort hdiv trivial)
    | .unopAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.unopAbort he' habort)
        · exact Or.inr (.unopAbort hdiv trivial)
    | .binopVal he₀ he₁ hop =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
          · exact Or.inl (.binopVal he₀' he₁' hop)
          · exact Or.inr (.binopAbortRight he₀' hdiv₁ trivial)
        · exact Or.inr (.binopAbortLeft hdiv₀ trivial)
    | .binopAbortLeft he₀ habort =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · exact Or.inl (.binopAbortLeft he₀' habort)
        · exact Or.inr (.binopAbortLeft hdiv₀ trivial)
    | .binopAbortRight he₀ he₁ habort =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
          · exact Or.inl (.binopAbortRight he₀' he₁' habort)
          · exact Or.inr (.binopAbortRight he₀' hdiv₁ trivial)
        · exact Or.inr (.binopAbortLeft hdiv₀ trivial)
    | .pairVal he₀ he₁ =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
          · exact Or.inl (.pairVal he₀' he₁')
          · exact Or.inr (.pairAbortRight he₀' hdiv₁ trivial)
        · exact Or.inr (.pairAbortLeft hdiv₀ trivial)
    | .pairAbortLeft he₀ habort =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · exact Or.inl (.pairAbortLeft he₀' habort)
        · exact Or.inr (.pairAbortLeft hdiv₀ trivial)
    | .pairAbortRight he₀ he₁ habort =>
        rcases stepEval_of_le_succ ih_fuel hle he₀ with he₀' | hdiv₀
        · rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
          · exact Or.inl (.pairAbortRight he₀' he₁' habort)
          · exact Or.inr (.pairAbortRight he₀' hdiv₁ trivial)
        · exact Or.inr (.pairAbortLeft hdiv₀ trivial)
    | .fstVal he =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.fstVal he')
        · exact Or.inr (.fstAbort hdiv trivial)
    | .fstAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.fstAbort he' habort)
        · exact Or.inr (.fstAbort hdiv trivial)
    | .sndVal he =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.sndVal he')
        · exact Or.inr (.sndAbort hdiv trivial)
    | .sndAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.sndAbort he' habort)
        · exact Or.inr (.sndAbort hdiv trivial)
    | .inlVal he =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.inlVal he')
        · exact Or.inr (.inlAbort hdiv trivial)
    | .inlAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.inlAbort he' habort)
        · exact Or.inr (.inlAbort hdiv trivial)
    | .inrVal he =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.inrVal he')
        · exact Or.inr (.inrAbort hdiv trivial)
    | .inrAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.inrAbort he' habort)
        · exact Or.inr (.inrAbort hdiv trivial)
    | .matchInl he hbranch =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · rcases stepEval_of_le_succ ih_fuel hle hbranch with hb' | hdiv_b
          · exact Or.inl (.matchInl he' hb')
          · exact Or.inr (.matchInl he' hdiv_b)
        · exact Or.inr (.matchAbort hdiv trivial)
    | .matchInr he hbranch =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · rcases stepEval_of_le_succ ih_fuel hle hbranch with hb' | hdiv_b
          · exact Or.inl (.matchInr he' hb')
          · exact Or.inr (.matchInr he' hdiv_b)
        · exact Or.inr (.matchAbort hdiv trivial)
    | .matchAbort he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.matchAbort he' habort)
        · exact Or.inr (.matchAbort hdiv trivial)
    | .iteTrue hc ht =>
        rcases stepEval_of_le_succ ih_fuel hle hc with hc' | hdiv
        · rcases stepEval_of_le_succ ih_fuel hle ht with ht' | hdiv_t
          · exact Or.inl (.iteTrue hc' ht')
          · exact Or.inr (.iteTrue hc' hdiv_t)
        · exact Or.inr (.iteAbort hdiv trivial)
    | .iteFalse hc he =>
        rcases stepEval_of_le_succ ih_fuel hle hc with hc' | hdiv
        · rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv_e
          · exact Or.inl (.iteFalse hc' he')
          · exact Or.inr (.iteFalse hc' hdiv_e)
        · exact Or.inr (.iteAbort hdiv trivial)
    | .iteAbort hc habort =>
        rcases stepEval_of_le_succ ih_fuel hle hc with hc' | hdiv
        · exact Or.inl (.iteAbort hc' habort)
        · exact Or.inr (.iteAbort hdiv trivial)
    | .letVal he₁ he₂ =>
        rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
        · rcases stepEval_of_le_succ ih_fuel hle he₂ with he₂' | hdiv₂
          · exact Or.inl (.letVal he₁' he₂')
          · exact Or.inr (.letVal he₁' hdiv₂)
        · exact Or.inr (.letAbort hdiv₁ trivial)
    | .letAbort he₁ habort =>
        rcases stepEval_of_le_succ ih_fuel hle he₁ with he₁' | hdiv₁
        · exact Or.inl (.letAbort he₁' habort)
        · exact Or.inr (.letAbort hdiv₁ trivial)
    | .appVal hef hea hbody =>
        rcases stepEval_of_le_succ ih_fuel hle hef with hef' | hdiv_f
        · rcases stepEval_of_le_succ ih_fuel hle hea with hea' | hdiv_a
          · rcases ih_fuel hle hbody with hb' | hdiv_b
            · exact Or.inl (.appVal hef' hea' hb')
            · exact Or.inr (.appVal hef' hea' hdiv_b)
          · exact Or.inr (.appAbortArg hef' hdiv_a trivial)
        · exact Or.inr (.appAbortFn hdiv_f trivial)
    | .appAbortFn hef habort =>
        rcases stepEval_of_le_succ ih_fuel hle hef with hef' | hdiv_f
        · exact Or.inl (.appAbortFn hef' habort)
        · exact Or.inr (.appAbortFn hdiv_f trivial)
    | .appAbortArg hef hea habort =>
        rcases stepEval_of_le_succ ih_fuel hle hef with hef' | hdiv_f
        · rcases stepEval_of_le_succ ih_fuel hle hea with hea' | hdiv_a
          · exact Or.inl (.appAbortArg hef' hea' habort)
          · exact Or.inr (.appAbortArg hef' hdiv_a trivial)
        · exact Or.inr (.appAbortFn hdiv_f trivial)
    | .callVal hargs hfind hlen hbody =>
        rcases stepEvalArgs_of_le_succ ih_fuel hle hargs with hargs' | hdiv_args
        · rcases ih_fuel hle hbody with hb' | hdiv_b
          · exact Or.inl (.callVal hargs' hfind hlen hb')
          · exact Or.inr (.callVal hargs' hfind hlen hdiv_b)
        · exact Or.inr (.callAbortArgs hdiv_args)
    | .callAbortArgs hargs =>
        rcases stepEvalArgs_of_le_succ ih_fuel hle hargs with hargs' | hdiv_args
        · exact Or.inl (.callAbortArgs hargs')
        · exact Or.inr (.callAbortArgs hdiv_args)
    | .loopBreak hinit hbody =>
        rcases stepEval_of_le_succ ih_fuel hle hinit with hinit' | hdiv_i
        · rcases stepEval_of_le_succ ih_fuel hle hbody with hbody' | hdiv_b
          · exact Or.inl (.loopBreak hinit' hbody')
          · exact Or.inr (.loopBodyAbort hinit' hdiv_b trivial)
        · exact Or.inr (.loopInitAbort hdiv_i trivial)
    | .loopContinue hinit hbody hrest =>
        rcases stepEval_of_le_succ ih_fuel hle hinit with hinit' | hdiv_i
        · rcases stepEval_of_le_succ ih_fuel hle hbody with hbody' | hdiv_b
          · rcases ih_fuel hle hrest with hrest' | hdiv_r
            · exact Or.inl (.loopContinue hinit' hbody' hrest')
            · exact Or.inr (.loopContinue hinit' hbody' hdiv_r)
          · exact Or.inr (.loopBodyAbort hinit' hdiv_b trivial)
        · exact Or.inr (.loopInitAbort hdiv_i trivial)
    | .loopInitAbort hinit habort =>
        rcases stepEval_of_le_succ ih_fuel hle hinit with hinit' | hdiv_i
        · exact Or.inl (.loopInitAbort hinit' habort)
        · exact Or.inr (.loopInitAbort hdiv_i trivial)
    | .loopBodyAbort hinit hbody habort =>
        rcases stepEval_of_le_succ ih_fuel hle hinit with hinit' | hdiv_i
        · rcases stepEval_of_le_succ ih_fuel hle hbody with hbody' | hdiv_b
          · exact Or.inl (.loopBodyAbort hinit' hbody' habort)
          · exact Or.inr (.loopBodyAbort hinit' hdiv_b trivial)
        · exact Or.inr (.loopInitAbort hdiv_i trivial)
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem stepEvalArgs_of_le_succ {prog : Prog} {m : Nat}
      (ih_fuel : ∀ {e : Expr} {res : Result} {k : Nat},
        k ≤ m → StepEval prog m e res → StepEval prog k e res ∨ StepEval prog k e .div)
      {es : List Expr} {out : Result ⊕ List Val} {k : Nat}
      (hle : k ≤ m) (heval : StepEvalArgs prog (m + 1) es out) :
      StepEvalArgs prog (k + 1) es out ∨ StepEvalArgs prog (k + 1) es (.inl .div) := by
    match heval with
    | .nil _ => exact Or.inl (.nil k)
    | .consVal he hes =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · rcases stepEvalArgs_of_le_succ ih_fuel hle hes with hes' | hdiv_es
          · exact Or.inl (.consVal he' hes')
          · exact Or.inr (.consAbortTail he' hdiv_es)
        · exact Or.inr (.consAbortHead hdiv trivial)
    | .consAbortHead he habort =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · exact Or.inl (.consAbortHead he' habort)
        · exact Or.inr (.consAbortHead hdiv trivial)
    | .consAbortTail he hes =>
        rcases stepEval_of_le_succ ih_fuel hle he with he' | hdiv
        · rcases stepEvalArgs_of_le_succ ih_fuel hle hes with hes' | hdiv_es
          · exact Or.inl (.consAbortTail he' hes')
          · exact Or.inr (.consAbortTail he' hdiv_es)
        · exact Or.inr (.consAbortHead hdiv trivial)
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- **Downward Fuel Reduction (`stepEval_of_le`)**:
    if `StepEval prog n e res` holds and `k ≤ n`, then evaluating `e` at fuel `k` either
    yields the same `res` or runs out of fuel producing `.div` (it never gets stuck). -/
theorem stepEval_of_le {prog : Prog} {n k : Nat} {e : Expr} {res : Result}
    (hle : k ≤ n) (heval : StepEval prog n e res) :
    StepEval prog k e res ∨ StepEval prog k e .div := by
  induction n generalizing k e res with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      exact Or.inl heval
  | succ m ih =>
      cases k with
      | zero => exact Or.inr (.zero e)
      | succ k' =>
          exact stepEval_of_le_succ
            (fun hle' h' => ih hle' h')
            (Nat.le_of_succ_le_succ hle) heval

theorem stepEvalArgs_of_le {prog : Prog} {m k : Nat} {es : List Expr} {out : Result ⊕ List Val}
    (hle : k ≤ m) (heval : StepEvalArgs prog (m + 1) es out) :
    StepEvalArgs prog (k + 1) es out ∨ StepEvalArgs prog (k + 1) es (.inl .div) :=
  stepEvalArgs_of_le_succ (fun hle' h' => stepEval_of_le hle' h') hle heval

theorem stepEval_exists_of_le {prog : Prog} {n k : Nat} {e : Expr} {res : Result}
    (hle : k ≤ n) (heval : StepEval prog n e res) :
    ∃ res', StepEval prog k e res' := by
  rcases stepEval_of_le hle heval with h | h
  · exact ⟨res, h⟩
  · exact ⟨.div, h⟩

theorem stepEvalArgs_exists_of_le {prog : Prog} {m k : Nat} {es : List Expr}
    {out : Result ⊕ List Val}
    (hle : k ≤ m) (heval : StepEvalArgs prog (m + 1) es out) :
    ∃ out', StepEvalArgs prog (k + 1) es out' := by
  rcases stepEvalArgs_of_le hle heval with h | h
  · exact ⟨out, h⟩
  · exact ⟨.inl .div, h⟩

end FuelReduction

/-! ## 2. Semantic Safety (`SemSafe`) and Canonical Postcondition (`semPost`) -/

/-- Semantic safety (stuck-freedom at all step-indices): at every fuel `n`, `e` evaluates to
    some `Result` (`val`, `panic`, or `div`), i.e. `e` never gets stuck. -/
def SemSafe (prog : Prog) (e : Expr) : Prop :=
  ∀ n, ∃ res, StepEval prog n e res

/-- Argument-list semantic safety at all positive step-indices `m + 1`. -/
def SemSafeArgs (prog : Prog) (es : List Expr) : Prop :=
  ∀ m, ∃ out, StepEvalArgs prog (m + 1) es out

/-- Canonical semantic postcondition of `(prog, e)`:
    there is a step-index `n` at which `e` terminates in `r` (`val v` or `panic`). -/
def semPost (prog : Prog) (e : Expr) (r : RtVal) : Prop :=
  ∃ n, StepEval prog n e r.toResult

namespace SemSafe

theorem pos_fuel_of_toResult {prog : Prog} {n : Nat} {e : Expr} {r : RtVal}
    (h : StepEval prog n e r.toResult) : ∃ m, n = m + 1 := by
  cases n with
  | zero => cases r <;> cases h
  | succ m => exact ⟨m, rfl⟩

theorem pos_fuel_of_val {prog : Prog} {n : Nat} {e : Expr} {v : Val}
    (h : StepEval prog n e (.val v)) : ∃ m, n = m + 1 :=
  pos_fuel_of_toResult (r := .val v) h

theorem not_var {prog : Prog} (x : Var) : ¬ SemSafe prog (.var x) := by
  intro hsafe
  obtain ⟨_, h⟩ := hsafe 1
  cases h

theorem unop_sub {prog : Prog} {op : UnOp} {e₀ : Expr}
    (hsafe : SemSafe prog (.unop op e₀)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | unopVal he _ => exact ⟨_, he⟩
      | unopAbort he _ => exact ⟨_, he⟩

theorem unop_eval {prog : Prog} {op : UnOp} {e₀ : Expr} {n : Nat} {v : Val}
    (hsafe : SemSafe prog (.unop op e₀)) (he₀ : StepEval prog n e₀ (.val v)) :
    ∃ v', evalUnOp op v = some v' ∧ StepEval prog n (.unop op e₀) (.val v') := by
  obtain ⟨m, rfl⟩ := pos_fuel_of_val he₀
  obtain ⟨_, h⟩ := hsafe (m + 1)
  cases h with
  | unopVal he₀' hop =>
      have hv := he₀.deterministic he₀'
      injection hv with hv; subst hv
      exact ⟨_, hop, .unopVal he₀ hop⟩
  | unopAbort he₀' habort =>
      have hv := he₀.deterministic he₀'
      subst hv; cases habort

theorem binop_left {prog : Prog} {op : BinOp} {e₀ e₁ : Expr}
    (hsafe : SemSafe prog (.binop op e₀ e₁)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | binopVal he₀ _ _ => exact ⟨_, he₀⟩
      | binopAbortLeft he₀ _ => exact ⟨_, he₀⟩
      | binopAbortRight he₀ _ _ => exact ⟨_, he₀⟩

theorem binop_right {prog : Prog} {op : BinOp} {e₀ e₁ : Expr} {n₀ : Nat} {v₀ : Val}
    (hsafe : SemSafe prog (.binop op e₀ e₁)) (he₀ : StepEval prog n₀ e₀ (.val v₀)) :
    SemSafe prog e₁ := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val he₀
  intro n₁
  let N := max (m₀ + 1) n₁
  have he₀_N : StepEval prog N e₀ (.val v₀) :=
    StepEval.mono_fuel (Nat.le_max_left _ _) he₀ nofun
  have hN_pos : ∃ M, N = M + 1 := ⟨max m₀ (n₁ - 1), by omega⟩
  obtain ⟨M, hN_eq⟩ := hN_pos
  rw [hN_eq] at he₀_N
  obtain ⟨_, h⟩ := hsafe (M + 1)
  have hle : n₁ ≤ M + 1 := by omega
  cases h with
  | binopVal _ he₁ _ => exact stepEval_exists_of_le hle he₁
  | binopAbortRight _ he₁ _ => exact stepEval_exists_of_le hle he₁
  | binopAbortLeft he₀' habort =>
      have hv := he₀_N.deterministic he₀'
      subst hv; cases habort

theorem binop_eval {prog : Prog} {op : BinOp} {e₀ e₁ : Expr}
    {n₀ n₁ : Nat} {v₀ v₁ : Val}
    (hsafe : SemSafe prog (.binop op e₀ e₁))
    (he₀ : StepEval prog n₀ e₀ (.val v₀))
    (he₁ : StepEval prog n₁ e₁ (.val v₁)) :
    ∃ n v', evalBinOp op v₀ v₁ = some v' ∧ StepEval prog n (.binop op e₀ e₁) (.val v') := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val he₀
  obtain ⟨m₁, rfl⟩ := pos_fuel_of_val he₁
  let M := max m₀ m₁
  have he₀_M : StepEval prog (M + 1) e₀ (.val v₀) :=
    StepEval.mono_fuel (by omega) he₀ nofun
  have he₁_M : StepEval prog (M + 1) e₁ (.val v₁) :=
    StepEval.mono_fuel (by omega) he₁ nofun
  obtain ⟨_, h⟩ := hsafe (M + 1)
  cases h with
  | binopVal he₀' he₁' hop =>
      have hv₀ := he₀_M.deterministic he₀'
      have hv₁ := he₁_M.deterministic he₁'
      injection hv₀ with hv₀; subst hv₀
      injection hv₁ with hv₁; subst hv₁
      exact ⟨M + 1, _, hop, .binopVal he₀_M he₁_M hop⟩
  | binopAbortLeft he₀' habort =>
      have hv₀ := he₀_M.deterministic he₀'; subst hv₀; cases habort
  | binopAbortRight _ he₁' habort =>
      have hv₁ := he₁_M.deterministic he₁'; subst hv₁; cases habort

theorem pair_left {prog : Prog} {e₀ e₁ : Expr}
    (hsafe : SemSafe prog (.pair e₀ e₁)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | pairVal he₀ _ => exact ⟨_, he₀⟩
      | pairAbortLeft he₀ _ => exact ⟨_, he₀⟩
      | pairAbortRight he₀ _ _ => exact ⟨_, he₀⟩

theorem pair_right {prog : Prog} {e₀ e₁ : Expr} {n₀ : Nat} {v₀ : Val}
    (hsafe : SemSafe prog (.pair e₀ e₁)) (he₀ : StepEval prog n₀ e₀ (.val v₀)) :
    SemSafe prog e₁ := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val he₀
  intro n₁
  let M := max m₀ n₁
  have he₀_M : StepEval prog (M + 1) e₀ (.val v₀) :=
    StepEval.mono_fuel (by omega) he₀ nofun
  obtain ⟨_, h⟩ := hsafe (M + 1)
  have hle : n₁ ≤ M + 1 := by omega
  cases h with
  | pairVal _ he₁ => exact stepEval_exists_of_le hle he₁
  | pairAbortRight _ he₁ _ => exact stepEval_exists_of_le hle he₁
  | pairAbortLeft he₀' habort =>
      have hv := he₀_M.deterministic he₀'; subst hv; cases habort

theorem fst_sub {prog : Prog} {e₀ : Expr}
    (hsafe : SemSafe prog (.fst e₀)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | fstVal he => exact ⟨_, he⟩
      | fstAbort he _ => exact ⟨_, he⟩

theorem fst_eval {prog : Prog} {e₀ : Expr} {n : Nat} {v : Val}
    (hsafe : SemSafe prog (.fst e₀)) (he₀ : StepEval prog n e₀ (.val v)) :
    ∃ v₀ v₁, v = .pair v₀ v₁ ∧ StepEval prog n (.fst e₀) (.val v₀) := by
  obtain ⟨m, rfl⟩ := pos_fuel_of_val he₀
  obtain ⟨_, h⟩ := hsafe (m + 1)
  cases h with
  | fstVal he₀' =>
      have hv := he₀.deterministic he₀'
      injection hv with hv; subst hv
      exact ⟨_, _, rfl, .fstVal he₀⟩
  | fstAbort he₀' habort =>
      have hv := he₀.deterministic he₀'; subst hv; cases habort

theorem snd_sub {prog : Prog} {e₀ : Expr}
    (hsafe : SemSafe prog (.snd e₀)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | sndVal he => exact ⟨_, he⟩
      | sndAbort he _ => exact ⟨_, he⟩

theorem snd_eval {prog : Prog} {e₀ : Expr} {n : Nat} {v : Val}
    (hsafe : SemSafe prog (.snd e₀)) (he₀ : StepEval prog n e₀ (.val v)) :
    ∃ v₀ v₁, v = .pair v₀ v₁ ∧ StepEval prog n (.snd e₀) (.val v₁) := by
  obtain ⟨m, rfl⟩ := pos_fuel_of_val he₀
  obtain ⟨_, h⟩ := hsafe (m + 1)
  cases h with
  | sndVal he₀' =>
      have hv := he₀.deterministic he₀'
      injection hv with hv; subst hv
      exact ⟨_, _, rfl, .sndVal he₀⟩
  | sndAbort he₀' habort =>
      have hv := he₀.deterministic he₀'; subst hv; cases habort

theorem inl_sub {prog : Prog} {e₀ : Expr}
    (hsafe : SemSafe prog (.inl e₀)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | inlVal he => exact ⟨_, he⟩
      | inlAbort he _ => exact ⟨_, he⟩

theorem inr_sub {prog : Prog} {e₀ : Expr}
    (hsafe : SemSafe prog (.inr e₀)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | inrVal he => exact ⟨_, he⟩
      | inrAbort he _ => exact ⟨_, he⟩

theorem matchSum_scrut {prog : Prog} {e₀ : Expr} {x₀ : Var} {e_inl : Expr} {x₁ : Var} {e_inr : Expr}
    (hsafe : SemSafe prog (.matchSum e₀ x₀ e_inl x₁ e_inr)) : SemSafe prog e₀ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₀⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | matchInl he _ => exact ⟨_, he⟩
      | matchInr he _ => exact ⟨_, he⟩
      | matchAbort he _ => exact ⟨_, he⟩

theorem matchSum_cases {prog : Prog} {e₀ : Expr} {x₀ : Var} {e_inl : Expr} {x₁ : Var} {e_inr : Expr}
    {n₀ : Nat} {v : Val}
    (hsafe : SemSafe prog (.matchSum e₀ x₀ e_inl x₁ e_inr))
    (he₀ : StepEval prog n₀ e₀ (.val v)) :
    (∃ v₀, v = .inl v₀ ∧ SemSafe prog (e_inl.subst x₀ v₀)) ∨
    (∃ v₁, v = .inr v₁ ∧ SemSafe prog (e_inr.subst x₁ v₁)) := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val he₀
  obtain ⟨_, h₀⟩ := hsafe (m₀ + 1)
  cases h₀ with
  | matchAbort he₀' habort =>
      have hv := he₀.deterministic he₀'; subst hv; cases habort
  | matchInl he₀' _ =>
      have hv := he₀.deterministic he₀'
      injection hv with hv; subst hv
      refine Or.inl ⟨_, rfl, fun n => ?_⟩
      let M := max m₀ n
      have he₀_M : StepEval prog (M + 1) e₀ (.val (.inl _)) :=
        StepEval.mono_fuel (by omega) he₀ nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | matchInl he₀_M' hbranch =>
          have heq := he₀_M.deterministic he₀_M'
          injection heq with heq; injection heq with heq; subst heq
          exact stepEval_exists_of_le (by omega) hbranch
      | matchInr he₀_M' _ =>
          have heq := he₀_M.deterministic he₀_M'
          injection heq with heq; cases heq
      | matchAbort he₀_M' habort =>
          have heq := he₀_M.deterministic he₀_M'; subst heq; cases habort
  | matchInr he₀' _ =>
      have hv := he₀.deterministic he₀'
      injection hv with hv; subst hv
      refine Or.inr ⟨_, rfl, fun n => ?_⟩
      let M := max m₀ n
      have he₀_M : StepEval prog (M + 1) e₀ (.val (.inr _)) :=
        StepEval.mono_fuel (by omega) he₀ nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | matchInr he₀_M' hbranch =>
          have heq := he₀_M.deterministic he₀_M'
          injection heq with heq; injection heq with heq; subst heq
          exact stepEval_exists_of_le (by omega) hbranch
      | matchInl he₀_M' _ =>
          have heq := he₀_M.deterministic he₀_M'
          injection heq with heq; cases heq
      | matchAbort he₀_M' habort =>
          have heq := he₀_M.deterministic he₀_M'; subst heq; cases habort

theorem ite_cond {prog : Prog} {ec et ee : Expr}
    (hsafe : SemSafe prog (.ite ec et ee)) : SemSafe prog ec := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero ec⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | iteTrue hc _ => exact ⟨_, hc⟩
      | iteFalse hc _ => exact ⟨_, hc⟩
      | iteAbort hc _ => exact ⟨_, hc⟩

theorem ite_cases {prog : Prog} {ec et ee : Expr} {nc : Nat} {v : Val}
    (hsafe : SemSafe prog (.ite ec et ee))
    (hc : StepEval prog nc ec (.val v)) :
    (v = .bool Bool.true ∧ SemSafe prog et) ∨
    (v = .bool Bool.false ∧ SemSafe prog ee) := by
  obtain ⟨mc, rfl⟩ := pos_fuel_of_val hc
  obtain ⟨_, h₀⟩ := hsafe (mc + 1)
  cases h₀ with
  | iteAbort hc' habort =>
      have hv := hc.deterministic hc'; subst hv; cases habort
  | iteTrue hc' _ =>
      have hv := hc.deterministic hc'
      injection hv with hv; subst hv
      refine Or.inl ⟨rfl, fun n => ?_⟩
      let M := max mc n
      have hc_M : StepEval prog (M + 1) ec (.val (.bool Bool.true)) :=
        StepEval.mono_fuel (by omega) hc nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | iteTrue _ ht => exact stepEval_exists_of_le (by omega) ht
      | iteFalse hc_M' _ =>
          have heq := hc_M.deterministic hc_M'
          injection heq with heq; injection heq with heq; cases heq
      | iteAbort hc_M' habort =>
          have heq := hc_M.deterministic hc_M'; subst heq; cases habort
  | iteFalse hc' _ =>
      have hv := hc.deterministic hc'
      injection hv with hv; subst hv
      refine Or.inr ⟨rfl, fun n => ?_⟩
      let M := max mc n
      have hc_M : StepEval prog (M + 1) ec (.val (.bool Bool.false)) :=
        StepEval.mono_fuel (by omega) hc nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | iteFalse _ he => exact stepEval_exists_of_le (by omega) he
      | iteTrue hc_M' _ =>
          have heq := hc_M.deterministic hc_M'
          injection heq with heq; injection heq with heq; cases heq
      | iteAbort hc_M' habort =>
          have heq := hc_M.deterministic hc_M'; subst heq; cases habort

theorem letIn_head {prog : Prog} {x : Var} {e₁ e₂ : Expr}
    (hsafe : SemSafe prog (.letIn x e₁ e₂)) : SemSafe prog e₁ := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e₁⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | letVal he₁ _ => exact ⟨_, he₁⟩
      | letAbort he₁ _ => exact ⟨_, he₁⟩

theorem letIn_body {prog : Prog} {x : Var} {e₁ e₂ : Expr} {n₁ : Nat} {v₁ : Val}
    (hsafe : SemSafe prog (.letIn x e₁ e₂))
    (he₁ : StepEval prog n₁ e₁ (.val v₁)) :
    SemSafe prog (e₂.subst x v₁) := by
  obtain ⟨m₁, rfl⟩ := pos_fuel_of_val he₁
  intro n
  let M := max m₁ n
  have he₁_M : StepEval prog (M + 1) e₁ (.val v₁) :=
    StepEval.mono_fuel (by omega) he₁ nofun
  obtain ⟨_, hM⟩ := hsafe (M + 1)
  cases hM with
  | letVal he₁_M' he₂ =>
      have heq := he₁_M.deterministic he₁_M'
      injection heq with heq; subst heq
      exact stepEval_exists_of_le (by omega) he₂
  | letAbort he₁_M' habort =>
      have heq := he₁_M.deterministic he₁_M'; subst heq; cases habort

theorem app_fn {prog : Prog} {ef ea : Expr}
    (hsafe : SemSafe prog (.app ef ea)) : SemSafe prog ef := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero ef⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | appVal hef _ _ => exact ⟨_, hef⟩
      | appAbortFn hef _ => exact ⟨_, hef⟩
      | appAbortArg hef _ _ => exact ⟨_, hef⟩

theorem app_arg {prog : Prog} {ef ea : Expr} {nf : Nat} {vf : Val}
    (hsafe : SemSafe prog (.app ef ea))
    (hef : StepEval prog nf ef (.val vf)) :
    SemSafe prog ea := by
  obtain ⟨mf, rfl⟩ := pos_fuel_of_val hef
  intro n
  let M := max mf n
  have hef_M : StepEval prog (M + 1) ef (.val vf) :=
    StepEval.mono_fuel (by omega) hef nofun
  obtain ⟨_, hM⟩ := hsafe (M + 1)
  cases hM with
  | appVal _ hea _ => exact stepEval_exists_of_le (by omega) hea
  | appAbortArg _ hea _ => exact stepEval_exists_of_le (by omega) hea
  | appAbortFn hef_M' habort =>
      have heq := hef_M.deterministic hef_M'; subst heq; cases habort

theorem app_body {prog : Prog} {ef ea : Expr} {nf na : Nat} {vf va : Val}
    (hsafe : SemSafe prog (.app ef ea))
    (hef : StepEval prog nf ef (.val vf))
    (hea : StepEval prog na ea (.val va)) :
    ∃ x body, vf = .lam x body ∧ SemSafe prog (body.subst x va) := by
  obtain ⟨mf, rfl⟩ := pos_fuel_of_val hef
  obtain ⟨ma, rfl⟩ := pos_fuel_of_val hea
  let M₀ := max mf ma
  have hef₀ : StepEval prog (M₀ + 1) ef (.val vf) :=
    StepEval.mono_fuel (by omega) hef nofun
  have hea₀ : StepEval prog (M₀ + 1) ea (.val va) :=
    StepEval.mono_fuel (by omega) hea nofun
  obtain ⟨_, h₀⟩ := hsafe (M₀ + 1)
  cases h₀ with
  | appAbortFn hef' habort =>
      have heq := hef₀.deterministic hef'; subst heq; cases habort
  | appAbortArg _ hea' habort =>
      have heq := hea₀.deterministic hea'; subst heq; cases habort
  | appVal hef' _ _ =>
      have hf := hef₀.deterministic hef'
      injection hf with hf; subst hf
      refine ⟨_, _, rfl, fun nb => ?_⟩
      let M := max M₀ nb
      have hef_M : StepEval prog (M + 1) ef (.val (.lam _ _)) :=
        StepEval.mono_fuel (by omega) hef₀ nofun
      have hea_M : StepEval prog (M + 1) ea (.val va) :=
        StepEval.mono_fuel (by omega) hea₀ nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | appVal hef_M' hea_M' hbody =>
          have hf' := hef_M.deterministic hef_M'
          injection hf' with hf'; injection hf' with hx hb; subst hx; subst hb
          have ha' := hea_M.deterministic hea_M'
          injection ha' with ha'; subst ha'
          exact stepEval_exists_of_le (by omega) hbody
      | appAbortFn hef_M' habort =>
          have heq := hef_M.deterministic hef_M'; subst heq; cases habort
      | appAbortArg _ hea_M' habort =>
          have heq := hea_M.deterministic hea_M'; subst heq; cases habort

theorem call_args {prog : Prog} {fn : FunName} {args : List Expr}
    (hsafe : SemSafe prog (.call fn args)) : SemSafeArgs prog args := by
  intro m
  obtain ⟨_, h⟩ := hsafe (m + 1)
  cases h with
  | callVal hargs _ _ _ => exact ⟨_, hargs⟩
  | callAbortArgs hargs => exact ⟨_, hargs⟩

theorem args_cons_head {prog : Prog} {e : Expr} {rest : List Expr}
    (hsafe : SemSafeArgs prog (e :: rest)) : SemSafe prog e := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe m
      cases h with
      | consVal he _ => exact ⟨_, he⟩
      | consAbortHead he _ => exact ⟨_, he⟩
      | consAbortTail he _ => exact ⟨_, he⟩

theorem args_cons_tail {prog : Prog} {e : Expr} {rest : List Expr} {n₀ : Nat} {v : Val}
    (hsafe : SemSafeArgs prog (e :: rest))
    (he₀ : StepEval prog n₀ e (.val v)) :
    SemSafeArgs prog rest := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val he₀
  intro m₁
  let M := max m₀ m₁
  have he₀_M : StepEval prog (M + 1) e (.val v) :=
    StepEval.mono_fuel (by omega) he₀ nofun
  obtain ⟨_, hM⟩ := hsafe M
  cases hM with
  | consVal _ hes => exact stepEvalArgs_exists_of_le (by omega) hes
  | consAbortTail _ hes => exact stepEvalArgs_exists_of_le (by omega) hes
  | consAbortHead he₀' habort =>
      have heq := he₀_M.deterministic he₀'; subst heq; cases habort

theorem call_body {prog : Prog} {fn : FunName} {args : List Expr} {m : Nat} {vs : List Val}
    (hsafe : SemSafe prog (.call fn args))
    (hargs : StepEvalArgs prog (m + 1) args (.inr vs)) :
    ∃ fd, prog.findFun? fn = some fd ∧
          fd.params.length = vs.length ∧
          SemSafe prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) := by
  obtain ⟨_, h₀⟩ := hsafe (m + 1)
  cases h₀ with
  | callAbortArgs hargs' =>
      have heq := hargs.deterministic hargs'; cases heq
  | callVal hargs' hfind hlen _ =>
      have heq := hargs.deterministic hargs'
      injection heq with heq; subst heq
      refine ⟨_, hfind, hlen, fun nb => ?_⟩
      let M := max m nb
      have hargs_M : StepEvalArgs prog (M + 1) args (.inr vs) :=
        StepEvalArgs.mono_fuel (by omega) hargs nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | callVal hargs_M' hfind' _ hbody =>
          have ha := hargs_M.deterministic hargs_M'
          injection ha with ha; subst ha
          rw [hfind] at hfind'; injection hfind' with hfind'; subst hfind'
          exact stepEval_exists_of_le (by omega) hbody
      | callAbortArgs hargs_M' =>
          have ha := hargs_M.deterministic hargs_M'; cases ha

theorem loop_init {prog : Prog} {e_init : Expr} {x_acc : Var} {e_body : Expr}
    (hsafe : SemSafe prog (.loop e_init x_acc e_body)) : SemSafe prog e_init := by
  intro n
  cases n with
  | zero => exact ⟨.div, .zero e_init⟩
  | succ m =>
      obtain ⟨_, h⟩ := hsafe (m + 1)
      cases h with
      | loopBreak hinit _ => exact ⟨_, hinit⟩
      | loopContinue hinit _ _ => exact ⟨_, hinit⟩
      | loopInitAbort hinit _ => exact ⟨_, hinit⟩
      | loopBodyAbort hinit _ _ => exact ⟨_, hinit⟩

theorem loop_body {prog : Prog} {e_init : Expr} {x_acc : Var} {e_body : Expr}
    {ni : Nat} {v_init : Val}
    (hsafe : SemSafe prog (.loop e_init x_acc e_body))
    (hinit : StepEval prog ni e_init (.val v_init)) :
    SemSafe prog (e_body.subst x_acc v_init) := by
  obtain ⟨mi, rfl⟩ := pos_fuel_of_val hinit
  intro nb
  let M := max mi nb
  have hinit_M : StepEval prog (M + 1) e_init (.val v_init) :=
    StepEval.mono_fuel (by omega) hinit nofun
  obtain ⟨_, hM⟩ := hsafe (M + 1)
  cases hM with
  | loopBreak hinit_M' hbody =>
      have hi := hinit_M.deterministic hinit_M'
      injection hi with hi; subst hi
      exact stepEval_exists_of_le (by omega) hbody
  | loopContinue hinit_M' hbody _ =>
      have hi := hinit_M.deterministic hinit_M'
      injection hi with hi; subst hi
      exact stepEval_exists_of_le (by omega) hbody
  | loopBodyAbort hinit_M' hbody _ =>
      have hi := hinit_M.deterministic hinit_M'
      injection hi with hi; subst hi
      exact stepEval_exists_of_le (by omega) hbody
  | loopInitAbort hinit_M' habort =>
      have hi := hinit_M.deterministic hinit_M'; subst hi; cases habort

theorem loop_step {prog : Prog} {e_init : Expr} {x_acc : Var} {e_body : Expr}
    {ni nb : Nat} {v_init v_step : Val}
    (hsafe : SemSafe prog (.loop e_init x_acc e_body))
    (hinit : StepEval prog ni e_init (.val v_init))
    (hbody : StepEval prog nb (e_body.subst x_acc v_init) (.val v_step)) :
    (∃ v_out n, v_step = .inr v_out ∧ StepEval prog n (.loop e_init x_acc e_body) (.val v_out)) ∨
    (∃ v_next, v_step = .inl v_next ∧ SemSafe prog (.loop (.val v_next) x_acc e_body)) := by
  obtain ⟨mi, rfl⟩ := pos_fuel_of_val hinit
  obtain ⟨mb, rfl⟩ := pos_fuel_of_val hbody
  let M₀ := max mi mb
  have hinit₀ : StepEval prog (M₀ + 1) e_init (.val v_init) :=
    StepEval.mono_fuel (by omega) hinit nofun
  have hbody₀ : StepEval prog (M₀ + 1) (e_body.subst x_acc v_init) (.val v_step) :=
    StepEval.mono_fuel (by omega) hbody nofun
  obtain ⟨_, h₀⟩ := hsafe (M₀ + 1)
  cases h₀ with
  | loopInitAbort hinit' habort =>
      have hi := hinit₀.deterministic hinit'; subst hi; cases habort
  | loopBodyAbort hinit' hbody' habort =>
      have hi := hinit₀.deterministic hinit'
      injection hi with hi; subst hi
      have hb := hbody₀.deterministic hbody'; subst hb; cases habort
  | loopBreak hinit' hbody' =>
      have hi := hinit₀.deterministic hinit'
      injection hi with hi; subst hi
      have hb := hbody₀.deterministic hbody'
      injection hb with hb; subst hb
      exact Or.inl ⟨_, M₀ + 1, rfl, .loopBreak hinit₀ hbody₀⟩
  | loopContinue hinit' hbody' _ =>
      have hi := hinit₀.deterministic hinit'
      injection hi with hi; subst hi
      have hb := hbody₀.deterministic hbody'
      injection hb with hb; subst hb
      refine Or.inr ⟨_, rfl, fun n_rest => ?_⟩
      let M := max M₀ n_rest
      have hinit_M : StepEval prog (M + 1) e_init (.val v_init) :=
        StepEval.mono_fuel (by omega) hinit₀ nofun
      have hbody_M : StepEval prog (M + 1) (e_body.subst x_acc v_init) (.val (.inl _)) :=
        StepEval.mono_fuel (by omega) hbody₀ nofun
      obtain ⟨_, hM⟩ := hsafe (M + 1)
      cases hM with
      | loopContinue hinit_M' hbody_M' hrest =>
          have hi' := hinit_M.deterministic hinit_M'
          injection hi' with hi'; subst hi'
          have hb' := hbody_M.deterministic hbody_M'
          injection hb' with hb'; injection hb' with hb'; subst hb'
          exact stepEval_exists_of_le (by omega) hrest
      | loopBreak hinit_M' hbody_M' =>
          have hi' := hinit_M.deterministic hinit_M'
          injection hi' with hi'; subst hi'
          have hb' := hbody_M.deterministic hbody_M'
          injection hb' with hb'; cases hb'
      | loopInitAbort hinit_M' habort =>
          have hi' := hinit_M.deterministic hinit_M'; subst hi'; cases habort
      | loopBodyAbort hinit_M' hbody_M' habort =>
          have hi' := hinit_M.deterministic hinit_M'
          injection hi' with hi'; subst hi'
          have hb' := hbody_M.deterministic hbody_M'; subst hb'; cases habort

/-- Lifting helper for combining two terminating sub-evaluations at a common positive fuel. -/
theorem lift_two_pos {prog : Prog} {n₀ n₁ : Nat} {e₀ e₁ : Expr} {r₀ r₁ : RtVal}
    (h₀ : StepEval prog n₀ e₀ r₀.toResult)
    (h₁ : StepEval prog n₁ e₁ r₁.toResult) :
    ∃ M, StepEval prog (M + 1) e₀ r₀.toResult ∧ StepEval prog (M + 1) e₁ r₁.toResult := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_toResult h₀
  obtain ⟨m₁, rfl⟩ := pos_fuel_of_toResult h₁
  exact ⟨max m₀ m₁,
    StepEval.mono_fuel (by omega) h₀ (RtVal.toResult_ne_div r₀),
    StepEval.mono_fuel (by omega) h₁ (RtVal.toResult_ne_div r₁)⟩

/-- Lifting helper for combining two value evaluations and a fuel-decremented jump evaluation. -/
theorem lift_jump {prog : Prog} {n₀ n₁ nb : Nat} {e₀ e₁ eb : Expr} {v₀ v₁ : Val} {rb : RtVal}
    (h₀ : StepEval prog n₀ e₀ (.val v₀))
    (h₁ : StepEval prog n₁ e₁ (.val v₁))
    (hb : StepEval prog nb eb rb.toResult) :
    ∃ M, StepEval prog (M + 1) e₀ (.val v₀) ∧
         StepEval prog (M + 1) e₁ (.val v₁) ∧
         StepEval prog M eb rb.toResult := by
  obtain ⟨m₀, rfl⟩ := pos_fuel_of_val h₀
  obtain ⟨m₁, rfl⟩ := pos_fuel_of_val h₁
  refine ⟨max (max m₀ m₁) nb,
    StepEval.mono_fuel (by omega) h₀ nofun,
    StepEval.mono_fuel (by omega) h₁ nofun,
    ?_⟩
  by_cases hnb : nb = max (max m₀ m₁) nb
  · rwa [← hnb]
  · exact StepEval.mono_fuel (by omega) hb (RtVal.toResult_ne_div rb)

end SemSafe

/-! ## 3. Coinductive Invariant & Internal `IProp GF` Completeness -/

section InternalCompleteness

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

/-- Coinductive invariant characterizing semantic weakest precondition for safe expressions:
    `e` is semantically safe at all fuels, and `|={E}=> Φ r` holds whenever `e` terminates in `r`. -/
def semWpInv (E : CoPset) (prog : Prog) : WpArgs GF → IProp GF
  | (e, Φ) =>
      iprop(⌜SemSafe prog e⌝ ∗
            (∀ (n : Nat) (r : RtVal), ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r))

instance instNonExpansiveSemWpInv (E : CoPset) (prog : Prog) :
    OFE.NonExpansive (semWpInv (GF := GF) E prog) where
  ne := fun {_} ⟨e₁, _⟩ ⟨e₂, _⟩ ⟨he, hΦ⟩ => by
    obtain rfl : e₁ = e₂ := he
    refine sep_ne.ne .rfl ?_
    exact forall_ne fun _ => forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΦ r))

private theorem callK_semWpInv_intro {prog : Prog} {e : Expr} {Φ : Post GF}
    (hsafe : SemSafe prog e) :
    iprop(∀ (n : Nat) (r : RtVal), ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r) ⊢
      callK E (semWpInv E prog) e Φ := by
  dsimp only [callK, semWpInv]
  iintro Hall
  iexists Φ
  isplitl [Hall]
  · iframe Hall
    ipureintro
    exact hsafe
  · iintro %_ H
    imodintro
    iexact H

/-- Opaque Prop wrapper around `P ⊢ Q` so Lean's mutual well-founded equation compiler never
    runs `whnf` on `BIBase.Entails` over `IProp GF`. -/
private structure HoldComp (P Q : IProp GF) : Prop where
  out : P ⊢ Q

mutual
  private theorem semWpStep {prog : Prog} (e : Expr) (Φ : Post GF)
      (hsafe : SemSafe prog e) :
      HoldComp
        iprop(∀ (n : Nat) (r : RtVal), ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r)
        (wpStep E prog (callK E (semWpInv E prog)) e Φ) := by
    match e with
    | .val v =>
        refine ⟨?_⟩; simp only [wpStep_val]
        iintro Hall
        iapply Hall $$ %1 %(.val v)
        ipureintro
        exact .val 0 v
    | .lam x body =>
        refine ⟨?_⟩; simp only [wpStep_lam]
        iintro Hall
        iapply Hall $$ %1 %(.val (.lam x body))
        ipureintro
        exact .lam 0 x body
    | .panic =>
        refine ⟨?_⟩; simp only [wpStep_panic]
        iintro Hall
        iapply Hall $$ %1 %.panic
        ipureintro
        exact .panic 0
    | .var x =>
        exact (hsafe.not_var x).elim
    | .unop op e₀ =>
        refine ⟨?_⟩; simp only [wpStep_unop]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.unop_sub).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .unopAbort he₀ trivial
        | val v =>
            obtain ⟨v', hop, hunop⟩ := hsafe.unop_eval he₀
            simp only [bindVal_val, hop, fupd_idem_eq]
            iapply Hall $$ %n₀ %(.val v')
            ipureintro
            exact hunop
    | .binop op e₀ e₁ =>
        refine ⟨?_⟩; simp only [wpStep_binop]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.binop_left).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .binopAbortLeft he₀ trivial
        | val v₀ =>
            dsimp only [bindVal]; rw [fupd_wpStep]
            iapply (semWpStep e₁ _ (hsafe.binop_right he₀)).out $$ [Hall]
            iintro %n₁ %r₁ %he₁
            cases r₁ with
            | panic =>
                obtain ⟨M, he₀_M, he₁_M⟩ :=
                  SemSafe.lift_two_pos (r₀ := .val v₀) (r₁ := .panic) he₀ he₁
                dsimp only [bindVal]
                iapply Hall $$ %(M + 1) %.panic
                ipureintro
                exact .binopAbortRight he₀_M he₁_M trivial
            | val v₁ =>
                obtain ⟨n, v', hop, hbin⟩ := hsafe.binop_eval he₀ he₁
                simp only [bindVal_val, hop, fupd_idem_eq]
                iapply Hall $$ %n %(.val v')
                ipureintro
                exact hbin
    | .pair e₀ e₁ =>
        refine ⟨?_⟩; simp only [wpStep_pair]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.pair_left).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .pairAbortLeft he₀ trivial
        | val v₀ =>
            dsimp only [bindVal]; rw [fupd_wpStep]
            iapply (semWpStep e₁ _ (hsafe.pair_right he₀)).out $$ [Hall]
            iintro %n₁ %r₁ %he₁
            obtain ⟨M, he₀_M, he₁_M⟩ := SemSafe.lift_two_pos (r₀ := .val v₀) he₀ he₁
            cases r₁ with
            | panic =>
                dsimp only [bindVal]
                iapply Hall $$ %(M + 1) %.panic
                ipureintro
                exact .pairAbortRight he₀_M he₁_M trivial
            | val v₁ =>
                dsimp only [bindVal]; rw [fupd_idem_eq]
                iapply Hall $$ %(M + 1) %(.val (.pair v₀ v₁))
                ipureintro
                exact .pairVal he₀_M he₁_M
    | .fst e₀ =>
        refine ⟨?_⟩; simp only [wpStep_fst]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.fst_sub).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .fstAbort he₀ trivial
        | val v =>
            obtain ⟨v₀, v₁, rfl, hfst⟩ := hsafe.fst_eval he₀
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply Hall $$ %n₀ %(.val v₀)
            ipureintro
            exact hfst
    | .snd e₀ =>
        refine ⟨?_⟩; simp only [wpStep_snd]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.snd_sub).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .sndAbort he₀ trivial
        | val v =>
            obtain ⟨v₀, v₁, rfl, hsnd⟩ := hsafe.snd_eval he₀
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply Hall $$ %n₀ %(.val v₁)
            ipureintro
            exact hsnd
    | .inl e₀ =>
        refine ⟨?_⟩; simp only [wpStep_inl]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.inl_sub).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult he₀
        cases r₀ with
        | panic =>
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .inlAbort he₀ trivial
        | val v =>
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply Hall $$ %(m₀ + 1) %(.val (.inl v))
            ipureintro
            exact .inlVal he₀
    | .inr e₀ =>
        refine ⟨?_⟩; simp only [wpStep_inr]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.inr_sub).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult he₀
        cases r₀ with
        | panic =>
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .inrAbort he₀ trivial
        | val v =>
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply Hall $$ %(m₀ + 1) %(.val (.inr v))
            ipureintro
            exact .inrVal he₀
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        refine ⟨?_⟩; simp only [wpStep_matchSum]
        iintro Hall
        iapply (semWpStep e₀ _ hsafe.matchSum_scrut).out $$ [Hall]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hall $$ %(m₀ + 1) %.panic
            ipureintro
            exact .matchAbort he₀ trivial
        | val v =>
            rcases hsafe.matchSum_cases he₀ with ⟨v₀, rfl, hsafe₀⟩ | ⟨v₁, rfl, hsafe₁⟩
            · dsimp only [bindVal]; rw [fupd_wpStep]
              iapply (semWpStep (e_inl.subst x₀ v₀) Φ hsafe₀).out $$ [Hall]
              iintro %nb %rb %hb
              obtain ⟨M, he₀_M, hb_M⟩ := SemSafe.lift_two_pos (r₀ := .val (.inl v₀)) he₀ hb
              iapply Hall $$ %(M + 1) %rb
              ipureintro
              exact .matchInl he₀_M hb_M
            · dsimp only [bindVal]; rw [fupd_wpStep]
              iapply (semWpStep (e_inr.subst x₁ v₁) Φ hsafe₁).out $$ [Hall]
              iintro %nb %rb %hb
              obtain ⟨M, he₀_M, hb_M⟩ := SemSafe.lift_two_pos (r₀ := .val (.inr v₁)) he₀ hb
              iapply Hall $$ %(M + 1) %rb
              ipureintro
              exact .matchInr he₀_M hb_M
    | .ite ec et ee =>
        refine ⟨?_⟩; simp only [wpStep_ite]
        iintro Hall
        iapply (semWpStep ec _ hsafe.ite_cond).out $$ [Hall]
        iintro %nc %rc %hc
        cases rc with
        | panic =>
            obtain ⟨mc, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) hc
            dsimp only [bindVal]
            iapply Hall $$ %(mc + 1) %.panic
            ipureintro
            exact .iteAbort hc trivial
        | val v =>
            rcases hsafe.ite_cases hc with ⟨rfl, hsafe_t⟩ | ⟨rfl, hsafe_e⟩
            · dsimp only [bindVal]; rw [fupd_wpStep]
              iapply (semWpStep et Φ hsafe_t).out $$ [Hall]
              iintro %nb %rb %hb
              obtain ⟨M, hc_M, hb_M⟩ :=
                SemSafe.lift_two_pos (r₀ := .val (.bool Bool.true)) hc hb
              iapply Hall $$ %(M + 1) %rb
              ipureintro
              exact .iteTrue hc_M hb_M
            · dsimp only [bindVal]; rw [fupd_wpStep]
              iapply (semWpStep ee Φ hsafe_e).out $$ [Hall]
              iintro %nb %rb %hb
              obtain ⟨M, hc_M, hb_M⟩ :=
                SemSafe.lift_two_pos (r₀ := .val (.bool Bool.false)) hc hb
              iapply Hall $$ %(M + 1) %rb
              ipureintro
              exact .iteFalse hc_M hb_M
    | .letIn x e₁ e₂ =>
        refine ⟨?_⟩; simp only [wpStep_letIn]
        iintro Hall
        iapply (semWpStep e₁ _ hsafe.letIn_head).out $$ [Hall]
        iintro %n₁ %r₁ %he₁
        cases r₁ with
        | panic =>
            obtain ⟨m₁, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₁
            dsimp only [bindVal]
            iapply Hall $$ %(m₁ + 1) %.panic
            ipureintro
            exact .letAbort he₁ trivial
        | val v₁ =>
            dsimp only [bindVal]; rw [fupd_wpStep]
            iapply (semWpStep (e₂.subst x v₁) Φ (hsafe.letIn_body he₁)).out $$ [Hall]
            iintro %n₂ %r₂ %he₂
            obtain ⟨M, he₁_M, he₂_M⟩ := SemSafe.lift_two_pos (r₀ := .val v₁) he₁ he₂
            iapply Hall $$ %(M + 1) %r₂
            ipureintro
            exact .letVal he₁_M he₂_M
    | .app ef ea =>
        refine ⟨?_⟩; simp only [wpStep_app]
        iintro Hall
        iapply (semWpStep ef _ hsafe.app_fn).out $$ [Hall]
        iintro %nf %rf %hef
        cases rf with
        | panic =>
            obtain ⟨mf, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) hef
            dsimp only [bindVal]
            iapply Hall $$ %(mf + 1) %.panic
            ipureintro
            exact .appAbortFn hef trivial
        | val vf =>
            dsimp only [bindVal]; rw [fupd_wpStep]
            iapply (semWpStep ea _ (hsafe.app_arg hef)).out $$ [Hall]
            iintro %na %ra %hea
            cases ra with
            | panic =>
                obtain ⟨M, hef_M, hea_M⟩ :=
                  SemSafe.lift_two_pos (r₀ := .val vf) (r₁ := .panic) hef hea
                dsimp only [bindVal]
                iapply Hall $$ %(M + 1) %.panic
                ipureintro
                exact .appAbortArg hef_M hea_M trivial
            | val va =>
                obtain ⟨x, body, rfl, hsafe_b⟩ := hsafe.app_body hef hea
                dsimp only [bindVal]; rw [fupd_idem_eq]
                imodintro
                iapply (callK_semWpInv_intro hsafe_b) $$ [Hall]
                iintro %nb %rb %hb
                obtain ⟨M, hef_M, hea_M, hb_M⟩ := SemSafe.lift_jump hef hea hb
                iapply Hall $$ %(M + 1) %rb
                ipureintro
                exact .appVal hef_M hea_M hb_M
    | .call fn args =>
        refine ⟨?_⟩; simp only [wpStep_call]
        iintro Hall
        iapply (semWpStepArgs args Φ _ hsafe.call_args).out $$ [Hall]
        iintro %m %out
        cases out with
        | inl res =>
            cases res with
            | panic =>
                iintro %hargs
                iapply Hall $$ %(m + 1) %.panic
                ipureintro
                exact .callAbortArgs hargs
            | _ => exact true_intro
        | inr vs =>
            iintro %hargs
            obtain ⟨fd, hfind, hlen, hsafe_b⟩ := hsafe.call_body hargs
            simp only [hfind, hlen, ↓reduceIte, fupd_idem_eq]
            imodintro
            iapply (callK_semWpInv_intro hsafe_b) $$ [Hall]
            iintro %nb %rb %hb
            let M := max m nb
            have hargs_M : StepEvalArgs prog (M + 1) args (.inr vs) :=
              StepEvalArgs.mono_fuel (by omega) hargs nofun
            have hb_M : StepEval prog M (fd.body.substMany ((fd.params.map Prod.fst).zip vs))
                rb.toResult := by
              by_cases hnb : nb = M
              · rwa [← hnb]
              · exact StepEval.mono_fuel (by omega) hb (RtVal.toResult_ne_div rb)
            iapply Hall $$ %(M + 1) %rb
            ipureintro
            exact .callVal hargs_M hfind hlen hb_M
    | .loop e_init x_acc e_body =>
        refine ⟨?_⟩; simp only [wpStep_loop]
        iintro Hall
        iapply (semWpStep e_init _ hsafe.loop_init).out $$ [Hall]
        iintro %ni %ri %hinit
        cases ri with
        | panic =>
            obtain ⟨mi, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) hinit
            dsimp only [bindVal]
            iapply Hall $$ %(mi + 1) %.panic
            ipureintro
            exact .loopInitAbort hinit trivial
        | val v_init =>
            dsimp only [bindVal]; rw [fupd_wpStep]
            iapply (semWpStep (e_body.subst x_acc v_init) _ (hsafe.loop_body hinit)).out $$ [Hall]
            iintro %nb %rb %hbody
            cases rb with
            | panic =>
                obtain ⟨M, hinit_M, hbody_M⟩ :=
                  SemSafe.lift_two_pos (r₀ := .val v_init) (r₁ := .panic) hinit hbody
                dsimp only [bindVal]
                iapply Hall $$ %(M + 1) %.panic
                ipureintro
                exact .loopBodyAbort hinit_M hbody_M trivial
            | val v_step =>
                rcases hsafe.loop_step hinit hbody with
                  ⟨v_out, n_out, rfl, hloop_out⟩ | ⟨v_next, rfl, hsafe_next⟩
                · dsimp only [bindVal]; rw [fupd_idem_eq]
                  iapply Hall $$ %n_out %(.val v_out)
                  ipureintro
                  exact hloop_out
                · dsimp only [bindVal]; rw [fupd_idem_eq]
                  imodintro
                  iapply (callK_semWpInv_intro hsafe_next) $$ [Hall]
                  iintro %nr %rr %hrest
                  obtain ⟨M, hinit_M, hbody_M, hrest_M⟩ :=
                    SemSafe.lift_jump hinit hbody hrest
                  iapply Hall $$ %(M + 1) %rr
                  ipureintro
                  exact .loopContinue hinit_M hbody_M hrest_M
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem semWpStepArgs {prog : Prog} (es : List Expr)
      (Φ_panic : Post GF) (K_vals : List Val → IProp GF)
      (hsafe : SemSafeArgs prog es) :
      HoldComp
        iprop(∀ (m : Nat) (out : Result ⊕ List Val),
          match out with
          | .inl .panic => ⌜StepEvalArgs prog (m + 1) es (.inl .panic)⌝ ={E}=∗ Φ_panic .panic
          | .inr vs => ⌜StepEvalArgs prog (m + 1) es (.inr vs)⌝ ={E}=∗ K_vals vs
          | .inl _ => True)
        (wpStepArgs E prog (callK E (semWpInv E prog)) es Φ_panic K_vals) := by
    match es with
    | [] =>
        refine ⟨?_⟩; simp only [wpStepArgs_nil]
        iintro Hargs
        iapply Hargs $$ %0 %(.inr [])
        ipureintro
        exact .nil 0
    | e :: rest =>
        refine ⟨?_⟩; simp only [wpStepArgs_cons]
        iintro Hargs
        iapply (semWpStep e _ (SemSafe.args_cons_head hsafe)).out $$ [Hargs]
        iintro %n₀ %r₀ %he₀
        cases r₀ with
        | panic =>
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_toResult (r := .panic) he₀
            dsimp only [bindVal]
            iapply Hargs $$ %m₀ %(.inl .panic)
            ipureintro
            exact .consAbortHead he₀ trivial
        | val v =>
            dsimp only [bindVal]; rw [fupd_wpStepArgs]
            iapply (semWpStepArgs rest Φ_panic (fun vs => K_vals (v :: vs))
              (SemSafe.args_cons_tail hsafe he₀)).out $$ [Hargs]
            obtain ⟨m₀, rfl⟩ := SemSafe.pos_fuel_of_val he₀
            iintro %m₁ %out
            let M := max m₀ m₁
            have he₀_M : StepEval prog (M + 1) e (.val v) :=
              StepEval.mono_fuel (by omega) he₀ nofun
            cases out with
            | inl res =>
                cases res with
                | panic =>
                    iintro %hrest
                    have hrest_M : StepEvalArgs prog (M + 1) rest (.inl .panic) :=
                      StepEvalArgs.mono_fuel (by omega) hrest nofun
                    iapply Hargs $$ %M %(.inl .panic)
                    ipureintro
                    exact .consAbortTail he₀_M hrest_M
                | _ => exact true_intro
            | inr vs =>
                iintro %hrest
                have hrest_M : StepEvalArgs prog (M + 1) rest (.inr vs) :=
                  StepEvalArgs.mono_fuel (by omega) hrest nofun
                iapply Hargs $$ %M %(.inr (v :: vs))
                ipureintro
                exact .consVal he₀_M hrest_M
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- **Internal `IProp GF` Completeness (`wp_complete_wand`)**:
    if `SemSafe prog e` holds, then `wp E prog e Φ` follows from
    `∀ n r, ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r`. -/
theorem wp_complete_wand {prog : Prog} {e : Expr}
    (hsafe : SemSafe prog e) (Φ : Post GF) :
    iprop(∀ (n : Nat) (r : RtVal), ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r) ⊢
      wp E prog e Φ := by
  dsimp only [wp]
  iintro Hall
  ihave Hcoiter : (∀ a, semWpInv E prog a -∗ bi_greatest_fixpoint (wpPre E prog) a) $$ []
  · iapply (greatest_fixpoint_coiter (wpPre E prog) (semWpInv E prog))
    iintro !> %a Hinv
    rcases a with ⟨e', Φ'⟩
    dsimp only [semWpInv, wpPre]
    icases Hinv with ⟨%hsafe', Hall'⟩
    iapply (semWpStep e' Φ' hsafe').out $$ Hall'
  iapply Hcoiter $$ %(e, Φ)
  dsimp only [semWpInv]
  iframe Hall
  ipureintro
  exact hsafe

/-- **Exact Characterization of `wp` for Safe Expressions (`wp_eq_of_semSafe`)**:
    once `SemSafe prog e` holds, the greatest-fixpoint syntactic `wp E prog e Φ` is literally
    equal (`=`) to quantifying over all terminating big-step evaluations of `e`. -/
theorem wp_eq_of_semSafe {prog : Prog} {e : Expr}
    (hsafe : SemSafe prog e) (Φ : Post GF) :
    wp E prog e Φ =
      iprop(∀ (n : Nat) (r : RtVal), ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r) := by
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro Hwp %n %r %heval
    iapply (wp_stepEval_toResult Φ heval) $$ Hwp
  · exact wp_complete_wand hsafe Φ

/-- **Entailment Completeness (`wp_entails_iff_of_semSafe`)**:
    for any safe expression `e`, spatial precondition `P : IProp GF`, and postcondition `Φ : Post GF`,
    `P ⊢ wp E prog e Φ` holds iff `P ⊢ |={E}=> Φ r` holds for every terminating evaluation
    `StepEval prog n e r.toResult`. -/
theorem wp_entails_iff_of_semSafe {prog : Prog} {e : Expr}
    (hsafe : SemSafe prog e) (P : IProp GF) (Φ : Post GF) :
    (P ⊢ wp E prog e Φ) ↔
      ∀ (n : Nat) (r : RtVal), StepEval prog n e r.toResult → (P ⊢ |={E}=> Φ r) := by
  constructor
  · intro hP n r heval
    exact hP.trans (wp_stepEval_toResult Φ heval)
  · intro hall
    refine (?_ : P ⊢ iprop(∀ (n : Nat) (r : RtVal),
        ⌜StepEval prog n e r.toResult⌝ ={E}=∗ Φ r)).trans
      (wp_complete_wand hsafe Φ)
    iintro HP %n %r %heval
    iapply (hall n r heval) $$ HP

/-- **Canonical Strongest-Postcondition Completeness (`wp_complete_semPost`)**:
    if for all step-indices `n`, `e` is not stuck (`SemSafe prog e`), then `wp E prog e` holds with
    postcondition `r ↦ ⌜∃ n, StepEval prog n e r.toResult⌝`. -/
theorem wp_complete_semPost {prog : Prog} {e : Expr}
    (hsafe : SemSafe prog e) :
    ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜∃ n, StepEval prog n e r.toResult⌝ }} := by
  iapply (wp_complete_wand hsafe _)
  iintro %n %r %heval
  imodintro
  ipureintro
  exact ⟨n, heval⟩

/-- **Pure Specification Completeness (`wp_complete`)**:
    if `e` is never stuck and every terminating outcome satisfies `φ`,
    then `⊢ HLLC_WP[prog] e @ E {{ r, ⌜φ r⌝ }}`. -/
theorem wp_complete {prog : Prog} {e : Expr} {φ : RtVal → Prop}
    (hsafe : SemSafe prog e)
    (hpost : ∀ n r, StepEval prog n e r.toResult → φ r) :
    ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜φ r⌝ }} := by
  iapply (wp_complete_wand hsafe _)
  iintro %n %r %heval
  imodintro
  ipureintro
  exact hpost n r heval

/-- **Type-Safety Corollary (`wp_semPost_of_hasType`)**:
    every closed well-typed `HLLC` expression in a well-typed program `prog` automatically has a
    valid syntactic weakest precondition establishing `ResultHasType` and `semPost`
    (for the semantic version see `wp_of_hasType` in `LeanDev.HLLC.Iris.LogicalRelation`). -/
theorem wp_semPost_of_hasType {prog : Prog} (hprog : ProgWellTyped prog)
    {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r,
      ⌜ResultHasType prog r.toResult τ ∧ ∃ n, StepEval prog n e r.toResult⌝ }} := by
  have hsafe : SemSafe prog e := fun n => (HLLC.type_safety hprog n ht).imp fun _ h => h.1
  refine wp_complete hsafe fun n r heval => ⟨?_, n, heval⟩
  cases r with
  | val v => exact .val (HLLC.stepEval_valHasType hprog ht heval)
  | panic => exact .panic τ

end InternalCompleteness

/-! ## 4. Exact Converses of Adequacy (`↔` Soundness & Completeness in `IProp GF`) -/

section AdequacyConverses

/-- **General Safety Equivalence (`wp_safe_gen_iff`)** under `[InvGpreS GF]`. -/
theorem wp_safe_gen_iff {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} :
    (∃ Φ : ∀ [InvGS_gen hlc GF], Post GF,
      ∀ [InvGS_gen hlc GF], ⊢@{IProp GF} wp E prog e Φ) ↔
      (∀ n, ∃ res, StepEval prog n e res) :=
  ⟨fun ⟨_, hwp⟩ => wp_adequacy_safe_gen (hlc := hlc) GF (E := E) hwp,
   fun hsafe => ⟨fun [_] r => iprop(⌜∃ n, StepEval prog n e r.toResult⌝),
     fun [_] => wp_complete_semPost hsafe⟩⟩

/-- **General Canonical Strongest-Postcondition Equivalence (`wp_semPost_gen_iff`)**. -/
theorem wp_semPost_gen_iff {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} :
    (∀ [InvGS_gen hlc GF],
      ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜∃ n, StepEval prog n e r.toResult⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) :=
  ⟨wp_adequacy_safe_gen (hlc := hlc) GF (E := E), fun hsafe [_] => wp_complete_semPost hsafe⟩

/-- **General Adequacy Equivalence (`wp_adequacy_gen_iff`)** under `[InvGpreS GF]`. -/
theorem wp_adequacy_gen_iff {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} {φ : RtVal → Prop} :
    (∀ [InvGS_gen hlc GF], ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜φ r⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) ∧
      (∀ n r, StepEval prog n e r.toResult → φ r) := by
  constructor
  · intro hwp
    have ⟨hsafe, hpost⟩ := wp_adequacy_gen (hlc := hlc) GF (E := E) hwp
    exact ⟨hsafe, fun _ r heval => hpost heval (RtVal.ofResult?_toResult r)⟩
  · rintro ⟨hsafe, hpost⟩ _
    exact wp_complete hsafe hpost

/-- **General Value & Panic-Freedom Equivalence (`wp_adequacy_val_gen_iff`)** under `[InvGpreS GF]`. -/
theorem wp_adequacy_val_gen_iff {hlc : HasLC} (GF : BundledGFunctors) [InvGpreS GF]
    {E : CoPset} {prog : Prog} {e : Expr} {ψ : Val → Prop} :
    (∀ [InvGS_gen hlc GF], ⊢@{IProp GF} HLLC_WP[prog] e @ E {{ r, ⌜∃ v, r = .val v ∧ ψ v⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) ∧
      (∀ n, ¬ StepEval prog n e .panic) ∧
      (∀ n v, StepEval prog n e (.val v) → ψ v) := by
  constructor
  · exact wp_adequacy_val_gen (hlc := hlc) GF (E := E)
  · rintro ⟨hsafe, hnpanic, hval⟩ _
    refine wp_complete hsafe fun n r heval => ?_
    cases r with
    | panic => exact (hnpanic n heval).elim
    | val v => exact ⟨v, rfl, hval n v heval⟩

/-- **Exact Converse of `wp_adequacy_safe` (`wp_safe_iff`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_safe_iff {prog : Prog} {e : Expr} :
    (∃ Φ : ∀ [InvGS_gen .hasLC InvGF], Post InvGF,
      ∀ [InvGS_gen .hasLC InvGF], ⊢@{IProp InvGF} HLLC_WP[prog] e {{ Φ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) :=
  wp_safe_gen_iff (hlc := .hasLC) InvGF (E := ⊤)

/-- **Canonical Strongest-Postcondition Equivalence (`wp_semPost_iff`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_semPost_iff {prog : Prog} {e : Expr} :
    (∀ [InvGS_gen .hasLC InvGF],
      ⊢@{IProp InvGF} HLLC_WP[prog] e {{ r, ⌜∃ n, StepEval prog n e r.toResult⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) :=
  wp_semPost_gen_iff (hlc := .hasLC) InvGF (E := ⊤)

/-- **Exact Converse of `wp_adequacy` (`wp_adequacy_iff`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_adequacy_iff {prog : Prog} {e : Expr} {φ : RtVal → Prop} :
    (∀ [InvGS_gen .hasLC InvGF], ⊢@{IProp InvGF} HLLC_WP[prog] e {{ r, ⌜φ r⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) ∧
      (∀ n r, StepEval prog n e r.toResult → φ r) :=
  wp_adequacy_gen_iff (hlc := .hasLC) InvGF (E := ⊤)

/-- **Exact Converse of `wp_adequacy_val` (`wp_adequacy_val_iff`)** at `GF := InvGF`, `E := ⊤`. -/
theorem wp_adequacy_val_iff {prog : Prog} {e : Expr} {ψ : Val → Prop} :
    (∀ [InvGS_gen .hasLC InvGF],
      ⊢@{IProp InvGF} HLLC_WP[prog] e {{ r, ⌜∃ v, r = .val v ∧ ψ v⌝ }}) ↔
      (∀ n, ∃ res, StepEval prog n e res) ∧
      (∀ n, ¬ StepEval prog n e .panic) ∧
      (∀ n v, StepEval prog n e (.val v) → ψ v) :=
  wp_adequacy_val_gen_iff (hlc := .hasLC) InvGF (E := ⊤)

end AdequacyConverses

end LeanDev.HLLC.Iris
