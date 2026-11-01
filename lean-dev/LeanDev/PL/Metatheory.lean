/-
  Metatheory of the Pointer Language (`PL`):
  Step-Indexed Semantics Monotonicity and Coherence.
-/
import LeanDev.PL.Semantics

namespace LeanDev.PL

/-- Downward fuel reduction for `PL`:
    if `prog, Ω ⊢_pl s ⇝^n res` and `k ≤ n`, then either evaluation at fuel `k`
    yields the same result `res`, or fuel runs out producing `StepResult.div`. -/
theorem StepEvalStmt.of_le {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n Ω s res) {k : Nat} (hle : k ≤ n) :
    StepEvalStmt prog k Ω s res ∨ StepEvalStmt prog k Ω s .div := by
  induction h generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact Or.inl (.zero _ _)
  | skip _ Ω =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.skip k' Ω)
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih₀ (show k' + 1 ≤ _ by omega) with h₀' | h₀_div
      · rcases ih₁ (show k' + 1 ≤ _ by omega) with h₁' | h₁_div
        · exact Or.inl (.seqUnit h₀' h₁')
        · exact Or.inr (.seqUnit h₀' h₁_div)
      · exact Or.inr (.seqDiv h₀_div)
  | seqPropagate hr heval₀ ih₀ =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih₀ (show k' + 1 ≤ _ by omega) with h₀' | h₀_div
      · exact Or.inl (.seqPropagate hr h₀')
      · exact Or.inr (.seqDiv h₀_div)
  | seqDiv heval₀ ih₀ =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih₀ (show k' + 1 ≤ _ by omega) with h₀' | h₀_div
      · exact Or.inr (.seqDiv h₀')
      · exact Or.inr (.seqDiv h₀_div)
  | ifTrue hcond htrue heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.ifTrue hcond htrue h')
      · exact Or.inr (.ifTrue hcond htrue h_div)
  | ifFalse hcond heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.ifFalse hcond h')
      · exact Or.inr (.ifFalse hcond h_div)
  | output hread =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.output hread)
  | assign hrv hres hwrite =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.assign hrv hres hwrite)
  | ret _ Ω =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.ret k' Ω)
  | panic _ Ω =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.panic k' Ω)
  | brk _ Ω i =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.brk k' Ω i)
  | cont _ Ω i =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Or.inl (.cont k' Ω i)
  | loopBreakInner heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.loopBreakInner h')
      · exact Or.inr (.loopDiv h_div)
  | loopBreakOuter heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.loopBreakOuter h')
      · exact Or.inr (.loopDiv h_div)
  | loopContinueInner heval₁ heval₂ ih₁ ih₂ =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih₁ (show k' + 1 ≤ _ by omega) with h₁' | h₁_div
      · rcases ih₂ (show k' ≤ _ by omega) with h₂' | h₂_div
        · exact Or.inl (.loopContinueInner h₁' h₂')
        · exact Or.inr (.loopContinueInner h₁' h₂_div)
      · exact Or.inr (.loopDiv h₁_div)
  | loopContinueOuter heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.loopContinueOuter h')
      · exact Or.inr (.loopDiv h_div)
  | loopPanic heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.loopPanic h')
      · exact Or.inr (.loopDiv h_div)
  | loopReturn heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inl (.loopReturn h')
      · exact Or.inr (.loopDiv h_div)
  | loopDiv heval ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' + 1 ≤ _ by omega) with h' | h_div
      · exact Or.inr (.loopDiv h')
      · exact Or.inr (.loopDiv h_div)
  | callRet hfd hargs hinit hbody hdrop hpop ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' ≤ _ by omega) with hbody' | hbody_div
      · exact Or.inl (.callRet hfd hargs hinit hbody' hdrop hpop)
      · exact Or.inr (.callDiv hfd hargs hinit hbody_div)
  | callPanic hfd hargs hinit hbody ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' ≤ _ by omega) with hbody' | hbody_div
      · exact Or.inl (.callPanic hfd hargs hinit hbody')
      · exact Or.inr (.callDiv hfd hargs hinit hbody_div)
  | callDiv hfd hargs hinit hbody ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Or.inr (.zero _ _)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases ih (show k' ≤ _ by omega) with hbody' | hbody_div
      · exact Or.inr (.callDiv hfd hargs hinit hbody')
      · exact Or.inr (.callDiv hfd hargs hinit hbody_div)

/-- Downward monotonicity of divergence:
    if `prog, Ω ⊢_pl s ⇝^n .div` and `k ≤ n`, then `prog, Ω ⊢_pl s ⇝^k .div`. -/
theorem StepEvalStmt.mono_div {prog : Prog} {n : Nat} {Ω : State} {s : Stmt}
    (h : StepEvalStmt prog n Ω s .div) {k : Nat} (hle : k ≤ n) :
    StepEvalStmt prog k Ω s .div := by
  rcases h.of_le hle with h' | h' <;> exact h'

/-- Alias for `StepEvalStmt.mono_div`. -/
abbrev StepEvalStmt.antimono_div := @StepEvalStmt.mono_div

/-- Upward monotonicity for unit return outcomes `.done .unit Ω'`. -/
theorem StepEvalStmt.mono_unit {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt}
    (h : StepEvalStmt prog n Ω s (.done .unit Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done .unit Ω') :=
  h.mono_done hle

/-- Upward monotonicity for function return outcomes `.done .ret Ω'`. -/
theorem StepEvalStmt.mono_ret {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt}
    (h : StepEvalStmt prog n Ω s (.done .ret Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done .ret Ω') :=
  h.mono_done hle

/-- Upward monotonicity for panic outcomes `.done .panic Ω'`. -/
theorem StepEvalStmt.mono_panic {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt}
    (h : StepEvalStmt prog n Ω s (.done .panic Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done .panic Ω') :=
  h.mono_done hle

/-- Upward monotonicity for break outcomes `.done (.brk i) Ω'`. -/
theorem StepEvalStmt.mono_brk {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
    (h : StepEvalStmt prog n Ω s (.done (.brk i) Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done (.brk i) Ω') :=
  h.mono_done hle

/-- Upward monotonicity for continue outcomes `.done (.cont i) Ω'`. -/
theorem StepEvalStmt.mono_cont {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
    (h : StepEvalStmt prog n Ω s (.done (.cont i) Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done (.cont i) Ω') :=
  h.mono_done hle

/-- Combined monotonicity of `PL` step-indexed evaluation:
    - If `res = .div`, fuel can be decreased (`k ≤ n`).
    - If `res ≠ .div` (covering all terminating outcomes: `.unit`, `.ret`, `.panic`, `.brk i`, `.cont i`),
      fuel can be increased (`n ≤ k`). -/
theorem StepEvalStmt.mono {prog : Prog} {n k : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n Ω s res) :
    (res = .div → k ≤ n → StepEvalStmt prog k Ω s .div) ∧
    (res ≠ .div → n ≤ k → StepEvalStmt prog k Ω s res) :=
  ⟨fun hdiv hle => (hdiv ▸ h).mono_div hle, fun hne hle => h.mono_of_ne_div hne hle⟩

/-- Match-based form of `StepEvalStmt.mono`. -/
theorem StepEvalStmt.mono_match {prog : Prog} {n k : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n Ω s res) :
    match res with
    | .div => k ≤ n → StepEvalStmt prog k Ω s .div
    | .done r Ω' => n ≤ k → StepEvalStmt prog k Ω s (.done r Ω') := by
  cases res with
  | div => exact fun hle => h.mono_div hle
  | done r Ω' => exact fun hle => h.mono_done hle

/-- Result coherence across step indices:
    if evaluation at fuel `k` produces `res₁` and at larger fuel `n` produces `res₂`,
    then either `res₁ = res₂` or `res₁` was `.div` (insufficient fuel). -/
theorem StepEvalStmt.eq_or_div_of_le {prog : Prog} {k n : Nat} {Ω : State} {s : Stmt}
    {res₁ res₂ : StepResult}
    (h₁ : StepEvalStmt prog k Ω s res₁)
    (h₂ : StepEvalStmt prog n Ω s res₂)
    (hle : k ≤ n) :
    res₁ = res₂ ∨ res₁ = .div := by
  rcases h₂.of_le hle with h₂' | h₂_div
  · exact Or.inl (h₁.deterministic h₂')
  · exact Or.inr (h₁.deterministic h₂_div)

end LeanDev.PL
