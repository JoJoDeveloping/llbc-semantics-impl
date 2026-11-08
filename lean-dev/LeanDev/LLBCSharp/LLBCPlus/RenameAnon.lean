import LeanDev.LLBCSharp.StateWF.Semantics
import LeanDev.LLBCSharp.Reborrow.Split

namespace LeanDev.LLBCSharp

/-! ## Canonical Size-Matching Type (`Ty.ofSize`), Fresh Named Variables, and `ValStateRel` -/

/-- Canonical type of a given positive size in memory cells. -/
def Ty.ofSize : Nat → Ty
  | 0 | 1 => .int
  | n + 2 => .pair .int (Ty.ofSize (n + 1))

theorem Ty.sizeof_ofSize {n : Nat} (hn : 1 ≤ n) : (Ty.ofSize n).sizeof = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Ty.ofSize, Ty.sizeof]
      have hk := ih (by omega)
      omega

theorem Val.sizeof_ofSize (v : Val) : v.sizeof = (Ty.ofSize v.sizeof).sizeof :=
  (Ty.sizeof_ofSize v.sizeof_pos).symm

theorem State.fresh_of_freshVarShift_le {Ω : State} {k : Nat} (hle : Ω.freshVarShift ≤ k) (x : Var) :
    Ω (.var (shiftVar k x)) = none := by
  cases h : Ω (.var (shiftVar k x)) with
  | none => rfl
  | some v =>
    have hlen := (Ω.freshVarShift_le_iff k).mp hle (shiftVar k x) (by simp [h])
    rw [shiftVar_length] at hlen
    omega

/-- Given two states `Ω₁`, `Ω₂` and a variable `avoid : Var`, there exists a fresh variable `x ≠ avoid`
    with `Ω₁ (.var x) = none` and `Ω₂ (.var x) = none`. -/
theorem State.exists_fresh_var_ne (Ω₁ Ω₂ : State) (avoid : Var) :
    ∃ x : Var, x ≠ avoid ∧ Ω₁ (.var x) = none ∧ Ω₂ (.var x) = none := by
  let k := max Ω₁.freshVarShift (max Ω₂.freshVarShift (avoid.toList.length + 1))
  refine ⟨shiftVar k "_tmp", ?_, ?_, ?_⟩
  · intro heq
    have hlen := congrArg (fun s : String => s.toList.length) heq
    rw [shiftVar_length] at hlen
    have hk : avoid.toList.length + 1 ≤ k :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    omega
  · exact State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_tmp"
  · exact State.fresh_of_freshVarShift_le
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) "_tmp"

theorem State.erase_set_comm (Ω : State) {id₁ id₂ : Ident} (v : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ v).erase id₂ = (Ω.erase id₂).set id₁ v := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ := eq_of_beq h₁
      have e₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

/-- Maximum length of any variable key bound in `ρ`. -/
def HLLCEnv.maxKeyLen (ρ : HLLCEnv) : Nat :=
  ρ.foldr (fun kv acc => max kv.1.toList.length acc) 0

theorem HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt {ρ : HLLCEnv} {z : Var}
    (hlt : ρ.maxKeyLen < z.toList.length) : ρ.lookup? z = none := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [maxKeyLen, List.foldr_cons, Nat.max_lt] at hlt
    have hne : k ≠ z := fun h => by subst h; omega
    simp [HLLCEnv.lookup?, hne, ih hlt.2]

theorem HLLCEnv.lookup?_anonVar_eq_none_of_maxKeyLen_lt {ρ : HLLCEnv} {u : Unnamed}
    (hlt : ρ.maxKeyLen < u) : ρ.lookup? (anonVar u) = none := by
  apply HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt
  simp [anonVar]; omega

theorem HLLCEnv.erase_of_lookup?_eq_none {ρ : HLLCEnv} {z : Var}
    (hnone : ρ.lookup? z = none) : ρ.erase z = ρ := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [HLLCEnv.lookup?] at hnone
    by_cases hk : k = z
    · simp [hk] at hnone
    · simp only [hk, ↓reduceIte] at hnone
      simp [HLLCEnv.erase, hk, ih hnone]

theorem HLLCEnv.erase_set_self (ρ : HLLCEnv) (z : Var) (v : HLLC.Val) :
    (ρ.set z v).erase z = ρ.erase z := by
  have hnone : (ρ.erase z).lookup? z = none := by simp
  simp [HLLCEnv.set, HLLCEnv.erase, HLLCEnv.erase_of_lookup?_eq_none hnone]

theorem HLLCEnv.erase_setOpt_self (ρ : HLLCEnv) (z : Var) (hv? : Option HLLC.Val) :
    (ρ.setOpt z hv?).erase z = ρ.erase z := by
  cases hv? with
  | none => rfl
  | some v => exact HLLCEnv.erase_set_self ρ z v

/-- Given two bundled states `S₁`, `S₂` and a variable `avoid : Var`, there exists a fresh variable
    `x ≠ avoid` fresh in both `S₁.Ω`, `S₂.Ω` and unbound in both `S₁.ρ`, `S₂.ρ`. -/
theorem EnvState.exists_fresh_var_ne (S₁ S₂ : EnvState) (avoid : Var) :
    ∃ x : Var, x ≠ avoid ∧ S₁ (.var x) = none ∧ S₂ (.var x) = none ∧
      S₁.ρ.lookup? (progVar x) = none ∧ S₂.ρ.lookup? (progVar x) = none := by
  let k := max S₁.Ω.freshVarShift (max S₂.Ω.freshVarShift
    (max (avoid.toList.length + 1) (max S₁.ρ.maxKeyLen S₂.ρ.maxKeyLen)))
  refine ⟨shiftVar k "_tmp", ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hlen := congrArg (fun s : String => s.toList.length) heq
    rw [shiftVar_length] at hlen; omega
  · exact State.fresh_of_freshVarShift_le (by omega) "_tmp"
  · exact State.fresh_of_freshVarShift_le (by omega) "_tmp"
  · apply HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt
    have hl := shiftVar_length k "_tmp"
    simp [progVar] at *; omega
  · apply HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt
    have hl := shiftVar_length k "_tmp"
    simp [progVar] at *; omega

/-- Any anonymous variable `.unnamed u` holding a value `v` with no loans or borrows
    can be erased via `StateRelEnv.toAbs` with `ToAbsEnv.empty`. -/
theorem StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows {S : EnvState} {u : Unnamed} {v : Val}
    (hlook : S (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hsrc_cond : v.isBot = Bool.true ∨ ∃ hv, S.ρ.lookup? (anonVar u) = some hv) :
    StateRelEnv S (S.eraseWithHLLC (.unnamed u)) := by
  have hsrc : ∃ e_src, ToAbsSourceExpr S.Ω S.ρ u v e_src := by
    cases hlook_ρ : S.ρ.lookup? (anonVar u) with
    | some hv => exact ⟨.val hv, .bound hlook_ρ⟩
    | none =>
      rcases hsrc_cond with hbot | ⟨hv, hsome⟩
      · exact ⟨.val (defaultHLLCVal v.ty), .unbound hbot hlook_ρ⟩
      · rw [hlook_ρ] at hsome; cases hsome
  obtain ⟨e_src, hsrc⟩ := hsrc
  have h := StateRelEnv.toAbs hlook hsrc (ToAbsEnv.empty hplain) List.nodup_nil (fun _ hA => nomatch hA)
  have heq : S.stepTo ((S.Ω.erase (.unnamed u)).pushAbsList []) (S.ρ.erase (anonVar u)) =
      S.eraseWithHLLC (.unnamed u) := by
    rcases S with ⟨⟨env, abs⟩, ρ⟩
    simp [EnvState.stepTo, EnvState.eraseWithHLLC, State.pushAbsList, State.erase, identToHLLC]
  rwa [heq] at h

theorem StateRelEnv.erase_unnamed_bot {S : EnvState} {u : Unnamed} {τ : Ty}
    (hlook : S (.unnamed u) = some (.bot τ)) :
    StateRelEnv S (S.eraseWithHLLC (.unnamed u)) :=
  StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows hlook rfl (Or.inl rfl)

theorem StateRelEnv.erase_unnamed_of_valCoherent {S : EnvState} {u : Unnamed} {v : Val}
    (hvc : S.ValCoherent) (hlook : S (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    StateRelEnv S (S.eraseWithHLLC (.unnamed u)) := by
  apply StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows hlook hplain
  cases hb : v.isBot with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨hv, hlook_ρ, _⟩ := hvc (.unnamed u) v hlook hb
    exact Or.inr ⟨hv, hlook_ρ⟩

theorem ValLiveAgree.of_evalValWithPrev_both {Ω : State} {ρ : HLLCEnv} {v : Val} {a b : HLLC.Val}
    (h₀ : EvalValWithPrev Ω ρ v (some a) (some a))
    (h₁ : EvalValWithPrev Ω ρ v (some b) (some b)) :
    ValLiveAgree v a b := by
  induction v generalizing a b with
  | lit l =>
    generalize ho₀ : (some a : Option HLLC.Val) = o₀ at h₀
    generalize ho₁ : (some b : Option HLLC.Val) = o₁ at h₁
    cases h₀; cases h₁; cases ho₀; cases ho₁; exact .lit l _
  | sym σ τ =>
    generalize ho₀ : (some a : Option HLLC.Val) = o₀ at h₀
    generalize ho₁ : (some b : Option HLLC.Val) = o₁ at h₁
    cases h₀; cases h₁; rw [← ho₁] at ho₀; cases ho₀; exact .sym σ τ _
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize ho₀ : (some a : Option HLLC.Val) = o₀ at h₀
    generalize ho₁ : (some b : Option HLLC.Val) = o₁ at h₁
    cases h₀ with | @pair _ _ _ a₀? a₁? ha₀ ha₁ =>
    cases h₁ with | @pair _ _ _ b₀? b₁? hb₀ hb₁ =>
    rcases a₀? with _ | a₀ <;> rcases a₁? with _ | a₁ <;>
      simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at ho₀
    rcases b₀? with _ | b₀ <;> rcases b₁? with _ | b₁ <;>
      simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at ho₁
    subst ho₀; subst ho₁; exact .pair (ih₀ ha₀ hb₀) (ih₁ ha₁ hb₁)
  | left v τ ih =>
    generalize ho₀ : (some a : Option HLLC.Val) = o₀ at h₀
    generalize ho₁ : (some b : Option HLLC.Val) = o₁ at h₁
    cases h₀ with | @left _ _ _ a? ha =>
    cases h₁ with | @left _ _ _ b? hb =>
    rcases a? with _ | a₀ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho₀
    rcases b? with _ | b₀ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho₁
    subst ho₀; subst ho₁; exact .left τ (ih ha hb)
  | right v τ ih =>
    generalize ho₀ : (some a : Option HLLC.Val) = o₀ at h₀
    generalize ho₁ : (some b : Option HLLC.Val) = o₁ at h₁
    cases h₀ with | @right _ _ _ a? ha =>
    cases h₁ with | @right _ _ _ b? hb =>
    rcases a? with _ | a₀ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho₀
    rcases b? with _ | b₀ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho₁
    subst ho₀; subst ho₁; exact .right τ (ih ha hb)
  | borrowMut ℓ _ ih =>
    cases h₀ with | borrowMut _ ha => cases h₁ with | borrowMut _ hb => exact .borrowMut ℓ (ih ha hb)
  | loanShr ℓ _ ih =>
    cases h₀ with | loanShr _ ha => cases h₁ with | loanShr _ hb => exact .loanShr ℓ (ih ha hb)
  | borrowShr ℓ τ =>
    cases h₀ with | borrowShr _ _ hf₀ hw₀ =>
    cases h₁ with | borrowShr _ _ hf₁ hw₁ =>
    rw [hf₀] at hf₁; cases hf₁; cases hw₀.det hw₁; exact .borrowShr ℓ τ _
  | borrowRes ℓ τ =>
    cases h₀ with | borrowRes _ _ hf₀ hw₀ =>
    cases h₁ with | borrowRes _ _ hf₁ hw₁ =>
    rw [hf₀] at hf₁; cases hf₁; cases hw₀.det hw₁; exact .borrowRes ℓ τ _
  | bot τ => exact .bot τ a b
  | loanMut ℓ τ => exact .loanMut ℓ τ a b
  | ignored τ => exact .ignored τ a b

theorem StateRelEnv.envEquiv_of_wf_lookup?_eq {S₀ S₁ : EnvState}
    (hS : S₀.WF) (hΩ : S₀.Ω = S₁.Ω) (hlook : ∀ z, S₀.ρ.lookup? z = S₁.ρ.lookup? z) :
    StateRelEnv S₀ S₁ := by
  rcases S₀ with ⟨Ω, ρ₀⟩; rcases S₁ with ⟨Ω₁, ρ₁⟩
  dsimp only at hΩ hlook; subst hΩ
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot; ⟨hv, h, (hlook _).symm.trans h⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA; ⟨x₀, b₀, x₀, b₀, h, (hlook _).symm.trans h, .refl _⟩)
    (fun id w hid hnb =>
      let ⟨hv₀, h, hev⟩ := hS.val_coherent id w hid hnb
      ⟨hv₀, hv₀, h, (hlook _).symm.trans h, ValLiveAgree.of_evalValWithPrev hev⟩)
    (fun idx => hlook (tmpVar idx))

theorem EnvState.WF.exists_evalHoleOrVal {S : EnvState} (hS : S.WF) (h : Hole) (v : Val)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalHoleOrVal S.Ω S.ρ h v hv? := by
  apply EvalHoleOrVal.exists S.ρ h v
  intro ℓ hc
  obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
    (hS.uniqueLoanShr ℓ) (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
  exact ⟨w, some hv, some hv, hf, hev, EvalValDefault.of_evalVal_some hev⟩

theorem EnvState.WF.exists_evalVal {S : EnvState} (hS : S.WF) (v : Val)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalVal S.Ω S.ρ v hv? := by
  apply EvalVal.exists S.ρ v
  intro ℓ hc
  obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
    (hS.uniqueLoanShr ℓ) (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
  exact ⟨w, some hv, hf, hev⟩

theorem EvalVal.congr_sym_lookup {Ω : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (heval : EvalVal Ω ρ₁ v hv?)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω ρ₂ v hv? := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ hf ih
  | borrowRes τ hf _ ih => exact .borrowRes τ hf ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.congr_sym_lookup {Ω : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (heval : EvalValWithPrev Ω ρ₁ v prev? hv?)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValWithPrev Ω ρ₂ v prev? hv? := by
  induction heval with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hsym σ]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hf hev => exact .borrowShr τ p hf (hev.congr_sym_lookup hsym)
  | borrowRes τ p hf hev => exact .borrowRes τ p hf (hev.congr_sym_lookup hsym)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

private theorem Val.eq_bot_of_isBot {v : Val} (h : v.isBot = Bool.true) : ∃ τ, v = .bot τ := by
  cases v <;> simp [Val.isBot] at h
  exact ⟨_, rfl⟩

private theorem holeToExprStateHLLC_id_of_not_outerLoan_not_bot {Ω : State} {id : Ident} {v : Val}
    (hlook : Ω id = some v) (hnoOuter : v.hasOuterLoan = Bool.false) (hnotBot : v.isBot = Bool.false) :
    ∃ e, holeToExprStateHLLC Ω (.id id) = some e := by
  have hstrip : v.stripLoans = v := by
    cases v <;> simp [Val.hasOuterLoan] at hnoOuter <;> rfl
  unfold holeToExprStateHLLC
  change ∃ e, (match (Ω id).map Val.stripLoans with
    | some (.sym σ _) => some (HLLC.Expr.var (symVar σ))
    | some (.borrowMut _ (.sym σ _)) => some (HLLC.Expr.var (symVar σ))
    | some (.bot _) | some (.loanMut _ _) | none => none
    | _ => holeToExprHLLC (.id id)) = some e
  rw [hlook, Option.map_some, hstrip]
  cases v with
  | bot _ => simp [Val.isBot] at hnotBot
  | loanMut _ _ | loanShr _ _ => simp [Val.hasOuterLoan] at hnoOuter
  | sym σ _ => exact ⟨_, rfl⟩
  | borrowMut ℓ w => cases w <;> exact ⟨_, rfl⟩
  | lit _ | pair _ _ | left _ _ | right _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨_, rfl⟩

private theorem StateRelEnv.envEquiv_at_unnamed {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    {u₁ u₂ : Unnamed} {v : Val}
    (hS₀ : ({ Ω := Ω.set (.unnamed u₂) v, ρ := ρ₀ } : EnvState).WF)
    (hu₁ : Ω (.unnamed u₁) = none)
    (hvc₁ : v.isBot = Bool.false →
      ∃ hv₁, ρ₁.lookup? (anonVar u₂) = some hv₁ ∧
        EvalValWithPrev (Ω.set (.unnamed u₂) v) ρ₁ v (some hv₁) (some hv₁))
    (hlook : ∀ z, z ≠ anonVar u₁ → z ≠ anonVar u₂ → ρ₀.lookup? z = ρ₁.lookup? z) :
    StateRelEnv { Ω := Ω.set (.unnamed u₂) v, ρ := ρ₀ } { Ω := Ω.set (.unnamed u₂) v, ρ := ρ₁ } := by
  have hsym_eq : ∀ σ, ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
    fun σ => hlook _ (anonVar_ne_symVar u₁ σ).symm (anonVar_ne_symVar u₂ σ).symm
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS₀.sym_bound σ hnot; ⟨hv, h, (hsym_eq σ).symm.trans h⟩)
    (fun A hA =>
      let ⟨x₀, b₀, h⟩ := hS₀.abs_bound A hA
      have hb := hlook _ (anonVar_ne_backVar u₁ A.absId).symm (anonVar_ne_backVar u₂ A.absId).symm
      ⟨x₀, b₀, x₀, b₀, h, hb.symm.trans h, .refl _⟩)
    (fun id w hid hnb => ?_)
    (fun idx => hlook _ (anonVar_ne_tmpVar u₁ idx).symm (anonVar_ne_tmpVar u₂ idx).symm)
  by_cases he₂ : id = .unnamed u₂
  · subst he₂
    rw [State.set_self] at hid; injection hid with hw; subst hw
    obtain ⟨hv₀, h₀, hev₀⟩ := hS₀.val_coherent (.unnamed u₂) v (State.set_self _ _ _) hnb
    obtain ⟨hv₁, h₁, hev₁⟩ := hvc₁ hnb
    exact ⟨hv₀, hv₁, h₀, h₁,
      ValLiveAgree.of_evalValWithPrev_both hev₀ (hev₁.congr_sym_lookup hsym_eq)⟩
  · have hid_Ω : Ω id = some w := by rwa [State.set_ne _ _ he₂] at hid
    have he₁ : id ≠ .unnamed u₁ := fun hc => by rw [hc, hu₁] at hid_Ω; cases hid_Ω
    obtain ⟨hv₀, h₀, hev₀⟩ := hS₀.val_coherent id w hid hnb
    have h_eq := hlook (identToHLLC id)
      (mt (identToHLLC_inj (id₂ := .unnamed u₁)).mp he₁)
      (mt (identToHLLC_inj (id₂ := .unnamed u₂)).mp he₂)
    exact ⟨hv₀, hv₀, h₀, h_eq.symm.trans h₀, ValLiveAgree.of_evalValWithPrev hev₀⟩

/-- Renaming an anonymous variable `.unnamed u₁` to `.unnamed u₂` preserves `StateRelEnv`
    whenever `v.hasOuterLoan = false` and `S₁.WF` holds. -/
theorem StateRelEnv.rename_unnamed {Ω : State} {S₁ S₂ : EnvState} {u₁ u₂ : Unnamed} {v : Val}
    (hΩ₁ : S₁.Ω = Ω.set (.unnamed u₁) v) (hΩ₂ : S₂.Ω = Ω.set (.unnamed u₂) v)
    (hu₁ : Ω (.unnamed u₁) = none) (hu₂ : Ω (.unnamed u₂) = none)
    (hv : v.hasOuterLoan = Bool.false)
    (hS₁ : S₁.WF)
    (hvc₂ : v.isBot = Bool.false →
      ∃ hv₂, S₂.ρ.lookup? (anonVar u₂) = some hv₂ ∧
        EvalValWithPrev (Ω.set (.unnamed u₂) v) S₂.ρ v (some hv₂) (some hv₂))
    (hlook : ∀ z, z ≠ anonVar u₁ → z ≠ anonVar u₂ → S₁.ρ.lookup? z = S₂.ρ.lookup? z) :
    StateRelEnv S₁ S₂ := by
  rcases S₁ with ⟨Ω_a, ρ₁⟩; rcases S₂ with ⟨Ω_b, ρ₂⟩
  dsimp only at hΩ₁ hΩ₂ hvc₂ hlook; subst hΩ₁; subst hΩ₂
  by_cases heq : u₁ = u₂
  · subst heq; exact StateRelEnv.envEquiv_at_unnamed hS₁ hu₁ hvc₂ hlook
  · have hne_id : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
    cases hbot : v.isBot with
    | true =>
      obtain ⟨τ, rfl⟩ := Val.eq_bot_of_isBot hbot
      have her := StateRelEnv.erase_unnamed_bot (S := { Ω := Ω.set (.unnamed u₁) (.bot τ), ρ := ρ₁ })
        (State.set_self Ω (.unnamed u₁) (.bot τ))
      have her_Ω : (Ω.set (.unnamed u₁) (.bot τ)).erase (.unnamed u₁) = Ω :=
        State.erase_set_of_none hu₁ (.bot τ)
      have hanon : StateRelEnv { Ω := Ω, ρ := ρ₁.erase (anonVar u₁) }
          { Ω := Ω.set (.unnamed u₂) (.bot τ),
            ρ := (ρ₁.erase (anonVar u₁)).set (anonVar u₂) (defaultHLLCVal τ) } :=
        StateRelEnv.anonValue hu₂ rfl (.bot τ)
      have hstep : StateRelEnv { Ω := Ω.set (.unnamed u₁) (.bot τ), ρ := ρ₁ }
          { Ω := Ω.set (.unnamed u₂) (.bot τ),
            ρ := (ρ₁.erase (anonVar u₁)).set (anonVar u₂) (defaultHLLCVal τ) } := by
        refine her.trans ?_
        simpa [EnvState.eraseWithHLLC, her_Ω, identToHLLC] using hanon
      refine hstep.trans (StateRelEnv.envEquiv_at_unnamed (hstep.preserves_wf hS₁) hu₁
        (fun hc => by simp [Val.isBot] at hc) (fun z hz₁ hz₂ => ?_))
      simp [HLLCEnv.lookup?_set, hz₂, HLLCEnv.lookup?_erase, hz₁, hlook z hz₁ hz₂]
    | false =>
      obtain ⟨hv₁, hρ₁_u₁, hev₁⟩ :=
        hS₁.val_coherent (.unnamed u₁) v (State.set_self _ _ _) hbot
      dsimp only [identToHLLC] at hρ₁_u₁ hev₁
      obtain ⟨e_h, hsome⟩ := holeToExprStateHLLC_id_of_not_outerLoan_not_bot
        (State.set_self Ω (.unnamed u₁) v) hv hbot
      have heval_h : EvalHoleOrVal (Ω.set (.unnamed u₁) v) ρ₁ (.id (.unnamed u₁)) v (some hv₁) :=
        .someHole hsome (by rw [evalHolePrev?, identToHLLC, hρ₁_u₁]; exact hev₁)
      let τ := v.ty
      have hupd : (Ω.set (.unnamed u₁) v).update (.id (.unnamed u₁)) (.bot τ) =
          some (Ω.set (.unnamed u₁) (.bot τ)) := by
        simp [State.update, State.set_set_self]
      have hfresh_u₂ : (Ω.set (.unnamed u₁) (.bot τ)) (.unnamed u₂) = none := by
        rw [State.set_ne _ _ hne_id.symm, hu₂]
      have href : RefreshHoleRootEnv ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) (.id (.unnamed u₁))
          (ρ₁.set (anonVar u₂) hv₁) (ρ₁.set (anonVar u₂) hv₁) :=
        .someRoot rfl (.inactive (.inr ⟨.bot τ, by rw [State.set_ne _ _ hne_id, State.set_self], rfl⟩))
      have hlook_u₁ : ({ Ω := Ω.set (.unnamed u₁) v, ρ := ρ₁ } : EnvState).lookup (.id (.unnamed u₁)) = some v :=
        State.set_self Ω (.unnamed u₁) v
      have hmv := StateRelEnv.moveValue hlook_u₁ hv rfl rfl hupd hfresh_u₂ heval_h href
        v.sizeof_ty.symm hbot (eqUpToRegions_stateValTy_of_ty_eq _ rfl)
      have hcomm : (Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v =
          (Ω.set (.unnamed u₂) v).set (.unnamed u₁) (.bot τ) :=
        State.set_set_comm Ω (.bot τ) v hne_id
      have her := StateRelEnv.erase_unnamed_bot
        (S := { Ω := (Ω.set (.unnamed u₂) v).set (.unnamed u₁) (.bot τ), ρ := ρ₁.set (anonVar u₂) hv₁ })
        (State.set_self _ (.unnamed u₁) (.bot τ))
      have her_Ω : ((Ω.set (.unnamed u₂) v).set (.unnamed u₁) (.bot τ)).erase (.unnamed u₁) =
          Ω.set (.unnamed u₂) v := by
        apply State.erase_set_of_none; rw [State.set_ne _ _ hne_id, hu₁]
      have hstep : StateRelEnv { Ω := Ω.set (.unnamed u₁) v, ρ := ρ₁ }
          { Ω := Ω.set (.unnamed u₂) v, ρ := (ρ₁.set (anonVar u₂) hv₁).erase (anonVar u₁) } := by
        refine hmv.trans ?_
        simpa [EnvState.stepTo, hcomm, EnvState.eraseWithHLLC, her_Ω, identToHLLC] using her
      refine hstep.trans (StateRelEnv.envEquiv_at_unnamed (hstep.preserves_wf hS₁) hu₁ hvc₂
        (fun z hz₁ hz₂ => ?_))
      simp [HLLCEnv.lookup?_erase, hz₁, HLLCEnv.lookup?_set, hz₂, hlook z hz₁ hz₂]

theorem StateRelEnv.rename_unnamed_wf {Ω : State} {S₁ S₂ : EnvState} {u₁ u₂ : Unnamed} {v : Val}
    (hΩ₁ : S₁.Ω = Ω.set (.unnamed u₁) v) (hΩ₂ : S₂.Ω = Ω.set (.unnamed u₂) v)
    (hu₁ : Ω (.unnamed u₁) = none) (hu₂ : Ω (.unnamed u₂) = none)
    (hv : v.hasOuterLoan = Bool.false)
    (hS₁ : S₁.WF) (hvc₂ : S₂.ValCoherent)
    (hlook : ∀ z, z ≠ anonVar u₁ → z ≠ anonVar u₂ → S₁.ρ.lookup? z = S₂.ρ.lookup? z) :
    StateRelEnv S₁ S₂ :=
  StateRelEnv.rename_unnamed hΩ₁ hΩ₂ hu₁ hu₂ hv hS₁
    (fun hnb => by
      have hget : S₂ (.unnamed u₂) = some v := by
        change S₂.Ω (.unnamed u₂) = some v; rw [hΩ₂]; exact State.set_self _ _ _
      obtain ⟨hv₂, hlook₂, hev₂⟩ := hvc₂ (.unnamed u₂) v hget hnb
      exact ⟨hv₂, hlook₂, hΩ₂ ▸ hev₂⟩)
    hlook

theorem ValStateRelEnv.var_eq_none_iff {v_l v_r : Val} {S_l S_r : EnvState}
    (hval : ValStateRelEnv v_l S_l v_r S_r)
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r?, EvalVal S_r.Ω S_r.ρ v_r hv_r?)
    (x : Var) :
    S_l (.var x) = none ↔ S_r (.var x) = none := by
  obtain ⟨hv_l?, hev_l⟩ := hev_l
  obtain ⟨hv_r?, hev_r⟩ := hev_r
  obtain ⟨x₀, hx₀, hx₀_l, hx₀_r, _, _⟩ := EnvState.exists_fresh_var_ne S_l S_r x
  have hrel_x₀ := hval x₀ hv_l? hv_r? hx₀_l hx₀_r hev_l hev_r
  have hne : Ident.var x ≠ .var x₀ := fun h => hx₀ (Ident.var.inj h).symm
  have hiff := hrel_x₀.var_eq_none_iff x
  dsimp only [EnvState.stepTo] at hiff
  change (S_l.Ω.set (.var x₀) v_l) (.var x) = none ↔ (S_r.Ω.set (.var x₀) v_r) (.var x) = none at hiff
  rwa [State.set_ne S_l.Ω v_l hne, State.set_ne S_r.Ω v_r hne] at hiff

theorem ValStateRelEnv.trans {v₀ v₁ v₂ : Val} {S₀ S₁ S₂ : EnvState}
    (h₀₁ : ValStateRelEnv v₀ S₀ v₁ S₁)
    (h₁₂ : ValStateRelEnv v₁ S₁ v₂ S₂)
    (hev₁ : ∃ hv₁?, EvalVal S₁.Ω S₁.ρ v₁ hv₁?) :
    ValStateRelEnv v₀ S₀ v₂ S₂ := by
  intro x hv₀? hv₂? hx₀ hx₂ hev₀ hev₂
  obtain ⟨hv₁?, hev₁⟩ := hev₁
  have hx₁ : S₁ (.var x) = none := (h₀₁.var_eq_none_iff ⟨hv₀?, hev₀⟩ ⟨hv₁?, hev₁⟩ x).mp hx₀
  exact StateRelEnv.trans (h₀₁ x hv₀? hv₁? hx₀ hx₁ hev₀ hev₁) (h₁₂ x hv₁? hv₂? hx₁ hx₂ hev₁ hev₂)

/-! ## Renaming a Fresh Named Variable `x` to a Fresh Anonymous Variable `_u` Across `StateRel` -/

/-- Rename `.var x` to `.unnamed u`, leaving all other identifiers unchanged. -/
def Ident.renameVarToUnnamed (x : Var) (u : Unnamed) : Ident → Ident
  | .var x' => if x' == x then .unnamed u else .var x'
  | .unnamed u' => .unnamed u'

/-- Rename `.id (.var x)` to `.id (.unnamed u)` at the root of a `Hole`. -/
def Hole.renameVarToUnnamed (x : Var) (u : Unnamed) : Hole → Hole
  | .id i => .id (i.renameVarToUnnamed x u)
  | .abs absId idx => .abs absId idx
  | .step h δ => .step (h.renameVarToUnnamed x u) δ

@[simp]
theorem Hole.insideAbs_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideAbs = h.insideAbs := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideAbs, *]

@[simp]
theorem Hole.insideBorrowedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideBorrowedValue, *]

@[simp]
theorem Hole.insideSharedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideSharedValue, *]

/-- Move any binding at `.var x` in `Ω` to `.unnamed u` (and erase `.var x`). -/
def State.renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) : State :=
  { env := match Ω (.var x) with
           | none => Ω.env
           | some v => ((Ω.erase (.var x)).set (.unnamed u) v).env
    abs := Ω.abs }

@[simp]
theorem State.renameVarToUnnamed_abs (x : Var) (u : Unnamed) (Ω : State) :
    (Ω.renameVarToUnnamed x u).abs = Ω.abs := rfl

@[simp]
theorem State.findAbs?_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.renameVarToUnnamed x u).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem State.renameVarToUnnamed_apply (x : Var) (u : Unnamed) (Ω : State) (id : Ident) :
    (Ω.renameVarToUnnamed x u) id =
      match Ω (.var x) with
      | none => Ω id
      | some v => if id == .unnamed u then some v else if id == .var x then none else Ω id := by
  unfold State.renameVarToUnnamed
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    change ((Ω.erase (.var x)).set (.unnamed u) v) id = _
    simp

theorem State.renameVarToUnnamed_set_var_self {Ω : State} {x : Var} {u : Unnamed}
    (hx : Ω (.var x) = none) (v : Val) :
    (Ω.set (.var x) v).renameVarToUnnamed x u = Ω.set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply, beq_self_eq_true, ↓reduceIte]
    by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
    · simp [h₁]
    · simp [h₁]
    · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
    · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_apply_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {id : Ident} (hne : id ≠ .unnamed u) :
    (Ω.renameVarToUnnamed x u) (id.renameVarToUnnamed x u) = Ω id := by
  rw [State.renameVarToUnnamed_apply]
  cases hx : Ω (.var x) with
  | none =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hu, hx]
      · simp [Ident.renameVarToUnnamed, h]
    | unnamed u' => rfl
  | some v =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hx]
      · have hne_x : (Ident.var x' == .var x) = Bool.false := by simpa using h
        simp [Ident.renameVarToUnnamed, h, hne_x]
    | unnamed u' =>
      have hne_u : (Ident.unnamed u' == .unnamed u) = Bool.false := beq_false_of_ne hne
      simp [Ident.renameVarToUnnamed, hne_u]

theorem State.renameVarToUnnamed_apply_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.renameVarToUnnamed x u) (.unnamed u₀) = Ω (.unnamed u₀) := by
  rw [State.renameVarToUnnamed_apply]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    have hne_u : (Ident.unnamed u₀ == .unnamed u) = Bool.false :=
      beq_false_of_ne (fun h => hne (Ident.unnamed.inj h))
    simp [hne_u]

theorem State.renameVarToUnnamed_set_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    {id : Ident} (hne : id ≠ .unnamed u) (w : Val) :
    (Ω.set id w).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).set (id.renameVarToUnnamed x u) w := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply]
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp only [Ident.renameVarToUnnamed, beq_self_eq_true, ↓reduceIte]
        cases hx : Ω (.var x') with
        | none =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
          · simp [h₁, h₂]
        | some v =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · simp [h₁, h₂]
          · simp [h₁, h₂]
      · have hne_x : (Ident.var x == .var x') = Bool.false :=
          beq_false_of_ne (fun heq => by cases heq; exact h (beq_self_eq_true x))
        simp only [Ident.renameVarToUnnamed, h, Bool.false_eq_true, ↓reduceIte, hne_x]
        cases Ω (.var x) with
        | none => rfl
        | some v =>
          by_cases h₁ : id' == .var x' <;> by_cases h₂ : id' == .unnamed u
          · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
          · have e₁ := eq_of_beq h₁; subst e₁
            have hne' : (Ident.var x' == .var x) = Bool.false := by simpa using h
            simp [hne']
          · simp [h₁, h₂]
          · simp [h₁, h₂]
    | unnamed u' =>
      simp only [Ident.renameVarToUnnamed]
      have hne_vx : (Ident.var x == .unnamed u') = Bool.false := rfl
      rw [hne_vx]
      cases Ω (.var x) with
      | none => rfl
      | some v =>
        by_cases h₁ : id' == .unnamed u' <;> by_cases h₂ : id' == .unnamed u
        · have e₁ := eq_of_beq h₁
          have e₂ := eq_of_beq h₂
          exact False.elim (hne (e₁.symm.trans e₂))
        · have e₁ := eq_of_beq h₁; subst e₁; simp [h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_erase_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.erase (.unnamed u₀)).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).erase (.unnamed u₀) := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.erase_apply]
    have hne_vx : (Ident.var x == .unnamed u₀) = Bool.false := rfl
    rw [hne_vx]
    cases Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u₀ <;> by_cases h₂ : id' == .unnamed u
      · have e₁ := eq_of_beq h₁
        have e₂ := eq_of_beq h₂
        exact False.elim (hne (Ident.unnamed.inj (e₁.symm.trans e₂)))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_pushAbs (x : Var) (u : Unnamed) (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbs A := rfl

theorem State.renameVarToUnnamed_pushAbsList (x : Var) (u : Unnamed) (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbsList As := rfl

theorem State.renameVarToUnnamed_removeAbs (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).removeAbs absId := rfl

theorem State.renameVarToUnnamed_updateAbsVals (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).updateAbsVals absId vals' := rfl

theorem State.renameVarToUnnamed_substLoan (x : Var) (u : Unnamed) (Ω : State) (ℓ₁ ℓ₀ : Loan) :
    (Ω.substLoan ℓ₁ ℓ₀).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).substLoan ℓ₁ ℓ₀ := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.substLoan_apply]
    cases hx : Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
      · simp [h₁]
      · simp [h₁]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.lookup_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} (hroot : h.root ≠ .id (.unnamed u)) :
    (Ω.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = Ω.lookup h := by
  induction h with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    exact State.renameVarToUnnamed_apply_of_ne_unnamed hu hne
  | abs absId idx =>
    simp [Hole.renameVarToUnnamed, State.lookup]
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    cases δ <;> simp [Hole.renameVarToUnnamed, State.lookup, ih hroot₀]

theorem State.update_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} {w : Val}
    (hroot : h.root ≠ .id (.unnamed u)) (hupd : Ω.update h w = some Ω') :
    (Ω.renameVarToUnnamed x u).update (h.renameVarToUnnamed x u) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction h generalizing w Ω' with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [Hole.renameVarToUnnamed, State.update, State.renameVarToUnnamed_set_of_ne_unnamed hne w]
  | abs absId idx =>
    simp only [Hole.renameVarToUnnamed, State.update, State.findAbs?_renameVarToUnnamed] at hupd ⊢
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        rw [State.renameVarToUnnamed_updateAbsVals]
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    have hlook_eq := State.lookup_renameVarToUnnamed (x := x) hu hroot₀
    cases δ <;> simp only [Hole.renameVarToUnnamed, State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd

theorem State.lookupAll_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {v : Val}
    (hlooks : Ω.lookupAll hs v) :
    (Ω.renameVarToUnnamed x u).lookupAll (hs.map (Hole.renameVarToUnnamed x u)) v := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hlook := hlooks h hh
  have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hu
  rw [State.lookup_renameVarToUnnamed hu hroot, hlook]

theorem State.updateAll_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {w : Val}
    (hroots : ∀ h ∈ hs, h.root ≠ .id (.unnamed u))
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.renameVarToUnnamed x u).updateAll (hs.map (Hole.renameVarToUnnamed x u)) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_renameVarToUnnamed hu hroot_h hupd₁]
      have hu₁ : Ω₁ (.unnamed u) = none := by
        rw [State.update_apply_ne_root hupd₁ hroot_h, hu]
      exact ih hu₁ (fun h' hh' => hroots h' (.tail h hh')) hupds

theorem State.FreshLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.renameVarToUnnamed x u).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {σ : SymId}
    (hfresh : Ω.FreshSym σ) :
    (Ω.renameVarToUnnamed x u).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshAbsId.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.renameVarToUnnamed x u).FreshAbsId absId :=
  hfresh

theorem State.not_containsBorrowShrRes_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

@[simp]
theorem Hole.absId?_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).absId? = h.absId? := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.absId?, *]

@[simp]
theorem State.uniqueAbsAt_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (a : AbsId) :
    (Ω.renameVarToUnnamed x u).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := Iff.rfl

@[simp]
theorem Hole.uniqueAbsIn_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) (Ω : State) :
    (h.renameVarToUnnamed x u).UniqueAbsIn (Ω.renameVarToUnnamed x u) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  simp

theorem State.not_containsLoanMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.containsBorrowShrRes_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.containsLoanMut_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanMut ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.containsLoanShr_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanShr ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.AtMostOneBorrowMut.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.renameVarToUnnamed x u).AtMostOneBorrowMut ℓ := by
  rcases h with ⟨hcnt, hpair, habs, hcross⟩
  have horig : ∀ id' v, (Ω.renameVarToUnnamed x u) id' = some v →
      Ω (if id' == .unnamed u then .var x else id') = some v := by
    intro id' v hlook
    rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · rw [eq_of_beq h₁, hu] at hlook; cases hlook
      · simp [h₁, hlook]
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · simp [h₁] at hlook; subst hlook; simp [h₁, hx]
      · by_cases h₂ : id' == .var x <;> simp [h₁, h₂] at hlook
        simp [h₁, hlook]
  have hinj : ∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ →
      (Ω.renameVarToUnnamed x u) id₁ = some v₁ →
      (Ω.renameVarToUnnamed x u) id₂ = some v₂ →
      (if id₁ == .unnamed u then Ident.var x else id₁) ≠
      (if id₂ == .unnamed u then Ident.var x else id₂) := by
    intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂
    rw [State.renameVarToUnnamed_apply] at hlook₁ hlook₂
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook₁ hlook₂
      have h₁ : (id₁ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₁; cases hlook₁)
      have h₂ : (id₂ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₂; cases hlook₂)
      simp [h₁, h₂, hne]
    | some v_x =>
      rw [hx] at hlook₁ hlook₂
      by_cases h₁ : id₁ == .unnamed u <;> by_cases h₂ : id₂ == .unnamed u
      · exact False.elim (hne ((eq_of_beq h₁).trans (eq_of_beq h₂).symm))
      · have hx₂ : (id₂ == .var x) = Bool.false := by
          cases h₂x : id₂ == .var x
          · rfl
          · simp [h₂, h₂x] at hlook₂
        simp [h₁, h₂]
        exact fun e => by rw [e.symm] at hx₂; simp at hx₂
      · have hx₁ : (id₁ == .var x) = Bool.false := by
          cases h₁x : id₁ == .var x
          · rfl
          · simp [h₁, h₁x] at hlook₁
        simp [h₁, h₂]
        exact fun e => by rw [e] at hx₁; simp at hx₁
      · simp [h₁, h₂, hne]
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hlook
    exact hcnt _ v (horig id' v hlook)
  · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    exact hpair _ _ v₁ v₂ (hinj id₁ id₂ v₁ v₂ hne hlook₁ hlook₂)
      (horig id₁ v₁ hlook₁) (horig id₂ v₂ hlook₂) hcon₁
  · rintro ⟨⟨id', v, hlook, hcon⟩, habs₁⟩
    exact hcross ⟨⟨_, v, horig id' v hlook, hcon⟩, habs₁⟩

theorem State.ValidSubstLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.renameVarToUnnamed x u).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨State.containsLoanMut_of_renameVarToUnnamed hu hlm,
      hamo.renameVarToUnnamed hu,
      State.not_containsLoanShr_renameVarToUnnamed hnls,
      State.not_containsBorrowShrRes_renameVarToUnnamed hnbr⟩
  · exact Or.inr ⟨State.containsLoanShr_of_renameVarToUnnamed hu hls,
      State.not_containsLoanMut_renameVarToUnnamed hnlm,
      State.not_containsBorrowMut_renameVarToUnnamed hnbm⟩

theorem RewriteBorrowShr.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .step ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrRes.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | stepShr hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepShr ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)
  | stepRes hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowRes ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepRes ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrList.renameVarToUnnamed {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrList splits (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hstep hrest ih =>
    have hnone₁ : _ = none := (hstep.eq_none_iff (.unnamed u)).mp hnone
    exact .cons (hstep.renameVarToUnnamed x hnone) (ih hnone₁)

theorem Hole.renameVarToUnnamed_ne_step_loanShr {x : Var} {u : Unnamed} {h : Hole}
    (hnot : ∀ h', h ≠ .step h' .loanShr) (h' : Hole) :
    h.renameVarToUnnamed x u ≠ .step h' .loanShr := by
  cases h with
  | id i => cases i <;> simp [renameVarToUnnamed]
  | abs _ _ => simp [renameVarToUnnamed]
  | step h₀ δ =>
    cases δ <;> simp [renameVarToUnnamed]
    exact False.elim (hnot h₀ rfl)

mutual
  /-- Pointwise lookup-driven substitution on `HLLC.Expr` (characterizing `Expr.substMany`). -/
  def _root_.LeanDev.HLLC.Expr.substBy (f : Var → Option HLLC.Val) : HLLC.Expr → HLLC.Expr
    | .val w => .val w
    | .var y => match f y with | some v => .val v | none => .var y
    | .unop op e => .unop op (e.substBy f)
    | .binop op e₀ e₁ => .binop op (e₀.substBy f) (e₁.substBy f)
    | .pair e₀ e₁ => .pair (e₀.substBy f) (e₁.substBy f)
    | .fst e => .fst (e.substBy f)
    | .snd e => .snd (e.substBy f)
    | .inl e => .inl (e.substBy f)
    | .inr e => .inr (e.substBy f)
    | .matchSum e x₀ e₀ x₁ e₁ =>
        .matchSum (e.substBy f)
          x₀ (e₀.substBy (fun z => if z == x₀ then none else f z))
          x₁ (e₁.substBy (fun z => if z == x₁ then none else f z))
    | .ite ec et ee => .ite (ec.substBy f) (et.substBy f) (ee.substBy f)
    | .letIn y e₁ e₂ =>
        .letIn y (e₁.substBy f) (e₂.substBy (fun z => if z == y then none else f z))
    | .lam y body =>
        .lam y (body.substBy (fun z => if z == y then none else f z))
    | .app ef ea => .app (ef.substBy f) (ea.substBy f)
    | .call fn args => .call fn (HLLC.Expr.substByList f args)
    | .loop e_init x_acc e_body =>
        .loop (e_init.substBy f) x_acc (e_body.substBy (fun z => if z == x_acc then none else f z))
    | .panic => .panic

  def _root_.LeanDev.HLLC.Expr.substByList (f : Var → Option HLLC.Val) : List HLLC.Expr → List HLLC.Expr
    | [] => []
    | e :: es => e.substBy f :: HLLC.Expr.substByList f es
end

mutual
  theorem _root_.LeanDev.HLLC.Expr.substBy_congr {f₁ f₂ : Var → Option HLLC.Val} :
      ∀ (e : HLLC.Expr), (∀ z, e.hasVar z = Bool.true → f₁ z = f₂ z) → e.substBy f₁ = e.substBy f₂
    | .val _, _ | .panic, _ => rfl
    | .var y, h => by rw [HLLC.Expr.substBy, HLLC.Expr.substBy, h y (by simp [HLLC.Expr.hasVar])]
    | .unop op e, h => congrArg _ (e.substBy_congr h)
    | .binop op e₀ e₁, h => by
      simp only [HLLC.Expr.substBy]
      rw [e₀.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz]),
          e₁.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
    | .pair e₀ e₁, h => by
      simp only [HLLC.Expr.substBy]
      rw [e₀.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz]),
          e₁.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
    | .fst e, h => congrArg _ (e.substBy_congr h)
    | .snd e, h => congrArg _ (e.substBy_congr h)
    | .inl e, h => congrArg _ (e.substBy_congr h)
    | .inr e, h => congrArg _ (e.substBy_congr h)
    | .matchSum e x₀ e₀ x₁ e₁, h => by
      simp only [HLLC.Expr.substBy]
      congr 1
      · exact e.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])
      · refine e₀.substBy_congr fun z hz => ?_
        by_cases hx₀ : z == x₀
        · simp [hx₀]
        · have hne : (x₀ != z) = Bool.true := by
            simp [bne_iff_ne]; exact fun he => hx₀ (beq_iff_eq.mpr he.symm)
          simp [hx₀, h z (by simp [HLLC.Expr.hasVar, hne, hz])]
      · refine e₁.substBy_congr fun z hz => ?_
        by_cases hx₁ : z == x₁
        · simp [hx₁]
        · have hne : (x₁ != z) = Bool.true := by
            simp [bne_iff_ne]; exact fun he => hx₁ (beq_iff_eq.mpr he.symm)
          simp [hx₁, h z (by simp [HLLC.Expr.hasVar, hne, hz])]
    | .ite ec et ee, h => by
      simp only [HLLC.Expr.substBy]
      rw [ec.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz]),
          et.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz]),
          ee.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
    | .letIn y e₁ e₂, h => by
      simp only [HLLC.Expr.substBy]
      rw [e₁.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
      refine congrArg _ (e₂.substBy_congr fun z hz => ?_)
      by_cases hy : z == y
      · simp [hy]
      · have hne : (y != z) = Bool.true := by
          simp [bne_iff_ne]; exact fun he => hy (beq_iff_eq.mpr he.symm)
        simp [hy, h z (by simp [HLLC.Expr.hasVar, hne, hz])]
    | .lam y body, h => by
      simp only [HLLC.Expr.substBy]
      refine congrArg (HLLC.Expr.lam y) (body.substBy_congr fun z hz => ?_)
      by_cases hy : z == y
      · simp [hy]
      · have hne : (y != z) = Bool.true := by
          simp [bne_iff_ne]; exact fun he => hy (beq_iff_eq.mpr he.symm)
        simp [hy, h z (by simp [HLLC.Expr.hasVar, hne, hz])]
    | .app ef ea, h => by
      simp only [HLLC.Expr.substBy]
      rw [ef.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz]),
          ea.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
    | .call fn args, h => congrArg (HLLC.Expr.call fn) (HLLC.Expr.substByList_congr args h)
    | .loop ei xa eb, h => by
      simp only [HLLC.Expr.substBy]
      rw [ei.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVar, hz])]
      refine congrArg _ (eb.substBy_congr fun z hz => ?_)
      by_cases hx : z == xa
      · simp [hx]
      · have hne : (xa != z) = Bool.true := by
          simp [bne_iff_ne]; exact fun he => hx (beq_iff_eq.mpr he.symm)
        simp [hx, h z (by simp [HLLC.Expr.hasVar, hne, hz])]

  theorem _root_.LeanDev.HLLC.Expr.substByList_congr {f₁ f₂ : Var → Option HLLC.Val} :
      ∀ (es : List HLLC.Expr),
        (∀ z, HLLC.Expr.hasVarList z es = Bool.true → f₁ z = f₂ z) →
        HLLC.Expr.substByList f₁ es = HLLC.Expr.substByList f₂ es
    | [], _ => rfl
    | e :: es, h => by
      simp only [HLLC.Expr.substByList]
      rw [e.substBy_congr fun z hz => h z (by simp [HLLC.Expr.hasVarList, hz]),
          HLLC.Expr.substByList_congr es fun z hz => h z (by simp [HLLC.Expr.hasVarList, hz])]
end

private def extendSubstFn (f : Var → Option HLLC.Val) (x : Var) (v : HLLC.Val) (z : Var) :
    Option HLLC.Val :=
  match f z with
  | some w => some w
  | none => if z = x then some v else none

private theorem shadow_extendSubstFn (f : Var → Option HLLC.Val) (x y : Var) (v : HLLC.Val) :
    (if y == x then fun z => if z == y then none else f z
     else extendSubstFn (fun z => if z == y then none else f z) x v) =
    (fun z => if z == y then none else extendSubstFn f x v z) := by
  funext z
  by_cases hyx : y == x <;> by_cases hzy : z == y
  · simp [hyx, hzy]
  · have hzx : z ≠ x := fun h => hzy (by rw [h, eq_of_beq hyx]; simp)
    simp [hyx, hzy, extendSubstFn, hzx]; cases f z <;> rfl
  · simp [hyx, hzy, extendSubstFn, show z ≠ x from fun h => hyx (by rw [← h, eq_of_beq hzy]; simp)]
  · simp [hyx, hzy, extendSubstFn]

mutual
  private theorem _root_.LeanDev.HLLC.Expr.subst_substBy (f : Var → Option HLLC.Val) (x : Var) (v : HLLC.Val) :
      ∀ (e : HLLC.Expr), (e.substBy f).subst x v = e.substBy (extendSubstFn f x v)
    | .val _ | .panic => rfl
    | .var y => by
      simp only [HLLC.Expr.substBy, extendSubstFn]
      cases f y with
      | some w => rfl
      | none => by_cases h : y = x <;> simp [h, HLLC.Expr.subst]
    | .unop op e => congrArg _ (e.subst_substBy f x v)
    | .binop op e₀ e₁ => by simp [HLLC.Expr.substBy, HLLC.Expr.subst, e₀.subst_substBy, e₁.subst_substBy]
    | .pair e₀ e₁ => by simp [HLLC.Expr.substBy, HLLC.Expr.subst, e₀.subst_substBy, e₁.subst_substBy]
    | .fst e => congrArg _ (e.subst_substBy f x v)
    | .snd e => congrArg _ (e.subst_substBy f x v)
    | .inl e => congrArg _ (e.subst_substBy f x v)
    | .inr e => congrArg _ (e.subst_substBy f x v)
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp only [HLLC.Expr.substBy, HLLC.Expr.subst, e.subst_substBy f x v,
        e₀.subst_substBy _ x v, e₁.subst_substBy _ x v,
        ← shadow_extendSubstFn f x x₀ v, ← shadow_extendSubstFn f x x₁ v]
      by_cases h₀ : x₀ == x <;> by_cases h₁ : x₁ == x <;> simp [h₀, h₁]
    | .ite ec et ee => by
      simp [HLLC.Expr.substBy, HLLC.Expr.subst, ec.subst_substBy, et.subst_substBy, ee.subst_substBy]
    | .letIn y e₁ e₂ => by
      simp only [HLLC.Expr.substBy, HLLC.Expr.subst, e₁.subst_substBy f x v,
        e₂.subst_substBy _ x v, ← shadow_extendSubstFn f x y v]
      by_cases hy : y == x <;> simp [hy]
    | .lam y body => by
      simp only [HLLC.Expr.substBy, HLLC.Expr.subst, body.subst_substBy _ x v,
        ← shadow_extendSubstFn f x y v]
      by_cases hy : y == x <;> simp [hy]
    | .app ef ea => by simp [HLLC.Expr.substBy, HLLC.Expr.subst, ef.subst_substBy, ea.subst_substBy]
    | .call fn args => congrArg (HLLC.Expr.call fn) (HLLC.Expr.subst_substByList f x v args)
    | .loop ei xa eb => by
      simp only [HLLC.Expr.substBy, HLLC.Expr.subst, ei.subst_substBy f x v,
        eb.subst_substBy _ x v, ← shadow_extendSubstFn f x xa v]
      by_cases hx : xa == x <;> simp [hx]

  private theorem _root_.LeanDev.HLLC.Expr.subst_substByList (f : Var → Option HLLC.Val) (x : Var) (v : HLLC.Val) :
      ∀ (es : List HLLC.Expr),
        HLLC.Expr.substList x v (HLLC.Expr.substByList f es) = HLLC.Expr.substByList (extendSubstFn f x v) es
    | [] => rfl
    | e :: es => by simp [HLLC.Expr.substByList, HLLC.Expr.substList, e.subst_substBy, HLLC.Expr.subst_substByList]
end

private theorem _root_.LeanDev.HLLC.Expr.foldl_subst_substBy (f : Var → Option HLLC.Val) :
    ∀ (ρ : HLLCEnv) (e : HLLC.Expr),
      ρ.foldl (fun acc (kv : Var × HLLC.Val) => acc.subst kv.1 kv.2) (e.substBy f) =
        e.substBy (fun z => (f z).or (ρ.lookup? z))
  | [], e => e.substBy_congr fun z _ => by cases f z <;> rfl
  | (k, v) :: rest, e => by
    simp only [List.foldl_cons, e.subst_substBy f k v, HLLC.Expr.foldl_subst_substBy _ rest]
    refine e.substBy_congr fun z _ => ?_
    unfold extendSubstFn
    cases f z with
    | some w => rfl
    | none =>
      by_cases hk : k = z
      · subst hk; simp [HLLCEnv.lookup?]
      · have hzk : z ≠ k := Ne.symm hk
        simp [hzk, HLLCEnv.lookup?, hk]

private theorem shadow_none {f : Var → Option HLLC.Val} (hf : ∀ z, f z = none) (y z : Var) :
    (if z == y then none else f z) = none := by
  by_cases h : z == y <;> simp [h, hf z]

mutual
  private theorem _root_.LeanDev.HLLC.Expr.substBy_none {f : Var → Option HLLC.Val} (hf : ∀ z, f z = none) :
      ∀ (e : HLLC.Expr), e.substBy f = e
    | .val _ | .panic => rfl
    | .var y => by simp [HLLC.Expr.substBy, hf y]
    | .unop op e => congrArg _ (e.substBy_none hf)
    | .binop op e₀ e₁ => by simp [HLLC.Expr.substBy, e₀.substBy_none hf, e₁.substBy_none hf]
    | .pair e₀ e₁ => by simp [HLLC.Expr.substBy, e₀.substBy_none hf, e₁.substBy_none hf]
    | .fst e => congrArg _ (e.substBy_none hf)
    | .snd e => congrArg _ (e.substBy_none hf)
    | .inl e => congrArg _ (e.substBy_none hf)
    | .inr e => congrArg _ (e.substBy_none hf)
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp only [HLLC.Expr.substBy, e.substBy_none hf,
        e₀.substBy_none (shadow_none hf x₀), e₁.substBy_none (shadow_none hf x₁)]
    | .ite ec et ee => by simp [HLLC.Expr.substBy, ec.substBy_none hf, et.substBy_none hf, ee.substBy_none hf]
    | .letIn y e₁ e₂ => by
      simp only [HLLC.Expr.substBy, e₁.substBy_none hf, e₂.substBy_none (shadow_none hf y)]
    | .lam y body => by
      simp only [HLLC.Expr.substBy, body.substBy_none (shadow_none hf y)]
    | .app ef ea => by simp [HLLC.Expr.substBy, ef.substBy_none hf, ea.substBy_none hf]
    | .call fn args => congrArg _ (HLLC.Expr.substByList_none hf args)
    | .loop ei xa eb => by
      simp only [HLLC.Expr.substBy, ei.substBy_none hf, eb.substBy_none (shadow_none hf xa)]

  private theorem _root_.LeanDev.HLLC.Expr.substByList_none {f : Var → Option HLLC.Val} (hf : ∀ z, f z = none) :
      ∀ (es : List HLLC.Expr), HLLC.Expr.substByList f es = es
    | [] => rfl
    | e :: es => by simp [HLLC.Expr.substByList, e.substBy_none hf, HLLC.Expr.substByList_none hf es]
end

theorem _root_.LeanDev.HLLC.Expr.substMany_eq_substBy (e : HLLC.Expr) (ρ : HLLCEnv) :
    e.substMany ρ = e.substBy ρ.lookup? := by
  unfold HLLC.Expr.substMany
  have h := HLLC.Expr.foldl_subst_substBy (fun _ => none) ρ e
  rwa [e.substBy_none (fun _ => rfl)] at h

theorem _root_.LeanDev.HLLC.Expr.substMany_congr {e : HLLC.Expr} {ρ₁ ρ₂ : HLLCEnv}
    (h : ∀ z, e.hasVar z = Bool.true → ρ₁.lookup? z = ρ₂.lookup? z) :
    e.substMany ρ₁ = e.substMany ρ₂ := by
  rw [e.substMany_eq_substBy, e.substMany_eq_substBy]
  exact e.substBy_congr h

/-- Rename all variable keys in `ρ` via `f`. -/
def HLLCEnv.mapKeys (f : Var → Var) (ρ : HLLCEnv) : HLLCEnv :=
  ρ.map fun kv => (f kv.1, kv.2)

theorem HLLCEnv.lookup?_mapKeys_apply {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (z : Var) :
    (ρ.mapKeys f).lookup? (f z) = ρ.lookup? z := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold mapKeys at ih ⊢
    simp only [List.map_cons, HLLCEnv.lookup?, hf.eq_iff, ih]

theorem HLLCEnv.lookup?_mapKeys_of_fix {f : Var → Var} (hf : Function.Injective f)
    {z : Var} (hz : f z = z) (ρ : HLLCEnv) :
    (ρ.mapKeys f).lookup? z = ρ.lookup? z := by
  simpa [hz] using HLLCEnv.lookup?_mapKeys_apply hf ρ z

theorem HLLCEnv.erase_mapKeys {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (z : Var) :
    (ρ.erase z).mapKeys f = (ρ.mapKeys f).erase (f z) := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold mapKeys at ih ⊢
    simp only [HLLCEnv.erase, List.map_cons, hf.eq_iff]
    by_cases hk : k = z <;> simp [hk, ih]

theorem HLLCEnv.set_mapKeys {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (z : Var) (v : HLLC.Val) :
    (ρ.set z v).mapKeys f = (ρ.mapKeys f).set (f z) v := by
  have he := HLLCEnv.erase_mapKeys hf ρ z
  unfold mapKeys at he ⊢
  simp [HLLCEnv.set, he]

theorem HLLCEnv.setOpt_mapKeys {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (z : Var) (hv? : Option HLLC.Val) :
    (ρ.setOpt z hv?).mapKeys f = (ρ.mapKeys f).setOpt (f z) hv? := by
  cases hv? with
  | none => rfl
  | some v => exact HLLCEnv.set_mapKeys hf ρ z v

theorem HLLCEnv.mapKeys_eq_self {f : Var → Var} {ρ : HLLCEnv}
    (hfix : ∀ kv ∈ ρ, f kv.1 = kv.1) : ρ.mapKeys f = ρ := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    have hrest := ih fun p hp => hfix p (.tail _ hp)
    unfold mapKeys at hrest ⊢
    simp [hfix (k, v) (.head _), hrest]

theorem HLLCEnv.ne_of_lookup?_eq_none {ρ : HLLCEnv} {z : Var}
    (hnone : ρ.lookup? z = none) : ∀ kv ∈ ρ, kv.1 ≠ z := by
  induction ρ with
  | nil => intro _ hm; cases hm
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [HLLCEnv.lookup?] at hnone
    by_cases hk : k = z
    · simp [hk] at hnone
    · simp only [hk, ↓reduceIte] at hnone
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hk
      · exact ih hnone p hp'

/-- Involution swapping `progVar x` and `anonVar u` in HLLC variable names. -/
def swapVarToUnnamed (x : Var) (u : Unnamed) (z : Var) : Var :=
  if z == progVar x then anonVar u else if z == anonVar u then progVar x else z

theorem swapVarToUnnamed_invol (x : Var) (u : Unnamed) (z : Var) :
    swapVarToUnnamed x u (swapVarToUnnamed x u z) = z := by
  unfold swapVarToUnnamed
  have hne : (anonVar u == progVar x) = Bool.false := beq_false_of_ne (progVar_ne_anonVar x u).symm
  by_cases h₁ : z == progVar x
  · rw [eq_of_beq h₁]; simp [hne]
  · by_cases h₂ : z == anonVar u
    · rw [eq_of_beq h₂]; simp [hne]
    · simp [h₁, h₂]

theorem swapVarToUnnamed_inj (x : Var) (u : Unnamed) :
    Function.Injective (swapVarToUnnamed x u) :=
  Function.LeftInverse.injective (swapVarToUnnamed_invol x u)

@[simp] theorem swapVarToUnnamed_progVar_self (x : Var) (u : Unnamed) :
    swapVarToUnnamed x u (progVar x) = anonVar u := by simp [swapVarToUnnamed]

@[simp] theorem swapVarToUnnamed_anonVar_self (x : Var) (u : Unnamed) :
    swapVarToUnnamed x u (anonVar u) = progVar x := by
  simp [swapVarToUnnamed, beq_false_of_ne (progVar_ne_anonVar x u).symm]

@[simp] theorem swapVarToUnnamed_symVar (x : Var) (u : Unnamed) (σ : SymId) :
    swapVarToUnnamed x u (symVar σ) = symVar σ := by
  simp [swapVarToUnnamed, beq_false_of_ne (progVar_ne_symVar x σ).symm,
    beq_false_of_ne (anonVar_ne_symVar u σ).symm]

@[simp] theorem swapVarToUnnamed_backVar (x : Var) (u : Unnamed) (a : AbsId) :
    swapVarToUnnamed x u (backVar a) = backVar a := by
  simp [swapVarToUnnamed, beq_false_of_ne (progVar_ne_backVar x a).symm,
    beq_false_of_ne (anonVar_ne_backVar u a).symm]

@[simp] theorem swapVarToUnnamed_tmpVar (x : Var) (u : Unnamed) (idx : Nat) :
    swapVarToUnnamed x u (tmpVar idx) = tmpVar idx := by
  simp [swapVarToUnnamed, beq_false_of_ne (progVar_ne_tmpVar x idx).symm,
    beq_false_of_ne (anonVar_ne_tmpVar u idx).symm]

theorem swapVarToUnnamed_anonVar_ne (x : Var) {u₀ u : Unnamed} (hne : u₀ ≠ u) :
    swapVarToUnnamed x u (anonVar u₀) = anonVar u₀ := by
  simp [swapVarToUnnamed, beq_false_of_ne (progVar_ne_anonVar x u₀).symm,
    beq_false_of_ne (mt anonVar_inj.mp hne)]

theorem swapVarToUnnamed_identToHLLC (x : Var) {u : Unnamed} {i : Ident} (hne : i ≠ .unnamed u) :
    identToHLLC (i.renameVarToUnnamed x u) = swapVarToUnnamed x u (identToHLLC i) := by
  cases i with
  | var x' =>
    by_cases hx : x' == x
    · rw [eq_of_beq hx]; simp [Ident.renameVarToUnnamed, identToHLLC]
    · have hne_x : progVar x' ≠ progVar x := fun h => hx (beq_iff_eq.mpr (progVar_inj.mp h))
      simp [Ident.renameVarToUnnamed, hx, identToHLLC, swapVarToUnnamed,
        beq_false_of_ne hne_x, beq_false_of_ne (progVar_ne_anonVar x' u)]
  | unnamed u' =>
    have hne_u : u' ≠ u := fun h => hne (congrArg Ident.unnamed h)
    simp [Ident.renameVarToUnnamed, identToHLLC, swapVarToUnnamed_anonVar_ne x hne_u]

/-- Rename `.var x` to `.unnamed u` in both `S.Ω` and `S.ρ`. -/
def EnvState.renameVarToUnnamed (x : Var) (u : Unnamed) (S : EnvState) : EnvState :=
  { Ω := S.Ω.renameVarToUnnamed x u, ρ := S.ρ.mapKeys (swapVarToUnnamed x u) }

theorem AtMostOneOf.renameVarToUnnamed {cnt : Val → Nat} {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) (hamo : AtMostOneOf cnt Ω) :
    AtMostOneOf cnt (Ω.renameVarToUnnamed x u) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have horig : ∀ id' v, (Ω.renameVarToUnnamed x u) id' = some v →
      Ω (if id' == .unnamed u then .var x else id') = some v := by
    intro id' v hlook; rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · rw [eq_of_beq h₁, hu] at hlook; cases hlook
      · simp [h₁, hlook]
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · simp [h₁] at hlook; subst hlook; simp [h₁, hx]
      · by_cases h₂ : id' == .var x <;> simp [h₁, h₂] at hlook; simp [h₁, hlook]
  have hinj : ∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ →
      (Ω.renameVarToUnnamed x u) id₁ = some v₁ → (Ω.renameVarToUnnamed x u) id₂ = some v₂ →
      (if id₁ == .unnamed u then Ident.var x else id₁) ≠
      (if id₂ == .unnamed u then Ident.var x else id₂) := by
    intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂; rw [State.renameVarToUnnamed_apply] at hlook₁ hlook₂
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook₁ hlook₂
      have h₁ : (id₁ == .unnamed u) = Bool.false := beq_false_of_ne fun e => by rw [e, hu] at hlook₁; cases hlook₁
      have h₂ : (id₂ == .unnamed u) = Bool.false := beq_false_of_ne fun e => by rw [e, hu] at hlook₂; cases hlook₂
      simp [h₁, h₂, hne]
    | some v_x =>
      rw [hx] at hlook₁ hlook₂
      by_cases h₁ : id₁ == .unnamed u <;> by_cases h₂ : id₂ == .unnamed u
      · exact False.elim (hne ((eq_of_beq h₁).trans (eq_of_beq h₂).symm))
      · have hx₂ : (id₂ == .var x) = Bool.false := by cases h₂x : id₂ == .var x <;> simp_all
        simp [h₁, h₂]; exact fun e => by rw [e.symm] at hx₂; simp at hx₂
      · have hx₁ : (id₁ == .var x) = Bool.false := by cases h₁x : id₁ == .var x <;> simp_all
        simp [h₁, h₂]; exact fun e => by rw [e] at hx₁; simp at hx₁
      · simp [h₁, h₂, hne]
  exact ⟨fun id' v hl => hcnt _ v (horig id' v hl),
    fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp => hpair _ _ v₁ v₂ (hinj id₁ id₂ v₁ v₂ hne h₁ h₂) (horig id₁ v₁ h₁) (horig id₂ v₂ h₂) hp,
    habs,
    fun ⟨⟨id', v, hl, hp⟩, ha⟩ => hcross ⟨⟨_, v, horig id' v hl, hp⟩, ha⟩⟩

theorem State.findSharedLoanVal?_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hu : Ω (.unnamed u) = none) :
    (Ω.renameVarToUnnamed x u).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo' := hamo.renameVarToUnnamed (x := x) hu
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  refine ⟨?_, ?_⟩
  · rintro (⟨id', z, hlook, hf⟩ | hA)
    · rw [State.renameVarToUnnamed_apply] at hlook
      cases hx : Ω (.var x) with
      | none => rw [hx] at hlook; exact .inl ⟨id', z, hlook, hf⟩
      | some v_x =>
        rw [hx] at hlook
        by_cases h₁ : id' == .unnamed u
        · simp [h₁] at hlook; subst hlook; exact .inl ⟨.var x, v_x, hx, hf⟩
        · by_cases h₂ : id' == .var x <;> simp [h₁, h₂] at hlook
          exact .inl ⟨id', z, hlook, hf⟩
    · exact .inr hA
  · rintro (⟨id', z, hlook, hf⟩ | hA)
    · have hne : id' ≠ .unnamed u := fun he => by rw [he, hu] at hlook; cases hlook
      exact .inl ⟨id'.renameVarToUnnamed x u, z,
        (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hf⟩
    · exact .inr hA

theorem EvalVal.renameVarToUnnamed {Ω : State} {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    {x : Var} {u : Unnamed} (huniq : Ω.UniqueLoanShr) (hu : Ω (.unnamed u) = none)
    (heval : EvalVal Ω ρ v hv?) :
    EvalVal (Ω.renameVarToUnnamed x u) (ρ.mapKeys (swapVarToUnnamed x u)) v hv? :=
  (heval.congr_findSharedLoanVal?_eq fun ℓ =>
    State.findSharedLoanVal?_renameVarToUnnamed (huniq ℓ) hu).congr_sym_lookup fun σ =>
    HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) ρ

theorem EvalValWithPrev.renameVarToUnnamed {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} {x : Var} {u : Unnamed}
    (huniq : Ω.UniqueLoanShr) (hu : Ω (.unnamed u) = none)
    (heval : EvalValWithPrev Ω ρ v prev? hv?) :
    EvalValWithPrev (Ω.renameVarToUnnamed x u) (ρ.mapKeys (swapVarToUnnamed x u)) v prev? hv? :=
  (heval.congr_findSharedLoanVal?_eq fun ℓ =>
    State.findSharedLoanVal?_renameVarToUnnamed (huniq ℓ) hu).congr_sym_lookup fun σ =>
    HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) ρ

theorem EvalValDefault.renameVarToUnnamed {Ω : State} {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    {x : Var} {u : Unnamed} (huniq : Ω.UniqueLoanShr) (hu : Ω (.unnamed u) = none)
    (heval : EvalValDefault Ω ρ v hv?) :
    EvalValDefault (Ω.renameVarToUnnamed x u) (ρ.mapKeys (swapVarToUnnamed x u)) v hv? := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ =>
    rw [← HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) ρ]
    exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ ((State.findSharedLoanVal?_renameVarToUnnamed (huniq _) hu).trans hf) ih
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ ((State.findSharedLoanVal?_renameVarToUnnamed (huniq _) hu).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem evalHolePrev?_renameVarToUnnamed (ρ : HLLCEnv) (x : Var) {u : Unnamed} :
    ∀ {h : Hole}, h.root ≠ .id (.unnamed u) →
      evalHolePrev? (ρ.mapKeys (swapVarToUnnamed x u)) (h.renameVarToUnnamed x u) = evalHolePrev? ρ h
  | .id i, hroot => by
    have hne : i ≠ .unnamed u := fun he => hroot (by simp [Hole.root, he])
    simp [Hole.renameVarToUnnamed, evalHolePrev?, swapVarToUnnamed_identToHLLC x hne,
      HLLCEnv.lookup?_mapKeys_apply (swapVarToUnnamed_inj x u)]
  | .abs _ _, _ => rfl
  | .step h' δ, hroot => by
    have ih := evalHolePrev?_renameVarToUnnamed ρ x (h := h') (by simpa [Hole.root] using hroot)
    cases δ <;> simp [Hole.renameVarToUnnamed, evalHolePrev?, ih]

private theorem holeToExprHLLC_isSome_renameVarToUnnamed (x : Var) (u : Unnamed) :
    ∀ (h : Hole), (holeToExprHLLC (h.renameVarToUnnamed x u)).isSome = (holeToExprHLLC h).isSome
  | .id _ => rfl
  | .abs _ _ => rfl
  | .step h' δ => by
    have ih := holeToExprHLLC_isSome_renameVarToUnnamed x u h'
    cases δ <;> simp [Hole.renameVarToUnnamed, holeToExprHLLC, Option.isSome_map, ih]

private theorem holeToExprStateHLLC_isSome_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    {h : Hole} (hu : Ω (.unnamed u) = none) (hroot : h.root ≠ .id (.unnamed u)) :
    (holeToExprStateHLLC (Ω.renameVarToUnnamed x u) (h.renameVarToUnnamed x u)).isSome =
      (holeToExprStateHLLC Ω h).isSome := by
  unfold holeToExprStateHLLC
  rw [State.lookup_renameVarToUnnamed hu hroot]
  have hs := holeToExprHLLC_isSome_renameVarToUnnamed x u h
  cases (Ω.lookup h).map Val.stripLoans with
  | none => rfl
  | some w =>
    cases w with
    | sym _ _ | bot _ | loanMut _ _ => rfl
    | borrowMut _ z => cases z <;> first | rfl | exact hs
    | _ => exact hs

theorem EvalHoleOrVal.renameVarToUnnamed {Ω : State} {ρ : HLLCEnv} {h : Hole} {v : Val}
    {hv? : Option HLLC.Val} {x : Var} {u : Unnamed}
    (huniq : Ω.UniqueLoanShr) (hu : Ω (.unnamed u) = none) (hroot : h.root ≠ .id (.unnamed u))
    (heval : EvalHoleOrVal Ω ρ h v hv?) :
    EvalHoleOrVal (Ω.renameVarToUnnamed x u) (ρ.mapKeys (swapVarToUnnamed x u))
      (h.renameVarToUnnamed x u) v hv? := by
  have his := holeToExprStateHLLC_isSome_renameVarToUnnamed (x := x) hu hroot
  cases heval with
  | someHole hsome hev =>
    rw [hsome, Option.isSome_some] at his
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp his
    refine .someHole he' ?_
    rw [evalHolePrev?_renameVarToUnnamed ρ x hroot]
    exact hev.renameVarToUnnamed huniq hu
  | noneHole hnone hev =>
    rw [hnone, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at his
    exact .noneHole his (hev.renameVarToUnnamed huniq hu)

private theorem Hole.rootIdent?_renameVarToUnnamed (x : Var) (u : Unnamed) :
    ∀ (h : Hole), (h.renameVarToUnnamed x u).rootIdent? = (h.rootIdent?).map (Ident.renameVarToUnnamed x u)
  | .id _ => rfl
  | .abs _ _ => rfl
  | .step h' _ => Hole.rootIdent?_renameVarToUnnamed x u h'

private theorem Hole.ne_unnamed_of_root_ne {u : Unnamed} {h : Hole} {id₀ : Ident}
    (hr : h.root ≠ .id (.unnamed u)) (hi : h.rootIdent? = some id₀) : id₀ ≠ .unnamed u := by
  induction h with
  | id i => cases hi; exact fun he => hr (by simp [Hole.root, he])
  | abs _ _ => cases hi
  | step h' _ ih => exact ih (by simpa [Hole.root] using hr) hi

theorem RefreshIdentEnv.renameVarToUnnamed {Ω_upd : State} {id : Ident} {ρ ρ' : HLLCEnv}
    {x : Var} {u : Unnamed}
    (huniq : Ω_upd.UniqueLoanShr) (hu : Ω_upd (.unnamed u) = none) (hne : id ≠ .unnamed u)
    (href : RefreshIdentEnv Ω_upd id ρ ρ') :
    RefreshIdentEnv (Ω_upd.renameVarToUnnamed x u) (id.renameVarToUnnamed x u)
      (ρ.mapKeys (swapVarToUnnamed x u)) (ρ'.mapKeys (swapVarToUnnamed x u)) := by
  have happly := State.renameVarToUnnamed_apply_of_ne_unnamed (x := x) hu hne
  cases href with
  | @active w hv? hlook hnotBot heval =>
    rw [HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), ← swapVarToUnnamed_identToHLLC x hne]
    refine .active (happly.trans hlook) hnotBot ?_
    rw [swapVarToUnnamed_identToHLLC x hne, HLLCEnv.lookup?_mapKeys_apply (swapVarToUnnamed_inj x u)]
    exact heval.renameVarToUnnamed huniq hu
  | inactive hinact =>
    refine .inactive ?_
    rcases hinact with hnone | ⟨w, hlook, hbot⟩
    · exact .inl (happly.trans hnone)
    · exact .inr ⟨w, happly.trans hlook, hbot⟩

theorem RefreshHoleRootEnv.renameVarToUnnamed {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    {x : Var} {u : Unnamed}
    (huniq : Ω_upd.UniqueLoanShr) (hu : Ω_upd (.unnamed u) = none) (hroot : h.root ≠ .id (.unnamed u))
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') :
    RefreshHoleRootEnv (Ω_upd.renameVarToUnnamed x u) (h.renameVarToUnnamed x u)
      (ρ.mapKeys (swapVarToUnnamed x u)) (ρ'.mapKeys (swapVarToUnnamed x u)) := by
  cases href with
  | someRoot hr href_id =>
    exact .someRoot (by simp [Hole.rootIdent?_renameVarToUnnamed, hr])
      (href_id.renameVarToUnnamed huniq hu (Hole.ne_unnamed_of_root_ne hroot hr))
  | noneRoot hr =>
    exact .noneRoot (by simp [Hole.rootIdent?_renameVarToUnnamed, hr])

private theorem initFreshMutLoanRootEnv_renameVarToUnnamed {h : Hole} (v : Val) (τ : Ty)
    (ρ : HLLCEnv) (x : Var) {u : Unnamed} (hroot : h.root ≠ .id (.unnamed u)) :
    (initFreshMutLoanRootEnv h v τ ρ).mapKeys (swapVarToUnnamed x u) =
      initFreshMutLoanRootEnv (h.renameVarToUnnamed x u) v τ (ρ.mapKeys (swapVarToUnnamed x u)) := by
  cases h with
  | id i =>
    have hne : i ≠ .unnamed u := fun he => hroot (by simp [Hole.root, he])
    simp only [initFreshMutLoanRootEnv, Hole.renameVarToUnnamed]
    cases v.isBot <;> simp [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u),
      swapVarToUnnamed_identToHLLC x hne]
  | abs _ _ | step _ _ => rfl

theorem bindValSymsEnv_mapKeys {f : Var → Var} (hf : Function.Injective f)
    (hsym : ∀ σ, f (symVar σ) = symVar σ) :
    ∀ (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv),
      (bindValSymsEnv v hv ρ).mapKeys f = bindValSymsEnv v hv (ρ.mapKeys f)
  | .sym σ _, hv, ρ => by simp [bindValSymsEnv, HLLCEnv.set_mapKeys hf, hsym σ]
  | .pair v₀ v₁, .pair hv₀ hv₁, ρ => by
    simp [bindValSymsEnv, bindValSymsEnv_mapKeys hf hsym v₀, bindValSymsEnv_mapKeys hf hsym v₁]
  | .pair v₀ v₁, .lit _, ρ | .pair v₀ v₁, .inl _, ρ
  | .pair v₀ v₁, .inr _, ρ | .pair v₀ v₁, .lam _ _, ρ => by
    simp [bindValSymsEnv, bindValSymsEnv_mapKeys hf hsym v₀, bindValSymsEnv_mapKeys hf hsym v₁]
  | .left v _, .inl hv, ρ => bindValSymsEnv_mapKeys hf hsym v hv ρ
  | .left v _, .lit _, ρ | .left v _, .pair _ _, ρ
  | .left v _, .inr _, ρ | .left v _, .lam _ _, ρ => bindValSymsEnv_mapKeys hf hsym v _ ρ
  | .right v _, .inr hv, ρ => bindValSymsEnv_mapKeys hf hsym v hv ρ
  | .right v _, .lit _, ρ | .right v _, .pair _ _, ρ
  | .right v _, .inl _, ρ | .right v _, .lam _ _, ρ => bindValSymsEnv_mapKeys hf hsym v _ ρ
  | .borrowMut _ v, hv, ρ | .loanShr _ v, hv, ρ => bindValSymsEnv_mapKeys hf hsym v hv ρ
  | .lit _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .ignored _, _, _ => rfl

theorem bindValSymsOptEnv_mapKeys {f : Var → Var} (hf : Function.Injective f)
    (hsym : ∀ σ, f (symVar σ) = symVar σ) (v : Val) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    (bindValSymsOptEnv v hv? ρ).mapKeys f = bindValSymsOptEnv v hv? (ρ.mapKeys f) :=
  bindValSymsEnv_mapKeys hf hsym v _ ρ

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
    · simp only [hq]
      exact ih fun p hp => hnot p (.tail _ hp)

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
  | [y], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | y :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

private theorem zip_tmpVars_ne {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  have hm := List.of_mem_zip hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm.2
  rw [← hi]
  exact (hz_tmp (f i)).symm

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

private theorem substMany_mapKeys_swapVarToUnnamed {e : HLLC.Expr} {x : Var} {u : Unnamed}
    (hx : e.hasVar (progVar x) = Bool.false) (hu : e.hasVar (anonVar u) = Bool.false)
    (ρ : HLLCEnv) :
    e.substMany (ρ.mapKeys (swapVarToUnnamed x u)) = e.substMany ρ := by
  refine e.substMany_congr fun z hz => ?_
  have hzx : (z == progVar x) = Bool.false :=
    beq_false_of_ne fun he => by rw [he, hx] at hz; cases hz
  have hzu : (z == anonVar u) = Bool.false :=
    beq_false_of_ne fun he => by rw [he, hu] at hz; cases hz
  exact HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u)
    (by simp [swapVarToUnnamed, hzx, hzu]) ρ

private theorem ToAbsSourceExpr.renameVarToUnnamed {Ω : State} {ρ : HLLCEnv} {u₀ u : Unnamed}
    {v : Val} {e_src : HLLC.Expr} (x : Var) (hne : u₀ ≠ u)
    (hsrc : ToAbsSourceExpr Ω ρ u₀ v e_src) :
    ToAbsSourceExpr (Ω.renameVarToUnnamed x u) (ρ.mapKeys (swapVarToUnnamed x u)) u₀ v e_src ∧
    e_src.hasVar (progVar x) = Bool.false ∧ e_src.hasVar (anonVar u) = Bool.false := by
  have hl := HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u)
    (swapVarToUnnamed_anonVar_ne x hne) ρ
  cases hsrc with
  | bound hlook => exact ⟨.bound (hl.trans hlook), rfl, rfl⟩
  | unbound hbot hlook => exact ⟨.unbound hbot (hl.trans hlook), rfl, rfl⟩

private theorem ToAbsEnv.renameVarToUnnamed {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} {x : Var} {u : Unnamed}
    (hx : e_u.hasVar (progVar x) = Bool.false) (hu : e_u.hasVar (anonVar u) = Bool.false)
    (htoAbs : ToAbsEnv e_u v As ρ idx ρ_out) :
    ToAbsEnv e_u v As (ρ.mapKeys (swapVarToUnnamed x u)) idx (ρ_out.mapKeys (swapVarToUnnamed x u)) := by
  induction htoAbs with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain =>
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar]
    exact .plain absId regions hplain
  | sharedBorrow absId regions ℓ τ =>
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar]
    exact .sharedBorrow absId regions ℓ τ
  | mutLoan absId regions ℓ τ =>
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar]
    exact .mutLoan absId regions ℓ τ
  | sharedLoan absId regions ℓ v₀ =>
    unfold applyToAbsSharedLoanEnv
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar,
      ← substMany_mapKeys_swapVarToUnnamed hx hu _]
    exact .sharedLoan absId regions ℓ v₀
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    unfold applyToAbsMutBorrowEnv
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar,
      ← substMany_mapKeys_swapVarToUnnamed hx hu _]
    exact .mutBorrow absId regions hnoBor hinner hnotMem hsize hty
  | @sumLeft e₀ _ _ _ _ _ idx₀ _ ih =>
    exact .sumLeft (ih (projectExpr_hasVar_false (progVar_ne_tmpVar x) hx idx₀).1
      (projectExpr_hasVar_false (anonVar_ne_tmpVar u) hu idx₀).1)
  | @sumRight e₀ _ _ _ _ _ idx₀ _ ih =>
    exact .sumRight (ih (projectExpr_hasVar_false (progVar_ne_tmpVar x) hx idx₀).2.1
      (projectExpr_hasVar_false (anonVar_ne_tmpVar u) hu idx₀).2.1)
  | pair _ _ hdisj ihl ihr =>
    exact .pair (ihl (projectExpr_hasVar_false (progVar_ne_tmpVar x) hx 0).2.2.1
        (projectExpr_hasVar_false (anonVar_ne_tmpVar u) hu 0).2.2.1)
      (ihr (projectExpr_hasVar_false (progVar_ne_tmpVar x) hx 0).2.2.2
        (projectExpr_hasVar_false (anonVar_ne_tmpVar u) hu 0).2.2.2) hdisj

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
  have hin := zip_tmpVars_ne hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
  have hout₁ := zip_tmpVars_ne hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
  have hout₀ := zip_tmpVars_ne hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
  apply letTuple_hasVar_false hz_tmp
  · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
  · apply letTuple_hasVar_false hz_tmp
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
        exact lookupLoanVarExpr_hasVar_false _ hin k
    · apply letTuple_hasVar_false hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k

private theorem MergeAbsEnv.renameVarToUnnamed {A₀ A₁ A : RegionAbs} {ρ ρ_out : HLLCEnv}
    (x : Var) (u : Unnamed) (hmerge : MergeAbsEnv A₀ A₁ A ρ ρ_out) :
    MergeAbsEnv A₀ A₁ A (ρ.mapKeys (swapVarToUnnamed x u)) (ρ_out.mapKeys (swapVarToUnnamed x u)) := by
  cases hmerge with
  | mk hm =>
    unfold applyMergeAbsHLLC
    have hb_x := mergeAbsBody_hasVar_false A₀ A₁ A (progVar_ne_tmpVar x) (progVar_ne_backVar x)
    have hb_u := mergeAbsBody_hasVar_false A₀ A₁ A (anonVar_ne_tmpVar u) (anonVar_ne_backVar u)
    dsimp only at hb_x hb_u ⊢
    rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u),
      HLLCEnv.erase_mapKeys (swapVarToUnnamed_inj x u),
      HLLCEnv.erase_mapKeys (swapVarToUnnamed_inj x u),
      swapVarToUnnamed_backVar, swapVarToUnnamed_backVar, swapVarToUnnamed_backVar,
      ← substMany_mapKeys_swapVarToUnnamed hb_x hb_u _]
    exact .mk hm

private theorem applyAbsPermHLLC_renameVarToUnnamed (A : RegionAbs) (vals' : List Val)
    (ρ : HLLCEnv) (x : Var) (u : Unnamed) :
    (applyAbsPermHLLC A vals' ρ).mapKeys (swapVarToUnnamed x u) =
      applyAbsPermHLLC A vals' (ρ.mapKeys (swapVarToUnnamed x u)) := by
  unfold applyAbsPermHLLC
  dsimp only
  have hb_hasVar : ∀ {z : Var}, (∀ idx, z ≠ tmpVar idx) → (∀ a, z ≠ backVar a) →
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
           (tmpScratch + inVars'.length)) tmpScratch).hasVar z = Bool.false := by
    intro z hz_tmp hz_back; dsimp only
    have hin := zip_tmpVars_ne hz_tmp ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne hz_tmp A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false hz_tmp
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
    · apply letTuple_hasVar_false hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ hin k
      · exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ hout k
  rw [HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_backVar,
    substMany_mapKeys_swapVarToUnnamed
      (hb_hasVar (progVar_ne_tmpVar x) (progVar_ne_backVar x))
      (hb_hasVar (anonVar_ne_tmpVar u) (anonVar_ne_backVar u)) ρ]

/-- Any `StateRelEnv S_a S_b` derivation from a well-formed `S_a` remains valid under
    `EnvState.renameVarToUnnamed x u` for all sufficiently large `u > bound`. -/
theorem StateRelEnv.exists_bound_renameVarToUnnamed {S_a S_b : EnvState}
    (hS_a : S_a.WF) (hrel : StateRelEnv S_a S_b) (x : Var) :
    ∃ bound : Nat, ∀ u : Unnamed, bound < u →
      StateRelEnv (S_a.renameVarToUnnamed x u) (S_b.renameVarToUnnamed x u) := by
  induction hrel with
  | refl S =>
    exact ⟨0, fun u _ => StateRelEnv.refl (S.renameVarToUnnamed x u)⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    refine ⟨Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    refine StateRelEnv.envEquiv
      (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hlook hnb => ?_) (fun idx => ?_)
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ (mt State.FreshSym.renameVarToUnnamed hnot)
      exact ⟨hv, (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) ρ₀).trans h₀,
        (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u σ) ρ₁).trans h₁⟩
    · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
      exact ⟨x₀, b₀, x₁, b₁,
        (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_backVar x u A.absId) ρ₀).trans h₀,
        (HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_backVar x u A.absId) ρ₁).trans h₁, hcl⟩
    · let id_orig := if id' == .unnamed u then Ident.var x else id'
      have horig_eq : Ω id_orig = some w ∧ id_orig ≠ .unnamed u ∧ id_orig.renameVarToUnnamed x u = id' := by
        rw [State.renameVarToUnnamed_apply] at hlook
        cases hx : Ω (.var x) with
        | none =>
          rw [hx] at hlook
          have h₁ : (id' == .unnamed u) = Bool.false := beq_false_of_ne fun e => by rw [e, hnone] at hlook; cases hlook
          have h₂ : id' ≠ .var x := fun e => by rw [e, hx] at hlook; cases hlook
          refine ⟨by simpa [id_orig, h₁] using hlook,
            fun e => by dsimp [id_orig] at e; rw [h₁] at e; exact Bool.noConfusion (h₁.symm.trans (beq_iff_eq.mpr e)), ?_⟩
          cases id' with
          | var x' => simp [id_orig, h₁, Ident.renameVarToUnnamed, beq_false_of_ne (mt (congrArg Ident.var) h₂)]
          | unnamed _ => simp [id_orig, h₁, Ident.renameVarToUnnamed]
        | some v_x =>
          rw [hx] at hlook
          by_cases h₁ : id' == .unnamed u
          · simp only [h₁, ↓reduceIte, Option.some.injEq] at hlook; subst hlook
            exact ⟨by simpa [id_orig, h₁] using hx, by simp [id_orig, h₁],
              by simp [id_orig, Ident.renameVarToUnnamed, eq_of_beq h₁]⟩
          · have h₁f : (id' == .unnamed u) = Bool.false := Bool.eq_false_iff.mpr h₁
            have h₂f : (id' == .var x) = Bool.false := by cases hb : id' == .var x <;> simp_all
            simp only [h₁f, h₂f, Bool.false_eq_true, ↓reduceIte] at hlook
            refine ⟨by simpa [id_orig, h₁f] using hlook,
              fun e => h₁ (beq_iff_eq.mpr (by simpa [id_orig, h₁f] using e)), ?_⟩
            cases id' with
            | var x' =>
              have hx' : (x' == x) = Bool.false := beq_false_of_ne fun e => by rw [e] at h₂f; simp at h₂f
              simp [id_orig, h₁f, Ident.renameVarToUnnamed, hx']
            | unnamed _ => simp [id_orig, h₁f, Ident.renameVarToUnnamed]
      obtain ⟨hv₀, hv₁, h₀, h₁, hagree⟩ := hlive id_orig w horig_eq.1 hnb
      have hid_hllc : identToHLLC id' = swapVarToUnnamed x u (identToHLLC id_orig) := by
        rw [← horig_eq.2.2, swapVarToUnnamed_identToHLLC x horig_eq.2.1]
      exact ⟨hv₀, hv₁,
        by rw [hid_hllc, HLLCEnv.lookup?_mapKeys_apply (swapVarToUnnamed_inj x u)]; exact h₀,
        by rw [hid_hllc, HLLCEnv.lookup?_mapKeys_apply (swapVarToUnnamed_inj x u)]; exact h₁, hagree⟩
    · rw [HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_tmpVar x u idx),
        HLLCEnv.lookup?_mapKeys_of_fix (swapVarToUnnamed_inj x u) (swapVarToUnnamed_tmpVar x u idx), htmp idx]
  | trans h₀₁ _ ih₁ ih₂ =>
    obtain ⟨b₁, h₁⟩ := ih₁ hS_a
    obtain ⟨b₂, h₂⟩ := ih₂ (h₀₁.preserves_wf hS_a)
    exact ⟨max b₁ b₂, fun u hu => (h₁ u (Nat.max_lt.mp hu).1).trans (h₂ u (Nat.max_lt.mp hu).2)⟩
  | @toSymbolic S_l Ω_r h v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hstep_eq : (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (Ω_r.renameVarToUnnamed x u)
          ((S_l.renameVarToUnnamed x u).ρ.set (symVar σ) hv) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u)]
    rw [hstep_eq]
    exact StateRelEnv.toSymbolic hlook' hplain hfresh.renameVarToUnnamed hupd'
      (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone) hsize hty
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq)
  | @moveValue S_l Ω₁ h v u₀ τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none :=
      (State.renameVarToUnnamed_apply_unnamed_ne x hne).trans hfresh
    have huniq_out : (Ω₁.set (.unnamed u₀) v).UniqueLoanShr :=
      ((StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_a).uniqueLoanShr
    have hnone_out : (Ω₁.set (.unnamed u₀) v) (.unnamed u) = none := by
      rw [State.set_ne _ _ (fun hh => hne (Ident.unnamed.inj hh).symm), (State.update_eq_none_iff hlook hupd (.unnamed u)).mpr hnone]
    have href' := href.renameVarToUnnamed (x := x) huniq_out hnone_out hroot
    rw [State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) v,
      HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne] at href'
    dsimp only [Ident.renameVarToUnnamed] at href'
    have hstep_eq : (S_l.stepTo (Ω₁.set (.unnamed u₀) v) ρ').renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) v) (ρ'.mapKeys (swapVarToUnnamed x u)) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) v, Ident.renameVarToUnnamed]
    rw [hstep_eq]
    exact StateRelEnv.moveValue hlook' hnoOuter (by simp [hnotInBor]) (by simp [hnotInAbs]) hupd' hfresh'
      (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot) href' hsize hnotBot hty
  | @toAbs S_l u₀ v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hlook' : (S_l.renameVarToUnnamed x u) (.unnamed u₀) = some v := by
      change (S_l.Ω.renameVarToUnnamed x u) _ = _; rw [State.renameVarToUnnamed_apply_unnamed_ne x hne]; exact hlook
    obtain ⟨hsrc', hx_e, hu_e⟩ := hsrc.renameVarToUnnamed x hne
    have htoAbs' := htoAbs.renameVarToUnnamed hx_e hu_e
    rw [HLLCEnv.erase_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne] at htoAbs'
    have hstep_eq : (S_l.stepTo ((S_l.Ω.erase (.unnamed u₀)).pushAbsList As) ρ_out).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((((S_l.renameVarToUnnamed x u).Ω).erase (.unnamed u₀)).pushAbsList As)
          (ρ_out.mapKeys (swapVarToUnnamed x u)) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_pushAbsList, State.renameVarToUnnamed_erase_unnamed_ne x hne]
    rw [hstep_eq]
    exact StateRelEnv.toAbs hlook' hsrc' htoAbs' hnodup (fun A hA => (hfresh A hA).renameVarToUnnamed)
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine ⟨0, fun u _ => ?_⟩
    have hstep_eq : (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (((((S_l.renameVarToUnnamed x u).Ω).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
          (ρ_out.mapKeys (swapVarToUnnamed x u)) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_pushAbs, State.renameVarToUnnamed_removeAbs]
    rw [hstep_eq]
    refine StateRelEnv.mergeAbs (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA₀)
      (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA₁) hne (hmerge.renameVarToUnnamed x u) huniq₀ huniq₁ ?_ ?_ ?_
    · change (((S_l.Ω.renameVarToUnnamed x u).removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]; exact hfreshAbs.renameVarToUnnamed
    · intro ℓ h₁ h₂
      change ¬ (((S_l.Ω.renameVarToUnnamed x u).removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      exact State.not_containsLoanShr_renameVarToUnnamed (hnoDupShr ℓ h₁ h₂)
    · intro ℓ h₁ h₂
      change (((S_l.Ω.renameVarToUnnamed x u).removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ _
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂; exact ⟨hf.renameVarToUnnamed, hc⟩
  | @clearAbs S_l A hA hempty huniq =>
    refine ⟨0, fun u _ => ?_⟩
    have hstep_eq : (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId))).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (((S_l.renameVarToUnnamed x u).Ω).removeAbs A.absId)
          (((S_l.renameVarToUnnamed x u).ρ).erase (backVar A.absId)) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_removeAbs,
        HLLCEnv.erase_mapKeys (swapVarToUnnamed_inj x u)]
    rw [hstep_eq]
    exact StateRelEnv.clearAbs (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hempty huniq
  | @freshMutLoan S_l Ω₁ h v ℓ τ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none :=
      (State.renameVarToUnnamed_apply_unnamed_ne x hne).trans hfreshAnon
    have huniq_out : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)).UniqueLoanShr :=
      ((StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_a).uniqueLoanShr
    have hnone_out : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)) (.unnamed u) = none := by
      rw [State.set_ne _ _ (fun hh => hne (Ident.unnamed.inj hh).symm), (State.update_eq_none_iff hlook hupd (.unnamed u)).mpr hnone]
    have href' := href.renameVarToUnnamed (x := x) huniq_out hnone_out hroot
    rw [State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) _,
      initFreshMutLoanRootEnv_renameVarToUnnamed v τ _ x hroot,
      HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne] at href'
    dsimp only [Ident.renameVarToUnnamed] at href'
    have hstep_eq : (S_l.stepTo (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)) ρ').renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ v)) (ρ'.mapKeys (swapVarToUnnamed x u)) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) _, Ident.renameVarToUnnamed]
    rw [hstep_eq]
    exact StateRelEnv.freshMutLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh'
      (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot) href' hsize (by simp [hnotInShr]) (by simp [hnotInAbs]) hty
  | @freshSharedLoan S_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRelEnv.freshSharedLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq)
      (Hole.renameVarToUnnamed_ne_step_loanShr hnotStepShr) hcan
  | @reborrowMutBorrow S_l Ω₁ h ℓ₀ ℓ₁ v τ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowMut ℓ₀ v) :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none :=
      (State.renameVarToUnnamed_apply_unnamed_ne x hne).trans hfreshAnon
    have hstep_eq : (S_l.stepTo (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u₀) hv?)).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (((S_l.renameVarToUnnamed x u).ρ).setOpt (anonVar u₀) hv?) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) _, Ident.renameVarToUnnamed,
        HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne]
    rw [hstep_eq]
    exact StateRelEnv.reborrowMutBorrow hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh'
      (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot) hsize
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq) hty
  | @freshSharedBorrow S_l h ℓ v u₀ τ hv? hlook hfreshAnon heval hty =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hfresh' : (S_l.renameVarToUnnamed x u) (.unnamed u₀) = none :=
      (State.renameVarToUnnamed_apply_unnamed_ne x hne).trans hfreshAnon
    have hstep_eq : (S_l.stepTo (S_l.Ω.set (.unnamed u₀) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u₀) hv?)).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (((S_l.renameVarToUnnamed x u).Ω).set (.unnamed u₀) (.borrowShr ℓ τ))
          (((S_l.renameVarToUnnamed x u).ρ).setOpt (anonVar u₀) hv?) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) _, Ident.renameVarToUnnamed,
        HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne]
    rw [hstep_eq]
    exact StateRelEnv.freshSharedBorrow hlook' hfresh' (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot) hty
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hnone₁ : Ω₁ (.unnamed u) = none := (State.update_eq_none_iff hlook hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none := (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    have hstep_eq : (S_l.stepTo (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((Ω₃.renameVarToUnnamed x u).pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? ((S_l.renameVarToUnnamed x u).ρ)).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_pushAbs,
        HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u),
        bindValSymsOptEnv_mapKeys (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u)]
    rw [hstep_eq]
    refine StateRelEnv.reborrowSharedLoan hlook' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (State.not_containsLoanShr_renameVarToUnnamed hnoLoanShr) (hrew.renameVarToUnnamed x hnone₁)
      (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan S_l.Ω).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed) hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right; intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_of_renameVarToUnnamed hnone₂ hb))).renameVarToUnnamed
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot hupd_c
      change (S_l.Ω.renameVarToUnnamed x u).update _ _ = _ at hupd_c'
      rw [hupd_c_ren] at hupd_c'; injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
        State.not_containsLoanMut_renameVarToUnnamed h₂,
        State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absEndSharedLoan S_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRelEnv.absEndSharedLoan (by simp [hinAbs]) hlook'
      (State.not_containsBorrowShrRes_renameVarToUnnamed hnoBor) hupd' hfreshLoan.renameVarToUnnamed
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq)
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hroot_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hnone
    have hlook_l' : (S_l.renameVarToUnnamed x u).lookup (h_l.renameVarToUnnamed x u) = some (.loanShr ℓ v_l) :=
      (State.lookup_renameVarToUnnamed hnone hroot_l).trans hlook_l
    have hstep_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (((S_l.renameVarToUnnamed x u).Ω).updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf))
          ((S_l.renameVarToUnnamed x u).ρ) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_updateAbsVals]
    rw [hstep_eq]
    exact StateRelEnv.absEndDupSharedBorrow (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hvals ⟨_, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot_loan := State.root_ne_id_of_lookup_of_eq_none hloan hnone
    have hloan' : (S_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) :=
      (State.lookup_renameVarToUnnamed hnone hroot_loan).trans hloan
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd
    have hnone₁ : Ω₁ (.unnamed u) = none := (State.update_eq_none_iff hloan hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none := (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    have hstep_eq : (S_l.stepTo (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo ((Ω_r.renameVarToUnnamed x u).pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? ((S_l.renameVarToUnnamed x u).ρ)).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_pushAbs,
        HLLCEnv.set_mapKeys (swapVarToUnnamed_inj x u),
        bindValSymsOptEnv_mapKeys (swapVarToUnnamed_inj x u) (swapVarToUnnamed_symVar x u)]
    rw [hstep_eq]
    refine StateRelEnv.reborrowSharedBorrow hloan' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (hrew.renameVarToUnnamed x hnone₁) (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone hroot_loan) hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan S_l.Ω).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed) hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd_c
    change (S_l.Ω.renameVarToUnnamed x u).update _ _ = _ at hupd_c'
    rw [hupd_c_ren] at hupd_c'; injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
      State.not_containsLoanMut_renameVarToUnnamed h₂,
      State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    refine ⟨0, fun u _ => ?_⟩
    simp only [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_updateAbsVals]
    exact StateRelEnv.absClearValue (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hplain hvals huniq
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine ⟨0, fun u _ => ?_⟩
    simp only [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_updateAbsVals]
    exact StateRelEnv.absDeconstructPair (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum S_l A w v τ pre suf hA hw hvals hplain huniq =>
    refine ⟨0, fun u _ => ?_⟩
    simp only [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_updateAbsVals]
    exact StateRelEnv.absDeconstructSum (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hw hvals hplain huniq
  | @anonValue S_l u₀ v hv? hfreshAnon hclear heval =>
    refine ⟨max S_l.Ω.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hfresh' : (S_l.renameVarToUnnamed x u) (.unnamed u₀) = none :=
      (State.renameVarToUnnamed_apply_unnamed_ne x hne).trans hfreshAnon
    have hstep_eq : (S_l.stepTo (S_l.Ω.set (.unnamed u₀) v) (S_l.ρ.setOpt (anonVar u₀) hv?)).renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).stepTo (((S_l.renameVarToUnnamed x u).Ω).set (.unnamed u₀) v)
          (((S_l.renameVarToUnnamed x u).ρ).setOpt (anonVar u₀) hv?) := by
      simp [EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_set_of_ne_unnamed (fun hh => hne (Ident.unnamed.inj hh)) v, Ident.renameVarToUnnamed,
        HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_anonVar_ne x hne]
    rw [hstep_eq]
    exact StateRelEnv.anonValue hfresh' hclear (heval.renameVarToUnnamed hS_a.uniqueLoanShr hnone)
  | @absPerm S_l A vals' hA hperm huniq =>
    refine ⟨0, fun u _ => ?_⟩
    have hstep_eq : (S_l.permAbsVals A vals').renameVarToUnnamed x u =
        (S_l.renameVarToUnnamed x u).permAbsVals A vals' := by
      simp [EnvState.permAbsVals, EnvState.renameVarToUnnamed, EnvState.stepTo,
        State.renameVarToUnnamed_updateAbsVals, applyAbsPermHLLC_renameVarToUnnamed]
    rw [hstep_eq]
    exact StateRelEnv.absPerm (by simpa [EnvState.findAbs?, EnvState.renameVarToUnnamed] using hA) hperm huniq
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    simp only [EnvState.renameVarToUnnamed, EnvState.stepTo, State.renameVarToUnnamed_substLoan]
    exact StateRelEnv.substLoan hfresh.renameVarToUnnamed (hvalid.renameVarToUnnamed hnone)
  | @botCongr S_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.bot τ₁) :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRelEnv.botCongr hlook' hupd' hty ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq)
  | @borrowCongr S_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    refine ⟨S_l.Ω.maxUnnamed, fun u hu => ?_⟩
    have hnone := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (S_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v₁ :=
      (State.lookup_renameVarToUnnamed hnone hroot).trans hlook
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRelEnv.borrowCongr hv hlook' hupd' hty ((Hole.uniqueAbsIn_renameVarToUnnamed x u h S_l.Ω).mpr huniq)

private theorem mapKeys_swapVarToUnnamed_eq_self {ρ : HLLCEnv} {x : Var} {u : Unnamed}
    (hx : ρ.lookup? (progVar x) = none) (hu : ρ.lookup? (anonVar u) = none) :
    ρ.mapKeys (swapVarToUnnamed x u) = ρ := by
  refine HLLCEnv.mapKeys_eq_self fun kv hmem => ?_
  have hkx := beq_false_of_ne (HLLCEnv.ne_of_lookup?_eq_none hx kv hmem)
  have hku := beq_false_of_ne (HLLCEnv.ne_of_lookup?_eq_none hu kv hmem)
  simp [swapVarToUnnamed, hkx, hku]

/-- If `StateRelEnv` holds after setting a fresh variable `x` (`S_l (.var x) = none`, `S_r (.var x) = none`,
    `S_l.ρ.lookup? (progVar x) = none`, `S_r.ρ.lookup? (progVar x) = none`), then there exists a fresh
    anonymous variable `u` where `StateRelEnv` holds after setting `.unnamed u` and `anonVar u`. -/
theorem StateRelEnv.exists_unnamed_of_setOpt_var {S_l S_r : EnvState} {x : Var}
    {v_l v_r : Val} {hv_l? hv_r? : Option HLLC.Val}
    (hx_l : S_l (.var x) = none) (hx_r : S_r (.var x) = none)
    (hx_ρ_l : S_l.ρ.lookup? (progVar x) = none) (hx_ρ_r : S_r.ρ.lookup? (progVar x) = none)
    (hS_l : (S_l.stepTo (S_l.Ω.set (.var x) v_l) (S_l.ρ.setOpt (progVar x) hv_l?)).WF)
    (hrel : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) v_l) (S_l.ρ.setOpt (progVar x) hv_l?))
      (S_r.stepTo (S_r.Ω.set (.var x) v_r) (S_r.ρ.setOpt (progVar x) hv_r?))) :
    ∃ u : Unnamed,
      S_l (.unnamed u) = none ∧ S_r (.unnamed u) = none ∧
      S_l.ρ.lookup? (anonVar u) = none ∧ S_r.ρ.lookup? (anonVar u) = none ∧
      StateRelEnv
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v_l) (S_l.ρ.setOpt (anonVar u) hv_l?))
        (S_r.stepTo (S_r.Ω.set (.unnamed u) v_r) (S_r.ρ.setOpt (anonVar u) hv_r?)) := by
  obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed hS_l x
  let u : Unnamed := max bound (max (max S_l.Ω.maxUnnamed S_r.Ω.maxUnnamed) (max S_l.ρ.maxKeyLen S_r.ρ.maxKeyLen)) + 1
  have hu_l : S_l (.unnamed u) = none := S_l.Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hu_r : S_r (.unnamed u) = none := S_r.Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hu_ρ_l : S_l.ρ.lookup? (anonVar u) = none := HLLCEnv.lookup?_anonVar_eq_none_of_maxKeyLen_lt (by omega)
  have hu_ρ_r : S_r.ρ.lookup? (anonVar u) = none := HLLCEnv.lookup?_anonVar_eq_none_of_maxKeyLen_lt (by omega)
  have hrel_u := hbound u (by omega)
  simp only [EnvState.renameVarToUnnamed, EnvState.stepTo,
    State.renameVarToUnnamed_set_var_self hx_l, State.renameVarToUnnamed_set_var_self hx_r,
    HLLCEnv.setOpt_mapKeys (swapVarToUnnamed_inj x u), swapVarToUnnamed_progVar_self,
    mapKeys_swapVarToUnnamed_eq_self hx_ρ_l hu_ρ_l, mapKeys_swapVarToUnnamed_eq_self hx_ρ_r hu_ρ_r] at hrel_u
  exact ⟨u, hu_l, hu_r, hu_ρ_l, hu_ρ_r, by simpa [EnvState.stepTo] using hrel_u⟩

/-! ## `InitVars.preserves_rel` and `DropVars.preserves_rel` -/

theorem Val.containsLoan_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsSym_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsSym, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsBorrowShrRes_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.substLoan_eq_self_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ₁ ℓ₀ : Loan) :
    v.substLoan ℓ₁ ℓ₀ = v := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem State.FreshLoan.set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.set_of_isAnonClearable {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsSym_false_of_isAnonClearable hv σ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowShrRes_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowShrRes_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem Val.containsLoanShr_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoanShr, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem State.not_containsLoanShr_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanShr_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem Val.containsLoanMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsLoanMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

theorem Val.containsBorrowMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsBorrowMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

theorem State.not_containsLoanMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.containsBorrowShrRes_set_of_none {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.ValidSubstLoan.set_of_isAnonClearable {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (hv : v.isAnonClearable = Bool.true) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have hv_bm : v.containsBorrowMut ℓ = Bool.false := Val.containsBorrowMut_false_of_isAnonClearable hv ℓ
  have hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hv_bm
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_of_isAnonClearable hnls id hv,
      State.not_containsBorrowShrRes_set_of_isAnonClearable hnbr id hv⟩
    · rcases hlm with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
      · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
        exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
      · exact Or.inr ⟨A, hA, hcon⟩
    · intro id' w hlook
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; omega
      · exact hcnt id' w hlook
    · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
      simp only [State.set_apply] at hlook₁ hlook₂
      split at hlook₁
      · cases hlook₁; rw [hv_bm] at hcon₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; exact hv_bm
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hv_bm] at hcon; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_of_isAnonClearable hnlm id hv,
      State.not_containsBorrowMut_set_of_isAnonClearable hnbm id hv⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.lookupAll_set_ne_root {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAll hs v) (hnone : Ω id = none) (w : Val) :
    (Ω.set id w).lookupAll hs v := by
  intro h hh
  have hlook := hlooks h hh
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
  rw [State.lookup_set_ne_root Ω w hne, hlook]

theorem State.updateAll_set_ne_root {Ω Ω' : State} {hs : List Hole} {w_upd : Val} {id : Ident}
    (hroots : ∀ h ∈ hs, h.root ≠ .id id)
    (hupds : Ω.updateAll hs w_upd = some Ω') (w : Val) :
    (Ω.set id w).updateAll hs w_upd = some (Ω'.set id w) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w_upd with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_set_ne_root Ω w w_upd hroot_h, hupd₁]
      exact ih (fun h' hh' => hroots h' (.tail h hh')) hupds

/-- Canonical closed `HLLC.Val` for any `isAnonClearable` value `v`. -/
def Val.evalClearable : Val → HLLC.Val
  | .lit l => .lit (evalLit l)
  | .pair v₀ v₁ => .pair v₀.evalClearable v₁.evalClearable
  | .left v _ => .inl v.evalClearable
  | .right v _ => .inr v.evalClearable
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ
  | .borrowShr _ τ | .borrowRes _ τ => defaultHLLCVal τ
  | .loanShr _ v | .borrowMut _ v => v.evalClearable

theorem Val.valLiveAgree_evalClearable {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ValLiveAgree v v.evalClearable v.evalClearable := by
  induction v with
  | lit l => exact .lit l _
  | bot τ => exact .bot τ _ _
  | left v τ ih => exact .left τ (ih hv)
  | right v τ ih => exact .right τ (ih hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hv
    exact .pair (ih₀ hv.1) (ih₁ hv.2)
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.evalValWithPrev_evalClearable (Ω : State) (ρ : HLLCEnv) {v : Val}
    (hv : v.isAnonClearable = Bool.true) :
    EvalValWithPrev Ω ρ v (some v.evalClearable) (some v.evalClearable) := by
  induction v with
  | lit l => exact .lit l _
  | bot τ => exact .bot τ _
  | left v τ ih =>
    exact @EvalValWithPrev.left Ω ρ v τ (some (.inl v.evalClearable)) (some v.evalClearable) (ih hv)
  | right v τ ih =>
    exact @EvalValWithPrev.right Ω ρ v τ (some (.inr v.evalClearable)) (some v.evalClearable) (ih hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hv
    exact @EvalValWithPrev.pair Ω ρ v₀ v₁ (some (.pair v₀.evalClearable v₁.evalClearable))
      (some v₀.evalClearable) (some v₁.evalClearable) (ih₀ hv.1) (ih₁ hv.2)
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.evalValDefault_evalClearable (Ω : State) (ρ : HLLCEnv) {v : Val}
    (hv : v.isAnonClearable = Bool.true) :
    EvalValDefault Ω ρ v (some v.evalClearable) := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | left v τ ih => exact .left τ (ih hv)
  | right v τ ih => exact .right τ (ih hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hv
    exact .pair (ih₀ hv.1) (ih₁ hv.2)
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.evalVal_of_plain_isAnonClearable (Ω : State) (ρ : HLLCEnv) {v : Val}
    (hplain : v.isPlainVal = Bool.true) (hv : v.isAnonClearable = Bool.true) :
    EvalVal Ω ρ v (some v.evalClearable) := by
  induction v with
  | lit l => exact .lit l
  | left v τ ih => exact .left τ (ih hplain hv)
  | right v τ ih => exact .right τ (ih hplain hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Val.isAnonClearable, Bool.and_eq_true] at hplain hv
    exact .pair (ih₀ hplain.1 hv.1) (ih₁ hplain.2 hv.2)
  | bot _ | sym _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal, Val.isAnonClearable] at hplain hv

theorem State.findSharedLoanVal?_set_of_isAnonClearable {Ω : State} (huniq : Ω.UniqueLoanShr)
    {id : Ident} (hnone : Ω id = none) {v : Val} (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    (Ω.set id v).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  refine State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq ℓ) (fun w hw => by rw [hnone] at hw; cases hw) ?_
  cases hc : v.containsLoanShr ℓ with
  | false => rfl
  | true =>
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc
    have := val_countLoanShr_of_isAnonClearable hv ℓ
    omega

theorem State.WF.set_of_isAnonClearable {Ω : State} (hΩ : Ω.WF) (id : Ident)
    (hnoLoans : ∀ w, Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false)
    {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).WF := by
  refine hΩ.set_of_zero_counts id hnoLoans
    (fun ℓ => by induction v <;> simp_all [Val.isAnonClearable, Val.treeSum, fLoanShr])
    (fun ℓ => by induction v <;> simp_all [Val.isAnonClearable, Val.treeSum, fLoanMut])
    (fun ℓ => by induction v <;> simp_all [Val.isAnonClearable, Val.treeSum, fBorMut])
    (fun ℓ h => by
      have : v.treeSum (fBorShrRes ℓ) = 0 := by
        clear h; induction v <;> simp_all [Val.isAnonClearable, Val.treeSum, fBorShrRes]
      exact False.elim (by omega))
    (fun σ => by induction v <;> simp_all [Val.isAnonClearable, Val.countSym])
    (fun ℓ => by induction v <;> simp_all [Val.isAnonClearable, Val.countLoanMut])
    (fun ℓ => by induction v <;> simp_all [Val.isAnonClearable, Val.countBorrowMut])
    (Val.isEnvVal_of_isAnonClearable hv)
    (fun ℓ τ_ref _ _ => by induction v <;> simp_all [Val.isAnonClearable, Val.badBorrowShrResTy])

theorem EnvState.WF.setOpt_var_of_isAnonClearable {S : EnvState} (hS : S.WF)
    {x : Var} (hx : S (.var x) = none) {v : Val} (hv : v.isAnonClearable = Bool.true)
    {hv? : Option HLLC.Val}
    (hev : v.isBot = Bool.false → ∃ hv₀, hv? = some hv₀ ∧
      EvalValWithPrev (S.Ω.set (.var x) v) (S.ρ.setOpt (progVar x) hv?) v (some hv₀) (some hv₀)) :
    (S.stepTo (S.Ω.set (.var x) v) (S.ρ.setOpt (progVar x) hv?)).WF := by
  have hfind := State.findSharedLoanVal?_set_of_isAnonClearable hS.uniqueLoanShr hx hv
  refine { sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
           no_tmp := HLLCEnv.noTmpVars_setOpt hS.no_tmp (progVar_ne_tmpVar x) hv?,
           wf_Ω := hS.wf_Ω.set_of_isAnonClearable (.var x) (fun w hw => by cases hx.symm.trans hw) hv,
           uniqueLoanShr := fun ℓ => (hS.uniqueLoanShr ℓ).of_set_zero hx (val_countLoanShr_of_isAnonClearable hv ℓ),
           loanShrClean := hS.loanShrClean.of_set_zero_general (.var x) (val_badLoanShrClean_of_isAnonClearable hv),
           val_coherent := fun id w hlook hnb => ?_ }
  · dsimp only [EnvState.stepTo] at hnot ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne S.ρ (progVar_ne_symVar x σ).symm hv?]
    refine hS.sym_bound σ fun hf => hnot fun hcon => hf ?_
    rcases hcon with ⟨id', w', hg, hc⟩ | hA
    · by_cases heq : id' = .var x
      · subst heq; rw [State.set_self] at hg; injection hg with hvw; subst hvw
        rw [Val.containsSym_false_of_isAnonClearable hv σ] at hc; cases hc
      · rw [State.set_ne _ _ heq] at hg; exact .inl ⟨id', w', hg, hc⟩
    · exact .inr hA
  · dsimp only [EnvState.stepTo] at hA ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne S.ρ (progVar_ne_backVar x A.absId).symm hv?]
    exact hS.abs_bound A hA
  · dsimp only [EnvState.stepTo] at hlook ⊢
    by_cases heq : id = .var x
    · subst heq; rw [State.set_self] at hlook; injection hlook with hvw; subst hvw
      obtain ⟨hv₀, rfl, hev₀⟩ := hev hnb
      exact ⟨hv₀, by simp [HLLCEnv.setOpt, identToHLLC], hev₀⟩
    · rw [State.set_ne _ _ heq] at hlook
      obtain ⟨hv₀, hl₀, hev₀⟩ := hS.val_coherent id w hlook hnb
      have hne_id : identToHLLC id ≠ progVar x :=
        fun e => heq (identToHLLC_inj (id₁ := id) (id₂ := .var x) |>.mp e)
      exact ⟨hv₀, by rwa [HLLCEnv.lookup?_setOpt_of_ne S.ρ hne_id hv?],
        (hev₀.congr_findSharedLoanVal?_eq hfind).congr_sym_lookup
          fun σ => HLLCEnv.lookup?_setOpt_of_ne S.ρ (progVar_ne_symVar x σ).symm hv?⟩

private def AgreeExceptProgVar (x : Var) (hv? : Option HLLC.Val) (ρ_orig ρ_mod : HLLCEnv) : Prop :=
  ∀ z, ρ_mod.lookup? z = (ρ_orig.setOpt (progVar x) hv?).lookup? z

private theorem AgreeExceptProgVar.lookup?_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptProgVar x hv? ρ₁ ρ₂) {z : Var} (hz : z ≠ progVar x) :
    ρ₂.lookup? z = ρ₁.lookup? z :=
  (h z).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hz hv?)

private theorem AgreeExceptProgVar.set_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptProgVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w : HLLC.Val) :
    AgreeExceptProgVar x hv? (ρ₁.set k w) (ρ₂.set k w) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_set, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, hz]

private theorem AgreeExceptProgVar.setOpt_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptProgVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w? : Option HLLC.Val) :
    AgreeExceptProgVar x hv? (ρ₁.setOpt k w?) (ρ₂.setOpt k w?) := by
  cases w? with | none => exact h | some w => exact h.set_ne hk w

private theorem AgreeExceptProgVar.erase_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptProgVar x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) :
    AgreeExceptProgVar x hv? (ρ₁.erase k) (ρ₂.erase k) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_erase, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_erase, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hz]

private theorem AgreeExceptProgVar.substMany_eq {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptProgVar x hv? ρ₁ ρ₂) {e : HLLC.Expr} (he : e.hasVar (progVar x) = Bool.false) :
    e.substMany ρ₂ = e.substMany ρ₁ :=
  e.substMany_congr fun z hz => h.lookup?_ne fun hzx => by rw [hzx, he] at hz; cases hz
private theorem EvalValDefault.congr_find_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalValDefault Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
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
  | borrowShr τ hfind _ ih => exact .borrowShr τ ((hf _).trans hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ ((hf _).trans hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem evalHolePrev?_agreeExceptProgVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂) :
    ∀ {h : Hole}, h.root ≠ .id (.var x) → evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h
  | .id id₀, hr =>
    hag.lookup?_ne fun e =>
      hr (by have := identToHLLC_inj (id₁ := id₀) (id₂ := .var x) |>.mp e; simp [Hole.root, this])
  | .abs _ _, _ => rfl
  | .step h' δ, hr => by
    have ih := evalHolePrev?_agreeExceptProgVar hag (h := h') (by simpa [Hole.root] using hr)
    cases δ <;> simp [evalHolePrev?, ih]

private theorem EvalHoleOrVal.setOpt_var_of_isAnonClearable {Ω : State} {ρ₁ ρ₂ : HLLCEnv}
    {h : Hole} {w v : Val} {hw? hv? : Option HLLC.Val} {x : Var}
    (huniq : Ω.UniqueLoanShr) (hx : Ω (.var x) = none) (hv : v.isAnonClearable = Bool.true)
    (hroot : h.root ≠ .id (.var x)) (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂)
    (heval : EvalHoleOrVal Ω ρ₁ h w hw?) :
    EvalHoleOrVal (Ω.set (.var x) v) ρ₂ h w hw? := by
  have hfind := State.findSharedLoanVal?_set_of_isAnonClearable huniq hx hv
  have hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
    fun σ => hag.lookup?_ne (progVar_ne_symVar x σ).symm
  have hste : holeToExprStateHLLC (Ω.set (.var x) v) h = holeToExprStateHLLC Ω h := by
    simp [holeToExprStateHLLC, State.lookup_set_ne_root Ω v hroot]
  cases heval with
  | someHole hs hev =>
    refine .someHole (hste.trans hs) ?_
    rw [evalHolePrev?_agreeExceptProgVar hag hroot]
    exact (hev.congr_findSharedLoanVal?_eq hfind).congr_sym_lookup hsym
  | noneHole hn hev =>
    exact .noneHole (hste.trans hn) (hev.congr_find_sym hfind hsym)

private theorem Hole.ne_var_of_root_ne {x : Var} {h : Hole} {id₀ : Ident}
    (hr : h.root ≠ .id (.var x)) (hi : h.rootIdent? = some id₀) : id₀ ≠ .var x := by
  induction h with
  | id i => cases hi; exact fun he => hr (by simp [Hole.root, he])
  | abs _ _ => cases hi
  | step h' _ ih => exact ih (by simpa [Hole.root] using hr) hi

private theorem RefreshHoleRootEnv.setOpt_var_of_isAnonClearable {Ω_upd : State} {h : Hole}
    {ρ₁ ρ'₁ ρ₂ : HLLCEnv} {x : Var} {v : Val} {hv? : Option HLLC.Val}
    (huniq : Ω_upd.UniqueLoanShr) (hx : Ω_upd (.var x) = none) (hv : v.isAnonClearable = Bool.true)
    (hroot : h.root ≠ .id (.var x)) (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂)
    (href : RefreshHoleRootEnv Ω_upd h ρ₁ ρ'₁) :
    ∃ ρ'₂, RefreshHoleRootEnv (Ω_upd.set (.var x) v) h ρ₂ ρ'₂ ∧ AgreeExceptProgVar x hv? ρ'₁ ρ'₂ := by
  have hfind := State.findSharedLoanVal?_set_of_isAnonClearable huniq hx hv
  have hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
    fun σ => hag.lookup?_ne (progVar_ne_symVar x σ).symm
  cases href with
  | noneRoot hr => exact ⟨ρ₂, .noneRoot hr, hag⟩
  | someRoot hr href_id =>
    have hne_id := Hole.ne_var_of_root_ne hroot hr
    have hne_hllc : identToHLLC _ ≠ progVar x :=
      fun e => hne_id (identToHLLC_inj (id₁ := _) (id₂ := .var x) |>.mp e)
    cases href_id with
    | @active w hw? hlook hnb heval =>
      refine ⟨ρ₂.setOpt (identToHLLC _) hw?, .someRoot hr (.active (by rw [State.set_ne _ _ hne_id, hlook]) hnb ?_),
        hag.setOpt_ne hne_hllc hw?⟩
      rw [hag.lookup?_ne hne_hllc]
      exact (heval.congr_findSharedLoanVal?_eq hfind).congr_sym_lookup hsym
    | inactive hinact =>
      refine ⟨ρ₂, .someRoot hr (.inactive ?_), hag⟩
      rcases hinact with hn | ⟨w, hl, hb⟩
      · exact .inl (by rw [State.set_ne _ _ hne_id, hn])
      · exact .inr ⟨w, by rw [State.set_ne _ _ hne_id, hl], hb⟩

private theorem initFreshMutLoanRootEnv_agreeExceptProgVar {h : Hole} (w : Val) (τ : Ty)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hroot : h.root ≠ .id (.var x)) (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂) :
    AgreeExceptProgVar x hv? (initFreshMutLoanRootEnv h w τ ρ₁) (initFreshMutLoanRootEnv h w τ ρ₂) := by
  cases h with
  | id id₀ =>
    have hne : identToHLLC id₀ ≠ progVar x :=
      fun e => hroot (by have := identToHLLC_inj (id₁ := id₀) (id₂ := .var x) |>.mp e; simp [Hole.root, this])
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot <;> first | exact hag | exact hag.set_ne hne _
  | abs _ _ | step _ _ => exact hag

private theorem bindValSymsEnv_agreeExceptProgVar {x : Var} {hv? : Option HLLC.Val}
    (w : Val) (hw : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂) :
    AgreeExceptProgVar x hv? (bindValSymsEnv w hw ρ₁) (bindValSymsEnv w hw ρ₂) := by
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

private theorem ToAbsEnv.agreeExceptProgVar {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ₁ ρ_out₁ ρ₂ : HLLCEnv} {idx : Nat} {x : Var} {hv? : Option HLLC.Val}
    (he : e_u.hasVar (progVar x) = Bool.false) (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂)
    (hto : ToAbsEnv e_u w As ρ₁ idx ρ_out₁) :
    ∃ ρ_out₂, ToAbsEnv e_u w As ρ₂ idx ρ_out₂ ∧ AgreeExceptProgVar x hv? ρ_out₁ ρ_out₂ := by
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
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false (progVar_ne_tmpVar x) he idx₀).1 hag
    exact ⟨ρ', .sumLeft h', ha'⟩
  | @sumRight _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false (progVar_ne_tmpVar x) he idx₀).2.1 hag
    exact ⟨ρ', .sumRight h', ha'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_m, hl, hal⟩ := ihl (projectExpr_hasVar_false (progVar_ne_tmpVar x) he 0).2.2.1 hag
    obtain ⟨ρ_o, hr, har⟩ := ihr (projectExpr_hasVar_false (progVar_ne_tmpVar x) he 0).2.2.2 hal
    exact ⟨ρ_o, .pair hl hr hdisj, har⟩

private theorem MergeAbsEnv.agreeExceptProgVar {A₀ A₁ A : RegionAbs} {ρ₁ ρ_out₁ ρ₂ : HLLCEnv}
    {x : Var} {hv? : Option HLLC.Val} (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂)
    (hm : MergeAbsEnv A₀ A₁ A ρ₁ ρ_out₁) :
    ∃ ρ_out₂, MergeAbsEnv A₀ A₁ A ρ₂ ρ_out₂ ∧ AgreeExceptProgVar x hv? ρ_out₁ ρ_out₂ := by
  cases hm with
  | mk hmg =>
    refine ⟨_, .mk hmg, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    rw [hag.substMany_eq (mergeAbsBody_hasVar_false A₀ A₁ A (progVar_ne_tmpVar x) (progVar_ne_backVar x))]
    exact ((hag.erase_ne (progVar_ne_backVar x _).symm).erase_ne (progVar_ne_backVar x _).symm).set_ne
      (progVar_ne_backVar x _).symm _

private theorem applyAbsPermHLLC_agreeExceptProgVar (A : RegionAbs) (vals' : List Val)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptProgVar x hv? ρ₁ ρ₂) :
    AgreeExceptProgVar x hv? (applyAbsPermHLLC A vals' ρ₁) (applyAbsPermHLLC A vals' ρ₂) := by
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
    have hin := zip_tmpVars_ne (progVar_ne_tmpVar x) ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne (progVar_ne_tmpVar x) A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false (progVar_ne_tmpVar x)
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_tmpVar x 0).symm]
    · apply letTuple_hasVar_false (progVar_ne_tmpVar x)
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_backVar x A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ hin k
      · exact mkTupleExpr_hasVar_false _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false _ hout k
  rw [hag.substMany_eq hb]
  exact hag.set_ne (progVar_ne_backVar x A.absId).symm _

private theorem StateRelEnv.setOpt_var_of_isAnonClearable_aux {S_a S_b : EnvState}
    (hrel : StateRelEnv S_a S_b) {x : Var} {v : Val} {hv? : Option HLLC.Val}
    (hS_a : S_a.WF) (hx_a : S_a (.var x) = none) (hv : v.isAnonClearable = Bool.true)
    (hev_v : v.isBot = Bool.false → hv? = some v.evalClearable)
    {ρ_cur : HLLCEnv} (hag : AgreeExceptProgVar x hv? S_a.ρ ρ_cur) :
    ∃ ρ_out,
      StateRelEnv
        { Ω := S_a.Ω.set (.var x) v, ρ := ρ_cur }
        { Ω := S_b.Ω.set (.var x) v, ρ := ρ_out } ∧
      AgreeExceptProgVar x hv? S_b.ρ ρ_out := by
  induction hrel generalizing ρ_cur with
  | refl _ => exact ⟨ρ_cur, .refl _, hag⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    refine ⟨ρ₁.setOpt (progVar x) hv?, StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_)
      (fun id' w hlook hnb => ?_) (fun idx => ?_), fun _ => rfl⟩
    · obtain ⟨hv_s, h₀, h₁⟩ := hsym σ (mt (fun hf => hf.set_of_isAnonClearable (.var x) hv) hnot)
      exact ⟨hv_s, (hag.lookup?_ne (progVar_ne_symVar x σ).symm).trans h₀,
        (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_symVar x σ).symm hv?).trans h₁⟩
    · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
      exact ⟨x₀, b₀, x₁, b₁, (hag.lookup?_ne (progVar_ne_backVar x A.absId).symm).trans h₀,
        (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_backVar x A.absId).symm hv?).trans h₁, hcl⟩
    · by_cases heq : id' = .var x
      · subst heq; rw [State.set_self] at hlook; injection hlook with hvw; subst hvw
        have hv_eq := hev_v hnb; subst hv_eq
        exact ⟨v.evalClearable, v.evalClearable,
          (hag (progVar x)).trans (by simp [HLLCEnv.setOpt]),
          by simp [HLLCEnv.setOpt, identToHLLC], Val.valLiveAgree_evalClearable hv⟩
      · rw [State.set_ne _ _ heq] at hlook
        have hne_id : identToHLLC id' ≠ progVar x :=
          fun e => heq (identToHLLC_inj (id₁ := id') (id₂ := .var x) |>.mp e)
        obtain ⟨hv₀, hv₁, h₀, h₁, hal⟩ := hlive id' w hlook hnb
        exact ⟨hv₀, hv₁, (hag.lookup?_ne hne_id).trans h₀,
          (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hne_id hv?).trans h₁, hal⟩
    · exact (hag.lookup?_ne (progVar_ne_tmpVar x idx).symm).trans
        ((htmp idx).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_tmpVar x idx).symm hv?).symm)
  | trans h₀₁ _ ih₁ ih₂ =>
    obtain ⟨ρ_mid, hr₁, hag₁⟩ := ih₁ hS_a hx_a hag
    obtain ⟨ρ_out, hr₂, hag₂⟩ := ih₂ (h₀₁.preserves_wf hS_a) ((h₀₁.var_eq_none_iff x).mp hx_a) hag₁
    exact ⟨ρ_out, hr₁.trans hr₂, hag₂⟩
  | @toSymbolic S_l Ω_r h w σ τ hw hlook hplain hfresh hupd heval hsize hty huniq =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hfind := State.findSharedLoanVal?_set_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv
    have hsym := fun σ' => hag.lookup?_ne (progVar_ne_symVar x σ').symm
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some w :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.sym σ τ) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.sym σ τ) hroot, hupd]; rfl
    exact ⟨ρ_cur.set (symVar σ) hw,
      StateRelEnv.toSymbolic hlook' hplain (hfresh.set_of_isAnonClearable (.var x) hv) hupd'
        ((heval.congr_findSharedLoanVal?_eq hfind).congr_sym_lookup hsym) hsize hty
        ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq),
      hag.set_ne (progVar_ne_symVar x σ).symm hw⟩
  | @moveValue S_l Ω₁ h w u₀ τ hw? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some w :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.bot τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.bot τ) hroot, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none :=
      (State.set_ne Ω₁ v (fun h => Ident.noConfusion h)).trans hfresh
    have huniq_out : (Ω₁.set (.unnamed u₀) w).UniqueLoanShr :=
      ((StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_a).uniqueLoanShr
    have hx_out : (Ω₁.set (.unnamed u₀) w) (.var x) = none :=
      (State.set_ne Ω₁ w (fun h => Ident.noConfusion h)).trans ((State.update_eq_none_iff hlook hupd (.var x)).mpr hx_a)
    obtain ⟨ρ'₂, href', hag'⟩ := href.setOpt_var_of_isAnonClearable huniq_out hx_out hv hroot
      (hag.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?)
    have hcomm := State.set_comm_of_ne Ω₁ (id₁ := .unnamed u₀) (id₂ := .var x) (fun h => Ident.noConfusion h) w v
    rw [hcomm] at href'
    have hstep := StateRelEnv.moveValue (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook' hnoOuter hnotInBor hnotInAbs
      hupd' hfresh' (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) href' hsize hnotBot hty
    exact ⟨ρ'₂, by simpa [EnvState.stepTo, hcomm] using hstep, hag'⟩
  | @toAbs S_l u₀ w As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState) (.unnamed u₀) = some w :=
      (State.set_ne S_l.Ω v (fun h => Ident.noConfusion h)).trans hlook
    have hsrc' : ToAbsSourceExpr (S_l.Ω.set (.var x) v) ρ_cur u₀ w e_src ∧ e_src.hasVar (progVar x) = Bool.false := by
      cases hsrc with
      | bound hl => exact ⟨.bound ((hag.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hl), rfl⟩
      | unbound hb hl => exact ⟨.unbound hb ((hag.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hl), rfl⟩
    obtain ⟨ρ_out₂, htoAbs', hag'⟩ := htoAbs.agreeExceptProgVar hsrc'.2 (hag.erase_ne (progVar_ne_anonVar x u₀).symm)
    have her_eq : ((S_l.Ω.set (.var x) v).erase (.unnamed u₀)).pushAbsList As =
        ((S_l.Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) v := by
      rw [State.erase_set_comm S_l.Ω v (fun h => Ident.noConfusion h)]; rfl
    have hstep := StateRelEnv.toAbs (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook' hsrc'.1 htoAbs' hnodup hfresh
    exact ⟨ρ_out₂, by simpa [EnvState.stepTo, her_eq] using hstep, hag'⟩
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    obtain ⟨ρ_out₂, hmerge', hag'⟩ := hmerge.agreeExceptProgVar hag
    refine ⟨ρ_out₂, StateRelEnv.mergeAbs (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur })
      hA₀ hA₁ hne hmerge' huniq₀ huniq₁ hfreshAbs
      (fun ℓ h₁ h₂ => State.not_containsLoanShr_set_of_isAnonClearable (hnoDupShr ℓ h₁ h₂) (.var x) hv)
      (fun ℓ h₁ h₂ => ⟨(hnoDupMut ℓ h₁ h₂).1.set_of_isAnonClearable (.var x) hv, (hnoDupMut ℓ h₁ h₂).2⟩), hag'⟩
  | @clearAbs S_l A hA hempty huniq =>
    exact ⟨ρ_cur.erase (backVar A.absId),
      StateRelEnv.clearAbs (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hempty huniq,
      hag.erase_ne (progVar_ne_backVar x A.absId).symm⟩
  | @freshMutLoan S_l Ω₁ h w ℓ τ u₀ hw? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some w :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.loanMut ℓ τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.loanMut ℓ τ) hroot, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none :=
      (State.set_ne Ω₁ v (fun h => Ident.noConfusion h)).trans hfreshAnon
    have huniq_out : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ w)).UniqueLoanShr :=
      ((StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_a).uniqueLoanShr
    have hx_out : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ w)) (.var x) = none :=
      (State.set_ne Ω₁ _ (fun h => Ident.noConfusion h)).trans ((State.update_eq_none_iff hlook hupd (.var x)).mpr hx_a)
    obtain ⟨ρ'₂, href', hag'⟩ := href.setOpt_var_of_isAnonClearable huniq_out hx_out hv hroot
      (initFreshMutLoanRootEnv_agreeExceptProgVar w τ hroot (hag.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?))
    have hcomm := State.set_comm_of_ne Ω₁ (id₁ := .unnamed u₀) (id₂ := .var x) (fun h => Ident.noConfusion h) (.borrowMut ℓ w) v
    rw [hcomm] at href'
    have hstep := StateRelEnv.freshMutLoan (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook'
      (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh'
      (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) href' hsize hnotInShr hnotInAbs hty
    exact ⟨ρ'₂, by simpa [EnvState.stepTo, hcomm] using hstep, hag'⟩
  | @freshSharedLoan S_l Ω_r h w ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some w :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.loanShr ℓ w) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.loanShr ℓ w) hroot, hupd]; rfl
    exact ⟨ρ_cur,
      StateRelEnv.freshSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook'
        (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hnotLoanShr
        ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq) hnotStepShr hcan, hag⟩
  | @reborrowMutBorrow S_l Ω₁ h ℓ₀ ℓ₁ w τ u₀ hw? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some (.borrowMut ℓ₀ w) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.borrowMut ℓ₁ w) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.borrowMut ℓ₁ w) hroot, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none :=
      (State.set_ne Ω₁ v (fun h => Ident.noConfusion h)).trans hfreshAnon
    have hcomm := State.set_comm_of_ne Ω₁ (id₁ := .unnamed u₀) (id₂ := .var x) (fun h => Ident.noConfusion h)
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v
    have hstep := StateRelEnv.reborrowMutBorrow (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook'
      (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh'
      (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) hsize
      ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq) hty
    exact ⟨ρ_cur.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @freshSharedBorrow S_l h ℓ w u₀ τ hw? hlook hfreshAnon heval hty =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some (.loanShr ℓ w) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hfresh' : (S_l.Ω.set (.var x) v) (.unnamed u₀) = none :=
      (State.set_ne S_l.Ω v (fun h => Ident.noConfusion h)).trans hfreshAnon
    have hcomm := State.set_comm_of_ne S_l.Ω (id₁ := .unnamed u₀) (id₂ := .var x) (fun h => Ident.noConfusion h)
      (.borrowShr ℓ τ) v
    have hstep := StateRelEnv.freshSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook' hfresh'
      (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) hty
    exact ⟨ρ_cur.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h_loan = some (.loanShr ℓ₀ w) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h_loan (.loanShr ℓ₁ v_fresh) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.loanShr ℓ₁ v_fresh) hroot, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_a
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    refine ⟨(bindValSymsOptEnv v_fresh hw? ρ_cur).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))),
      StateRelEnv.reborrowSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hlook'
        (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
        (hfreshLoan.set_of_isAnonClearable (.var x) hv) (hfreshAbs.set (.var x) v) hupd'
        (State.not_containsLoanShr_set_of_isAnonClearable hnoLoanShr (.var x) hv) (hrew.set_ne_root hx₁ v)
        (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) ?_ hnodupInner ?_
        ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v).mpr huniq)
        (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv) hneSplits hnodupSplits
        (hrewSplits.set_ne_root hx₂ v),
      (bindValSymsEnv_agreeExceptProgVar v_fresh (hw?.getD (defaultHLLCVal v_fresh.ty)) hag).set_ne
        (progVar_ne_backVar x absId).symm _⟩
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right; intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_set_of_none hx₂ hb))).set_of_isAnonClearable (.var x) hv
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root S_l.Ω v (.lit .unit) hroot, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
        State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
        State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absEndSharedLoan S_l Ω_r h ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some (.loanShr ℓ w) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h w = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v w hroot, hupd]; rfl
    exact ⟨ρ_cur,
      StateRelEnv.absEndSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hinAbs hlook'
        (State.not_containsBorrowShrRes_set_of_isAnonClearable hnoBor (.var x) hv) hupd'
        (hfreshLoan.set_of_isAnonClearable (.var x) hv) ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq), hag⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hroot_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_a
    exact ⟨ρ_cur,
      StateRelEnv.absEndDupSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hvals
        ⟨h_l, v_l, (State.lookup_set_ne_root S_l.Ω v hroot_l).trans hlook_l⟩ huniq, hag⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hloan hx_a
    have hloan' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h_loan = some (.loanShr ℓ₀ w) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hloan
    have hupd' : (S_l.Ω.set (.var x) v).update h_loan (.loanShr ℓ₀ v_keep) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.loanShr ℓ₀ v_keep) hroot, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_a
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    refine ⟨(bindValSymsOptEnv v_fresh hw? ρ_cur).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))),
      StateRelEnv.reborrowSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hloan'
        (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
        (hfreshLoan.set_of_isAnonClearable (.var x) hv) (hfreshAbs.set (.var x) v) hupd' (hrew.set_ne_root hx₁ v)
        (heval.setOpt_var_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv hroot hag) hnodupInner ?_
        ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v).mpr huniq)
        (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv) hneSplits hnodupSplits
        (hrewSplits.set_ne_root hx₂ v),
      (bindValSymsEnv_agreeExceptProgVar v_fresh (hw?.getD (defaultHLLCVal v_fresh.ty)) hag).set_ne
        (progVar_ne_backVar x absId).symm _⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    rw [State.update_set_ne_root S_l.Ω v (.lit .unit) hroot, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
      State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
      State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absClearValue S_l A w pre suf hA hplain hvals huniq =>
    exact ⟨ρ_cur, StateRelEnv.absClearValue (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hplain hvals huniq, hag⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨ρ_cur, StateRelEnv.absDeconstructPair (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hvals hplain₀ hplain₁ huniq, hag⟩
  | @absDeconstructSum S_l A w w₀ τ pre suf hA hw hvals hplain huniq =>
    exact ⟨ρ_cur, StateRelEnv.absDeconstructSum (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hw hvals hplain huniq, hag⟩
  | @anonValue S_l u₀ w hw? hfreshAnon hclear heval =>
    have hfresh' : (S_l.Ω.set (.var x) v) (.unnamed u₀) = none :=
      (State.set_ne S_l.Ω v (fun h => Ident.noConfusion h)).trans hfreshAnon
    have hfind := State.findSharedLoanVal?_set_of_isAnonClearable hS_a.uniqueLoanShr hx_a hv
    have hsym := fun σ' => hag.lookup?_ne (progVar_ne_symVar x σ').symm
    have hcomm := State.set_comm_of_ne S_l.Ω (id₁ := .unnamed u₀) (id₂ := .var x) (fun h => Ident.noConfusion h) w v
    have hstep := StateRelEnv.anonValue (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hfresh' hclear
      (heval.congr_find_sym hfind hsym)
    exact ⟨ρ_cur.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    exact ⟨applyAbsPermHLLC A vals' ρ_cur,
      StateRelEnv.absPerm (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur }) hA hperm huniq,
      applyAbsPermHLLC_agreeExceptProgVar A vals' hag⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    have hsub_eq : (S_l.Ω.set (.var x) v).substLoan ℓ_new ℓ_old = (S_l.Ω.substLoan ℓ_new ℓ_old).set (.var x) v := by
      apply State.ext
      · intro id'
        by_cases hid : id' = .var x
        · subst hid; simp [State.substLoan_apply, Val.substLoan_eq_self_of_isAnonClearable hv]
        · simp [State.substLoan_apply, State.set_ne _ _ hid]
      · rfl
    have hstep := StateRelEnv.substLoan (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur })
      (hfresh.set_of_isAnonClearable (.var x) hv) (State.ValidSubstLoan.set_of_isAnonClearable hx_a hv hvalid)
    exact ⟨ρ_cur, by simpa [EnvState.stepTo, hsub_eq] using hstep, hag⟩
  | @botCongr S_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some (.bot τ₁) :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h (.bot τ₂) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v (.bot τ₂) hroot, hupd]; rfl
    exact ⟨ρ_cur, StateRelEnv.botCongr (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur })
      hlook' hupd' hty ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq), hag⟩
  | @borrowCongr S_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hvv hlook hupd hty huniq =>
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : ({ Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur } : EnvState).lookup h = some v₁ :=
      (State.lookup_set_ne_root S_l.Ω v hroot).trans hlook
    have hupd' : (S_l.Ω.set (.var x) v).update h v₂ = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root S_l.Ω v v₂ hroot, hupd]; rfl
    exact ⟨ρ_cur, StateRelEnv.borrowCongr (S_l := { Ω := S_l.Ω.set (.var x) v, ρ := ρ_cur })
      hvv hlook' hupd' hty ((Hole.uniqueAbsIn_set h S_l.Ω (.var x) v).mpr huniq), hag⟩

theorem StateRelEnv.setOpt_var_of_isAnonClearable {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) {x : Var} {v : Val} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF) (hx_l : S_l (.var x) = none) (hv : v.isAnonClearable = Bool.true)
    (hev_v : v.isBot = Bool.false → hv? = some v.evalClearable) :
    StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.setOpt (progVar x) hv?))
      (S_r.stepTo (S_r.Ω.set (.var x) v) (S_r.ρ.setOpt (progVar x) hv?)) := by
  obtain ⟨ρ_out, hr, hag⟩ :=
    hrel.setOpt_var_of_isAnonClearable_aux hS_l hx_l hv hev_v (fun _ => rfl)
  have hwf_l : (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.setOpt (progVar x) hv?)).WF :=
    hS_l.setOpt_var_of_isAnonClearable hx_l hv fun hnb =>
      ⟨v.evalClearable, hev_v hnb, Val.evalValWithPrev_evalClearable _ _ hv⟩
  exact hr.trans (StateRelEnv.envEquiv_of_wf_lookup?_eq (hr.preserves_wf hwf_l) rfl hag)

theorem EnvState.WF.set_var_bot {S : EnvState} (hS : S.WF) {x : Var}
    (hx : S (.var x) = none) (τ : Ty) :
    (S.set (.var x) (.bot τ)).WF :=
  hS.setOpt_var_of_isAnonClearable (hv? := none) hx rfl (fun h => by cases h)

theorem StateRelEnv.set_var_bot {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    (hS_l : S_l.WF) {x : Var} (hx_l : S_l (.var x) = none) (τ : Ty) :
    StateRelEnv (S_l.set (.var x) (.bot τ)) (S_r.set (.var x) (.bot τ)) :=
  hrel.setOpt_var_of_isAnonClearable (hv? := none) hS_l hx_l rfl (fun h => by cases h)

theorem StateRelEnv.setOpt_var_evalClearable {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    (hS_l : S_l.WF) {x : Var} (hx_l : S_l (.var x) = none) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    let hv? := if v.isBot then none else some v.evalClearable
    StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.setOpt (progVar x) hv?))
      (S_r.stepTo (S_r.Ω.set (.var x) v) (S_r.ρ.setOpt (progVar x) hv?)) :=
  hrel.setOpt_var_of_isAnonClearable hS_l hx_l hv (fun hnb => by simp [hnb])

theorem ValStateRelEnv.toSymbolic {S_l S_r : EnvState} {v : Val} {σ : SymId} {τ : Ty}
    (hS_l : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hplain : v.isPlainVal = Bool.true) (hclear : v.isAnonClearable = Bool.true)
    (hfresh : S_r.FreshSym σ) (hlook_σ : S_r.ρ.lookup? (symVar σ) = some v.evalClearable)
    (hsize : v.sizeof = τ.sizeof) (hty : v.ty = τ) :
    ValStateRelEnv v S_l (.sym σ τ) S_r := by
  intro x hv₀? hv₁? hx_l _ hev₀ hev₁
  cases hev₀.det (Val.evalVal_of_plain_isAnonClearable S_l.Ω S_l.ρ hplain hclear)
  have h₁ := (hev₁.det (.sym σ τ)).trans hlook_σ; subst h₁
  have hrel₁ := hrel.setOpt_var_of_isAnonClearable (hv? := some v.evalClearable) hS_l hx_l hclear (fun _ => rfl)
  have hwf₁ : (S_l.stepTo (S_l.Ω.set (.var x) v) (S_l.ρ.set (progVar x) v.evalClearable)).WF :=
    hS_l.setOpt_var_of_isAnonClearable (hv? := some v.evalClearable) hx_l hclear
      (fun _ => ⟨v.evalClearable, rfl, Val.evalValWithPrev_evalClearable _ _ hclear⟩)
  have hlook_x : (S_r.stepTo (S_r.Ω.set (.var x) v) (S_r.ρ.set (progVar x) v.evalClearable)).lookup (.id (.var x)) = some v := by
    simp [EnvState.lookup, State.lookup]
  have hupd_x : (S_r.Ω.set (.var x) v).update (.id (.var x)) (.sym σ τ) = some (S_r.Ω.set (.var x) (.sym σ τ)) := by
    simp [State.update, State.set_set_self]
  have hstep := StateRelEnv.toSymbolic hlook_x hplain
    (State.FreshSym.set_of_isAnonClearable hfresh (.var x) hclear) hupd_x
    (Val.evalVal_of_plain_isAnonClearable _ _ hplain hclear) hsize hty
  have hr := hrel₁.trans hstep
  refine hr.trans (StateRelEnv.envEquiv_of_wf_lookup?_eq (hr.preserves_wf hwf₁) rfl fun z => ?_)
  dsimp only [EnvState.stepTo, HLLCEnv.setOpt]
  by_cases hz : z = symVar σ
  · subst hz; simp [HLLCEnv.lookup?_set, (progVar_ne_symVar x σ).symm, hlook_σ]
  · simp [HLLCEnv.lookup?_set, hz]

theorem InitVarsEnv.preserves_rel {S_l S_r S'_r : EnvState} {vars : List (Var × Ty)}
    (hS_l : S_l.WF) (hrel : StateRelEnv S_l S_r) (hinit : InitVarsEnv S_r vars S'_r) :
    ∃ S'_l, InitVarsEnv S_l vars S'_l ∧ S'_l.WF ∧ StateRelEnv S'_l S'_r := by
  induction hinit generalizing S_l with
  | nil _ => exact ⟨S_l, .nil S_l, hS_l, hrel⟩
  | @cons S_r S'_r x τ xs hfresh _ ih =>
    have hx_l : S_l (.var x) = none := (hrel.var_eq_none_iff x).mpr hfresh
    obtain ⟨S'_l, hinit_l, hwf'_l, hrel'⟩ :=
      ih (hS_l.set_var_bot hx_l τ) (hrel.set_var_bot hS_l hx_l τ)
    exact ⟨S'_l, .cons hx_l hinit_l, hwf'_l, hrel'⟩

end LeanDev.LLBCSharp
