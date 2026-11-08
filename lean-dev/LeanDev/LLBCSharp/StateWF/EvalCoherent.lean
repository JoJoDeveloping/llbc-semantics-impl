/-
  Total Value Evaluation, Shared-Loan Evaluation Frame Lemmas, and Hole/Root Coherence
  Helpers for `EnvState.WF` (`ValCoherent`).
-/
import LeanDev.LLBCSharp.StateWF.Basic

namespace LeanDev.LLBCSharp

/-! ## 1. Basic Conversions Between `EvalVal`, `EvalValWithPrev`, and `EvalValDefault` -/

theorem EvalValWithPrev.of_evalVal_some {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ v (some hv)) (prev? : Option HLLC.Val) :
    EvalValWithPrev Ω ρ v prev? (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv prev? with
  | lit l => cases hout; exact .lit l prev?
  | sym σ τ => exact .sym σ τ prev?
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout; subst hout
        exact .pair (ih₀ _ rfl) (ih₁ _ rfl)
  | @left _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hout; subst hout
      exact .left τ (ih _ rfl)
  | @right _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hout; subst hout
      exact .right τ (ih _ rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih prev? hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih prev? hout)
  | borrowShr τ hfind hw => subst hout; exact .borrowShr τ prev? hfind hw
  | borrowRes τ hfind hw => subst hout; exact .borrowRes τ prev? hfind hw
  | bot _ | loanMut _ _ | ignored _ => cases hout

theorem EvalValDefault.of_evalVal_some {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ v (some hv)) :
    EvalValDefault Ω ρ v (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | lit l => cases hout; exact .lit l
  | sym σ τ => exact .sym σ τ
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout; subst hout
        exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .left τ (ih rfl)
  | @right _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .right τ (ih rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hout)
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind (ih hout)
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind (ih hout)
  | bot _ | loanMut _ _ | ignored _ => cases hout

theorem EvalValWithPrev.self_of_some {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? : Option HLLC.Val} {hv : HLLC.Val}
    (h : EvalValWithPrev Ω ρ v prev? (some hv)) :
    EvalValWithPrev Ω ρ v (some hv) (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | lit l _ => cases hout; exact .lit l _
  | sym σ τ _ => exact .sym σ τ _
  | @pair _ _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout; subst hout
        exact .pair (prev? := some (.pair a b)) (ih₀ rfl) (ih₁ rfl)
  | @left _ τ _ hv? _ ih =>
    cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .left (prev? := some (.inl _)) τ (ih rfl)
  | @right _ τ _ hv? _ ih =>
    cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .right (prev? := some (.inr _)) τ (ih rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hout)
  | borrowShr τ _ hfind hw => subst hout; exact .borrowShr τ _ hfind hw
  | borrowRes τ _ hfind hw => subst hout; exact .borrowRes τ _ hfind hw
  | bot τ _ => subst hout; exact .bot τ _
  | loanMut ℓ τ _ => subst hout; exact .loanMut ℓ τ _
  | ignored _ _ => cases hout

/-! ## 2. Type AST Depth and Total Evaluation of Shared Loans in `EnvState.WF` -/

/-- Structural AST depth of an LLBC# type (strictly decreasing across `.ref`/`.refMut`/`.pair`/`.sum`). -/
def Ty.astDepth : Ty → Nat
  | .bool | .int | .unit => 0
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => 1 + max τ₀.astDepth τ₁.astDepth
  | .ref _ τ | .refMut _ τ => 1 + τ.astDepth

theorem Ty.astDepth_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.astDepth = τ₂.astDepth := by
  induction h <;> simp [Ty.astDepth, *]

private theorem exists_mem_of_findSome?₂ {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some b' => rw [hx] at h; injection h with hb; exact ⟨x, .head _, hb ▸ hx⟩
    | none => rw [hx] at h; obtain ⟨a, hm, ha⟩ := ih h; exact ⟨a, .tail _ hm, ha⟩

private theorem eqUpToRegions_of_findSharedLoan? {z w : Val} {ℓ : Loan} {τ_ref : Ty}
    (hfind : z.findSharedLoan? ℓ = some w) (hz : z.badLoanShrTy ℓ τ_ref = 0) :
    EqUpToRegions w.ty τ_ref := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?, Val.badLoanShrTy] at hfind hz
    by_cases h : ℓ' == ℓ
    · have heq := eq_of_beq h; subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Bool.true_and] at hfind hz
      subst hfind
      exact Classical.byContradiction fun hnot => by simp [hnot] at hz
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind
      exact ih hfind (by omega)
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, Val.badLoanShrTy, HOrElse.hOrElse, OrElse.orElse] at hfind hz
    cases h₀ : u₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hfind; injection hfind with hw; subst hw; exact ih₀ h₀ (by omega)
    | none => rw [h₀] at hfind; exact ih₁ hfind (by omega)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hfind) (by simpa [Val.badLoanShrTy] using hz)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem eqUpToRegions_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val} {τ_ref : Ty}
    (hz : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω) (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    EqUpToRegions w.ty τ_ref := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    rw [henv] at hfind; injection hfind with hw; subst hw
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := exists_mem_of_findSome?₂ henv
    exact eqUpToRegions_of_findSharedLoan? hfz
      (hz.1 id z ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem))
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?₂ hfind
    obtain ⟨z, hz_mem, hfz⟩ := exists_mem_of_findSome?₂ hvals
    have hAz : listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals = 0 :=
      list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hA)
    exact eqUpToRegions_of_findSharedLoan? hfz
      (list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem hz_mem))

private theorem containsBorrowShrRes_of_findSharedLoan? {z w : Val} {ℓ₀ ℓ : Loan}
    (hfind : z.findSharedLoan? ℓ₀ = some w) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hfind
    by_cases h : ℓ' == ℓ₀
    · simp [h] at hfind; subst hfind; simpa [Val.containsBorrowShrRes] using hc
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind
      simpa [Val.containsBorrowShrRes] using ih hfind
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfind
    cases h₀ : u₀.findSharedLoan? ℓ₀ with
    | some _ => rw [h₀] at hfind; injection hfind with hw; subst hw; simp [Val.containsBorrowShrRes, ih₀ h₀]
    | none => rw [h₀] at hfind; simp [Val.containsBorrowShrRes, ih₁ hfind]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsBorrowShrRes] using ih (by simpa [Val.findSharedLoan?] using hfind)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem containsBorrowShrRes_of_findSharedLoanVal? {Ω : State} {ℓ₀ ℓ : Loan} {w : Val}
    (hfind : Ω.findSharedLoanVal? ℓ₀ = some w) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ₀) with
  | some _ =>
    rw [henv] at hfind; injection hfind with hw; subst hw
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := exists_mem_of_findSome?₂ henv
    exact .inl ⟨id, z, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem,
      containsBorrowShrRes_of_findSharedLoan? hfz hc⟩
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ₀)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?₂ hfind
    obtain ⟨z, hz_mem, hfz⟩ := exists_mem_of_findSome?₂ hvals
    exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz_mem, containsBorrowShrRes_of_findSharedLoan? hfz hc⟩⟩

private theorem badBorrowShrResTy_of_findSharedLoan? {z w : Val} {ℓ₀ ℓ : Loan} {τ_ref : Ty}
    (hfind : z.findSharedLoan? ℓ₀ = some w) (hz : z.badBorrowShrResTy ℓ τ_ref = 0) :
    w.badBorrowShrResTy ℓ τ_ref = 0 := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at hfind hz
    by_cases h : ℓ' == ℓ₀
    · simp [h] at hfind; subst hfind; exact hz
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind; exact ih hfind hz
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy, HOrElse.hOrElse, OrElse.orElse] at hfind hz
    cases h₀ : u₀.findSharedLoan? ℓ₀ with
    | some _ => rw [h₀] at hfind; injection hfind with hw; subst hw; exact ih₀ h₀ (by omega)
    | none => rw [h₀] at hfind; exact ih₁ hfind (by omega)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hfind) (by simpa [Val.badBorrowShrResTy] using hz)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

private theorem badBorrowShrResTy_of_findSharedLoanVal? {Ω : State} {ℓ₀ ℓ : Loan} {w : Val} {τ_ref : Ty}
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) (hfind : Ω.findSharedLoanVal? ℓ₀ = some w) :
    w.badBorrowShrResTy ℓ τ_ref = 0 := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ₀) with
  | some _ =>
    rw [henv] at hfind; injection hfind with hw; subst hw
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := exists_mem_of_findSome?₂ henv
    exact badBorrowShrResTy_of_findSharedLoan? hfz
      (hz.1 id z ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem))
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ₀)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?₂ hfind
    obtain ⟨z, hz_mem, hfz⟩ := exists_mem_of_findSome?₂ hvals
    have hAz : listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals = 0 :=
      list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hA)
    exact badBorrowShrResTy_of_findSharedLoan? hfz
      (list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem hz_mem))

theorem EnvState.WF.evalVal_of_findSharedLoanVal? {S : EnvState} (hS : S.WF)
    {ℓ₀ : Loan} {w₀ : Val} (hfind₀ : S.Ω.findSharedLoanVal? ℓ₀ = some w₀) :
    ∃ hv, EvalVal S.Ω S.ρ w₀ (some hv) := by
  suffices hmain : ∀ d ℓ w, w.ty.astDepth ≤ d → S.Ω.findSharedLoanVal? ℓ = some w →
      ∃ hv, EvalVal S.Ω S.ρ w (some hv) from hmain w₀.ty.astDepth ℓ₀ w₀ (Nat.le_refl _) hfind₀
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    intro ℓ₀ w hd hfind
    have hbad : w.badInShared = 0 := (hS.loanShrClean.of_findSharedLoanVal? hfind).1
    have hsub : ∀ u : Val, u.ty.astDepth ≤ d → u.badInShared = 0 →
        (∀ σ, u.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ) →
        (∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) →
        (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) S.Ω → u.badBorrowShrResTy ℓ τ_ref = 0) →
        ∃ hv, EvalVal S.Ω S.ρ u (some hv) := by
      intro u
      induction u with
      | lit l => intros; exact ⟨.lit (evalLit l), .lit l⟩
      | sym σ τ =>
        intro _ _ hsym _ _
        obtain ⟨hv, hl⟩ := hS.sym_bound σ (hsym σ (by simp [Val.containsSym]))
        exact ⟨hv, hl ▸ .sym σ τ⟩
      | pair u₀ u₁ ih₀ ih₁ =>
        intro hdu hbu hsym hcon hub
        simp only [Val.ty, Ty.astDepth, Val.badInShared] at hdu hbu
        obtain ⟨a, ha⟩ := ih₀ (by omega) (by omega)
          (fun σ h => hsym σ (by simp [Val.containsSym, h]))
          (fun ℓ h => hcon ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ τ_ref hz => by have := hub ℓ τ_ref hz; simp [Val.badBorrowShrResTy] at this; omega)
        obtain ⟨b, hb⟩ := ih₁ (by omega) (by omega)
          (fun σ h => hsym σ (by simp [Val.containsSym, h]))
          (fun ℓ h => hcon ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ τ_ref hz => by have := hub ℓ τ_ref hz; simp [Val.badBorrowShrResTy] at this; omega)
        exact ⟨.pair a b, .pair ha hb⟩
      | left u τ₁ ih =>
        intro hdu hbu hsym hcon hub
        simp only [Val.ty, Ty.astDepth, Val.badInShared] at hdu hbu
        obtain ⟨a, ha⟩ := ih (by omega) hbu (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
          (fun ℓ h => hcon ℓ (by simpa [Val.containsBorrowShrRes] using h))
          (fun ℓ τ_ref hz => by simpa [Val.badBorrowShrResTy] using hub ℓ τ_ref hz)
        exact ⟨.inl a, .left τ₁ ha⟩
      | right u τ₀ ih =>
        intro hdu hbu hsym hcon hub
        simp only [Val.ty, Ty.astDepth, Val.badInShared] at hdu hbu
        obtain ⟨a, ha⟩ := ih (by omega) hbu (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
          (fun ℓ h => hcon ℓ (by simpa [Val.containsBorrowShrRes] using h))
          (fun ℓ τ_ref hz => by simpa [Val.badBorrowShrResTy] using hub ℓ τ_ref hz)
        exact ⟨.inr a, .right τ₀ ha⟩
      | borrowMut ℓ' u ih =>
        intro hdu hbu hsym hcon hub
        simp only [Val.ty, Ty.astDepth, Val.badInShared] at hdu hbu
        obtain ⟨a, ha⟩ := ih (by omega) hbu (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
          (fun ℓ h => hcon ℓ (by simpa [Val.containsBorrowShrRes] using h))
          (fun ℓ τ_ref hz => by simpa [Val.badBorrowShrResTy] using hub ℓ τ_ref hz)
        exact ⟨a, .borrowMut ℓ' ha⟩
      | loanShr ℓ' u ih =>
        intro hdu hbu hsym hcon hub
        simp only [Val.ty, Val.badInShared] at hdu hbu
        obtain ⟨a, ha⟩ := ih hdu hbu (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
          (fun ℓ h => hcon ℓ (by simpa [Val.containsBorrowShrRes] using h))
          (fun ℓ τ_ref hz => by simpa [Val.badBorrowShrResTy] using hub ℓ τ_ref hz)
        exact ⟨a, .loanShr ℓ' ha⟩
      | borrowShr ℓ τ_b =>
        intro hdu _ _ hcon hub
        simp only [Val.ty, Ty.astDepth] at hdu
        have hbor : S.Ω.containsBorrowShrRes ℓ := hcon ℓ (by simp [Val.containsBorrowShrRes])
        obtain ⟨w', hfind'⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
          (hS.uniqueLoanShr ℓ) (hS.wf_Ω.borrowShrResHasLoan ℓ hbor)
        obtain ⟨τ_ref, hz_l, hz_b⟩ := hS.wf_Ω.sharedLoansTyped ℓ
        have hw'_ty := Ty.astDepth_eq_of_eqUpToRegions (eqUpToRegions_of_findSharedLoanVal? hz_l hfind')
        have hτ_ty : EqUpToRegions τ_b τ_ref := Classical.byContradiction fun hnot => by
          have := hub ℓ τ_ref hz_b; simp [Val.badBorrowShrResTy, hnot] at this
        have hτ_d := Ty.astDepth_eq_of_eqUpToRegions hτ_ty
        obtain ⟨hv', hev'⟩ := ih_d w'.ty.astDepth (by omega) ℓ w' (Nat.le_refl _) hfind'
        exact ⟨hv', .borrowShr τ_b hfind' hev'⟩
      | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
        intro _ hbu _ _ _; simp [Val.badInShared] at hbu
    exact hsub w hd hbad
      (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfind h))
      (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hfind h)
      (fun _ _ hz => badBorrowShrResTy_of_findSharedLoanVal? hz hfind)

/-- Value contains no `.bot`, `.loanMut`, or `.ignored` nodes (total under `EvalVal`). -/
def Val.hasNoBotLoanMutIgnored : Val → Bool
  | .lit _ | .sym _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasNoBotLoanMutIgnored
  | .pair v₀ v₁ => v₀.hasNoBotLoanMutIgnored && v₁.hasNoBotLoanMutIgnored
  | .bot _ | .loanMut _ _ | .ignored _ => Bool.false

theorem Val.hasNoBotLoanMutIgnored_of_canTakeImmBor {v : Val} (h : v.canTakeImmBor = Bool.true) :
    v.hasNoBotLoanMutIgnored = Bool.true := by
  induction v <;> simp_all [Val.canTakeImmBor, Val.hasNoBotLoanMutIgnored]

theorem Val.hasNoBotLoanMutIgnored_of_canBeRval {v : Val} (h : v.canBeRval = Bool.true) :
    v.hasNoBotLoanMutIgnored = Bool.true := by
  induction v <;> simp_all [Val.canBeRval, Val.hasNoBotLoanMutIgnored]

theorem Val.hasNoBotLoanMutIgnored_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBotLoanMutIgnored = Bool.true :=
  Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor (Val.canTakeMutBor_of_isPlainVal h))

theorem containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hc : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing v with
  | id id' => exact .inl ⟨id', v, hlook, hc⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hc⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hp; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ _ hp; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₁ hl; exact ih hl (by simpa [Val.containsBorrowShrRes] using hc)
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₀ hr; exact ih hr (by simpa [Val.containsBorrowShrRes] using hc)
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hb; exact ih hb (by simpa [Val.containsBorrowShrRes] using hc)
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hl; exact ih hl (by simpa [Val.containsBorrowShrRes] using hc)

theorem EnvState.WF.evalVal_some {S : EnvState} (hS : S.WF) {v : Val}
    (hno : v.hasNoBotLoanMutIgnored = Bool.true)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv, EvalVal S.Ω S.ρ v (some hv) := by
  induction v with
  | lit l => exact ⟨.lit (evalLit l), .lit l⟩
  | sym σ τ => obtain ⟨hv, hl⟩ := hsym σ (by simp [Val.containsSym]); exact ⟨hv, hl ▸ .sym σ τ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoBotLoanMutIgnored, Bool.and_eq_true] at hno
    obtain ⟨a, ha⟩ := ih₀ hno.1 (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨b, hb⟩ := ih₁ hno.2 (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨.pair a b, .pair ha hb⟩
  | left v τ ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inl a, .left τ ha⟩
  | right v τ ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inr a, .right τ ha⟩
  | borrowMut ℓ v ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .borrowMut ℓ ha⟩
  | loanShr ℓ v ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .loanShr ℓ ha⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ (by simp [Val.containsBorrowShrRes])))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowShr τ hf hev⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ (by simp [Val.containsBorrowShrRes])))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowRes τ hf hev⟩
  | bot _ | loanMut _ _ | ignored _ => simp [Val.hasNoBotLoanMutIgnored] at hno

theorem EnvState.WF.evalValDefault_some {S : EnvState} (hS : S.WF) {v : Val}
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv, EvalValDefault S.Ω S.ρ v (some hv) := by
  induction v with
  | lit l => exact ⟨.lit (evalLit l), .lit l⟩
  | sym σ τ => obtain ⟨hv, hl⟩ := hsym σ (by simp [Val.containsSym]); exact ⟨hv, hl ▸ .sym σ τ⟩
  | bot τ => exact ⟨defaultHLLCVal τ, .bot τ⟩
  | loanMut ℓ τ => exact ⟨defaultHLLCVal τ, .loanMut ℓ τ⟩
  | ignored τ => exact ⟨defaultHLLCVal τ, .ignored τ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨a, ha⟩ := ih₀ (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨b, hb⟩ := ih₁ (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨.pair a b, .pair ha hb⟩
  | left v τ ih =>
    obtain ⟨a, ha⟩ := ih (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inl a, .left τ ha⟩
  | right v τ ih =>
    obtain ⟨a, ha⟩ := ih (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inr a, .right τ ha⟩
  | borrowMut ℓ v ih =>
    obtain ⟨a, ha⟩ := ih (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .borrowMut ℓ ha⟩
  | loanShr ℓ v ih =>
    obtain ⟨a, ha⟩ := ih (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .loanShr ℓ ha⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ (by simp [Val.containsBorrowShrRes])))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowShr τ hf (EvalValDefault.of_evalVal_some hev)⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ (by simp [Val.containsBorrowShrRes])))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowRes τ hf (EvalValDefault.of_evalVal_some hev)⟩

/-! ## 3. Shared-Loan Evaluation Frame (`SharedLoansEvalPreserved`) -/

/-- All shared loans referenced by active borrows in `S₁` continue to evaluate to the same HLLC value in `S₂`. -/
def SharedLoansEvalPreserved (S₁ S₂ : EnvState) : Prop :=
  ∀ ℓ w₁ hv,
    S₁.Ω.containsBorrowShrRes ℓ →
    S₁.Ω.findSharedLoanVal? ℓ = some w₁ →
    EvalVal S₁.Ω S₁.ρ w₁ (some hv) →
    ∃ w₂, S₂.Ω.findSharedLoanVal? ℓ = some w₂ ∧ EvalVal S₂.Ω S₂.ρ w₂ (some hv)

theorem EvalVal.frame {S₁ S₂ : EnvState} {v : Val} {hv : HLLC.Val}
    (heval : EvalVal S₁.Ω S₁.ρ v (some hv))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S₁.Ω.containsBorrowShrRes ℓ)
    (hshr : SharedLoansEvalPreserved S₁ S₂) :
    EvalVal S₂.Ω S₂.ρ v (some hv) := by
  induction v generalizing hv with
  | lit l => cases heval; exact .lit l
  | sym σ τ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval
    rw [← hsym σ (by simp [Val.containsSym])]
    exact .sym σ τ
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    cases heval with
    | @pair _ _ hv₀? hv₁? h₀ h₁ =>
      cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .pair
        (ih₀ h₀ (fun σ h => hsym σ (by simp [Val.containsSym, h])) (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h])))
        (ih₁ h₁ (fun σ h => hsym σ (by simp [Val.containsSym, h])) (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    cases heval with
    | @left _ _ hv? h₀ =>
      cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .left τ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    cases heval with
    | @right _ _ hv? h₀ =>
      cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .right τ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    cases heval with
    | borrowMut _ h₀ =>
      exact .borrowMut ℓ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    cases heval with
    | loanShr _ h₀ =>
      exact .loanShr ℓ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowShr ℓ τ =>
    cases heval with
    | borrowShr _ hf hw =>
      obtain ⟨w₂, hf₂, hw₂⟩ := hshr ℓ _ hv (hbor ℓ (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowShr τ hf₂ hw₂
  | borrowRes ℓ τ =>
    cases heval with
    | borrowRes _ hf hw =>
      obtain ⟨w₂, hf₂, hw₂⟩ := hshr ℓ _ hv (hbor ℓ (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowRes τ hf₂ hw₂
  | bot _ | loanMut _ _ | ignored _ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval; cases heval; cases hout

theorem EvalValWithPrev.frame {S₁ S₂ : EnvState} {v : Val} {prev? : Option HLLC.Val} {hv : HLLC.Val}
    (heval : EvalValWithPrev S₁.Ω S₁.ρ v prev? (some hv))
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S₁.Ω.containsBorrowShrRes ℓ)
    (hshr : SharedLoansEvalPreserved S₁ S₂) :
    EvalValWithPrev S₂.Ω S₂.ρ v prev? (some hv) := by
  induction v generalizing prev? hv with
  | lit l => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .lit l prev?
  | sym σ τ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval; rw [← hsym σ (by simp [Val.containsSym])]; exact .sym σ τ prev?
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval with
    | @pair _ _ _ hv₀? hv₁? h₀ h₁ =>
      cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .pair
        (ih₀ h₀ (fun σ h => hsym σ (by simp [Val.containsSym, h])) (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h])))
        (ih₁ h₁ (fun σ h => hsym σ (by simp [Val.containsSym, h])) (fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval with
    | @left _ _ _ hv? h₀ =>
      cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .left τ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval with
    | @right _ _ _ hv? h₀ =>
      cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .right τ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    cases heval with
    | borrowMut _ h₀ =>
      exact .borrowMut ℓ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    cases heval with
    | loanShr _ h₀ =>
      exact .loanShr ℓ (ih h₀ (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowShr ℓ τ =>
    cases heval with
    | borrowShr _ _ hf hw =>
      obtain ⟨w₂, hf₂, hw₂⟩ := hshr ℓ _ hv (hbor ℓ (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowShr τ prev? hf₂ hw₂
  | borrowRes ℓ τ =>
    cases heval with
    | borrowRes _ _ hf hw =>
      obtain ⟨w₂, hf₂, hw₂⟩ := hshr ℓ _ hv (hbor ℓ (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowRes τ prev? hf₂ hw₂
  | bot τ => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .bot τ _
  | loanMut ℓ τ => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .loanMut ℓ τ _
  | ignored _ => generalize hout : (some hv : Option HLLC.Val) = out at heval; cases heval; cases hout

theorem SharedLoansEvalPreserved.of_findSharedLoanVal?_eq {S₁ S₂ : EnvState}
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hfind : ∀ ℓ, S₁.Ω.containsBorrowShrRes ℓ → S₂.Ω.findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ) :
    SharedLoansEvalPreserved S₁ S₂ := by
  have haux : ∀ {u hv?}, EvalVal S₁.Ω S₁.ρ u hv? →
      (∀ σ, u.containsSym σ = Bool.true → ¬ S₁.Ω.FreshSym σ) →
      (∀ ℓ', u.containsBorrowShrRes ℓ' = Bool.true → S₁.Ω.containsBorrowShrRes ℓ') →
      EvalVal S₂.Ω S₂.ρ u hv? := by
    intro u hv? hev
    induction hev with
    | lit l => intros; exact .lit l
    | sym σ τ => intro hs _; rw [← hsym σ (hs σ (by simp [Val.containsSym]))]; exact .sym σ τ
    | pair _ _ ih₀ ih₁ =>
      intro hs hb
      exact .pair (ih₀ (fun σ h => hs σ (by simp [Val.containsSym, h])) (fun ℓ' h => hb ℓ' (by simp [Val.containsBorrowShrRes, h])))
        (ih₁ (fun σ h => hs σ (by simp [Val.containsSym, h])) (fun ℓ' h => hb ℓ' (by simp [Val.containsBorrowShrRes, h])))
    | left τ _ ih => intro hs hb; exact .left τ (ih (fun σ h => hs σ (by simpa [Val.containsSym] using h)) (fun ℓ' h => hb ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
    | right τ _ ih => intro hs hb; exact .right τ (ih (fun σ h => hs σ (by simpa [Val.containsSym] using h)) (fun ℓ' h => hb ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
    | borrowMut ℓ _ ih => intro hs hb; exact .borrowMut ℓ (ih (fun σ h => hs σ (by simpa [Val.containsSym] using h)) (fun ℓ' h => hb ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
    | loanShr ℓ _ ih => intro hs hb; exact .loanShr ℓ (ih (fun σ h => hs σ (by simpa [Val.containsSym] using h)) (fun ℓ' h => hb ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
    | borrowShr τ hf _ ih =>
      intro _ hb
      exact .borrowShr τ ((hfind _ (hb _ (by simp [Val.containsBorrowShrRes]))).trans hf)
        (ih (fun _ h hf₀ => hf₀ (EnvState.containsSym_of_findSharedLoanVal? hf h))
          (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf h))
    | borrowRes τ hf _ ih =>
      intro _ hb
      exact .borrowRes τ ((hfind _ (hb _ (by simp [Val.containsBorrowShrRes]))).trans hf)
        (ih (fun _ h hf₀ => hf₀ (EnvState.containsSym_of_findSharedLoanVal? hf h))
          (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf h))
    | bot τ => intros; exact .bot τ
    | loanMut ℓ τ => intros; exact .loanMut ℓ τ
    | ignored τ => intros; exact .ignored τ
  intro ℓ w₁ hv hbor hf hev
  exact ⟨w₁, (hfind ℓ hbor).trans hf, haux hev
    (fun _ h hf₀ => hf₀ (EnvState.containsSym_of_findSharedLoanVal? hf h))
    (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf h)⟩

/-! ## 4. Hole Projection and `EvalHoleOrVal` Coherence Lemmas -/

theorem EvalHoleOrVal.of_evalVal_some {Ω : State} {ρ : HLLCEnv} {h : Hole} {v : Val}
    {hv : HLLC.Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω ρ v (some hv)) (heval : EvalHoleOrVal Ω ρ h v hv?) :
    hv? = some hv := by
  cases heval with
  | someHole _ g => exact g.det (EvalValWithPrev.of_evalVal_some hev _)
  | noneHole _ g => exact g.det (EvalValDefault.of_evalVal_some hev)

theorem EnvState.WF.evalHolePrev?_of_lookup {S : EnvState} (hS : S.WF) {h : Hole} {v : Val}
    (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some v)
    (hnotRootBot : ∀ id, h = .id id → v.isBot = Bool.false) :
    ∃ hv, evalHolePrev? S.ρ h = some hv ∧ EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  induction h generalizing v with
  | id id =>
    exact hS.val_coherent id v hlook (hnotRootBot id rfl)
  | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotInAbs
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hp
      obtain ⟨hv_p, hep, hevp⟩ := ih hnotInAbs hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? h₀ _ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hep, fstHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ _ hp
      obtain ⟨hv_p, hep, hevp⟩ := ih hnotInAbs hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? _ h₁ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hep, sndHLLCOpt], h₁⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₁ hl
      obtain ⟨hv_l, hel, hevl⟩ := ih hnotInAbs hl (fun _ _ => rfl)
      generalize hout : (some hv_l : Option HLLC.Val) = out at hevl
      cases hevl with
      | @left _ _ _ a? h₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hel, inlPrevHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₀ hr
      obtain ⟨hv_r, her, hevr⟩ := ih hnotInAbs hr (fun _ _ => rfl)
      generalize hout : (some hv_r : Option HLLC.Val) = out at hevr
      cases hevr with
      | @right _ _ _ a? h₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, her, inrPrevHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hb
      obtain ⟨hv_b, heb, hevb⟩ := ih hnotInAbs hb (fun _ _ => rfl)
      cases hevb with
      | borrowMut _ h₀ => exact ⟨hv_b, heb, h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hl
      obtain ⟨hv_l, hel, hevl⟩ := ih hnotInAbs hl (fun _ _ => rfl)
      cases hevl with
      | loanShr _ h₀ => exact ⟨hv_l, hel, h₀⟩

private theorem evalVal_of_stripLoans_bot {Ω : State} {ρ : HLLCEnv} {v : Val} {τ : Ty}
    (hb : v.stripLoans = .bot τ) :
    EvalValDefault Ω ρ v (some (defaultHLLCVal τ)) ∧
    EvalValWithPrev Ω ρ v (some (defaultHLLCVal τ)) (some (defaultHLLCVal τ)) := by
  induction v with
  | bot τ' => simp [Val.stripLoans] at hb; subst hb; exact ⟨.bot _, .bot _ _⟩
  | loanShr ℓ u ih =>
    obtain ⟨h₁, h₂⟩ := ih (by simpa [Val.stripLoans] using hb)
    exact ⟨.loanShr ℓ h₁, .loanShr ℓ h₂⟩
  | lit _ | sym _ _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.stripLoans] at hb

private theorem evalVal_of_stripLoans_loanMut {Ω : State} {ρ : HLLCEnv} {v : Val} {ℓ : Loan} {τ : Ty}
    (hb : v.stripLoans = .loanMut ℓ τ) :
    EvalValDefault Ω ρ v (some (defaultHLLCVal τ)) ∧
    EvalValWithPrev Ω ρ v (some (defaultHLLCVal τ)) (some (defaultHLLCVal τ)) := by
  induction v with
  | loanMut ℓ' τ' =>
    simp only [Val.stripLoans, Val.loanMut.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
    exact ⟨.loanMut _ _, .loanMut _ _ _⟩
  | loanShr ℓ' u ih =>
    obtain ⟨h₁, h₂⟩ := ih (by simpa [Val.stripLoans] using hb)
    exact ⟨.loanShr ℓ' h₁, .loanShr ℓ' h₂⟩
  | lit _ | sym _ _ | bot _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hb

theorem EnvState.WF.evalHoleOrVal_not_insideAbs {S : EnvState} (hS : S.WF) {h : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some v) (hnotRootBot : ∀ id, h = .id id → v.isBot = Bool.false)
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv ∧ EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  cases heval with
  | someHole _ hev =>
    obtain ⟨hv, hep, hevp⟩ := hS.evalHolePrev?_of_lookup hnotInAbs hlook hnotRootBot
    rw [hep] at hev
    exact ⟨hv, hev.det hevp, hevp⟩
  | noneHole hnone hev =>
    obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
    dsimp [holeToExprStateHLLC] at hnone
    rw [hlook, Option.map_some] at hnone
    generalize hstrip : v.stripLoans = w at hnone
    cases w with
    | bot τ₀ =>
      obtain ⟨hd, hp⟩ := evalVal_of_stripLoans_bot (Ω := S.Ω) (ρ := S.ρ) hstrip
      exact ⟨_, hev.det hd, hp⟩
    | loanMut ℓ₀ τ₀ =>
      obtain ⟨hd, hp⟩ := evalVal_of_stripLoans_loanMut (Ω := S.Ω) (ρ := S.ρ) hstrip
      exact ⟨_, hev.det hd, hp⟩
    | sym _ _ => contradiction
    | borrowMut _ u => cases u <;> simp [he_h] at hnone
    | _ => simp [he_h] at hnone

theorem holeToExprHLLC_eq_none_of_insideAbs {h : Hole} (hin : h.insideAbs = Bool.true) :
    holeToExprHLLC h = none := by
  induction h with
  | id _ => simp [Hole.insideAbs] at hin
  | abs _ _ => rfl
  | step _ δ ih => cases δ <;> simp [holeToExprHLLC, ih (by simpa [Hole.insideAbs] using hin)]

theorem EnvState.WF.evalHoleOrVal_borrowMut_not_insideAbs {S : EnvState} (hS : S.WF) {h : Hole}
    {ℓ₀ : Loan} {v : Val} {hv? : Option HLLC.Val}
    (hin : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some (.borrowMut ℓ₀ v))
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv ∧ EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  obtain ⟨hv, heq, hevp⟩ := hS.evalHolePrev?_of_lookup (h := .step h .borrowMut) (v := v) hin
    (by simp [State.lookup, hlook]) (fun _ hc => by cases hc)
  cases heval with
  | someHole _ hev =>
    change evalHolePrev? S.ρ h = some hv at heq
    rw [heq] at hev; exact ⟨hv, hev.det hevp, hevp⟩
  | noneHole hnone _ =>
    obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hin
    dsimp [holeToExprStateHLLC] at hnone; rw [hlook, Option.map_some] at hnone
    cases v <;> simp [Val.stripLoans, he_h] at hnone

theorem EnvState.WF.evalHoleOrVal_borrowMut_some {S : EnvState} (hS : S.WF) {h : Hole} {ℓ₀ : Loan}
    {v : Val} {hv? : Option HLLC.Val} (hlook : S.Ω.lookup h = some (.borrowMut ℓ₀ v))
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hv, heq, _⟩ := hS.evalHoleOrVal_borrowMut_not_insideAbs hin hlook heval
    exact ⟨hv, heq⟩
  | true =>
    cases heval with
    | someHole hsome hev =>
      have hnone_h := holeToExprHLLC_eq_none_of_insideAbs hin
      dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
      cases v with
      | sym σ τ =>
        obtain ⟨hv, hl⟩ := hS.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook (by simp [Val.containsSym])))
        cases hev; exact ⟨hv, hl⟩
      | _ => simp [Val.stripLoans, hnone_h] at hsome
    | noneHole _ hev =>
      obtain ⟨hv, hd⟩ := hS.evalValDefault_some (v := v)
        (fun σ hs => hS.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hs))))
        (fun ℓ hb => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
      exact ⟨hv, hev.det hd⟩

/-! ## 6. Hole-Update Coherence for `SharedLoansEvalPreserved` and `EnvState.ValCoherent` -/

theorem Hole.rootIdent?_eq_none_of_insideAbs {h : Hole} (hin : h.insideAbs = Bool.true) :
    h.rootIdent? = none := by
  induction h with
  | id _ => simp [Hole.insideAbs] at hin
  | abs _ _ => rfl
  | step _ _ ih => exact ih hin

theorem Hole.exists_rootIdent?_of_not_insideAbs {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ id_r, h.rootIdent? = some id_r := by
  induction h with
  | id id_r => exact ⟨id_r, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step _ _ ih => exact ih hnot

theorem Hole.uniqueAbsIn_of_update {Ω₁ Ω₂ : State} {h h' : Hole} {w : Val}
    (hupd : Ω₁.update h w = some Ω₂) (huniq : h'.UniqueAbsIn Ω₁) :
    h'.UniqueAbsIn Ω₂ := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    simp only [habs] at huniq ⊢
    unfold State.UniqueAbsAt at huniq ⊢
    have hmap := State.abs_map_absId_update hupd
    have hcnt : ∀ xs : List RegionAbs, xs.countP (fun B => B.absId == a) =
        (xs.map RegionAbs.absId).countP (· == a) := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [List.countP_cons, ih]
    rw [hcnt Ω₂.abs, hmap, ← hcnt Ω₁.abs]; exact huniq

theorem State.lookup_of_update_uniqueAbsIn {Ω₁ Ω₂ : State} {h : Hole} {w : Val}
    (hupd : Ω₁.update h w = some Ω₂) (huniq : h.UniqueAbsIn Ω₁) :
    Ω₂.lookup h = some w := by
  induction h generalizing w Ω₂ with
  | id id => simp only [State.update, Option.some.injEq] at hupd; subst hupd; simp [State.lookup]
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω₁.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA] at hupd
      split at hupd <;> try contradiction
      rename_i hlt; injection hupd with hΩ; subst hΩ
      simp [State.lookup, State.findAbs?_updateAbsVals_self hA, List.getElem?_set_self hlt]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> simp [State.lookup, ih hupd huniq]

theorem State.update_apply_of_insideAbs {Ω₁ Ω₂ : State} {h : Hole} {w : Val}
    (hin : h.insideAbs = Bool.true) (hupd : Ω₁.update h w = some Ω₂) (id : Ident) :
    Ω₂ id = Ω₁ id := by
  induction h generalizing w Ω₂ with
  | id _ => simp [Hole.insideAbs] at hin
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω₁.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA] at hupd; split at hupd <;> try contradiction
      injection hupd with hΩ; subst hΩ; rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hin hupd

theorem State.update_apply_ne_rootIdent? {Ω₁ Ω₂ : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω₁.update h w = some Ω₂) (hne : h.rootIdent? ≠ some id) :
    Ω₂ id = Ω₁ id := by
  induction h generalizing w Ω₂ with
  | id id' =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    exact State.set_ne _ _ (fun heq => hne (by simp [Hole.rootIdent?, heq]))
  | abs absId idx =>
    exact State.update_apply_of_insideAbs rfl hupd id
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd hne

theorem State.root_not_bot_of_step_lookup {Ω : State} {h₀ : Hole} {δ : ValStep} {id_r : Ident} {u : Val}
    (hroot : (Hole.step h₀ δ).rootIdent? = some id_r)
    (hlook : Ω.lookup (.step h₀ δ) = some u) :
    ∃ v₀, Ω id_r = some v₀ ∧ v₀.isBot = Bool.false := by
  change h₀.rootIdent? = some id_r at hroot
  have hparent : ∀ {h₁ δ₁ u₁}, Ω.lookup (.step h₁ δ₁) = some u₁ →
      ∃ p, Ω.lookup h₁ = some p ∧ p.isBot = Bool.false := fun {h₁ δ₁ u₁} hl => by
    cases δ₁ <;> simp only [State.lookup] at hl
    · split at hl <;> try contradiction
      rename_i v₀ v₁ hp; exact ⟨_, hp, rfl⟩
    · split at hl <;> try contradiction
      rename_i v₀ v₁ hp; exact ⟨_, hp, rfl⟩
    · split at hl <;> try contradiction
      rename_i v₀ τ₁ hp; exact ⟨_, hp, rfl⟩
    · split at hl <;> try contradiction
      rename_i v₀ τ₀ hp; exact ⟨_, hp, rfl⟩
    · split at hl <;> try contradiction
      rename_i ℓ v₀ hp; exact ⟨_, hp, rfl⟩
    · split at hl <;> try contradiction
      rename_i ℓ v₀ hp; exact ⟨_, hp, rfl⟩
  obtain ⟨p, hp, hnb⟩ := hparent hlook
  clear hlook δ u
  induction h₀ generalizing p with
  | id id' =>
    simp only [Hole.rootIdent?, Option.some.injEq] at hroot; subst hroot
    exact ⟨p, hp, hnb⟩
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₁ δ₁ ih =>
    obtain ⟨p₁, hp₁, hnb₁⟩ := hparent hp
    exact ih hroot p₁ hp₁ hnb₁

theorem badBorrowShrResTy_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan} {τ_ref : Ty}
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) (hlook : Ω.lookup h = some u) :
    u.badBorrowShrResTy ℓ τ_ref = 0 := by
  induction h generalizing u with
  | id id => exact hz.1 id u hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      have hAz : listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals = 0 :=
        list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hA))
      exact list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem (List.mem_of_getElem? hlook))
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have := ih hp; simp only [Val.badBorrowShrResTy] at this; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have := ih hp; simp only [Val.badBorrowShrResTy] at this; omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hp; cases hlook; have := ih hp; simpa [Val.badBorrowShrResTy] using this
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hp; cases hlook; have := ih hp; simpa [Val.badBorrowShrResTy] using this
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hp; cases hlook; have := ih hp; simpa [Val.badBorrowShrResTy] using this
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hp; cases hlook; have := ih hp; simpa [Val.badBorrowShrResTy] using this

theorem evalVal_frame_lt {S₁ S₂ : EnvState} {d : Nat}
    (hS₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ' z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ' →
      S₁.Ω.findSharedLoanVal? ℓ' = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ' = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv'))
    {x : Val} {hv : HLLC.Val} (heval : EvalVal S₁.Ω S₁.ρ x (some hv))
    (hx_sym : ∀ σ, x.containsSym σ = Bool.true → ¬ S₁.Ω.FreshSym σ)
    (hx_bor : ∀ ℓ', x.containsBorrowShrRes ℓ' = Bool.true → S₁.Ω.containsBorrowShrRes ℓ')
    (hx_bad : ∀ ℓ' τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ' τ_ref) S₁.Ω → x.badBorrowShrResTy ℓ' τ_ref = 0)
    (hx_depth : x.ty.astDepth ≤ d) :
    EvalVal S₂.Ω S₂.ρ x (some hv) := by
  induction x generalizing hv with
  | lit l => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .lit l
  | sym σ τ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval; rw [← hsym σ (hx_sym σ (by simp [Val.containsSym]))]; exact .sym σ τ
  | pair x₀ x₁ ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | @pair _ _ a? b? h₀ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .pair
        (ih₀ h₀ (fun σ h => hx_sym σ (by simp [Val.containsSym, h]))
          (fun ℓ' h => hx_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ' τ_r hz => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega))
        (ih₁ h₁ (fun σ h => hx_sym σ (by simp [Val.containsSym, h]))
          (fun ℓ' h => hx_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ' τ_r hz => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega))
  | left y τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .left τ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | right y τ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .right τ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | borrowMut ℓ y ih =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | borrowMut _ h₀ => exact .borrowMut ℓ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | loanShr ℓ y ih =>
    simp only [Val.ty] at hx_depth
    cases heval with
    | loanShr _ h₀ => exact .loanShr ℓ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) hx_depth)
  | borrowShr ℓ' τ_b =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | borrowShr _ hf hw =>
      obtain ⟨τ_ref, hz_l, hz_b⟩ := hS₁.wf_Ω.sharedLoansTyped ℓ'
      have hw_d := Ty.astDepth_eq_of_eqUpToRegions (eqUpToRegions_of_findSharedLoanVal? hz_l hf)
      have hτ_eq : EqUpToRegions τ_b τ_ref := Classical.byContradiction fun hnot => by
        have := hx_bad ℓ' τ_ref hz_b; simp [Val.badBorrowShrResTy, hnot] at this
      have hτ_d := Ty.astDepth_eq_of_eqUpToRegions hτ_eq
      obtain ⟨z₂', hf₂, hw₂⟩ := ih_lt ℓ' _ hv (by omega) (hx_bor ℓ' (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowShr τ_b hf₂ hw₂
  | borrowRes ℓ' τ_b =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with
    | borrowRes _ hf hw =>
      obtain ⟨τ_ref, hz_l, hz_b⟩ := hS₁.wf_Ω.sharedLoansTyped ℓ'
      have hw_d := Ty.astDepth_eq_of_eqUpToRegions (eqUpToRegions_of_findSharedLoanVal? hz_l hf)
      have hτ_eq : EqUpToRegions τ_b τ_ref := Classical.byContradiction fun hnot => by
        have := hx_bad ℓ' τ_ref hz_b; simp [Val.badBorrowShrResTy, hnot] at this
      have hτ_d := Ty.astDepth_eq_of_eqUpToRegions hτ_eq
      obtain ⟨z₂', hf₂, hw₂⟩ := ih_lt ℓ' _ hv (by omega) (hx_bor ℓ' (by simp [Val.containsBorrowShrRes])) hf hw
      exact .borrowRes τ_b hf₂ hw₂
  | bot _ | loanMut _ _ | ignored _ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval; cases heval; cases hout

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {xs : List α}
    (hnodup : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hfeq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnodup.1 ⟨b, hb', hfeq.symm⟩)
    · exact False.elim (hnodup.1 ⟨a, ha', hfeq⟩)
    · exact ih hnodup.2 ha' hb'

private theorem hole_update_findSharedLoan_step {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {u w_new : Val} {d : Nat}
    (hS₁ : S₁.WF) (huniq₂ : Ω₂.UniqueLoanShr)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (huniq_h : h.UniqueAbsIn S₁.Ω)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ' z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ' →
      S₁.Ω.findSharedLoanVal? ℓ' = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', Ω₂.findSharedLoanVal? ℓ' = some z₂' ∧ EvalVal Ω₂ ρ₂ z₂' (some hv'))
    (h_inner : ∀ ℓ z₁ hv, z₁.ty.astDepth ≤ d → S₁.Ω.containsBorrowShrRes ℓ →
      u.findSharedLoan? ℓ = some z₁ → EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      ∃ z₂, Ω₂.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal Ω₂ ρ₂ z₂ (some hv))
    (h_encl : h.insideSharedValue = Bool.false ∨
      (∀ hv_u, u.ty.astDepth ≤ d → EvalVal S₁.Ω S₁.ρ u (some hv_u) → EvalVal Ω₂ ρ₂ w_new (some hv_u))) :
    ∀ ℓ z₁ hv, z₁.ty.astDepth ≤ d → S₁.Ω.containsBorrowShrRes ℓ →
      S₁.Ω.findSharedLoanVal? ℓ = some z₁ → EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      ∃ z₂, Ω₂.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal Ω₂ ρ₂ z₂ (some hv) := by
  have hz_frame : ∀ {ℓ z₁ hv}, z₁.ty.astDepth ≤ d → S₁.Ω.findSharedLoanVal? ℓ = some z₁ →
      EvalVal S₁.Ω S₁.ρ z₁ (some hv) → EvalVal Ω₂ ρ₂ z₁ (some hv) := fun hd hf hev =>
    evalVal_frame_lt (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hS₁ hsym ih_lt hev
      (fun _ hs hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hs))
      (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf hb)
      (fun _ _ hz => badBorrowShrResTy_of_findSharedLoanVal? hz hf) hd
  induction h generalizing u w_new with
  | id id_r =>
    intro ℓ z₁ hv hd hbor hfind hev
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ)).mp hfind with
      ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
    · by_cases he : id' = id_r
      · subst he; rw [hlook] at hid'; injection hid' with hr; subst hr
        exact h_inner ℓ z₁ hv hd hbor hfr hev
      · refine ⟨z₁, (State.findSharedLoanVal?_eq_some_iff (huniq₂ ℓ)).mpr
          (.inl ⟨id', r₁, by rw [← hupd, State.set_ne _ _ he]; exact hid', hfr⟩), hz_frame hd hfind hev⟩
    · refine ⟨z₁, (State.findSharedLoanVal?_eq_some_iff (huniq₂ ℓ)).mpr
        (.inr ⟨B, by rw [← hupd]; exact hB, r₁, hr₁, hfr⟩), hz_frame hd hfind hev⟩
  | abs absId idx =>
    intro ℓ z₁ hv hd hbor hfind hev
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : S₁.Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A₀ =>
      simp only [hA] at hlook hupd
      split at hupd <;> try contradiction
      rename_i hlt
      rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ)).mp hfind with
        ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
      · refine ⟨z₁, (State.findSharedLoanVal?_eq_some_iff (huniq₂ ℓ)).mpr
          (.inl ⟨id', r₁, by injection hupd with hΩ; rw [← hΩ]; exact hid', hfr⟩), hz_frame hd hfind hev⟩
      · by_cases hb_eq : B.absId = absId
        · have hA_eq : A₀.absId = absId := eq_of_beq (@List.find?_some RegionAbs (fun A => A.absId == absId) _ _ hA)
          have hBA : B = A₀ := eq_of_nodup_map hS₁.wf_Ω.allUniqueAbs hB
            (List.mem_of_find?_eq_some hA) (hb_eq.trans hA_eq.symm)
          subst B
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr₁
          by_cases hi_eq : i = idx
          · subst hi_eq; rw [List.getElem?_eq_getElem hi] at hlook; injection hlook with hu; subst hu
            exact h_inner ℓ z₁ hv hd hbor hfr hev
          · refine ⟨z₁, (State.findSharedLoanVal?_eq_some_iff (huniq₂ ℓ)).mpr
              (.inr ⟨{ A₀ with vals := A₀.vals.set idx w_new }, ?_, A₀.vals[i], ?_, hfr⟩), hz_frame hd hfind hev⟩
            · injection hupd with hΩ; rw [← hΩ]
              exact List.mem_map.mpr ⟨A₀, List.mem_of_find?_eq_some hA, by simp [hA_eq]⟩
            · exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hi_eq), List.getElem?_eq_getElem hi])
        · refine ⟨z₁, (State.findSharedLoanVal?_eq_some_iff (huniq₂ ℓ)).mpr
            (.inr ⟨B, ?_, r₁, hr₁, hfr⟩), hz_frame hd hfind hev⟩
          injection hupd with hΩ; rw [← hΩ]
          exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hb_eq]⟩
  | step h₀ δ ih =>
    have huniq₀ : h₀.UniqueAbsIn S₁.Ω := huniq_h
    have huniq₀_₂ : h₀.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_update hupd huniq_h
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ u₁ hpair; injection hlook with hu; subst hu; simp only [hpair] at hupd
      have hlook₂ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      refine ih hpair hupd huniq₀ (fun ℓ z₁ hv hd hbor hfp hev => ?_) ?_
      · simp only [Val.findSharedLoan?] at hfp
        cases hf₀ : v₀.findSharedLoan? ℓ with
        | some z₀ => rw [hf₀] at hfp; cases hfp; exact h_inner ℓ z₁ hv hd hbor hf₀ hev
        | none =>
          rw [hf₀] at hfp; change u₁.findSharedLoan? ℓ = some z₁ at hfp
          have hfind₁ := State.findSharedLoanVal?_of_lookup (w := z₁) (hS₁.uniqueLoanShr ℓ) hpair huniq₀
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp])
          have hle₂ := lookup_countLoanShr_le_one (huniq₂ ℓ) hlook₂ huniq₀_₂
          have hpos₁ := Val.countLoanShr_pos_of_findSharedLoan? hfp
          have hw_none : w_new.findSharedLoan? ℓ = none :=
            Val.findSharedLoan?_eq_none_iff.mpr (by simp only [Val.countLoanShr] at hle₂; omega)
          exact ⟨z₁, State.findSharedLoanVal?_of_lookup (w := z₁) (huniq₂ ℓ) hlook₂ huniq₀_₂
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hw_none, hfp]),
            hz_frame hd hfind₁ hev⟩
      · refine h_encl.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hg hv_p hd_p hev_p => ?_)
        simp only [Val.ty, Ty.astDepth] at hd_p
        generalize hout : (some hv_p : Option HLLC.Val) = out at hev_p
        cases hev_p with
        | @pair _ _ a? b? h₀_ev h₁_ev =>
          cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
          subst hout
          exact .pair (hg _ (by omega) h₀_ev)
            (evalVal_frame_lt (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hS₁ hsym ih_lt h₁_ev
              (fun _ hs hfr => hfr (EnvState.containsSym_of_lookup hpair (by simp [Val.containsSym, hs])))
              (fun _ hb => containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hb]))
              (fun _ _ hz => by have := badBorrowShrResTy_of_lookup hz hpair; simp [Val.badBorrowShrResTy] at this; omega)
              (by omega))
    · split at hlook <;> try contradiction
      rename_i u₀ v₁ hpair; injection hlook with hu; subst hu; simp only [hpair] at hupd
      have hlook₂ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      refine ih hpair hupd huniq₀ (fun ℓ z₁ hv hd hbor hfp hev => ?_) ?_
      · simp only [Val.findSharedLoan?] at hfp
        cases hf₀ : u₀.findSharedLoan? ℓ with
        | some z₀ =>
          rw [hf₀] at hfp; cases hfp
          have hfind₁ := State.findSharedLoanVal?_of_lookup (w := z₁) (hS₁.uniqueLoanShr ℓ) hpair huniq₀
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀])
          exact ⟨z₁, State.findSharedLoanVal?_of_lookup (w := z₁) (huniq₂ ℓ) hlook₂ huniq₀_₂
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀]),
            hz_frame hd hfind₁ hev⟩
        | none => rw [hf₀] at hfp; exact h_inner ℓ z₁ hv hd hbor hfp hev
      · refine h_encl.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hg hv_p hd_p hev_p => ?_)
        simp only [Val.ty, Ty.astDepth] at hd_p
        generalize hout : (some hv_p : Option HLLC.Val) = out at hev_p
        cases hev_p with
        | @pair _ _ a? b? h₀_ev h₁_ev =>
          cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
          subst hout
          exact .pair
            (evalVal_frame_lt (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hS₁ hsym ih_lt h₀_ev
              (fun _ hs hfr => hfr (EnvState.containsSym_of_lookup hpair (by simp [Val.containsSym, hs])))
              (fun _ hb => containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hb]))
              (fun _ _ hz => by have := badBorrowShrResTy_of_lookup hz hpair; simp [Val.badBorrowShrResTy] at this; omega)
              (by omega))
            (hg _ (by omega) h₁_ev)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      refine ih hl hupd huniq₀ (fun ℓ z₁ hv hd hbor hfl hev => h_inner ℓ z₁ hv hd hbor hfl hev) ?_
      refine h_encl.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hg hv_l hd_l hev_l => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_l
      generalize hout : (some hv_l : Option HLLC.Val) = out at hev_l
      cases hev_l with
      | @left _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .left τ₁ (hg _ (by omega) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      refine ih hr hupd huniq₀ (fun ℓ z₁ hv hd hbor hfr hev => h_inner ℓ z₁ hv hd hbor hfr hev) ?_
      refine h_encl.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hg hv_r hd_r hev_r => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_r
      generalize hout : (some hv_r : Option HLLC.Val) = out at hev_r
      cases hev_r with
      | @right _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .right τ₀ (hg _ (by omega) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      refine ih hb hupd huniq₀ (fun ℓ z₁ hv hd hbor hfb hev => h_inner ℓ z₁ hv hd hbor hfb hev) ?_
      refine h_encl.imp (by simp [Hole.insideSharedValue, ValStep.isShared]) (fun hg hv_b hd_b hev_b => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_b
      cases hev_b with
      | borrowMut _ h₀_ev => exact .borrowMut ℓ₀ (hg _ (by omega) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      have hlook₂ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      have hg : ∀ hv_u, v₀.ty.astDepth ≤ d → EvalVal S₁.Ω S₁.ρ v₀ (some hv_u) → EvalVal Ω₂ ρ₂ w_new (some hv_u) := by
        rcases h_encl with hns | hg
        · simp [Hole.insideSharedValue, ValStep.isShared] at hns
        · exact hg
      refine ih hl hupd huniq₀ (fun ℓ z₁ hv hd hbor hfl hev => ?_)
        (.inr fun hv_l hd_l hev_l => by cases hev_l with | loanShr _ h₀_ev => exact .loanShr ℓ₀ (hg _ hd_l h₀_ev))
      simp only [Val.findSharedLoan?] at hfl
      by_cases hℓ : ℓ₀ == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfl; subst hfl
        have heq : ℓ₀ = ℓ := eq_of_beq hℓ; subst heq
        exact ⟨w_new, State.findSharedLoanVal?_of_lookup_loanShr (huniq₂ ℓ₀) hlook₂ huniq₀_₂, hg hv hd hev⟩
      · simp only [hℓ] at hfl; exact h_inner ℓ z₁ hv hd hbor hfl hev

theorem SharedLoansEvalPreserved.of_hole_update {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {u w_new : Val}
    (hS₁ : S₁.WF) (huniq₂ : Ω₂.UniqueLoanShr)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (huniq_h : h.UniqueAbsIn S₁.Ω)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (h_inner : ∀ ℓ z₁ hv, S₁.Ω.containsBorrowShrRes ℓ → u.findSharedLoan? ℓ = some z₁ →
      EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      (∀ ℓ' z' hv', z'.ty.astDepth < z₁.ty.astDepth → S₁.Ω.containsBorrowShrRes ℓ' →
        S₁.Ω.findSharedLoanVal? ℓ' = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
        ∃ z₂', Ω₂.findSharedLoanVal? ℓ' = some z₂' ∧ EvalVal Ω₂ ρ₂ z₂' (some hv')) →
      ∃ z₂, Ω₂.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal Ω₂ ρ₂ z₂ (some hv))
    (h_encl : h.insideSharedValue = Bool.false ∨
      (∀ hv_u, EvalVal S₁.Ω S₁.ρ u (some hv_u) →
        (∀ ℓ' z' hv', z'.ty.astDepth < u.ty.astDepth → S₁.Ω.containsBorrowShrRes ℓ' →
          S₁.Ω.findSharedLoanVal? ℓ' = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
          ∃ z₂', Ω₂.findSharedLoanVal? ℓ' = some z₂' ∧ EvalVal Ω₂ ρ₂ z₂' (some hv')) →
        EvalVal Ω₂ ρ₂ w_new (some hv_u))) :
    SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ } := by
  suffices hmain : ∀ d ℓ z₁ hv, z₁.ty.astDepth ≤ d → S₁.Ω.containsBorrowShrRes ℓ →
      S₁.Ω.findSharedLoanVal? ℓ = some z₁ → EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      ∃ z₂, Ω₂.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal Ω₂ ρ₂ z₂ (some hv) from
    fun ℓ z₁ hv hbor hf hev => hmain z₁.ty.astDepth ℓ z₁ hv (Nat.le_refl _) hbor hf hev
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih_d =>
    have ih_lt : ∀ ℓ' z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ' →
        S₁.Ω.findSharedLoanVal? ℓ' = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
        ∃ z₂', Ω₂.findSharedLoanVal? ℓ' = some z₂' ∧ EvalVal Ω₂ ρ₂ z₂' (some hv') :=
      fun ℓ' z' hv' hlt => ih_d z'.ty.astDepth hlt ℓ' z' hv' (Nat.le_refl _)
    exact hole_update_findSharedLoan_step hS₁ huniq₂ hlook hupd huniq_h hsym ih_lt
      (fun ℓ z₁ hv hd hbor hfu hev => h_inner ℓ z₁ hv hbor hfu hev (fun ℓ' z' hv' hlt => ih_lt ℓ' z' hv' (by omega)))
      (h_encl.imp id (fun hg hv_u hd hev => hg hv_u hev (fun ℓ' z' hv' hlt => ih_lt ℓ' z' hv' (by omega))))

theorem evalValWithPrev_root_of_hole_update_same {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {id_r : Ident} {u w_new v₁ v₂ : Val} {hv₀ : HLLC.Val}
    (hroot : h.rootIdent? = some id_r)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (hv₁ : S₁.Ω id_r = some v₁) (hv₂ : Ω₂ id_r = some v₂)
    (hlook_ρ : S₁.ρ.lookup? (identToHLLC id_r) = some hv₀)
    (hev₁ : EvalValWithPrev S₁.Ω S₁.ρ v₁ (some hv₀) (some hv₀))
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ })
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hw : ∀ hv_u, evalHolePrev? S₁.ρ h = some hv_u →
      EvalValWithPrev S₁.Ω S₁.ρ u (some hv_u) (some hv_u) →
      EvalValWithPrev Ω₂ ρ₂ w_new (some hv_u) (some hv_u)) :
    EvalValWithPrev Ω₂ ρ₂ v₂ (some hv₀) (some hv₀) := by
  induction h generalizing u w_new with
  | id id' =>
    simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
    subst hroot; rw [hv₁] at hlook; injection hlook with hu; subst hu
    rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
    exact hw hv₀ hlook_ρ hev₁
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id_r at hroot
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      refine ih hroot hp hupd (fun hv_p hep hevp => ?_)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? h₀_ev h₁_ev =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        exact .pair (hw _ (by simp [evalHolePrev?, hep, fstHLLCOpt]) h₀_ev)
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₁_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      refine ih hroot hp hupd (fun hv_p hep hevp => ?_)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? h₀_ev h₁_ev =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        exact .pair
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₀_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
          (hw _ (by simp [evalHolePrev?, hep, sndHLLCOpt]) h₁_ev)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      refine ih hroot hl hupd (fun hv_l hel hevl => ?_)
      generalize hout : (some hv_l : Option HLLC.Val) = out at hevl
      cases hevl with
      | @left _ _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .left τ₁ (hw _ (by simp [evalHolePrev?, hel, inlPrevHLLCOpt]) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      refine ih hroot hr hupd (fun hv_r her hevr => ?_)
      generalize hout : (some hv_r : Option HLLC.Val) = out at hevr
      cases hevr with
      | @right _ _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .right τ₀ (hw _ (by simp [evalHolePrev?, her, inrPrevHLLCOpt]) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      exact ih hroot hb hupd (fun hv_b heb hevb => by cases hevb with | borrowMut _ h₀ => exact .borrowMut ℓ₀ (hw _ heb h₀))
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih hroot hl hupd (fun hv_l hel hevl => by cases hevl with | loanShr _ h₀ => exact .loanShr ℓ₀ (hw _ hel h₀))

theorem valCoherent_of_hole_update_same {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {u w_new : Val}
    (hvc₁ : S₁.ValCoherent) (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ })
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hid_eq : ∀ id, ρ₂.lookup? (identToHLLC id) = S₁.ρ.lookup? (identToHLLC id))
    (hbot : ∀ id, h = .id id → w_new.isBot = Bool.false → u.isBot = Bool.false)
    (hw : ∀ hv_u, h.insideAbs = Bool.false → evalHolePrev? S₁.ρ h = some hv_u →
      EvalValWithPrev S₁.Ω S₁.ρ u (some hv_u) (some hv_u) →
      EvalValWithPrev Ω₂ ρ₂ w_new (some hv_u) (some hv_u)) :
    EnvState.ValCoherent { Ω := Ω₂, ρ := ρ₂ } := by
  intro id v₂ hv₂ hnb₂
  by_cases hroot : h.rootIdent? = some id
  · have hin : h.insideAbs = Bool.false := by
      cases hi : h.insideAbs
      · rfl
      · rw [Hole.rootIdent?_eq_none_of_insideAbs hi] at hroot; cases hroot
    have hv₁_ex : ∃ v₁, S₁.Ω id = some v₁ ∧ v₁.isBot = Bool.false := by
      cases h with
      | id id' =>
        simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
        subst hroot; rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
        exact ⟨u, hlook, hbot _ rfl hnb₂⟩
      | abs _ _ => simp [Hole.rootIdent?] at hroot
      | step h₀ δ => exact State.root_not_bot_of_step_lookup hroot hlook
    obtain ⟨v₁, hv₁, hnb₁⟩ := hv₁_ex
    obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hvc₁ id v₁ hv₁ hnb₁
    exact ⟨hv₀, (hid_eq id).trans hlook_ρ, evalValWithPrev_root_of_hole_update_same
      hroot hlook hupd hv₁ hv₂ hlook_ρ hev₁ hshr hsym (fun hv_u => hw hv_u hin)⟩
  · have hv₁ : S₁.Ω id = some v₂ := (State.update_apply_ne_rootIdent? hupd hroot) ▸ hv₂
    obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hvc₁ id v₂ hv₁ hnb₂
    exact ⟨hv₀, (hid_eq id).trans hlook_ρ,
      EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hev₁
        (fun σ hs => hsym σ (fun hf => hf (.inl ⟨id, v₂, hv₁, hs⟩)))
        (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hv₁ hb) hshr⟩

theorem RefreshIdentEnv.valCoherent {Ω_upd : State} {id₀ : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id₀ ρ ρ')
    (hother : ∀ id w, id ≠ id₀ → Ω_upd id = some w → w.isBot = Bool.false →
      ∃ hv, ρ.lookup? (identToHLLC id) = some hv ∧ EvalValWithPrev Ω_upd ρ w (some hv) (some hv))
    (hself : ∀ w, Ω_upd id₀ = some w → w.isBot = Bool.false →
      ∃ hv₀, EvalValWithPrev Ω_upd ρ w (ρ.lookup? (identToHLLC id₀)) (some hv₀)) :
    EnvState.ValCoherent { Ω := Ω_upd, ρ := ρ' } := by
  have hshr : SharedLoansEvalPreserved { Ω := Ω_upd, ρ := ρ } { Ω := Ω_upd, ρ := ρ' } :=
    SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => href.lookup?_symVar σ) (fun _ _ => rfl)
  intro id w hlook hnb
  by_cases heq : id = id₀
  · subst heq
    cases href with
    | active hlook' _ heval =>
      rw [hlook] at hlook'; injection hlook' with hw; subst hw
      obtain ⟨hv₀, hev₀⟩ := hself w hlook hnb
      cases heval.det hev₀
      let S₁ : EnvState := { Ω := Ω_upd, ρ := ρ }
      let S₂ : EnvState := { Ω := Ω_upd, ρ := ρ.set (identToHLLC id) hv₀ }
      have hshr₀ : SharedLoansEvalPreserved S₁ S₂ :=
        SharedLoansEvalPreserved.of_findSharedLoanVal?_eq
          (fun σ _ => HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_symVar id σ).symm (some hv₀))
          (fun _ _ => rfl)
      exact ⟨hv₀, by simp [HLLCEnv.setOpt],
        EvalValWithPrev.frame (S₁ := S₁) (S₂ := S₂) hev₀.self_of_some
          (fun σ _ => HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_symVar id σ).symm (some hv₀))
          (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hlook hb) hshr₀⟩
    | inactive hinact =>
      rcases hinact with hn | ⟨w', hlook', hbot⟩
      · rw [hlook] at hn; cases hn
      · rw [hlook] at hlook'; injection hlook' with hw; subst hw; rw [hnb] at hbot; cases hbot
  · obtain ⟨hv, hlook_ρ, hev⟩ := hother id w heq hlook hnb
    have hlook_ρ' : ρ'.lookup? (identToHLLC id) = some hv := by
      cases href with
      | active _ _ _ =>
        exact (HLLCEnv.lookup?_setOpt_of_ne ρ (mt identToHLLC_inj.mp heq) _).trans hlook_ρ
      | inactive _ => exact hlook_ρ
    exact ⟨hv, hlook_ρ',
      EvalValWithPrev.frame (S₁ := { Ω := Ω_upd, ρ := ρ }) (S₂ := { Ω := Ω_upd, ρ := ρ' }) hev
        (fun σ _ => href.lookup?_symVar σ)
        (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hlook hb) hshr⟩

theorem RefreshIdentEnv.preserves_valCoherent {Ω_upd : State} {id₀ : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id₀ ρ ρ')
    (hvc : EnvState.ValCoherent { Ω := Ω_upd, ρ := ρ }) :
    EnvState.ValCoherent { Ω := Ω_upd, ρ := ρ' } :=
  href.valCoherent (fun id w _ => hvc id w) (fun w hlook hnb => by
    obtain ⟨hv₀, hlook_ρ, hev₀⟩ := hvc id₀ w hlook hnb
    exact ⟨hv₀, hlook_ρ.symm ▸ hev₀⟩)

theorem RefreshHoleRootEnv.preserves_valCoherent {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ')
    (hvc : EnvState.ValCoherent { Ω := Ω_upd, ρ := ρ }) :
    EnvState.ValCoherent { Ω := Ω_upd, ρ := ρ' } := by
  cases href with
  | someRoot _ hr => exact hr.preserves_valCoherent hvc
  | noneRoot _ => exact hvc

theorem EnvState.ValCoherent.set_ident {Ω : State} {ρ : HLLCEnv} {id₀ : Ident} {w₀ : Val}
    {hv₀? : Option HLLC.Val}
    (hvc : EnvState.ValCoherent { Ω := Ω, ρ := ρ })
    (hno_shr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set id₀ w₀).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    (hw₀ : w₀.isBot = Bool.false →
      ∃ hv₀, hv₀? = some hv₀ ∧ EvalValWithPrev (Ω.set id₀ w₀) ρ w₀ (some hv₀) (some hv₀)) :
    EnvState.ValCoherent { Ω := Ω.set id₀ w₀, ρ := ρ.setOpt (identToHLLC id₀) hv₀? } := by
  have hsym : ∀ σ, (ρ.setOpt (identToHLLC id₀) hv₀?).lookup? (symVar σ) = ρ.lookup? (symVar σ) :=
    fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_symVar id₀ σ).symm hv₀?
  have hshr : SharedLoansEvalPreserved { Ω := Ω, ρ := ρ }
      { Ω := Ω.set id₀ w₀, ρ := ρ.setOpt (identToHLLC id₀) hv₀? } :=
    SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) hno_shr
  intro id w hlook hnb
  by_cases heq : id = id₀
  · subst heq
    have hlook₀ : (Ω.set id w₀) id = some w := hlook
    rw [State.set_self] at hlook₀; injection hlook₀ with hw; subst hw
    obtain ⟨hv₀, rfl, hev₀⟩ := hw₀ hnb
    let S₁ : EnvState := { Ω := Ω.set id w₀, ρ := ρ }
    let S₂ : EnvState := { Ω := Ω.set id w₀, ρ := ρ.set (identToHLLC id) hv₀ }
    have hshr₀ : SharedLoansEvalPreserved S₁ S₂ :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun _ _ => rfl)
    exact ⟨hv₀, by simp [HLLCEnv.setOpt],
      EvalValWithPrev.frame (S₁ := S₁) (S₂ := S₂) hev₀ (fun σ _ => hsym σ)
        (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hlook hb) hshr₀⟩
  · rw [State.set_ne _ _ heq] at hlook
    obtain ⟨hv, hlook_ρ, hev⟩ := hvc id w hlook hnb
    exact ⟨hv, (HLLCEnv.lookup?_setOpt_of_ne ρ (mt identToHLLC_inj.mp heq) hv₀?).trans hlook_ρ,
      EvalValWithPrev.frame (S₁ := { Ω := Ω, ρ := ρ })
        (S₂ := { Ω := Ω.set id₀ w₀, ρ := ρ.setOpt (identToHLLC id₀) hv₀? }) hev
        (fun σ _ => hsym σ) (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hlook hb) hshr⟩

theorem EnvState.ValCoherent.evalHolePrev?_of_lookup {S : EnvState} (hvc : S.ValCoherent)
    {h : Hole} {v : Val} (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some v) (hnotRootBot : ∀ id, h = .id id → v.isBot = Bool.false) :
    ∃ hv, evalHolePrev? S.ρ h = some hv ∧ EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  induction h generalizing v with
  | id id => exact hvc id v hlook (hnotRootBot id rfl)
  | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotInAbs
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hp
      obtain ⟨hv_p, hep, hevp⟩ := ih hnotInAbs hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀ _ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hep, fstHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ _ hp
      obtain ⟨hv_p, hep, hevp⟩ := ih hnotInAbs hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? _ h₁ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hep, sndHLLCOpt], h₁⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₁ hl
      obtain ⟨hv_l, hel, hevl⟩ := ih hnotInAbs hl (fun _ _ => rfl)
      generalize hout : (some hv_l : Option HLLC.Val) = out at hevl
      cases hevl with | @left _ _ _ a? h₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, hel, inlPrevHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₀ hr
      obtain ⟨hv_r, her, hevr⟩ := ih hnotInAbs hr (fun _ _ => rfl)
      generalize hout : (some hv_r : Option HLLC.Val) = out at hevr
      cases hevr with | @right _ _ _ a? h₀ =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact ⟨_, by simp [evalHolePrev?, her, inrPrevHLLCOpt], h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hb
      obtain ⟨hv_b, heb, hevb⟩ := ih hnotInAbs hb (fun _ _ => rfl)
      cases hevb with | borrowMut _ h₀ => exact ⟨hv_b, heb, h₀⟩
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ₀ _ hl
      obtain ⟨hv_l, hel, hevl⟩ := ih hnotInAbs hl (fun _ _ => rfl)
      cases hevl with | loanShr _ h₀ => exact ⟨hv_l, hel, h₀⟩

theorem holeUpdateVal?_of_hole_update {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {id_r : Ident} {u w_new v₂ : Val} {hv_w : HLLC.Val}
    (hvc₁ : S₁.ValCoherent) (hroot : h.rootIdent? = some id_r)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (hv₂ : Ω₂ id_r = some v₂)
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ })
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hw : EvalValWithPrev Ω₂ ρ₂ w_new (some hv_w) (some hv_w)) :
    ∃ hv₂, holeUpdateVal? S₁.ρ h hv_w = some (id_r, hv₂) ∧
      EvalValWithPrev Ω₂ ρ₂ v₂ (some hv₂) (some hv₂) := by
  induction h generalizing u w_new hv_w with
  | id id' =>
    simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
    subst hroot; rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
    exact ⟨hv_w, rfl, hw⟩
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id_r at hroot
    have hin : h₀.insideAbs = Bool.false := by
      cases hi : h₀.insideAbs
      · rfl
      · rw [Hole.rootIdent?_eq_none_of_insideAbs hi] at hroot; cases hroot
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? _ h₁_ev =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; simp only [holeUpdateVal?, hep]
        exact ih hroot hp hupd (.pair (prev? := some (.pair hv_w _)) hw
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₁_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr))
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with
      | @pair _ _ _ a? b? h₀_ev _ =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout; simp only [holeUpdateVal?, hep]
        exact ih hroot hp hupd (.pair (prev? := some (.pair _ hv_w))
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₀_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr) hw)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih hroot hl hupd (.left (prev? := some (.inl hv_w)) τ₁ hw)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      exact ih hroot hr hupd (.right (prev? := some (.inr hv_w)) τ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      exact ih hroot hb hupd (.borrowMut ℓ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih hroot hl hupd (.loanShr ℓ₀ hw)

theorem EvalVal.congr_sym_all {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {w : Val} {out : Option HLLC.Val}
    (h : EvalVal Ω ρ₀ w out) (hsym : ∀ σ, ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) :
    EvalVal Ω ρ₁ w out := by
  induction h with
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

theorem EvalValWithPrev.congr_sym_all {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {w : Val}
    {prev? out : Option HLLC.Val} (h : EvalValWithPrev Ω ρ₀ w prev? out)
    (hsym : ∀ σ, ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) :
    EvalValWithPrev Ω ρ₁ w prev? out := by
  induction h with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hsym σ]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hf hev => exact .borrowShr τ p hf (hev.congr_sym_all hsym)
  | borrowRes τ p hf hev => exact .borrowRes τ p hf (hev.congr_sym_all hsym)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem holeUpdateVal?_rootIdent? {ρ : HLLCEnv} {h : Hole} {rhs : HLLC.Val}
    {id₀ : Ident} {hv_upd : HLLC.Val}
    (hup : holeUpdateVal? ρ h rhs = some (id₀, hv_upd)) :
    h.rootIdent? = some id₀ := by
  induction h generalizing rhs with
  | id x => simp only [holeUpdateVal?, Option.some.injEq, Prod.mk.injEq] at hup; simp [Hole.rootIdent?, hup.1]
  | abs _ _ => simp [holeUpdateVal?] at hup
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id₀
    cases δ <;> simp only [holeUpdateVal?] at hup
    · split at hup; exact ih hup; cases hup
    · split at hup; exact ih hup; cases hup
    · exact ih hup
    · exact ih hup
    · exact ih hup
    · exact ih hup

theorem applyHoleUpdateEnv_valCoherent {S₁ : EnvState} {Ω₂ : State}
    {h : Hole} {u w_new : Val} {hv_w : HLLC.Val}
    (hvc₁ : S₁.ValCoherent) (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (hshr₀ : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := S₁.ρ })
    (hw : EvalValWithPrev Ω₂ S₁.ρ w_new (some hv_w) (some hv_w)) :
    EnvState.ValCoherent { Ω := Ω₂, ρ := applyHoleUpdateEnv S₁.ρ h (some hv_w) } := by
  have hsym' := applyHoleUpdateEnv_lookup?_symVar S₁.ρ h (some hv_w)
  intro id v₂ hv₂ hnb₂
  by_cases hroot : h.rootIdent? = some id
  · obtain ⟨hv₂', hhu, hev₂⟩ := holeUpdateVal?_of_hole_update (ρ₂ := S₁.ρ)
      hvc₁ hroot hlook hupd hv₂ hshr₀ (fun _ _ => rfl) hw
    exact ⟨hv₂', by simp [applyHoleUpdateEnv, hhu], hev₂.congr_sym_all hsym'⟩
  · have hv₁ : S₁.Ω id = some v₂ := (State.update_apply_ne_rootIdent? hupd hroot) ▸ hv₂
    obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hvc₁ id v₂ hv₁ hnb₂
    have hid_eq : (applyHoleUpdateEnv S₁.ρ h (some hv_w)).lookup? (identToHLLC id) = some hv₀ := by
      unfold applyHoleUpdateEnv; simp only [Option.bind_some]
      cases hhu : holeUpdateVal? S₁.ρ h hv_w with
      | none => exact hlook_ρ
      | some p =>
        have hne : identToHLLC id ≠ identToHLLC p.1 :=
          mt identToHLLC_inj.mp (fun he => hroot (he ▸ holeUpdateVal?_rootIdent? hhu))
        simpa [HLLCEnv.lookup?_set, hne] using hlook_ρ
    exact ⟨hv₀, hid_eq,
      (EvalValWithPrev.frame (S₁ := S₁) (S₂ := { Ω := Ω₂, ρ := S₁.ρ }) hev₁
        (fun _ _ => rfl) (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hv₁ hb)
        hshr₀).congr_sym_all hsym'⟩

theorem evalValWithPrev_root_of_hole_update_evalVal {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {id_r : Ident} {u w_new v₂ : Val} {hv_w : HLLC.Val}
    (hvc₁ : S₁.ValCoherent) (hroot : h.rootIdent? = some id_r)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (hv₂ : Ω₂ id_r = some v₂)
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ })
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hid_eq : ρ₂.lookup? (identToHLLC id_r) = S₁.ρ.lookup? (identToHLLC id_r))
    (hw : EvalValWithPrev Ω₂ ρ₂ w_new (evalHolePrev? S₁.ρ h) (some hv_w)) :
    ∃ hv₂, EvalValWithPrev Ω₂ ρ₂ v₂ (ρ₂.lookup? (identToHLLC id_r)) (some hv₂) := by
  induction h generalizing u w_new hv_w with
  | id id' =>
    simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
    subst hroot; rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
    exact ⟨hv_w, hid_eq.symm ▸ hw⟩
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id_r at hroot
    have hin : h₀.insideAbs = Bool.false := by
      cases hi : h₀.insideAbs
      · rfl
      · rw [Hole.rootIdent?_eq_none_of_insideAbs hi] at hroot; cases hroot
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? _ h₁_ev =>
        rcases a? with _ | a <;> rcases b? with _ | b <;>
          simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        refine ih (hv_w := .pair hv_w b) hroot hp hupd ?_
        change EvalValWithPrev Ω₂ ρ₂ w_new (fstHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_w) at hw
        rw [hep] at hw ⊢; exact .pair hw
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₁_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀_ev _ =>
        rcases a? with _ | a <;> rcases b? with _ | b <;>
          simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        refine ih (hv_w := .pair a hv_w) hroot hp hupd ?_
        change EvalValWithPrev Ω₂ ρ₂ w_new (sndHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_w) at hw
        rw [hep] at hw ⊢; exact .pair
          (EvalValWithPrev.frame (S₂ := { Ω := Ω₂, ρ := ρ₂ }) h₀_ev
            (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
          hw
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih (hv_w := .inl hv_w) hroot hl hupd (.left τ₁ hw)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      exact ih (hv_w := .inr hv_w) hroot hr hupd (.right τ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      exact ih (hv_w := hv_w) hroot hb hupd (.borrowMut ℓ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih (hv_w := hv_w) hroot hl hupd (.loanShr ℓ₀ hw)

theorem ResolvePlace.rootIdent?_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.rootIdent? = some (.var p.rootVar) ∧ h.insideSharedValue = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → h.rootIdent? = some (.var p.rootVar) ∧ h.insideSharedValue = Bool.false)
    (fun k p h _ => k ≠ .imm → h.rootIdent? = some (.var p.rootVar) ∧ h.insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ _ _ _ ih hk'; obtain ⟨h₁, h₂⟩ := ih hk'; exact ⟨h₁, h₂⟩
  · intro _ _ _ _ _ _ _ _ ih hk'; obtain ⟨h₁, h₂⟩ := ih hk'; exact ⟨h₁, h₂⟩
  · intro _ _ _ _ _ _ _ ih hk'; obtain ⟨h₁, h₂⟩ := ih hk'; exact ⟨h₁, h₂⟩
  · intro _ _ _ _ _ _ _ ih hk'; obtain ⟨h₁, h₂⟩ := ih hk'; exact ⟨h₁, h₂⟩
  · intro _ _ _ _ _ _ _ _ ih hk'; obtain ⟨h₁, h₂⟩ := ih hk'; exact ⟨h₁, h₂⟩
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

end LeanDev.LLBCSharp
