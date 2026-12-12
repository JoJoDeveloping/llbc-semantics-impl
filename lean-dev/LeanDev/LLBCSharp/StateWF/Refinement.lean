/-
  Preservation of `State.WF` and `EnvState.WF` Across HLLC Refinement (`StateRelHLLC`, `StateRelEnv`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.StateWF.RefinementLoanShr
import LeanDev.LLBCSharp.StateWF.RefinementReborrow

namespace LeanDev.LLBCSharp

/-! ## Environment Borrow-Loan Matching (`State.EnvBorrowsHaveLoan`) -/

/-- Every `.borrowShr` or `.borrowRes` stored in the environment `Ω.env` has a matching
    `.loanShr ℓ` somewhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.EnvBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

private theorem ProjOutput.borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (hproj : ProjOutput Ω τ v A) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ | «mut» _ _ _ | symProj _ _ _ _ => simp [Val.containsBorrowShrRes] at hb
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ v_in, by simp, by simp [Val.containsLoanShr]⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputList.borrowShrRes_has_loanShr {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutputList Ω (ps.map Prod.snd) vs A) :
    ∀ {x v}, (x, v) ∈ (ps.map Prod.fst).zip vs → ∀ {ℓ}, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ p ∈ ps, ∃ ρ ∈ p.2.allRegions, ∃ u ∈ (A ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A with
  | nil => intro _ _ hm; simp at hm
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rename_i v₀ vs' A₀ A₁ _
      intro x v hm ℓ hb
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
        obtain ⟨ρ, hρ, u, hu, hls⟩ := hhd.borrowShrRes_has_loanShr hb
        exact ⟨p, .head _, ρ, hρ, u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ, hρ, u, hu, hls⟩ := ih htl hmem hb
        exact ⟨q, .tail _ hq, ρ, hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputNested.borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | base h => exact h.borrowShrRes_has_loanShr hb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩
  | refMutNested _ _ _ _ _ _ => simp [Val.containsBorrowShrRes] at hb

private theorem ProjOutputNestedList.borrowShrRes_has_loanShr {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNestedList Ω (ps.map Prod.snd) vs A_main A_pipe) :
    ∀ {x v}, (x, v) ∈ (ps.map Prod.fst).zip vs → ∀ {ℓ}, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ p ∈ ps, ∃ ρ ∈ p.2.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A_main A_pipe with
  | nil => intro _ _ hm; simp at hm
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rename_i v₀ vs' A₀ A₁ P₀ P₁ _
      intro x v hm ℓ hb
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
        obtain ⟨ρ, hρ, u, hu, hls⟩ := hhd.borrowShrRes_has_loanShr hb
        exact ⟨p, .head _, ρ, hρ, u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ, hρ, u, hu, hls⟩ := ih htl hmem hb
        exact ⟨q, .tail _ hq, ρ, hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputDag.borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ =>
    simp [Val.containsBorrowShrRes] at hb
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ (Val.mkSym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ v_in, by simp, by simp [Val.containsLoanShr]⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputDagList.borrowShrRes_has_loanShr {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω (ps.map Prod.snd) vs A_main A_pipe) :
    ∀ {x v}, (x, v) ∈ (ps.map Prod.fst).zip vs → ∀ {ℓ}, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ p ∈ ps, ∃ ρ ∈ p.2.allRegions, ∃ u ∈ (A_main ρ).1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A_main A_pipe with
  | nil => intro _ _ hm; simp at hm
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl _ =>
      intro x v hm ℓ hb
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
        obtain ⟨ρ, hρ, u, hu, hls⟩ := hhd.borrowShrRes_has_loanShr hb
        exact ⟨p, .head _, ρ, hρ, u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ, hρ, u, hu, hls⟩ := ih htl hmem hb
        exact ⟨q, .tail _ hq, ρ, hρ, u, List.mem_append_right _ hu, hls⟩

private theorem State.bindBotVars_get_bot_or {Ω : State} {ls : List (Var × Ty)}
    {id : Ident} {w : Val} (hg : (Ω.bindBotVars ls) id = some w) :
    (∃ τ, w = .bot τ) ∨ Ω id = some w := by
  induction ls generalizing Ω with
  | nil => exact .inr hg
  | cons p rest ih =>
    rcases ih hg with hb | hs
    · exact .inl hb
    · by_cases he : id = .var p.1
      · subst he; rw [State.set_self] at hs; cases hs; exact .inl ⟨p.2, rfl⟩
      · rw [State.set_ne _ _ he] at hs; exact .inr hs

private theorem State.bindVars_get_mem_or {Ω : State} {kvs : List (Var × Val)}
    {id : Ident} {w : Val} (hg : (Ω.bindVars kvs) id = some w) :
    (∃ x, id = .var x ∧ (x, w) ∈ kvs) ∨ Ω id = some w := by
  induction kvs generalizing Ω with
  | nil => exact .inr hg
  | cons p rest ih =>
    rcases ih hg with ⟨x, hidx, hmem⟩ | hs
    · exact .inl ⟨x, hidx, .tail _ hmem⟩
    · by_cases he : id = .var p.1
      · subst he; rw [State.set_self] at hs; cases hs; exact .inl ⟨p.1, rfl, .head _⟩
      · rw [State.set_ne _ _ he] at hs; exact .inr hs

theorem InitSym.envBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan := by
  cases hinit with
  | mk hlen _ _ hparams _ _ hA_in _ _ _ _ _ _ _ _ =>
    intro id v ℓ hid hb
    dsimp only [FunDecl.initSymState] at hid
    rw [State.pushAbsList_apply] at hid
    by_cases hret : id = .var fd.retVar
    · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.containsBorrowShrRes] at hb
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
      · simp [Val.containsBorrowShrRes] at hb
      · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
        · obtain ⟨p, hp, ρ, hρ, u, hu, hls⟩ := ProjOutputList.borrowShrRes_has_loanShr hparams hmem hb
          right
          rw [FunDecl.initSymState_abs, hA_in]
          by_cases hst : ρ = staticRegion
          · subst hst
            exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
              List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
          · have hreg := hparams_regs p hp ρ ((Ty.mem_nonStaticRegions_iff ρ p.2).mpr ⟨hρ, hst⟩)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hreg
            let aid := absIds[i]'(hlen ▸ hi)
            exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨(aid, fd.regions[i]),
              List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, hlen, Nat.min_self]; exact hi, by simp [aid]⟩, rfl⟩),
              List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
        · simp [State.empty, State.get?] at hemp
  | mkNested _ _ _ _ _ _ hparams _ _ hA_in _ _ _ _ _ _ _ =>
    intro id v ℓ hid hb
    dsimp only [FunDecl.initSymState] at hid
    rw [State.pushAbsList_apply] at hid
    by_cases hret : id = .var fd.retVar
    · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.containsBorrowShrRes] at hb
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
      · simp [Val.containsBorrowShrRes] at hb
      · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
        · obtain ⟨p, hp, ρ, hρ, u, hu, hls⟩ :=
            ProjOutputNestedList.borrowShrRes_has_loanShr hparams hmem hb
          right
          rw [FunDecl.initSymState_abs, hA_in]
          by_cases hst : ρ = staticRegion
          · subst hst
            exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
              List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
          · have hreg := hparams_regs p hp ρ ((Ty.mem_nonStaticRegions_iff ρ p.2).mpr ⟨hρ, hst⟩)
            by_cases hni : fd.nestedInnerRegions.contains ρ
            · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
                dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩),
                List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
            · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
                dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩),
                List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
        · simp [State.empty, State.get?] at hemp

theorem InitSymDag.envBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan := by
  cases hinit with
  | mk _ _ _ _ _ _ hparams _ _ hA_in _ _ _ _ _ _ =>
    intro id v ℓ hid hb
    dsimp only [FunDecl.initSymState] at hid
    rw [State.pushAbsList_apply] at hid
    by_cases hret : id = .var fd.retVar
    · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.containsBorrowShrRes] at hb
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
      · simp [Val.containsBorrowShrRes] at hb
      · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
        · obtain ⟨p, hp, ρ, hρ, u, hu, hls⟩ :=
            ProjOutputDagList.borrowShrRes_has_loanShr hparams hmem hb
          right
          rw [FunDecl.initSymState_abs, hA_in]
          by_cases hst : ρ = staticRegion
          · subst hst
            exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
              List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
          · have hreg := hparams_regs p hp ρ ((Ty.mem_nonStaticRegions_iff ρ p.2).mpr ⟨hρ, hst⟩)
            by_cases hni : fd.nestedInnerRegionsDag.contains ρ
            · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
                dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩),
                List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
            · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ, hreg, by
                dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩),
                List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
        · simp [State.empty, State.get?] at hemp

private theorem State.containsLoanShr_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w' =>
    obtain ⟨_, ⟨id, v⟩, _, hEq, hfz, _⟩ := List.findSome?_eq_some_iff.mp henv
    have hm : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env := by
      rw [hEq]; simp
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  | none =>
    rw [henv] at hf
    obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, v, _, hEqv, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
    exact .inr ⟨A, by rw [hEqA]; simp, List.any_eq_true.mpr ⟨v, by rw [hEqv]; simp,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

private theorem State.containsLoanShr_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    {ℓ : Loan} (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hle : u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ))
    (hls : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ :=
  (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
    (State.AnyValTree.to_update_le hlook hupd huniq hle
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mp hls))

private theorem State.containsLoanShr_of_lookup_borrowShrRes {Ω : State} {h : Hole} {v : Val}
    {ℓ : Loan} (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) (hno : Ω.EnvBorrowsHaveLoan) :
    Ω.containsLoanShr ℓ := by
  obtain ⟨Ω₁, hupd, _⟩ := State.update_lookup_self hlook v
  obtain ⟨id, v₀, _, hid, _, hle, _⟩ := (state_update_hole_balance
    (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd
    (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
  have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
  exact hno id v₀ ℓ hid (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))

private theorem State.envBorrowsHaveLoan_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hno : Ω.EnvBorrowsHaveLoan) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hsrc : ∀ ℓ, h.insideAbs = Bool.false → w.containsBorrowShrRes ℓ = Bool.true →
      Ω.containsLoanShr ℓ)
    (hkeep : ∀ ℓ, Ω'.containsBorrowShrRes ℓ →
      u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ)) :
    Ω'.EnvBorrowsHaveLoan := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countBorrowShrRes 0) hlook hupd huniq
  intro id v' ℓ hid hb
  have hbsr' : Ω'.containsBorrowShrRes ℓ := .inl ⟨id, v', hid, hb⟩
  have hls_Ω : Ω.containsLoanShr ℓ := by
    cases hin : h.insideAbs with
    | true =>
      obtain ⟨henv, _, _⟩ := ht hin
      have hid₀ : Ω id = some v' := by simpa [State.get?, henv] using hid
      exact hno id v' ℓ hid₀ hb
    | false =>
      obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hin
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid; cases hid
        have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ
        · exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
        · exact hsrc ℓ hin (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid
        exact hno id v' ℓ hid hb
  exact State.containsLoanShr_of_hole_update hlook hupd huniq (hkeep ℓ hbsr') hls_Ω

private theorem Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor {v : Val}
    (h : v.canEndMutBor = Bool.true) (ℓ : Loan) : v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih => simpa [Val.treeSum, fLoanShr] using ih h
  | pair _ _ iha ihb =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at h
    simp [Val.treeSum, iha h.1, ihb h.2]
  | loanShr _ _ _ => simp [Val.canEndMutBor] at h

private theorem Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut {v : Val}
    (h : v.canSplitPendingMut = Bool.true) (ℓ : Loan) : v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih => simpa [Val.treeSum, fLoanShr] using ih h
  | pair _ _ iha ihb =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at h
    simp [Val.treeSum, iha h.1, ihb h.2]
  | loanShr _ _ _ => simp [Val.canSplitPendingMut] at h

private theorem ReleaseAbsValsI.vals_no_loanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) {z : Val} (hz : z ∈ vs) (ℓ : Loan) :
    z.containsLoanShr ℓ = Bool.false := by
  induction hrel with
  | nil => cases hz
  | plain hplain _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this z hplain
    · exact ih htl
  | sharedBorrow _ _ ih => rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl
  | mutBorrow _ _ _ _ _ hv' _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
      have hpi : ∀ u : Val, u.isPlainOrIgnored = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; cases u <;> first | rfl | exact hp _ hu
      simpa [Val.containsLoanShr] using hpi _ hv'
    · exact ih htl

private theorem ReleaseAbsValsI.get?_cases {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) {id : Ident} {w : Val}
    (hg : Ω' id = some w) :
    Ω₀ id = some w ∨
    (∃ u σ τ ℓ, id = .unnamed u ∧ (w = .borrowMut ℓ (.sym σ τ) ∨ w = .borrowMut ℓ (.symB σ τ))) ∨
    (∃ u ℓ τ, id = .unnamed u ∧ (u, ℓ, τ) ∈ shrPairs ∧ w = .borrowShr ℓ τ) := by
  induction hrel with
  | nil => exact .inl hg
  | plain _ _ ih => exact ih hg
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ hfresh _ ih =>
    rcases ih hg with hg' | hmut | ⟨u, ℓ, τ, hid, hm, hw⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr ⟨u, ℓ, τ, hid, .tail _ hm, hw⟩)
  | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .inl rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)

private theorem ReleaseAbsValsI.to_containsLoanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) {ℓ : Loan}
    (hls : Ω₀.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hls
  | plain _ _ ih => exact ih hls
  | @sharedBorrow _ _ _ _ _ u _ _ hfresh _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrow _ _ _ _ _ u _ _ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA

private theorem ReleaseAbsProjsI.get?_eq {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (id : Ident) :
    Ω' id = Ω id := by
  induction hrel with
  | nil _ => rfl
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    simpa [State.updateAbsProjs_apply] using ih

private theorem ReleaseAbsProjsI.to_containsLoanShr {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {ℓ : Loan}
    (hls : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil _ => exact hls
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    rcases hls with ⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, by simpa [State.updateAbsProjs_apply] using hid, hc⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      split <;> simpa [RegionAbs.containsLoanShr] using hc

private theorem BindShrReleasesITree.findSharedLoanVal?_of_mem {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : ContITree E R}
    (hshr : BindShrReleasesITree Ω_rem shrPairs k k_shr)
    {q : Unnamed × Loan × Ty} (hq : q ∈ shrPairs) :
    ∃ w, Ω_rem.findSharedLoanVal? q.2.1 = some w := by
  induction hshr with
  | nil _ => cases hq
  | @cons _ _ _ _ _ _ _ he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hm
    · cases he with | borrowShr _ hfind _ => exact ⟨_, hfind⟩
    · exact ih hm

private theorem State.containsLoanShr_resolvePendingLoanProjs_iff {Ω : State} {ℓ₀ : Loan}
    {σ_new : SymId} {ℓ : Loan} :
    (Ω.resolvePendingLoanProjs ℓ₀ σ_new).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  constructor
  · rintro (⟨id, v, hid, hc⟩ | ⟨B', hB', hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact .inr ⟨B, hB, hc⟩
  · rintro (⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc⟩

private theorem State.containsLoanShr_removeWaitsOnAll_iff {Ω : State} {aid : AbsId} {ℓ : Loan} :
    (Ω.removeWaitsOnAll aid).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  constructor
  · rintro (⟨id, v, hid, hc⟩ | ⟨B', hB', hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact .inr ⟨B, hB, hc⟩
  · rintro (⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hc⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc⟩

private theorem ReleaseAbsValsNestedI.abs_mem {projs : List AbsProj} {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {B' : RegionAbs} (hB' : B' ∈ Ω'.abs) :
    ∃ B ∈ Ω₀.abs, B.absId = B'.absId ∧ B.vals = B'.vals := by
  induction hrel generalizing B' with
  | nil => exact ⟨B', hB', rfl, rfl⟩
  | plain _ _ ih => exact ih hB'
  | sharedBorrow _ _ ih => exact ih hB'
  | mutBorrow _ _ _ _ _ _ _ ih => exact ih hB'
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    obtain ⟨B₁, hB₁, hid₁, hvals₁⟩ := ih hB'
    simp only [State.resolvePendingLoanProjs, List.mem_map] at hB₁
    obtain ⟨B, hB, rfl⟩ := hB₁
    exact ⟨B, hB, hid₁, hvals₁⟩

private theorem ReleaseAbsValsNestedI.vals_no_loanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {z : Val} (hz : z ∈ vs) (ℓ : Loan) :
    z.containsLoanShr ℓ = Bool.false := by
  induction hrel with
  | nil => cases hz
  | plain hplain _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this z hplain
    · exact ih htl
  | sharedBorrow _ _ ih => rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl
  | mutBorrow _ _ _ _ _ hv' _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
      have hpi : ∀ u : Val, u.isPlainOrIgnored = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; cases u <;> first | rfl | exact hp _ hu
      simpa [Val.containsLoanShr] using hpi _ hv'
    · exact ih htl
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl

private theorem ReleaseAbsValsNestedI.get?_cases {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {id : Ident} {w : Val} (hg : Ω' id = some w) :
    Ω₀ id = some w ∨
    (∃ u σ τ ℓ, id = .unnamed u ∧ (w = .borrowMut ℓ (.sym σ τ) ∨ w = .borrowMut ℓ (.symB σ τ))) ∨
    (∃ u ℓ τ, id = .unnamed u ∧ (u, ℓ, τ) ∈ shrPairs ∧ w = .borrowShr ℓ τ) := by
  induction hrel with
  | nil => exact .inl hg
  | plain _ _ ih => exact ih hg
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ hfresh _ ih =>
    rcases ih hg with hg' | hmut | ⟨u, ℓ, τ, hid, hm, hw⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr ⟨u, ℓ, τ, hid, .tail _ hm, hw⟩)
  | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .inl rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)
  | @mutBorrowPending Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ hfreshAnon _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · change (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))) id = some w at hg'
      by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inl ⟨u₀, σ_new, τ_in, ℓ₀, rfl, .inr rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)

private theorem ReleaseAbsValsNestedI.to_containsLoanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs) {ℓ : Loan}
    (hls : Ω₀.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hls
  | plain _ _ ih => exact ih hls
  | @sharedBorrow _ _ _ _ _ u _ _ _ hfresh _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrow _ _ _ _ _ u _ _ _ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrowPending _ _ _ u _ _ _ _ _ _ _ _ hfreshAnon _ _ _ _ ih =>
    apply ih
    refine State.containsLoanShr_resolvePendingLoanProjs_iff.mpr ?_
    rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA

private theorem splitPendingByTy_treeSum_fLoanShr_of_canEndMutBor (R : List RegionVar)
    {v : Val} (τ : Ty) (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    (splitPendingByTy R v τ).1.treeSum (fLoanShr ℓ) = 0 := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.treeSum, fLoanShr] <;>
      first | rfl | (split <;> simp [Val.treeSum, fLoanShr])
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canEndMutBor] at hv
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
      simpa [splitPendingByTy, Val.treeSum, fLoanShr] using ih τ₀ hw
    | _ => simp [splitPendingByTy, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hv]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
      simpa [splitPendingByTy, Val.treeSum, fLoanShr] using ih τ₁ hw
    | _ => simp [splitPendingByTy, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    cases τ with
    | pair τ₀ τ₁ =>
      simp [splitPendingByTy, Val.treeSum, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
    | _ => simp [splitPendingByTy, Val.treeSum, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hv.1, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hv.2]
  | borrowMut ℓ' w ih =>
    have hw : w.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]
      split
      · exact ih τ' hw
      · simpa [Val.treeSum, fLoanShr] using ih τ' hw
    | _ => simp [splitPendingByTy, Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hw]

private theorem splitPendingByTy_countBorrowShrRes_le (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ : Loan) :
    (splitPendingByTy R v τ).1.countBorrowShrRes ℓ ≤ v.countBorrowShrRes ℓ := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy, Val.countBorrowShrRes]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTy, Val.countBorrowShrRes] using ih τ₀
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTy, Val.countBorrowShrRes] using ih τ₁
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, Val.countBorrowShrRes]
      have h₀ := ih₀ τ₀
      have h₁ := ih₁ τ₁
      omega
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]
      split
      · simpa [Val.countBorrowShrRes] using ih τ'
      · simpa [Val.countBorrowShrRes] using ih τ'
    | _ => simp [splitPendingByTy]
  | loanShr _ w _ =>
    cases τ <;> simp [splitPendingByTy]

private theorem treeSum_fLoanShr_zero_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) : v.treeSum (fLoanShr ℓ) = 0 := by
  induction v <;> simp_all [Val.isPlainVal, Val.treeSum, fLoanShr]

private theorem freezeStatic_containsLoanShr {Ω Ω₁ : State} {h_bor : Hole}
    {ℓ_leak ℓ_s : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hA : Ω₁.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (huniq : Ω₁.UniqueAbsAt A.absId) :
    ∀ {ℓ}, Ω.containsLoanShr ℓ →
      (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)).containsLoanShr ℓ := by
  intro ℓ hls
  have hplain := Val.isPlainVal_of_hasPlainTy hplainTy
  have hvp_z := treeSum_fLoanShr_zero_of_isPlainVal hplain ℓ
  by_cases he : ℓ = ℓ_s
  · subst he
    refine .inr ⟨{ A with vals := pre ++ [Val.loanShr ℓ v_plain] ++ suf },
      List.mem_map.mpr ⟨A, List.mem_of_find?_eq_some hA, by simp⟩,
      List.any_eq_true.mpr ⟨Val.loanShr ℓ v_plain,
        List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        by simp [Val.containsLoanShr]⟩⟩
  · have hls₁ : Ω₁.containsLoanShr ℓ :=
      State.containsLoanShr_of_hole_update hlook hupd
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (by simp [Val.treeSum, fLoanShr, beq_false_of_ne he, hvp_z]) hls
    rcases hls₁ with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases hEq : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB hEq; subst hBA
        have hc_new : (pre ++ [Val.loanShr ℓ_s v_plain] ++ suf).any (Val.containsLoanShr ℓ) = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
            List.any_nil, Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc' ⊢
          rcases hc' with hp | hs
          · exact .inl (.inl hp)
          · exact .inr hs
        exact .inr ⟨{ B with vals := pre ++ [Val.loanShr ℓ_s v_plain] ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hEq]⟩, hc'⟩

theorem ReorgITreeM.preserves_envBorrowsHaveLoan {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hno : Ω.EnvBorrowsHaveLoan) (hreorg : ReorgITreeM m Ω Ω' k e) :
    Ω'.EnvBorrowsHaveLoan := by
  induction hreorg with
  | none => exact hno
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | congr _ _ ih => exact ih hno
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try simp [Val.lookup] at hln
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    exact State.envBorrowsHaveLoan_of_hole_update hno₁ hlook_loan₁ hupd₂ (huniq.of_update hupd₁)
      (fun ℓ' _ hb => State.containsLoanShr_of_hole_update hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
        (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
          (by simpa [Val.containsBorrowShrRes] using hb) hno))
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr])
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @endSharedLoan Ω Ω' h ℓ v k hlook hnoBor hupd _ huniq =>
    refine State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun ℓ' hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      apply hnoBor
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
      rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω'₀ h_loan h_borrow ℓ τ τ_b v _
      hloan hbor hloanNotAbs hborNotAbs hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ _ =>
    have hdisj : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor; rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try simp [Val.lookup] at hbr
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbr)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hno₃ : Ω₃.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        (fun ℓ' _ hb => State.containsLoanShr_of_lookup_borrowShrRes hloanNotAbs hloan
          (by simpa [Val.containsBorrowShrRes] using hb) hno)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hlook_loan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
    refine State.envBorrowsHaveLoan_of_hole_update hno₃ hlook_loan₃ hupd₂
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
        ((State.update_idem hclear₁ _).trans hupd₁)
      have hm_end : Ω_mid.update h_loan (.loanMut ℓ' τ) = some Ω'₀ := (State.update_idem hm₂ _).trans hupd₂
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
        rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact h₂
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
            exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
        · simp [Val.treeSum, fBorShrRes] at hmut
      have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
        intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
      apply hnoLoan; apply State.containsLoan_of_anyValTree
      rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
      · exact .inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
      · exact .inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne,
      Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ']
  | expandPair _ hlook _ _ _ hupd huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | @expandSymPair Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ _ _ hlook _ _ _ hupd huniq _ =>
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro id w ℓ' hid hb
    rcases hno₁ id w ℓ' hid hb with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, hc⟩
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ hupd huniq howner huniqOwner _ _ _ _ =>
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro id w ℓ' hid hb
    rcases hno₁ id w ℓ' hid hb with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == ownerId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hc
  | @expandSymRefMutNested Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ _ _ _ _ hupd huniq howner huniqOwner _ _ _ _ _ =>
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro id w ℓ' hid hb
    rcases hno₁ id w ℓ' hid hb with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == ownerId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hc
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ _ _ hlook _ _ _ _ hupd huniq howner _ _ _ =>
    intro id w ℓ' hid hb
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      refine .inr ⟨{ A_owner.expandSymRef σ σ₀ r τ₀ with
          vals := A_owner.vals ++ [.loanShr ℓ' (Val.mkSym σ₀ τ₀)] }, ?_, ?_⟩
      · refine List.mem_map.mpr ⟨A_owner, List.mem_of_find?_eq_some howner, ?_⟩
        have hself : A_owner.absId = ownerId :=
          eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ownerId) howner)
        simp [hself, RegionAbs.expandSymRef]
      · exact List.any_eq_true.mpr ⟨.loanShr ℓ' (Val.mkSym σ₀ τ₀),
          List.mem_append_right _ (List.mem_singleton_self _), by simp [Val.containsLoanShr]⟩
    · have hls_Ω : Ω.containsLoanShr ℓ' := by
        have hid₁ : Ω₁ id = some w := hid
        obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq
        cases hin : h.insideAbs with
        | true =>
          obtain ⟨henv, _, _⟩ := ht hin
          exact hno id w ℓ' (by simpa [State.get?, henv] using hid₁) hb
        | false =>
          obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hin
          by_cases he : id = id₀
          · subst he; rw [hset, State.set_self] at hid₁; cases hid₁
            have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
            have hbor0 : (Val.borrowShr ℓ τ₀).countBorrowShrRes ℓ' = 0 := by
              simp [Val.countBorrowShrRes, beq_false_of_ne hEq]
            rw [hbor0] at hbal
            simp only [Val.countBorrowShrRes] at hbal
            exact hno id v₀ ℓ' hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
          · rw [hset, State.set_ne _ _ he] at hid₁
            exact hno id w ℓ' hid₁ hb
      have hls₁ : Ω₁.containsLoanShr ℓ' :=
        State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) hls_Ω
      rcases hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        dsimp only; split
        · simp only [RegionAbs.containsLoanShr, RegionAbs.expandSymRef] at hc ⊢
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
        · exact hc
  | @endAbstraction Ω₀ Ω_mid Ω'₀ A _ _ _ _ _ _ hA _ _ _ hrel hrelProjs hshr huniq =>
    intro id w ℓ' hid hb
    rw [hrelProjs.get?_eq id] at hid
    refine hrelProjs.to_containsLoanShr ?_
    rcases hrel.get?_cases hid with hrem | ⟨u, σ, τ, ℓ, rfl, rfl | rfl⟩ | ⟨u, ℓ₀, τ₀, rfl, hm, rfl⟩
    · have hls₀ := hno id w ℓ' hrem hb
      refine hrel.to_containsLoanShr ?_
      rcases hls₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id', v', hg, hc⟩
      · by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          rcases hc with ⟨z, hz, hzc⟩
          rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
        · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
    · simp [Val.containsBorrowShrRes] at hb
    · simp [Val.containsBorrowShrRes] at hb
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
      obtain ⟨w₀, hw₀⟩ := hshr.findSharedLoanVal?_of_mem hm
      exact hrel.to_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal? hw₀)
  | @endAbstractionNested Ω₀ Ω_mid Ω_p A _ _ _ _ _ _ _ hA _ _ hrel hrelProjs hshr huniq =>
    intro id w ℓ' hid hb
    change Ω_p id = some w at hid
    rw [hrelProjs.get?_eq id] at hid
    refine State.containsLoanShr_removeWaitsOnAll_iff.mpr (hrelProjs.to_containsLoanShr ?_)
    rcases hrel.get?_cases hid with hrem | ⟨u, σ, τ, ℓ, rfl, rfl | rfl⟩ | ⟨u, ℓ₀, τ₀, rfl, hm, rfl⟩
    · have hls₀ := hno id w ℓ' hrem hb
      refine hrel.to_containsLoanShr ?_
      rcases hls₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id', v', hg, hc⟩
      · by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          rcases hc with ⟨z, hz, hzc⟩
          rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
        · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
    · simp [Val.containsBorrowShrRes] at hb
    · simp [Val.containsBorrowShrRes] at hb
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
      obtain ⟨w₀, hw₀⟩ := hshr.findSharedLoanVal?_of_mem hm
      exact hrel.to_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal? hw₀)
  | @splitPendingMutBorrow Ω₀ Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p _ hloan hloanAbs hbor _ hnotInAbs _ hvalid hupd₁ hupd₂ hpipe _
      huniqLoan huniqPipe _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hno₂ : Ω₂.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno₁ hlook_loan₁ hupd₂ (huniqLoan.of_update hupd₁)
        (fun _ hf _ => by rw [hloanAbs] at hf; cases hf)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro id w ℓ' hid hb
    rcases hno₂ id w ℓ' (by simpa [State.updateAbsNoPureShr, State.updateAbs, State.get?] using hid) hb with
        ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsNoPureShr, State.updateAbs, State.get?] using hg', hc'⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc' ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp [Bool.eq_false_iff.mpr he, hc']
  | @splitPendingMutBorrowMulti Ω₀ Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets _ _ _ _
      hloan hloanAbs hbor _ hnotInAbs _ hvalid hupd₁ hupd₂ _ huniqLoan _ _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hno₂ : Ω₂.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno₁ hlook_loan₁ hupd₂ (huniqLoan.of_update hupd₁)
        (fun _ hf _ => by rw [hloanAbs] at hf; cases hf)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro id w ℓ' hid hb
    rcases hno₂ id w ℓ' (by simpa [updateAbsListMulti, State.get?] using hid) hb with
        ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [updateAbsListMulti, State.get?] using hg', hc'⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      cases targets.find? (fun t => t.pipeId == B.absId) with
      | none => exact hc'
      | some t =>
        simp only [RegionAbs.containsLoanShr] at hc' ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
  | dropStaticMut hlook _ hnotInAbs hplain _ _ _ _ _ hupd =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr, treeSum_fLoanShr_zero_of_isPlainVal hplain ℓ'])
  | @dropStaticLoanMut Ω₀ A _ _ pre suf _ hA _ hvals _ _ huniq =>
    intro id w ℓ' hid hb
    rcases hno id w ℓ' hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        have hc_new : (pre ++ suf).any (·.containsLoanShr ℓ') = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
            List.any_nil, Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc' ⊢
          exact hc'
        exact .inr ⟨{ B with vals := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | @freezeStatic Ω₀ Ω₁ h_bor ℓ_leak ℓ_s v_plain A τ pre suf _
      hlook _ hnotInAbs hplainTy hupd _ hA _ hvals _ _ huniq _ _ =>
    intro id w ℓ hid hb
    have hid₁ : Ω₁ id = some w := hid
    obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
      (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
    have hls_Ω : Ω₀.containsLoanShr ℓ := by
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid₁; cases hid₁
        have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        have hbot0 : (Val.bot (.refMut 0 v_plain.ty)).countBorrowShrRes ℓ = 0 := rfl
        exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid₁
        exact hno id w ℓ hid₁ hb
    exact freezeStatic_containsLoanShr hlook hnotInAbs hplainTy hupd hA hvals huniq hls_Ω
  | @clearStaticAbs Ω₀ A _ hA _ hempty _ _ huniq =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty.1] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩

private theorem State.envBorrowsHaveLoan_set_of_none {Ω : State} {id₀ : Ident} {w : Val}
    (hno : Ω.EnvBorrowsHaveLoan) (hnone : Ω id₀ = none)
    (hw : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ) :
    (Ω.set id₀ w).EnvBorrowsHaveLoan := by
  intro id v ℓ hid hb
  have hls : Ω.containsLoanShr ℓ := by
    by_cases he : id = id₀
    · subst he; rw [State.set_self] at hid; cases hid; exact hw ℓ hb
    · rw [State.set_ne _ _ he] at hid; exact hno id v ℓ hid hb
  rcases hls with ⟨id', v', hg, hc⟩ | hA
  · have hne : id' ≠ id₀ := fun he => by subst he; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v', by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr hA

private theorem State.envBorrowsHaveLoan_of_hole_relocate {Ω Ω₁ : State} {h : Hole}
    {v w_hole w_new : Val} {u : Unnamed} (hno : Ω.EnvBorrowsHaveLoan)
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w_hole = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (hwh_bor : ∀ ℓ, w_hole.containsBorrowShrRes ℓ = Bool.false)
    (hwh_ls : ∀ ℓ, w_hole.countLoanShr ℓ = 0)
    (hwn_bor : ∀ ℓ, w_new.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ)
    (hwn_ls : ∀ ℓ, v.countLoanShr ℓ ≤ w_new.countLoanShr ℓ) :
    (Ω₁.set (.unnamed u) w_new).EnvBorrowsHaveLoan := by
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  intro id w ℓ hid hb
  have hls_Ω : Ω.containsLoanShr ℓ := by
    by_cases he : id = .unnamed u
    · subst he; rw [State.set_self] at hid; cases hid
      rw [hwn_bor ℓ] at hb
      exact State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hlook hb hno
    · rw [State.set_ne _ _ he] at hid
      obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hnotInAbs
      by_cases he₀ : id = id₀
      · subst he₀; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        have hwh0 : w_hole.countBorrowShrRes ℓ = 0 := by
          cases hc : w_hole.countBorrowShrRes ℓ
          · rfl
          · have htr := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr
              (show 1 ≤ w_hole.countBorrowShrRes ℓ by omega)
            rw [hwh_bor ℓ] at htr; cases htr
        exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he₀] at hid; exact hno id w ℓ hid hb
  obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
    (state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq).1 hnotInAbs
  have hnone₀ : Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have hv_le := hwn_ls ℓ
  have hwh_c := hwh_ls ℓ
  rcases hls_Ω with ⟨id', u', hg', hc'⟩ | ⟨A, hA, hc'⟩
  · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
    by_cases he₀ : id' = id₀
    · subst he₀; rw [hid₀] at hg'; cases hg'
      by_cases hn : 1 ≤ v_new.countLoanShr ℓ
      · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hid₀; cases hid₀
        exact .inl ⟨id', v_new, by rw [State.set_ne _ _ hne_u, hset, State.set_self],
          Val.containsLoanShr_iff_countLoanShr_pos.mpr hn⟩
      · exact .inl ⟨.unnamed u, w_new, State.set_self ..,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (by omega)⟩
    · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hg'; cases hg'
      exact .inl ⟨id', u', by rw [State.set_ne _ _ hne_u, hset, State.set_ne _ _ he₀, hg'], hc'⟩
  · exact .inr ⟨A, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hA, hc'⟩

private theorem ToAbs.containsLoanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {ℓ : Loan} (hc : v.containsLoanShr ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
  have hno_bor : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ = Bool.false := by
    intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
  have hno_pl : ∀ u : Val, u.isPlainVal = Bool.true → u.containsLoanShr ℓ = Bool.false := by
    intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
  induction hto with
  | empty hno => rw [hno_bor _ hno] at hc; cases hc
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ | symB _ _ _ _ _ _ => simp [Val.containsLoanShr] at hc
  | plain _ _ hpl => rw [hno_pl _ hpl] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with ha | hb
    · obtain ⟨A, hA, hca⟩ := iha ha; exact ⟨A, List.mem_append_left _ hA, hca⟩
    · obtain ⟨A, hA, hcb⟩ := ihb hb; exact ⟨A, List.mem_append_right _ hA, hcb⟩
  | sharedLoan absId regions ℓ₀ v₀ =>
    exact ⟨_, List.mem_singleton_self _, List.any_eq_true.mpr ⟨.loanShr ℓ₀ v₀, .head _, hc⟩⟩
  | mutBorrow =>
    rename_i ih
    simp only [Val.containsLoanShr] at hc
    obtain ⟨A, hA, hca⟩ := ih hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hca
    obtain ⟨z, hz, hzc⟩ := hca
    exact ⟨_, List.mem_singleton_self _, List.any_eq_true.mpr
      ⟨z, .tail _ (List.mem_flatMap.mpr ⟨A, hA, hz⟩), hzc⟩⟩

private theorem MergeAbs.containsLoanShr_mpr {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A) {ℓ : Loan} :
    (∃ z ∈ A₀.vals, z.containsLoanShr ℓ = Bool.true) ∨
      (∃ z ∈ A₁.vals, z.containsLoanShr ℓ = Bool.true) →
      ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union =>
    rintro (⟨z, hz, hc⟩ | ⟨z, hz, hc⟩)
    · exact ⟨z, List.mem_append_left _ hz, hc⟩
    · exact ⟨z, List.mem_append_right _ hz, hc⟩
  | mutCancel h₀ h₁ _ ih =>
    rintro (⟨z, hz, hc⟩ | ⟨z, hz, hc⟩)
    · rw [h₀] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inl ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inl ⟨z, List.mem_append_right _ hs, hc⟩)
    · rw [h₁] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inr ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inr ⟨z, List.mem_append_right _ hs, hc⟩)
  | sharedCancel _ h₁ _ ih =>
    rintro (h₀ | ⟨z, hz, hc⟩)
    · exact ih (.inl h₀)
    · rw [h₁] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inr ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inr ⟨z, List.mem_append_right _ hs, hc⟩)
  | projCancel _ _ _ _ _ ih => exact ih

private theorem State.envBorrowsHaveLoan_of_updateAbsVals {Ω : State} {A : RegionAbs}
    {vals' : List Val} (hno : Ω.EnvBorrowsHaveLoan) (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hle : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → List.any vals' (·.containsLoanShr ℓ) = Bool.true) :
    (Ω.updateAbsVals A.absId vals').EnvBorrowsHaveLoan := by
  intro id v ℓ hid hb
  rcases hno id v ℓ (by simpa [State.updateAbsVals, State.get?] using hid) hb with
      ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
  · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact .inr ⟨{ B with vals := vals' },
        List.mem_map.mpr ⟨B, hB, by simp⟩, by simpa [RegionAbs.containsLoanShr] using hle ℓ hc'⟩
    · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩

private theorem SharedReborrowVal.containsBorrowShrRes_imp {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    (v_k.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (v_f.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨id, id⟩
  | sym _ _ _ _ => exact ⟨id, fun h => by simp [Val.containsBorrowShrRes] at h⟩
  | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact ⟨fun h => h.imp iha.1 ihb.1, fun h => h.imp iha.2 ihb.2⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsBorrowShrRes] using ih

private theorem RewriteBorrowShr.preserves_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hls
  | step _ hlook hupd huniq ih =>
    exact State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) ih

private theorem RewriteBorrowShrRes.preserves_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hls
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) ih

private theorem RewriteBorrowShrList.preserves_containsLoanShr {splits : List (Loan × Loan)}
    {ℓ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact hls
  | cons hs _ ih => exact ih (hs.preserves_containsLoanShr hls)

private theorem state_update_borrowShrRes_imp {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ₁ ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hu : ℓ ≠ ℓ₁ → w.countBorrowShrRes ℓ ≤ u.countBorrowShrRes ℓ)
    {id : Ident} {v : Val} (hid : Ω' id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  by_cases he : ℓ = ℓ₁
  · exact .inl he
  · right
    cases hin : h.insideAbs with
    | true =>
      obtain ⟨henv, _, _⟩ := (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).2 hin
      exact ⟨id, v, by simpa [State.get?, henv] using hid, hb⟩
    | false =>
      obtain ⟨id₀, v₀, v_new, hid₀, hset, hle, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hin
      by_cases hid_eq : id = id₀
      · subst hid_eq; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        have hwu := hu he
        exact ⟨id, v₀, hid₀, Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega)⟩
      · rw [hset, State.set_ne _ _ hid_eq] at hid
        exact ⟨id, v, hid, hb⟩

private theorem RewriteBorrowShr.borrowShrRes_imp {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | refl => exact .inr ⟨id, v, hid, hb⟩
  | step _ hlook hupd huniq ih =>
    rcases state_update_borrowShrRes_imp (ℓ₁ := ℓ₁) hlook hupd huniq
        (fun hne => by simp [Val.countBorrowShrRes, beq_false_of_ne hne]) hid hb with
      rfl | ⟨id', v', hid', hb'⟩
    · exact .inl rfl
    · exact ih hid' hb'

private theorem RewriteBorrowShrRes.borrowShrRes_imp {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | refl => exact .inr ⟨id, v, hid, hb⟩
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    rcases state_update_borrowShrRes_imp (ℓ₁ := ℓ₁) hlook hupd huniq
        (fun hne => by simp [Val.countBorrowShrRes, beq_false_of_ne hne]) hid hb with
      rfl | ⟨id', v', hid', hb'⟩
    · exact .inl rfl
    · exact ih hid' hb'

private theorem RewriteBorrowShrList.borrowShrRes_imp {splits : List (Loan × Loan)}
    {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    (∃ p ∈ splits, ℓ = p.2) ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | nil => exact .inr ⟨id, v, hid, hb⟩
  | cons hs _ ih =>
    rcases ih hid hb with ⟨p, hp, rfl⟩ | ⟨id', v', hid', hb'⟩
    · exact .inl ⟨p, .tail _ hp, rfl⟩
    · rcases hs.borrowShrRes_imp hid' hb' with rfl | h₀
      · exact .inl ⟨_, .head _, rfl⟩
      · exact .inr h₀

private theorem State.envBorrowsHaveLoan_of_reborrowShared
    {Ω_l Ω₁ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_h ℓ_a : Loan}
    {v v_keep v_fresh v_h v_a : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {τ_b : Ty}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn Ω_l) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ_h v_h) = some Ω₁)
    (hsym : (ℓ_h = ℓ₀ ∧ v_h = v_keep ∧ ℓ_a = ℓ₁ ∧ v_a = v_fresh) ∨
            (ℓ_h = ℓ₁ ∧ v_h = v_fresh ∧ ℓ_a = ℓ₀ ∧ v_a = v_keep))
    (hrew_bsr : ∀ {id w ℓ}, Ω₃ id = some w → w.containsBorrowShrRes ℓ = Bool.true →
      ℓ = ℓ₁ ∨ (∃ p ∈ splits, ℓ = p.2) ∨
        ∃ id' v', Ω₁ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true)
    (hrew_ls : ∀ ℓ, Ω₁.containsLoanShr ℓ → Ω₃.containsLoanShr ℓ) :
    (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a] [] [] [] Bool.false)).EnvBorrowsHaveLoan := by
  have hpush : ∀ {ℓ'}, (Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ') →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a] [] [] [] Bool.false)).containsLoanShr ℓ' := by
    rintro ℓ' (hls₁ | hpos)
    · rcases hrew_ls ℓ' hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.any_eq_true.mpr
        ⟨.loanShr ℓ_a v_a, .tail _ (.head _), Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos⟩⟩
  have hsum : ∀ ℓ', (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' =
      (Val.loanShr ℓ₀ v).countLoanShr ℓ' + (if ℓ' == ℓ₁ then 1 else 0) + (splits.map Prod.snd).count ℓ' := by
    intro ℓ'; have hc := sharedReborrowVal_countLoanShr hpart ℓ'
    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [Val.countLoanShr] at hc ⊢ <;> omega
  have hfrom_sum : ∀ ℓ', 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' →
      Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ' := by
    intro ℓ' hle
    by_cases h1 : 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ'
    · left
      have hts : ∀ z : Val, z.treeSum (fLoanShr ℓ') = z.countLoanShr ℓ' := fun z => by
        induction z <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]
      exact (State.containsLoanShr_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup
        (State.lookup_of_update hupd) (by rw [hts]; exact h1))
    · right; omega
  intro id w ℓ' hid hb
  rcases hrew_bsr hid hb with rfl | ⟨p, hp, rfl⟩ | ⟨id', v', hid', hb'⟩
  · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; simp at this; omega))
  · have hpos : 0 < (splits.map Prod.snd).count p.2 :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact hpush (hfrom_sum p.2 (by have := hsum p.2; omega))
  · have hls_Ω : Ω_l.containsLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | true =>
        obtain ⟨henv, _, _⟩ := (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq).2 hin
        exact hno id' v' ℓ' (by simpa [State.get?, henv] using hid') hb'
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
          (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq).1 hin
        by_cases he : id' = id₀
        · subst he; rw [hset, State.set_self] at hid'; cases hid'
          have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb'
          by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ'
          · exact hno id' v₀ ℓ' hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
          · have hbh : v_h.containsBorrowShrRes ℓ' = Bool.true :=
              Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by
                simpa [Val.countBorrowShrRes] using (by omega : 1 ≤ (Val.loanShr ℓ_h v_h).countBorrowShrRes ℓ'))
            have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
              rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
              · exact (hpart.containsBorrowShrRes_imp ℓ').1 hbh
              · exact (hpart.containsBorrowShrRes_imp ℓ').2 hbh
            exact State.containsLoanShr_of_lookup_borrowShrRes hin hlook
              (by simpa [Val.containsBorrowShrRes] using hbv) hno
        · rw [hset, State.set_ne _ _ he] at hid'; exact hno id' v' ℓ' hid' hb'
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
    have hsplit : Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · by_cases he : id'' = id₀
          · subst he; rw [hid₀] at hg''; cases hg''
            have hup := Val.containsLoanShr_iff_countLoanShr_pos.mp hc''
            by_cases hvn : 1 ≤ v_new.countLoanShr ℓ'
            · left; exact .inl ⟨id'', v_new, by rw [hset, State.set_self],
                Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩
            · right; omega
          · left; exact .inl ⟨id'', u'', by rw [hset, State.set_ne _ _ he, hg''], hc''⟩
        · left; exact .inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hin hupd] using hB, hc''⟩
      | true =>
        obtain ⟨henv, _, hbal⟩ := ht hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · left; exact .inl ⟨id'', u'', by simpa [State.get?, henv] using hg'', hc''⟩
        · obtain ⟨u'', hu'', huc⟩ := List.any_eq_true.mp hc''
          have hu_pos := Val.containsLoanShr_iff_countLoanShr_pos.mp huc
          have hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω_l.abs :=
            Nat.le_trans hu_pos (Nat.le_trans (list_le_sum_of_mem (List.mem_map_of_mem hu''))
              (list_le_sum_of_mem (List.mem_map_of_mem hB)))
          by_cases hpa : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω₁.abs
          · left; right; exact Classical.byContradiction fun hnone => by
              have hzero : absSumCnt (Val.countLoanShr ℓ') Ω₁.abs = 0 := by
                simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
                intro x hx; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hx
                simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
                intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
                cases hc : z.containsLoanShr ℓ' with
                | false => rfl
                | true => exact False.elim (hnone ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, hc⟩⟩)
              omega
          · right; omega
    rcases hsplit with hls₁ | hpos₀
    · exact hpush (.inl hls₁)
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; omega))

private theorem State.containsLoanShr_of_toSymbolicWithBorrows
    {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
    (htoAbs : ToAbs v As) {ℓ : Loan} (hls : Ω_l.containsLoanShr ℓ) :
    (Ω_mid.pushAbs
      { absId := absId, regions := regions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }).containsLoanShr ℓ := by
  have huniq : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  obtain ⟨hf, _⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hnotInAbs
  have hpush_mid : Ω_mid.containsLoanShr ℓ →
      (Ω_mid.pushAbs
        { absId := absId, regions := regions,
          vals := As.flatMap RegionAbs.vals,
          projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }).containsLoanShr ℓ := by
    rintro (hE | ⟨B, hB, hc⟩)
    · exact .inl hE
    · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
  rcases hls with ⟨id', u', hg', hc'⟩ | ⟨B, hB, hc'⟩
  · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
    by_cases he₀ : id' = id₀
    · subst he₀; rw [hid₀] at hg'; cases hg'
      by_cases hvn : 1 ≤ v_new.countLoanShr ℓ
      · exact hpush_mid (.inl ⟨id', v_new, by rw [hset, State.set_self],
          Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩)
      · have hvp : 1 ≤ v.countLoanShr ℓ := by simp only [Val.countLoanShr] at hbal; omega
        obtain ⟨A, hA, hcA⟩ := htoAbs.containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hvp)
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcA
        exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z, List.mem_flatMap.mpr ⟨A, hA, hz⟩, hzc⟩⟩
    · exact hpush_mid (.inl ⟨id', u', by rw [hset, State.set_ne _ _ he₀, hg'], hc'⟩)
  · exact hpush_mid (.inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hB, hc'⟩)

theorem StateRelITree.preserves_envBorrowsHaveLoan {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hrel : StateRelITree Ω_l Ω_r k_r k_l) :
    Ω_r.EnvBorrowsHaveLoan := by
  induction hrel with
  | refl => exact hno
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | congr _ _ ih => exact ih hno
  | toSymbolic hlook hplain _ hupd _ _ _ huniq =>
    have hno_pl : ∀ z : Val, z.isPlainVal = Bool.true → ∀ ℓ, z.treeSum (fLoanShr ℓ) = 0 := by
      intro z hz ℓ; induction z <;> simp_all [Val.isPlainVal, Val.treeSum, fLoanShr]
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by simp [hno_pl _ hplain ℓ', Val.treeSum, fLoanShr])
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_relocate hno hnotInAbs hlook hupd hfresh
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.le_refl _)
  | @toAbs Ω_l u v As _ _ hlook htoAbs _ _ =>
    intro id w ℓ hid hb
    simp only [State.pushAbsList_apply, State.erase_apply] at hid
    split at hid <;> try contradiction
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hlook] at hg'; cases hg'
        obtain ⟨A, hA, hcA⟩ := htoAbs.toToAbs.containsLoanShr hc'
        exact .inr ⟨A, List.mem_append_right _ hA, hcA⟩
      · exact .inl ⟨id', v', by simp [State.pushAbsList_apply, State.erase_apply,
          beq_false_of_ne heq, hg'], hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨B, List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
              by simp [bne, Bool.eq_false_iff.mpr h₁]⟩), hc'⟩
  | @mergeAbsWaits Ω_l A₀ A₁ A _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ _ _ _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn A.absId A₀.absId,
                List.mem_map.mpr ⟨B, List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h₁]⟩, rfl⟩, rfl⟩), hc'⟩
  | @mergeParentChildWaits Ω_l A₀ A₁ A' _ hA₀ hA₁ _ _ _ _ _ hm huniq₀ huniq₁ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀
        rw [hBA] at hc'
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
          List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁
          rw [hBA] at hc'
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
            List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn A'.absId A₀.absId,
                List.mem_map.mpr ⟨B, List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h₁]⟩, rfl⟩, rfl⟩), hc'⟩
  | @absTaintNoPureShr Ω_l A _ _ _ _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · have hc'' : (if B.absId == A.absId then { B with noPureShr := Bool.true } else B).containsLoanShr ℓ =
          Bool.true := by split <;> exact hc'
      exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc''⟩
  | @clearAbs Ω_l A _ hA hempty _ _ huniq =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty.1] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | freshMutLoan hlook _ hupd hfreshAnon _ _ _ hnotInAbs _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_relocate hno hnotInAbs hlook hupd hfreshAnon
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [Val.countLoanShr])
  | freshSharedLoan hlook _ hupd _ huniq _ _ _ _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ _ huniq _ _ hnotInAbs =>
    have hno₁ := State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
    exact State.envBorrowsHaveLoan_set_of_none hno₁ hfreshAnon
      (fun _ hb => by simp [Val.containsBorrowShrRes] at hb)
  | freshSharedBorrow hlook hfreshAnon _ _ =>
    refine State.envBorrowsHaveLoan_set_of_none hno hfreshAnon (fun ℓ' hb => ?_)
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact (State.containsLoanShr_iff_anyValTree _ _).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ huniq _ _ _ hrewSplits =>
    refine State.envBorrowsHaveLoan_of_reborrowShared hno hlook huniq hpart hupd (.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun hid hb => ?_) (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.borrowShrRes_imp hid hb with hm | ⟨id', v', hid', hb'⟩
    · exact .inr (.inl hm)
    · rcases hrew.borrowShrRes_imp hid' hb' with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absEndSharedLoan Ω_l Ω_r h ℓ₀ v _ hinAbs hlook hnoBor hupd _ huniq _ =>
    refine State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf _ => by rw [hinAbs] at hf; cases hf) (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ₀ := by
      rintro rfl; apply hnoBor
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
      rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf _ hA hvals hnoBor hdrop _ huniq _ =>
    intro id w ℓ' hid hb
    have hid' : Ω_l id = some w := by
      simpa [State.updateAbsVals, State.get?] using hid
    have hne : ℓ' ≠ ℓ := by
      rintro rfl; exact hnoBor (.inl ⟨id, w, hid', hb⟩)
    have hnv : v.containsLoanShr ℓ' = Bool.false := Val.isShrDropVal_containsLoanShr_false hdrop ℓ'
    rcases hno id w ℓ' hid' hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
    · by_cases hEq : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB hEq; subst hBA
        have hc_new : List.any (pre ++ suf) (·.containsLoanShr ℓ') = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
            Bool.or_eq_true, Val.containsLoanShr, beq_false_of_ne hne, hnv, Bool.or_false] at hc' ⊢
          exact hc'
        exact .inr ⟨{ B with vals := pre ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hEq]⟩, hc'⟩
  | @absEndDupSharedBorrow _ A ℓ₁ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
      Bool.or_eq_true, Val.containsLoanShr, Bool.false_or] at hc ⊢
    rcases hc with (h | h) | h <;> simp [h]
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ _ huniq _ _ _ hrewSplits =>
    refine State.envBorrowsHaveLoan_of_reborrowShared hno hloan huniq hpart hupd (.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun hid hb => ?_) (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.borrowShrRes_imp hid hb with hm | ⟨id', v', hid', hb'⟩
    · exact .inr (.inl hm)
    · rcases hrew.borrowShrRes_imp hid' hb' with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absClearValue _ A v pre suf _ hA hplain hvals huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    have hnv : v.containsLoanShr ℓ' = Bool.false := by
      have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ' = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this v hplain
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
      Bool.or_eq_true, hnv, Bool.or_false] at hc ⊢
    exact hc
  | @absClearSymB _ A σ τ pre suf _ hA hvals huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
      Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
    exact hc
  | @absDeconstructPair _ A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
      Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
    rcases hc with (h | h₀ | h₁) | h <;> simp [*]
  | @absDeconstructSum _ A w v τ pre suf _ hA hw hvals _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    rcases hw with rfl | rfl <;> {
      simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      exact hc }
  | anonValue hfreshAnon hclear _ =>
    refine State.envBorrowsHaveLoan_set_of_none hno hfreshAnon (fun ℓ' hb => ?_)
    have : ∀ u : Val, u.isAnonClearable = Bool.true → u.containsBorrowShrRes ℓ' = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isAnonClearable, Val.containsBorrowShrRes]
    rw [this _ hclear] at hb; cases hb
  | @absPerm _ A vals' _ hA hperm huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨z, hperm.mem_iff.mp hz, hzc⟩
  | @absPermProjs _ A projs' _ _ _ _ =>
    intro id v ℓ hid hb
    rcases hno id v ℓ (by simpa [State.updateAbsProjs, State.get?] using hid) hb with
        ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsProjs, State.get?] using hg', hc'⟩
    · exact .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
        List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> simpa [RegionAbs.containsLoanShr] using hc'⟩
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro id v ℓ hid hb
    rcases hno id v ℓ (by simpa [State.updateAbsProjs, State.get?] using hid) hb with
        ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsProjs, State.get?] using hg', hc'⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> simpa [RegionAbs.containsLoanShr] using hc'⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ _ =>
    have hbsr_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.containsBorrowShrRes ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.containsBorrowShrRes ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => simp [Val.substLoan, Val.containsBorrowShrRes] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substLoan, Val.containsBorrowShrRes] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | borrowShr ℓ' _ | borrowRes ℓ' _ =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, beq_iff_eq] at hu ⊢
        by_cases he : ℓ' = ℓ_old
        · subst he; simp_all
        · simp [he] at hu; exact .inr ⟨hu ▸ he, hu⟩
    have hls_map : ∀ (z : Val) ℓ, z.containsLoanShr ℓ = Bool.true →
        (z.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
      intro z ℓ hz; induction z with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.containsLoanShr] at hz
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.containsLoanShr] using ih hz
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hz ⊢
        exact hz.imp iha ihb
      | loanShr ℓ' _ ih =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hz ⊢
        rcases hz with rfl | hz'
        · by_cases he : ℓ = ℓ_old <;> simp [he]
        · exact .inr (by simpa using ih hz')
    have lift : ∀ {ℓ₀ : Loan}, Ω_l.containsLoanShr ℓ₀ →
        (Ω_l.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
      rintro ℓ₀ (⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩)
      · exact .inl ⟨id', z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg], hls_map z ℓ₀ hz⟩
      · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
        exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
          List.any_eq_true.mpr ⟨z.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hz, hls_map z ℓ₀ hzc⟩⟩
    intro id w ℓ hid hb
    rw [State.substLoan_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
    rcases hbsr_imp u ℓ hb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
    · simpa using lift (hno id u ℓ_old hu hbo)
    · simpa [beq_false_of_ne hne] using lift (hno id u ℓ hu hbu)
  | botCongr hlook hupd _ huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | borrowCongr hv hlook hupd _ huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun ℓ' hf hb => by
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact State.containsLoanShr_of_lookup_borrowShrRes hf hlook
            (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId _ As _ _ hlook _ _ _ _ _ hnotInAbs _ _ hupd htoAbs _ _ _ _ =>
    intro id w ℓ hid hb
    rw [State.pushAbs_apply] at hid
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    have hls_l : Ω_l.containsLoanShr ℓ := by
      obtain ⟨id₀, v₀, _, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hnotInAbs
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        simp only [Val.countBorrowShrRes] at hbal
        exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid
        exact hno id w ℓ hid hb
    exact State.containsLoanShr_of_toSymbolicWithBorrows hnotInAbs hlook hupd htoAbs hls_l
  | @substSymB Ω_l σ_new σ_old _ _ =>
    have hbsr_eq : ∀ (u : Val) ℓ, (u.substSymB σ_new σ_old).containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ :=
      fun u ℓ => by induction u <;> simp_all [Val.substSymB, Val.containsBorrowShrRes]
    have hls_eq : ∀ (z : Val) ℓ, (z.substSymB σ_new σ_old).containsLoanShr ℓ = z.containsLoanShr ℓ :=
      fun z ℓ => by induction z <;> simp_all [Val.substSymB, Val.containsLoanShr]
    intro id w ℓ hid hb
    rw [State.substSymB_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
    rw [hbsr_eq] at hb
    rcases hno id u ℓ hu hb with ⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩
    · exact .inl ⟨id', z.substSymB σ_new σ_old, by simp [State.substSymB_apply, hg], by rw [hls_eq]; exact hz⟩
    · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
      exact .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA,
        List.any_eq_true.mpr ⟨z.substSymB σ_new σ_old, List.mem_map_of_mem hz, by rw [hls_eq]; exact hzc⟩⟩
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As
      _ _ hlook _ _ _ hnotInAbs _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro id w ℓ hid hb
    simp only [State.pushAbs_apply] at hid
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    have hls_l : Ω_l.containsLoanShr ℓ := by
      obtain ⟨id₀, v₀', _, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hnotInAbs
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        simp only [Val.countBorrowShrRes] at hbal
        exact hno id v₀' ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid
        exact hno id w ℓ hid hb
    obtain ⟨hf, _⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
    obtain ⟨id₀, v₀', v_new, hid₀, hset, _, hbal⟩ := hf hnotInAbs
    have hpush_mid : Ω_mid.containsLoanShr ℓ →
        (((Ω_mid.pushAbs
          { absId := id_outer, regions := regions_outer,
            vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
            projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
          { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
            projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                     τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
            waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
          { absId := id_main, regions := τ_in.distinctRegions,
            vals := As.flatMap RegionAbs.vals,
            projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
            waitsOn := [id_pipe] }).containsLoanShr ℓ := by
      rintro (hE | ⟨B, hB, hc⟩)
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)), hc⟩
    rcases hls_l with ⟨id', u', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
      by_cases he₀ : id' = id₀
      · subst he₀; rw [hid₀] at hg'; cases hg'
        by_cases hvn : 1 ≤ v_new.countLoanShr ℓ
        · exact hpush_mid (.inl ⟨id', v_new, by rw [hset, State.set_self],
            Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩)
        · have hvp : 1 ≤ v₀.countLoanShr ℓ := by simp only [Val.countLoanShr] at hbal; omega
          obtain ⟨A, hA, hcA⟩ := htoAbs.containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hvp)
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcA
          exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z, List.mem_flatMap.mpr ⟨A, hA, hz⟩, hzc⟩⟩
      · exact hpush_mid (.inl ⟨id', u', by rw [hset, State.set_ne _ _ he₀, hg'], hc'⟩)
    · exact hpush_mid (.inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hB, hc'⟩)
  | dropStaticMut hlook _ hnotInAbs hplain _ _ _ _ _ hupd =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr, treeSum_fLoanShr_zero_of_isPlainVal hplain ℓ'])
  | @dropStaticLoanMut Ω₀ A _ _ pre suf _ hA _ hvals _ _ huniq =>
    intro id w ℓ' hid hb
    rcases hno id w ℓ' hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        have hc_new : (pre ++ suf).any (·.containsLoanShr ℓ') = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
            List.any_nil, Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc' ⊢
          exact hc'
        exact .inr ⟨{ B with vals := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | dropStaticShr hlook _ hnotInAbs _ _ _ hupd =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | introEmptyAbs _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩

/-! ## Shared-Loan Payload Borrow-Loan Matching (`State.SharedLoansBorrowsHaveLoan`) -/

/-- Every `.borrowShr` or `.borrowRes` stored inside a shared-loan payload found by
    `Ω.findSharedLoanVal? ℓ_s` has a matching `.loanShr ℓ` somewhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.SharedLoansBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ ℓ_s w_s ℓ, Ω.findSharedLoanVal? ℓ_s = some w_s →
    w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

theorem ProjOutput.val_findSharedLoan?_eq_none {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (hproj : ProjOutput Ω τ v A) (ℓ_s : Loan) :
    v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ _ | symProj _ _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih₀, ih₁]

theorem ProjOutput.abs_findSharedLoan?_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (hproj : ProjOutput Ω τ v A) {ρ : RegionVar}
    {z w_s : Val} {ℓ_s ℓ : Loan} (hz : z ∈ (A ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ' ∈ τ.allRegions, ∃ u ∈ (A ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj generalizing ρ with
  | symbolic _ _ => cases hz
  | symProj _ _ _ _ => dsimp only at hz; split at hz <;> cases hz
  | «mut» _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz
  | shared _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf
      simp only [Val.findSharedLoan?] at hf
      split at hf
      · injection hf with hw; subst hw; rw [Val.mkSym_containsBorrowShrRes] at hb; cases hb
      · unfold Val.mkSym at hf; split at hf <;> simp [Val.findSharedLoan?] at hf
    · cases hz
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in _ _ _ hinner _ ih =>
    dsimp only at hz
    rcases List.mem_append.mp hz with hhead | hin
    · split at hhead
      · rw [List.mem_singleton.mp hhead] at hf
        simp only [Val.findSharedLoan?] at hf
        split at hf
        · injection hf with hw; subst hw
          obtain ⟨ρ', hρ', u, hu, hls⟩ := hinner.borrowShrRes_has_loanShr hb
          exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
        · rw [hinner.val_findSharedLoan?_eq_none ℓ_s] at hf; cases hf
      · cases hhead
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih hin
      exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ', List.mem_append_left _ hρ', u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ', List.mem_append_right _ hρ', u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputList.val_findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {vs : List Val} {A : RegionVar → List Val × List AbsProj} (hproj : ProjOutputList Ω τs vs A)
    {v : Val} (hv : v ∈ vs) (ℓ_s : Loan) : v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | nil => cases hv
  | cons hhd _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hhd.val_findSharedLoan?_eq_none ℓ_s
    · exact ih htl

private theorem ProjOutputList.abs_findSharedLoan?_has_loanShr {Ω : State}
    {ps : List (Var × Ty)} {vs : List Val} {A : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutputList Ω (ps.map Prod.snd) vs A) {ρ : RegionVar} {z w_s : Val} {ℓ_s ℓ : Loan}
    (hz : z ∈ (A ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, ∃ u ∈ (A ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A with
  | nil => cases hproj; cases hz
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rcases List.mem_append.mp hz with h₀ | h₁
      · obtain ⟨ρ', hρ', u, hu, hls⟩ := hhd.abs_findSharedLoan?_has_loanShr h₀ hf hb
        exact ⟨p, .head _, ρ', hρ', u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ', hρ', u, hu, hls⟩ := ih htl h₁
        exact ⟨q, .tail _ hq, ρ', hρ', u, List.mem_append_right _ hu, hls⟩

private theorem InitExtern.findSharedLoan?_eq_none {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj} (hext : InitExtern Ω τ A) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | symbolic _ => cases hz
  | symProj _ _ _ _ => dsimp only at hz; split at hz <;> cases hz
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz]; rfl
    · cases hz
  | sharedUnfold _ _ _ _ _ ih =>
    rcases List.mem_append.mp hz with hhead | hin
    · split at hhead
      · rw [List.mem_singleton.mp hhead]; rfl
      · cases hhead
    · exact ih hin

private theorem InitExternList.findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val × List AbsProj} (hext : InitExternList Ω τs A) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | nil => cases hz
  | cons hhd _ _ _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.findSharedLoan?_eq_none h₀ ℓ_s
    · exact ih h₁

private theorem ProjOutputNested.val_findSharedLoan?_eq_none {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) (ℓ_s : Loan) :
    v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | base h => exact h.val_findSharedLoan?_eq_none ℓ_s
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih₀, ih₁]
  | refMutNested _ _ _ _ _ _ => rfl

private theorem ProjOutputNestedList.val_findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNestedList Ω τs vs A_main A_pipe)
    {v : Val} (hv : v ∈ vs) (ℓ_s : Loan) : v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | nil => cases hv
  | cons hhd _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hhd.val_findSharedLoan?_eq_none ℓ_s
    · exact ih htl

private theorem ProjOutputNested.abs_findSharedLoan?_has_loanShr {Ω : State}
    {τ : Ty} {v : Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ' ∈ τ.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | base h => exact h.abs_findSharedLoan?_has_loanShr hz hf hb
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ', List.mem_append_left _ hρ', u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ', List.mem_append_right _ hρ', u, List.mem_append_right _ hu, hls⟩
  | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz

private theorem ProjOutputNestedList.abs_findSharedLoan?_has_loanShr {Ω : State}
    {ps : List (Var × Ty)} {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNestedList Ω (ps.map Prod.snd) vs A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A_main A_pipe with
  | nil => cases hproj; cases hz
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rcases List.mem_append.mp hz with h₀ | h₁
      · obtain ⟨ρ', hρ', u, hu, hls⟩ := hhd.abs_findSharedLoan?_has_loanShr h₀ hf hb
        exact ⟨p, .head _, ρ', hρ', u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ', hρ', u, hu, hls⟩ := ih htl h₁
        exact ⟨q, .tail _ hq, ρ', hρ', u, List.mem_append_right _ hu, hls⟩

private theorem InitExternNested.findSharedLoan?_eq_none {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternNested Ω τ A_main A_pipe) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A_main ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | base h => exact h.findSharedLoan?_eq_none hz ℓ_s
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz]; rfl
    · cases hz

private theorem InitExternNestedList.findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternNestedList Ω τs A_main A_pipe) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A_main ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | nil => cases hz
  | cons hhd _ _ _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.findSharedLoan?_eq_none h₀ ℓ_s
    · exact ih h₁

private theorem ProjOutputDag.val_findSharedLoan?_eq_none {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) (ℓ_s : Loan) :
    v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ => rfl
  | sharedUnfold _ _ _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih₀, ih₁]

private theorem ProjOutputDagList.val_findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_main A_pipe)
    {v : Val} (hv : v ∈ vs) (ℓ_s : Loan) : v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | nil => cases hv
  | cons hhd _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hhd.val_findSharedLoan?_eq_none ℓ_s
    · exact ih htl

private theorem ProjOutputDag.abs_findSharedLoan?_has_loanShr {Ω : State}
    {τ : Ty} {v : Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ' ∈ τ.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction hproj generalizing ρ with
  | symbolic _ _ => cases hz
  | symProj _ _ _ _ _ => dsimp only at hz; split at hz <;> cases hz
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz
  | @shared ρ₀ τ₀ σ₀ ℓ₀ hflat _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf
      simp only [Val.findSharedLoan?] at hf
      split at hf
      · injection hf with hw; subst hw
        rw [Val.mkSym_containsBorrowShrRes] at hb; cases hb
      · unfold Val.mkSym at hf; split at hf <;> simp [Val.findSharedLoan?] at hf
    · cases hz
  | @sharedUnfold ρ₀ τ₀ ℓ₀ v_in A_in P_in _ _ _ hinner _ ih =>
    dsimp only at hz
    rcases List.mem_append.mp hz with h₀ | h₁
    · split at h₀
      · rw [List.mem_singleton.mp h₀] at hf
        simp only [Val.findSharedLoan?] at hf
        split at hf
        · injection hf with hw; subst hw
          obtain ⟨ρ', hρ', u, hu, hls⟩ := hinner.borrowShrRes_has_loanShr hb
          exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
        · rw [hinner.val_findSharedLoan?_eq_none ℓ_s] at hf; cases hf
      · cases h₀
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih h₁
      exact ⟨ρ', List.mem_cons_of_mem _ hρ', u, List.mem_append_right _ hu, hls⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ', List.mem_append_left _ hρ', u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ', hρ', u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ', List.mem_append_right _ hρ', u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputDagList.abs_findSharedLoan?_has_loanShr {Ω : State}
    {ps : List (Var × Ty)} {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω (ps.map Prod.snd) vs A_main A_pipe) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ (A_main ρ).1) (hf : z.findSharedLoan? ℓ_s = some w_s)
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, ∃ u ∈ (A_main ρ').1, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A_main A_pipe with
  | nil => cases hproj; cases hz
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl _ =>
      rcases List.mem_append.mp hz with h₀ | h₁
      · obtain ⟨ρ', hρ', u, hu, hls⟩ := hhd.abs_findSharedLoan?_has_loanShr h₀ hf hb
        exact ⟨p, .head _, ρ', hρ', u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ', hρ', u, hu, hls⟩ := ih htl h₁
        exact ⟨q, .tail _ hq, ρ', hρ', u, List.mem_append_right _ hu, hls⟩

private theorem InitExternDag.findSharedLoan?_eq_none {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternDag Ω τ A_main A_pipe) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A_main ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | symbolic _ => cases hz
  | symProj _ _ _ _ _ => dsimp only at hz; split at hz <;> cases hz
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ | refMutNested _ _ _ _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz]; rfl
    · cases hz
  | sharedUnfold _ _ _ _ _ ih =>
    dsimp only at hz
    rcases List.mem_append.mp hz with h₀ | h₁
    · split at h₀
      · rw [List.mem_singleton.mp h₀]; rfl
      · cases h₀
    · exact ih h₁

private theorem InitExternDagList.findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternDagList Ω τs A_main A_pipe) {ρ : RegionVar} {z : Val}
    (hz : z ∈ (A_main ρ).1) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | nil => cases hz
  | cons hhd _ _ _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.findSharedLoan?_eq_none h₀ ℓ_s
    · exact ih h₁

theorem InitSym.sharedLoansBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.SharedLoansBorrowsHaveLoan := by
  cases hinit with
  | mk hlen _ hext hparams _ _ hA_in _ _ _ _ _ _ _ _ =>
    let A_out_params := (fun {X} (_ : ProjOutputList _ _ _ X) => X) hparams
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF)
        (fd.initSymState paramVals []).env).findSome? (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      obtain ⟨w₁, ⟨id, v⟩, w₂, hEq, hfv, _⟩ := List.findSome?_eq_some_iff.mp henv
      have hm : (id, v) ∈ w₁ ++ (id, v) :: w₂ := by simp
      rw [← hEq] at hm
      have hid : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars fd.locals).set
          (.var fd.retVar) (.bot fd.retTy)) id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      by_cases hret : id = .var fd.retVar
      · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.findSharedLoan?] at hfv
      · rw [State.set_ne _ _ hret] at hid
        rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
        · simp [Val.findSharedLoan?] at hfv
        · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
          · dsimp only at hfv
            rw [hparams.val_findSharedLoan?_eq_none (List.of_mem_zip hmem).2 ℓ_s] at hfv
            cases hfv
          · simp [State.empty, State.get?] at hemp
    | none =>
      change (List.findSome? (fun x => Val.findSharedLoan? ℓ_s x.2)
        (Iris.Std.FiniteMap.toList (fd.initSymState paramVals []).env) <|> _) = some w_s at hf
      rw [henv] at hf
      obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
      have hAm : A ∈ w₁ ++ A :: w₂ := by simp
      rw [← hEqA] at hAm
      have hzm : z ∈ A.vals := by rw [hEqz]; simp
      rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hAm
      have hout_mem : ∃ ρ, z ∈ (A_out_params ρ).1 := by
        rcases hAm with hfin | hstat
        · obtain ⟨⟨_, ρ⟩, _, rfl⟩ := List.mem_map.mp hfin
          rcases List.mem_append.mp hzm with hext_m | hout_m
          · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
          · exact ⟨ρ, hout_m⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
          exact ⟨staticRegion, hzm⟩
      obtain ⟨_, hout_m⟩ := hout_mem
      obtain ⟨p, hp, ρ', hρ', u, hu, hls⟩ :=
        ProjOutputList.abs_findSharedLoan?_has_loanShr hparams hout_m hfz hb
      right
      rw [FunDecl.initSymState_abs, hA_in]
      by_cases hst : ρ' = staticRegion
      · subst hst
        exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
          List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
      · have hreg := hparams_regs p hp ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hst⟩)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hreg
        let aid' := absIds[i]'(hlen ▸ hi)
        exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨(aid', fd.regions[i]), List.mem_iff_getElem.mpr
          ⟨i, by rw [List.length_zip, hlen, Nat.min_self]; exact hi, by simp [aid']⟩, rfl⟩),
          List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
  | mkNested _ _ _ _ _ hext hparams _ _ hA_in _ _ _ _ _ _ _ =>
    let A_out_params := (fun {X Y} (_ : ProjOutputNestedList _ _ _ X Y) => X) hparams
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF)
        (fd.initSymState paramVals []).env).findSome? (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      obtain ⟨w₁, ⟨id, v⟩, w₂, hEq, hfv, _⟩ := List.findSome?_eq_some_iff.mp henv
      have hm : (id, v) ∈ w₁ ++ (id, v) :: w₂ := by simp
      rw [← hEq] at hm
      have hid : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars fd.locals).set
          (.var fd.retVar) (.bot fd.retTy)) id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      by_cases hret : id = .var fd.retVar
      · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.findSharedLoan?] at hfv
      · rw [State.set_ne _ _ hret] at hid
        rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
        · simp [Val.findSharedLoan?] at hfv
        · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
          · dsimp only at hfv
            rw [hparams.val_findSharedLoan?_eq_none (List.of_mem_zip hmem).2 ℓ_s] at hfv
            cases hfv
          · simp [State.empty, State.get?] at hemp
    | none =>
      change (List.findSome? (fun x => Val.findSharedLoan? ℓ_s x.2)
        (Iris.Std.FiniteMap.toList (fd.initSymState paramVals []).env) <|> _) = some w_s at hf
      rw [henv] at hf
      obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
      have hAm : A ∈ w₁ ++ A :: w₂ := by simp
      rw [← hEqA] at hAm
      have hzm : z ∈ A.vals := by rw [hEqz]; simp
      rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hAm
      have hout_mem : ∃ ρ, z ∈ (A_out_params ρ).1 := by
        rcases hAm with hfin | hstat
        · dsimp only [buildNestedAbsList] at hfin
          obtain ⟨ρ, _, hmem⟩ := List.mem_flatMap.mp hfin
          split at hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · cases hzm
            · rcases List.mem_append.mp hzm with hext_m | hout_m
              · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
              · exact ⟨ρ, hout_m⟩
          · simp only [List.mem_singleton] at hmem; subst hmem
            rcases List.mem_append.mp hzm with hext_m | hout_m
            · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
            · exact ⟨ρ, hout_m⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
          exact ⟨staticRegion, hzm⟩
      obtain ⟨_, hout_m⟩ := hout_mem
      obtain ⟨p, hp, ρ', hρ', u, hu, hls⟩ :=
        ProjOutputNestedList.abs_findSharedLoan?_has_loanShr hparams hout_m hfz hb
      right
      rw [FunDecl.initSymState_abs, hA_in]
      by_cases hst : ρ' = staticRegion
      · subst hst
        exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
          List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
      · have hreg := hparams_regs p hp ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hst⟩)
        by_cases hni : fd.nestedInnerRegions.contains ρ'
        · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
            dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩),
            List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
        · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
            dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩),
            List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InitSym.borrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan ∧ Ω₀.SharedLoansBorrowsHaveLoan :=
  ⟨hinit.envBorrowsHaveLoan hparams_regs, hinit.sharedLoansBorrowsHaveLoan hparams_regs⟩

theorem InitSymDag.sharedLoansBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.SharedLoansBorrowsHaveLoan := by
  cases hinit with
  | @mk _ A_out_params _ _ _ _ _ _ _ _ _ _ hext hparams _ _ hA_in _ _ _ _ _ _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF)
        (fd.initSymState paramVals []).env).findSome? (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      obtain ⟨w₁, ⟨id, v⟩, w₂, hEq, hfv, _⟩ := List.findSome?_eq_some_iff.mp henv
      have hm : (id, v) ∈ w₁ ++ (id, v) :: w₂ := by simp
      rw [← hEq] at hm
      have hid : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars fd.locals).set
          (.var fd.retVar) (.bot fd.retTy)) id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      by_cases hret : id = .var fd.retVar
      · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.findSharedLoan?] at hfv
      · rw [State.set_ne _ _ hret] at hid
        rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
        · simp [Val.findSharedLoan?] at hfv
        · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
          · dsimp only at hfv
            rw [hparams.val_findSharedLoan?_eq_none (List.of_mem_zip hmem).2 ℓ_s] at hfv
            cases hfv
          · simp [State.empty, State.get?] at hemp
    | none =>
      change (List.findSome? (fun x => Val.findSharedLoan? ℓ_s x.2)
        (Iris.Std.FiniteMap.toList (fd.initSymState paramVals []).env) <|> _) = some w_s at hf
      rw [henv] at hf
      obtain ⟨w₁, A, w₂, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
      have hAm : A ∈ w₁ ++ A :: w₂ := by simp
      rw [← hEqA] at hAm
      have hzm : z ∈ A.vals := by rw [hEqz]; simp
      rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hAm
      have hout_mem : ∃ ρ, z ∈ (A_out_params ρ).1 := by
        rcases hAm with hfin | hstat
        · dsimp only [buildDagAbsList] at hfin
          obtain ⟨ρ, _, hmem⟩ := List.mem_flatMap.mp hfin
          split at hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · cases hzm
            · rcases List.mem_append.mp hzm with hext_m | hout_m
              · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
              · exact ⟨ρ, hout_m⟩
          · simp only [List.mem_singleton] at hmem; subst hmem
            rcases List.mem_append.mp hzm with hext_m | hout_m
            · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
            · exact ⟨ρ, hout_m⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
          exact ⟨staticRegion, hzm⟩
      obtain ⟨_, hout_m⟩ := hout_mem
      obtain ⟨p, hp, ρ', hρ', u, hu, hls⟩ :=
        ProjOutputDagList.abs_findSharedLoan?_has_loanShr hparams hout_m hfz hb
      right
      rw [FunDecl.initSymState_abs, hA_in]
      by_cases hst : ρ' = staticRegion
      · subst hst
        exact ⟨_, List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hu),
          List.any_eq_true.mpr ⟨u, hu, hls⟩⟩
      · have hreg := hparams_regs p hp ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hst⟩)
        by_cases hni : fd.nestedInnerRegionsDag.contains ρ'
        · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
            dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩),
            List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩
        · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hreg, by
            dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩),
            List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩⟩

theorem InitSymDag.borrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan ∧ Ω₀.SharedLoansBorrowsHaveLoan :=
  ⟨hinit.envBorrowsHaveLoan hparams_regs, hinit.sharedLoansBorrowsHaveLoan hparams_regs⟩

/-- Whether `v` contains a `.loanShr _ w` subvalue whose payload `w` has
    `w.containsBorrowShrRes ℓ = Bool.true`. -/
def Val.hasBorInLoanShr (ℓ : Loan) : Val → Bool
  | .loanShr _ w => w.containsBorrowShrRes ℓ
  | .pair a b => a.hasBorInLoanShr ℓ || b.hasBorInLoanShr ℓ
  | .left a _ | .right a _ | .borrowMut _ a => a.hasBorInLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ =>
    Bool.false

/-- Whether some root value in `Ω` (`Ω.env` or `Ω.abs`) has `hasBorInLoanShr ℓ = Bool.true`. -/
def State.AnyBorInLoanShr (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id z, Ω id = some z ∧ z.hasBorInLoanShr ℓ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ z ∈ A.vals, z.hasBorInLoanShr ℓ = Bool.true)

/-- Structural equivalent of `SharedLoansBorrowsHaveLoan` (under `UniqueLoanShr`) quantifying
    over all `.loanShr` subvalues in `Ω` without needing `UniqueLoanShr` at intermediate steps. -/
def State.AllSharedLoansBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ ℓ, Ω.AnyBorInLoanShr ℓ → Ω.containsLoanShr ℓ

theorem Val.containsBorrowShrRes_of_hasBorInLoanShr {v : Val} {ℓ : Loan}
    (h : v.hasBorInLoanShr ℓ = Bool.true) : v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | loanShr _ _ _ => exact h
  | pair _ _ iha ihb =>
    simp only [Val.hasBorInLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.hasBorInLoanShr, Val.containsBorrowShrRes] using ih h
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases h

theorem State.containsBorrowShrRes_of_anyBorInLoanShr {Ω : State} {ℓ : Loan}
    (h : Ω.AnyBorInLoanShr ℓ) : Ω.containsBorrowShrRes ℓ := by
  rcases h with ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz, hzb⟩
  · exact .inl ⟨id, z, hid, Val.containsBorrowShrRes_of_hasBorInLoanShr hz⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr
      ⟨z, hz, Val.containsBorrowShrRes_of_hasBorInLoanShr hzb⟩⟩

private theorem Val.hasBorInLoanShr_of_findSharedLoan? {z w_s : Val} {ℓ_s ℓ : Loan}
    (hf : z.findSharedLoan? ℓ_s = some w_s) (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    z.hasBorInLoanShr ℓ = Bool.true := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' == ℓ_s
    · simp only [he, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact hb
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf
      exact Val.containsBorrowShrRes_of_hasBorInLoanShr (ih hf)
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases ha : a.findSharedLoan? ℓ_s with
    | some _ => rw [ha] at hf; cases hf; simp [Val.hasBorInLoanShr, iha ha]
    | none => rw [ha] at hf; simp [Val.hasBorInLoanShr, ihb hf]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem Val.exists_findSharedLoan?_of_hasBorInLoanShr {z : Val} {ℓ : Loan}
    (hz : z.hasBorInLoanShr ℓ = Bool.true) :
    ∃ ℓ_s w_s, (z.countLoanShr ℓ_s ≤ 1 → z.findSharedLoan? ℓ_s = some w_s) ∧
      w_s.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | loanShr ℓ₀ w _ =>
    exact ⟨ℓ₀, w, fun _ => by simp [Val.findSharedLoan?], hz⟩
  | pair a b iha ihb =>
    simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hz
    rcases hz with ha | hb
    · obtain ⟨ℓ_s, w_s, hfa, hbw⟩ := iha ha
      refine ⟨ℓ_s, w_s, fun hle => ?_, hbw⟩
      simp only [Val.countLoanShr] at hle
      simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa (by omega)]
    · obtain ⟨ℓ_s, w_s, hfb, hbw⟩ := ihb hb
      refine ⟨ℓ_s, w_s, fun hle => ?_, hbw⟩
      simp only [Val.countLoanShr] at hle
      have hfb' := hfb (by omega)
      have hbp := Val.countLoanShr_pos_of_findSharedLoan? hfb'
      have ha0 := Val.findSharedLoan?_eq_none_iff.mpr (show a.countLoanShr ℓ_s = 0 by omega)
      simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ha0, hfb']
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    obtain ⟨ℓ_s, w_s, hfa, hbw⟩ := ih hz
    exact ⟨ℓ_s, w_s, fun hle => by
      simpa [Val.findSharedLoan?] using hfa (by simpa [Val.countLoanShr] using hle), hbw⟩
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hz

theorem State.AllSharedLoansBorrowsHaveLoan.to_sharedLoansBorrowsHaveLoan {Ω : State}
    (hall_shr : Ω.AllSharedLoansBorrowsHaveLoan) : Ω.SharedLoansBorrowsHaveLoan := by
  intro ℓ_s w_s ℓ hf hb
  apply hall_shr ℓ
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ_s) with
  | some _ =>
    rw [henv] at hf; cases hf
    obtain ⟨_, ⟨id, z⟩, _, hEq, hfz, _⟩ := List.findSome?_eq_some_iff.mp henv
    have hm : (id, z) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env := by rw [hEq]; simp
    exact .inl ⟨id, z, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm,
      Val.hasBorInLoanShr_of_findSharedLoan? hfz hb⟩
  | none =>
    rw [henv] at hf
    obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
    exact .inr ⟨A, by rw [hEqA]; simp, z, by rw [hEqz]; simp,
      Val.hasBorInLoanShr_of_findSharedLoan? hfz hb⟩

theorem State.SharedLoansBorrowsHaveLoan.to_all {Ω : State}
    (hu : Ω.UniqueLoanShr) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    Ω.AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany
  rcases hany with ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hzm, hz⟩
  · obtain ⟨ℓ_s, w_s, hfz, hbw⟩ := Val.exists_findSharedLoan?_of_hasBorInLoanShr hz
    have hfind := (State.findSharedLoanVal?_eq_some_iff (hu ℓ_s)).mpr
      (.inl ⟨id, z, hid, hfz ((hu ℓ_s).1 id z hid)⟩)
    exact hshr ℓ_s w_s ℓ hfind hbw
  · obtain ⟨ℓ_s, w_s, hfz, hbw⟩ := Val.exists_findSharedLoan?_of_hasBorInLoanShr hz
    have hz_le : z.countLoanShr ℓ_s ≤ 1 := by
      have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ_s) hzm)
      have h2 := list_le_sum_of_mem
        (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ_s) B.vals) hA)
      have h3 := (hu ℓ_s).2.2.1; dsimp only [absSumCnt, listSumCnt] at h2 h3; omega
    have hfind := (State.findSharedLoanVal?_eq_some_iff (hu ℓ_s)).mpr
      (.inr ⟨A, hA, z, hzm, hfz hz_le⟩)
    exact hshr ℓ_s w_s ℓ hfind hbw

theorem State.anyBorInLoanShr_of_lookup_hasBorInLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hb : v.hasBorInLoanShr ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ := by
  induction h generalizing v with
  | id id => exact .inl ⟨id, v, hlook, hb⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hA, v, List.mem_of_getElem? hlook, hb⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hp (by simp [Val.hasBorInLoanShr, hb])
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hp (by simp [Val.hasBorInLoanShr, hb])
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook
      exact ih hp (Val.containsBorrowShrRes_of_hasBorInLoanShr hb)

theorem State.anyBorInLoanShr_of_lookup_loanShr {Ω : State} {h : Hole} {ℓ_s ℓ : Loan} {w_s : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ_s w_s))
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ :=
  State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hb

theorem State.anyBorInLoanShr_of_lookup_insideSharedValue {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hin : h.insideSharedValue = Bool.true) (hlook : Ω.lookup h = some v)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ := by
  induction h generalizing v with
  | id _ | abs _ _ => simp [Hole.insideSharedValue] at hin
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, Hole.insideSharedValue, ValStep.isShared,
      Bool.false_or, Bool.true_or] at hin hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hin hp (by simp [Val.containsBorrowShrRes, hb])
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hin hp (by simp [Val.containsBorrowShrRes, hb])
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook
      exact State.anyBorInLoanShr_of_lookup_loanShr hp hb

theorem State.anyBorInLoanShr_of_hole_update_imp {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hany' : Ω'.AnyBorInLoanShr ℓ) :
    Ω.AnyBorInLoanShr ℓ ∨ w.hasBorInLoanShr ℓ = Bool.true ∨
      (h.insideSharedValue = Bool.true ∧ w.containsBorrowShrRes ℓ = Bool.true) := by
  induction h generalizing u w Ω' with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    rcases hany' with ⟨id, z, hg, hz⟩ | hB
    · by_cases he : id = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact .inr (.inl hz)
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, z, hg, hz⟩)
    · exact .inl (.inr hB)
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      simp only [hA] at hlook hupd
      split at hupd <;> try contradiction
      injection hupd with hΩ; subst hΩ
      rcases hany' with hE | ⟨B', hB', z', hz', hzb⟩
      · exact .inl (.inl hE)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz'
          rcases List.mem_or_eq_of_mem_set hz' with hm | rfl
          · exact .inl (.inr ⟨A, List.mem_of_find?_eq_some hA, z', hm, hzb⟩)
          · exact .inr (.inl hzb)
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
          exact .inl (.inr ⟨B, hB, z', hz', hzb⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw_pair | hshr_pair
      · exact .inl h₀_any
      · simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hw_pair
        rcases hw_pair with hwa | hwb
        · exact .inr (.inl hwa)
        · exact .inl (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hp
            (by simp [Val.hasBorInLoanShr, hwb]))
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hshr_pair
        rcases hshr_pair with ⟨hin, hwa | hwb⟩
        · exact .inr (.inr ⟨by simpa [Hole.insideSharedValue, ValStep.isShared] using hin, hwa⟩)
        · exact .inl (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hp
            (by simp [Val.containsBorrowShrRes, hwb]))
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw_pair | hshr_pair
      · exact .inl h₀_any
      · simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hw_pair
        rcases hw_pair with hwa | hwb
        · exact .inl (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hp
            (by simp [Val.hasBorInLoanShr, hwa]))
        · exact .inr (.inl hwb)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hshr_pair
        rcases hshr_pair with ⟨hin, hwa | hwb⟩
        · exact .inl (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hp
            (by simp [Val.containsBorrowShrRes, hwa]))
        · exact .inr (.inr ⟨by simpa [Hole.insideSharedValue, ValStep.isShared] using hin, hwb⟩)
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw | ⟨_, hw⟩
      · exact .inl h₀_any
      · exact .inr (.inr ⟨by simp [Hole.insideSharedValue, ValStep.isShared], hw⟩)
      · exact .inr (.inr ⟨by simp [Hole.insideSharedValue, ValStep.isShared], hw⟩)

theorem State.allSharedLoansBorrowsHaveLoan_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hshr : Ω.AllSharedLoansBorrowsHaveLoan) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hsrc : ∀ ℓ, (w.hasBorInLoanShr ℓ = Bool.true ∨
        (h.insideSharedValue = Bool.true ∧ w.containsBorrowShrRes ℓ = Bool.true)) →
      Ω.containsLoanShr ℓ)
    (hkeep : ∀ ℓ, Ω'.containsBorrowShrRes ℓ →
      u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ)) :
    Ω'.AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hbsr' := State.containsBorrowShrRes_of_anyBorInLoanShr hany'
  have hls_Ω : Ω.containsLoanShr ℓ := by
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany' with h₀ | hw | hsw
    · exact hshr ℓ h₀
    · exact hsrc ℓ (.inl hw)
    · exact hsrc ℓ (.inr hsw)
  exact State.containsLoanShr_of_hole_update hlook hupd huniq (hkeep ℓ hbsr') hls_Ω

theorem State.allSharedLoansBorrowsHaveLoan_set_of_none {Ω : State} {id₀ : Ident} {w : Val}
    (hshr : Ω.AllSharedLoansBorrowsHaveLoan) (hnone : Ω id₀ = none)
    (hw : ∀ ℓ, w.hasBorInLoanShr ℓ = Bool.true → Ω.containsLoanShr ℓ) :
    (Ω.set id₀ w).AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hls : Ω.containsLoanShr ℓ := by
    rcases hany' with ⟨id, z, hg, hz⟩ | hB
    · by_cases he : id = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact hw ℓ hz
      · rw [State.set_ne _ _ he] at hg; exact hshr ℓ (.inl ⟨id, z, hg, hz⟩)
    · exact hshr ℓ (.inr hB)
  rcases hls with ⟨id', v', hg, hc⟩ | hA
  · have hne : id' ≠ id₀ := fun he => by subst he; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v', by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr hA

theorem State.containsLoanShr_of_hole_relocate {Ω Ω₁ : State} {h : Hole}
    {v w_hole w_new : Val} {u : Unnamed} {ℓ : Loan}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w_hole = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (hwh_ls : w_hole.countLoanShr ℓ = 0)
    (hwn_ls : v.countLoanShr ℓ ≤ w_new.countLoanShr ℓ)
    (hls_Ω : Ω.containsLoanShr ℓ) :
    (Ω₁.set (.unnamed u) w_new).containsLoanShr ℓ := by
  obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
    (state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
  have hnone₀ : Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  rcases hls_Ω with ⟨id', u', hg', hc'⟩ | ⟨A, hA, hc'⟩
  · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
    by_cases he₀ : id' = id₀
    · subst he₀; rw [hid₀] at hg'; cases hg'
      by_cases hn : 1 ≤ v_new.countLoanShr ℓ
      · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hid₀; cases hid₀
        exact .inl ⟨id', v_new, by rw [State.set_ne _ _ hne_u, hset, State.set_self],
          Val.containsLoanShr_iff_countLoanShr_pos.mpr hn⟩
      · exact .inl ⟨.unnamed u, w_new, State.set_self ..,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (by omega)⟩
    · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hg'; cases hg'
      exact .inl ⟨id', u', by rw [State.set_ne _ _ hne_u, hset, State.set_ne _ _ he₀, hg'], hc'⟩
  · exact .inr ⟨A, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hA, hc'⟩

private theorem ReleaseAbsProjsI.anyBorInLoanShr_imp {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {ℓ : Loan}
    (hany : Ω'.AnyBorInLoanShr ℓ) : Ω.AnyBorInLoanShr ℓ := by
  induction hrel with
  | nil _ => exact hany
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hany with ⟨id, z, hid, hz⟩ | ⟨B', hB', z, hz, hzb⟩
    · exact .inl ⟨id, z, by simpa [State.updateAbsProjs_apply] using hid, hz⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      refine .inr ⟨B, hB, z, ?_, hzb⟩
      split at hz <;> exact hz

private theorem State.anyBorInLoanShr_resolvePendingLoanProjs_iff {Ω : State} {ℓ₀ : Loan}
    {σ_new : SymId} {ℓ : Loan} :
    (Ω.resolvePendingLoanProjs ℓ₀ σ_new).AnyBorInLoanShr ℓ ↔ Ω.AnyBorInLoanShr ℓ := by
  constructor
  · rintro (⟨id, z, hid, hz⟩ | ⟨B', hB', z, hz, hzb⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact .inr ⟨B, hB, z, hz, hzb⟩
  · rintro (⟨id, z, hid, hz⟩ | ⟨B, hB, z, hz, hzb⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, z, hz, hzb⟩

private theorem State.anyBorInLoanShr_removeWaitsOnAll_iff {Ω : State} {aid : AbsId} {ℓ : Loan} :
    (Ω.removeWaitsOnAll aid).AnyBorInLoanShr ℓ ↔ Ω.AnyBorInLoanShr ℓ := by
  constructor
  · rintro (⟨id, z, hid, hz⟩ | ⟨B', hB', z, hz, hzb⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact .inr ⟨B, hB, z, hz, hzb⟩
  · rintro (⟨id, z, hid, hz⟩ | ⟨B, hB, z, hz, hzb⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, z, hz, hzb⟩

private theorem splitPendingByTy_hasBorInLoanShr_of_canSplitPendingMut (R : List RegionVar)
    {v : Val} (τ : Ty) (hv : v.canSplitPendingMut = Bool.true) (ℓ : Loan) :
    (splitPendingByTy R v τ).1.hasBorInLoanShr ℓ = Bool.false := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.hasBorInLoanShr] <;>
      first | rfl | (split <;> rfl)
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy, Val.hasBorInLoanShr] <;> first | rfl | (split <;> rfl)
  | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canSplitPendingMut] at hv
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      simpa [splitPendingByTy, Val.hasBorInLoanShr] using ih τ₀ hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTy] using this (.left w _) hv
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      simpa [splitPendingByTy, Val.hasBorInLoanShr] using ih τ₁ hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTy] using this (.right w _) hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hv
    cases τ with
    | pair τ₀ τ₁ =>
      simp [splitPendingByTy, Val.hasBorInLoanShr, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTy] using this (.pair v₀ v₁) (by simp [Val.canSplitPendingMut, hv])
  | borrowMut ℓ' w ih =>
    have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]
      split
      · exact ih τ' hw
      · simpa [Val.hasBorInLoanShr] using ih τ' hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTy] using this (.borrowMut ℓ' w) hv

private theorem splitPendingByTy_pipeVals_clean (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ z ∈ (splitPendingByTy R v τ).2.1,
      (∀ ℓ, z.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTy]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp [Val.containsLoanShr, Val.hasBorInLoanShr])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₀ z hz
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₁ z hz
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro z hz
      simp only [splitPendingByTy, List.mem_append] at hz
      rcases hz with h₀ | h₁
      · exact ih₀ τ₀ z h₀
      · exact ih₁ τ₁ z h₁
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro z hz
      dsimp only [splitPendingByTy] at hz
      split at hz
      · rw [List.mem_singleton.mp hz]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ih τ' z hz
    | _ => simp [splitPendingByTy]

private theorem splitPendingByTyDag_countBorrowShrRes_le (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ : Loan) :
    (splitPendingByTyDag R v τ).1.countBorrowShrRes ℓ ≤ v.countBorrowShrRes ℓ := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countBorrowShrRes]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countBorrowShrRes] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countBorrowShrRes])
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTyDag, Val.countBorrowShrRes] using ih τ₀
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTyDag, Val.countBorrowShrRes] using ih τ₁
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, Val.countBorrowShrRes]
      have h₀ := ih₀ τ₀
      have h₁ := ih₁ τ₁
      omega
    | _ => simp [splitPendingByTyDag]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · simpa [Val.countBorrowShrRes] using ih τ'
      · simpa [Val.countBorrowShrRes] using ih τ'
    | _ => simp [splitPendingByTyDag]
  | loanShr _ w _ =>
    cases τ <;> simp [splitPendingByTyDag]

private theorem splitPendingByTyDag_hasBorInLoanShr_of_canSplitPendingMut (R : List RegionVar)
    {v : Val} (τ : Ty) (hv : v.canSplitPendingMut = Bool.true) (ℓ : Loan) :
    (splitPendingByTyDag R v τ).1.hasBorInLoanShr ℓ = Bool.false := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.hasBorInLoanShr] <;>
      first | rfl | (split <;> rfl)
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.hasBorInLoanShr] <;> first | rfl | (split <;> rfl)
  | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canSplitPendingMut] at hv
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      simpa [splitPendingByTyDag, Val.hasBorInLoanShr] using ih τ₀ hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTyDag] using this (.left w _) hv
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
      simpa [splitPendingByTyDag, Val.hasBorInLoanShr] using ih τ₁ hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTyDag] using this (.right w _) hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hv
    cases τ with
    | pair τ₀ τ₁ =>
      simp [splitPendingByTyDag, Val.hasBorInLoanShr, ih₀ τ₀ hv.1, ih₁ τ₁ hv.2]
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTyDag] using this (.pair v₀ v₁) (by simp [Val.canSplitPendingMut, hv])
  | borrowMut ℓ' w ih =>
    have hw : w.canSplitPendingMut = Bool.true := by simpa [Val.canSplitPendingMut] using hv
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · exact ih τ' hw
      · simpa [Val.hasBorInLoanShr] using ih τ' hw
    | _ =>
      have : ∀ u : Val, u.canSplitPendingMut = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.canSplitPendingMut, Val.hasBorInLoanShr]
      simpa [splitPendingByTyDag] using this (.borrowMut ℓ' w) hv

private theorem splitPendingByTyDag_pipeVals_clean (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ z ∈ (splitPendingByTyDag R v τ).2.1,
      (∀ ℓ, z.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, z.hasBorInLoanShr ℓ = Bool.false) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _ | sym _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp [Val.containsLoanShr, Val.hasBorInLoanShr])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | symB _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;>
      first | exact False.elim ‹_› | (split <;> simp)
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₀ z hz
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro z hz; exact ih τ₁ z hz
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro z hz
      simp only [splitPendingByTyDag, List.mem_append] at hz
      rcases hz with h₀ | h₁
      · exact ih₀ τ₀ z h₀
      · exact ih₁ τ₁ z h₁
    | _ => simp [splitPendingByTyDag]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro z hz
      dsimp only [splitPendingByTyDag] at hz
      split at hz
      · rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · exact ih τ' z htl
      · exact ih τ' z hz
    | _ => simp [splitPendingByTyDag]

private theorem State.allSharedLoansBorrowsHaveLoan_of_reorg {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan)
    (hreorg : ReorgITreeM m Ω Ω' k e) :
    Ω'.AllSharedLoansBorrowsHaveLoan := by
  induction hreorg with
  | none => exact hshr
  | seq h₁ _ ih₁ ih₂ => exact ih₂ (h₁.preserves_envBorrowsHaveLoan hno) (ih₁ hno hshr)
  | congr _ _ ih => exact ih hno hshr
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try simp [Val.lookup] at hln
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₁ hlook_loan₁ hupd₂
      (huniq.of_update hupd₁) (fun ℓ' hs => ?_) (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
      rcases hs with hw | ⟨_, hw⟩
      · exact Val.containsBorrowShrRes_of_hasBorInLoanShr hw
      · exact hw
    exact State.containsLoanShr_of_hole_update hbor hupd₁
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
      (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
        (by simpa [Val.containsBorrowShrRes] using hbv) hno)
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @endSharedLoan Ω Ω' h ℓ v k hlook hnoBor hupd _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => ?_) (fun ℓ' hbsr' => ?_)
    · have hbv : v.containsBorrowShrRes ℓ' = Bool.true :=
        hs.elim Val.containsBorrowShrRes_of_hasBorInLoanShr And.right
      exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv)
    · have hne : ℓ' ≠ ℓ := by
        rintro rfl; apply hnoBor
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
      simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω'₀ h_loan h_borrow ℓ τ τ_b v _
      hloan hbor hloanNotAbs hborNotAbs hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ _ =>
    have hdisj : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor; rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try simp [Val.lookup] at hbr
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbr)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hshr₃ : Ω₃.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        (fun ℓ' hs => by
          have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hs with hw | ⟨_, hw⟩
            · exact Val.containsBorrowShrRes_of_hasBorInLoanShr (by simpa [Val.hasBorInLoanShr] using hw)
            · simpa [Val.containsBorrowShrRes] using hw
          exact State.containsLoanShr_of_lookup_borrowShrRes hloanNotAbs hloan
            (by simpa [Val.containsBorrowShrRes] using hbv) hno)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hlook_loan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₃ hlook_loan₃ hupd₂
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
        ((State.update_idem hclear₁ _).trans hupd₁)
      have hm_end : Ω_mid.update h_loan (.loanMut ℓ' τ) = some Ω'₀ := (State.update_idem hm₂ _).trans hupd₂
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
        rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact h₂
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
            exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
        · simp [Val.treeSum, fBorShrRes] at hmut
      have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
        intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
      apply hnoLoan; apply State.containsLoan_of_anyValTree
      rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
      · exact .inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
      · exact .inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne,
      Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ']
  | expandPair _ hlook _ _ _ hupd huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | @expandSymPair Ω Ω₁ h σ σ₀ σ₁ τ₀ τ₁ _ _ hlook _ _ _ hupd huniq _ =>
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
        (fun _ hs => by
          have hmk : ∀ σ' τ' ℓ', (Val.mkSym σ' τ').hasBorInLoanShr ℓ' = Bool.false := fun σ' τ' ℓ' => by
            unfold Val.mkSym; split <;> rfl
          rcases hs with hw | ⟨_, hw⟩
          · simp [Val.hasBorInLoanShr, hmk] at hw
          · simp [Val.containsBorrowShrRes, Val.mkSym_containsBorrowShrRes] at hw)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro ℓ' hany'
    have hany₁ : Ω₁.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨B, hB, z, hz, hzb⟩
    rcases hshr₁ ℓ' hany₁ with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, hc⟩
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ hupd huniq howner huniqOwner _ _ _ _ =>
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro ℓ' hany'
    have hany₁ : Ω₁.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == ownerId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
          simp only [he, ↓reduceIte] at hz
          rcases List.mem_append.mp hz with hz_old | hz_new
          · exact .inr ⟨B, hB, z, hz_old, hzb⟩
          · rw [List.mem_singleton.mp hz_new] at hzb; simp [Val.hasBorInLoanShr] at hzb
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B, hB, z, hz, hzb⟩
    rcases hshr₁ ℓ' hany₁ with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == ownerId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hc
  | @expandSymRefMutNested Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf _ _ hlook _ _ _ _ _ _ _ hupd huniq howner huniqOwner _ _ _ _ _ =>
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    intro ℓ' hany'
    have hany₁ : Ω₁.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == ownerId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
          simp only [he, ↓reduceIte] at hz
          rcases List.mem_append.mp hz with hz_old | hz_new
          · exact .inr ⟨B, hB, z, hz_old, hzb⟩
          · rw [List.mem_singleton.mp hz_new] at hzb; simp [Val.hasBorInLoanShr] at hzb
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B, hB, z, hz, hzb⟩
    rcases hshr₁ ℓ' hany₁ with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == ownerId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hc
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ _ _ hlook _ _ _ _ hupd huniq howner _ _ _ =>
    intro ℓ' hany'
    have hany₁ : Ω₁.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        dsimp only at hz
        split at hz
        · rcases List.mem_append.mp hz with hz_old | hz_new
          · exact .inr ⟨B, hB, z, hz_old, hzb⟩
          · rw [List.mem_singleton.mp hz_new] at hzb
            simp [Val.hasBorInLoanShr, Val.mkSym_containsBorrowShrRes] at hzb
        · exact .inr ⟨B, hB, z, hz, hzb⟩
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      refine .inr ⟨{ A_owner.expandSymRef σ σ₀ r τ₀ with
          vals := A_owner.vals ++ [.loanShr ℓ' (Val.mkSym σ₀ τ₀)] }, ?_, ?_⟩
      · refine List.mem_map.mpr ⟨A_owner, List.mem_of_find?_eq_some howner, ?_⟩
        have hself : A_owner.absId = ownerId :=
          eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ownerId) howner)
        simp [hself, RegionAbs.expandSymRef]
      · exact List.any_eq_true.mpr ⟨.loanShr ℓ' (Val.mkSym σ₀ τ₀),
          List.mem_append_right _ (List.mem_singleton_self _), by simp [Val.containsLoanShr]⟩
    · have hany₀ : Ω.AnyBorInLoanShr ℓ' := by
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany₁ with h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw
          exact False.elim (hEq hw)
      have hls₁ : Ω₁.containsLoanShr ℓ' :=
        State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) (hshr ℓ' hany₀)
      rcases hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        dsimp only; split
        · simp only [RegionAbs.containsLoanShr, RegionAbs.expandSymRef] at hc ⊢
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
        · exact hc
  | @endAbstraction Ω₀ Ω_mid Ω'₀ A _ _ _ _ _ _ hA _ _ _ hrel hrelProjs _ huniq =>
    intro ℓ' hany'
    have hany_mid := hrelProjs.anyBorInLoanShr_imp hany'
    have hany₀ : Ω₀.AnyBorInLoanShr ℓ' := by
      rcases hany_mid with ⟨id, w, hid, hwb⟩ | ⟨B, hB, z, hzm, hzb⟩
      · rcases hrel.get?_cases hid with hrem | ⟨_, _, _, _, rfl, rfl | rfl⟩ | ⟨_, _, _, rfl, _, rfl⟩
        · exact .inl ⟨id, w, hrem, hwb⟩
        · simp [Val.hasBorInLoanShr] at hwb
        · simp [Val.hasBorInLoanShr] at hwb
        · simp [Val.hasBorInLoanShr] at hwb
      · rw [hrel.abs_eq] at hB
        exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hzm, hzb⟩
    refine hrelProjs.to_containsLoanShr (hrel.to_containsLoanShr ?_)
    rcases hshr ℓ' hany₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id', v', hg, hc⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        rcases hc with ⟨z, hz, hzc⟩
        rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
  | @endAbstractionNested Ω₀ Ω_mid Ω_p A _ _ _ _ _ _ _ hA _ _ hrel hrelProjs _ huniq =>
    intro ℓ' hany'
    have hany_p := State.anyBorInLoanShr_removeWaitsOnAll_iff.mp hany'
    have hany_mid := hrelProjs.anyBorInLoanShr_imp hany_p
    have hany₀ : Ω₀.AnyBorInLoanShr ℓ' := by
      rcases hany_mid with ⟨id, w, hid, hwb⟩ | ⟨B', hB', z, hzm, hzb⟩
      · rcases hrel.get?_cases hid with hrem | ⟨_, _, _, _, rfl, rfl | rfl⟩ | ⟨_, _, _, rfl, _, rfl⟩
        · exact .inl ⟨id, w, hrem, hwb⟩
        · simp [Val.hasBorInLoanShr] at hwb
        · simp [Val.hasBorInLoanShr] at hwb
        · simp [Val.hasBorInLoanShr] at hwb
      · obtain ⟨B, hB, _, hvals⟩ := hrel.abs_mem hB'
        exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hvals ▸ hzm, hzb⟩
    refine State.containsLoanShr_removeWaitsOnAll_iff.mpr
      (hrelProjs.to_containsLoanShr (hrel.to_containsLoanShr ?_))
    rcases hshr ℓ' hany₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id', v', hg, hc⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        rcases hc with ⟨z, hz, hzc⟩
        rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
  | @splitPendingMutBorrow Ω₀ Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg
      pre_p suf_p _ hloan hloanAbs hbor _ hnotInAbs _ hvalid hupd₁ hupd₂ hpipe _
      huniqLoan huniqPipe _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hshr₂ : Ω₂.AllSharedLoansBorrowsHaveLoan := by
      refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₁ hlook_loan₁ hupd₂
        (huniqLoan.of_update hupd₁) (fun ℓ' hs => ?_) (fun _ _ => by simp [Val.treeSum, fLoanShr])
      rcases hs with hw | ⟨_, hw⟩
      · rw [splitPendingByTy_hasBorInLoanShr_of_canSplitPendingMut R_reg τ_in hvalid ℓ'] at hw; cases hw
      · have hle := splitPendingByTy_countBorrowShrRes_le R_reg v_gb τ_in ℓ'
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hw
        have hbv : v_gb.containsBorrowShrRes ℓ' = Bool.true :=
          Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega)
        exact State.containsLoanShr_of_hole_update hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
          (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
          (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
            (by simpa [Val.containsBorrowShrRes] using hbv) hno)
    intro ℓ' hany'
    have hany₂ : Ω₂.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B_mid, hB_mid, rfl⟩ := List.mem_map.mp hB'
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB_mid
        by_cases he : (B.absId == pipeId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
          simp only [he, ↓reduceIte] at hz
          rcases List.mem_append.mp hz with hz_old | hz_new
          · exact .inr ⟨B, hB, z, hz_old, hzb⟩
          · have hclean := (splitPendingByTy_pipeVals_clean R_reg v_gb τ_in z hz_new).2 ℓ'
            rw [hclean] at hzb; cases hzb
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B, hB, z, hz, hzb⟩
    rcases hshr₂ ℓ' hany₂ with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp [Bool.eq_false_iff.mpr he, hc]
  | @splitPendingMutBorrowMulti Ω₀ Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets _ _ _ _
      hloan hloanAbs hbor _ hnotInAbs _ hvalid hupd₁ hupd₂ _ huniqLoan _ _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hshr₂ : Ω₂.AllSharedLoansBorrowsHaveLoan := by
      refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₁ hlook_loan₁ hupd₂
        (huniqLoan.of_update hupd₁) (fun ℓ' hs => ?_) (fun _ _ => by simp [Val.treeSum, fLoanShr])
      rcases hs with hw | ⟨_, hw⟩
      · rw [splitPendingByTyDag_hasBorInLoanShr_of_canSplitPendingMut (targets.flatMap SplitPendingTarget.R_reg) τ_in hvalid ℓ'] at hw; cases hw
      · have hle := splitPendingByTyDag_countBorrowShrRes_le (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in ℓ'
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hw
        have hbv : v_gb.containsBorrowShrRes ℓ' = Bool.true :=
          Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega)
        exact State.containsLoanShr_of_hole_update hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
          (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canSplitPendingMut hvalid ℓ'])
          (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
            (by simpa [Val.containsBorrowShrRes] using hbv) hno)
    intro ℓ' hany'
    have hany₂ : Ω₂.AnyBorInLoanShr ℓ' := by
      rcases hany' with hE | ⟨B', hB', z, hz, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        cases hfind : targets.find? (fun t => t.pipeId == B.absId) with
        | none =>
          simp only [hfind] at hz
          exact .inr ⟨B, hB, z, hz, hzb⟩
        | some t =>
          simp only [hfind] at hz
          rcases List.mem_append.mp hz with hz_old | hz_new
          · exact .inr ⟨B, hB, z, hz_old, hzb⟩
          · have hclean := (splitPendingByTyDag_pipeVals_clean t.R_reg v_gb τ_in z hz_new).2 ℓ'
            rw [hclean] at hzb; cases hzb
    rcases hshr₂ ℓ' hany₂ with hE | ⟨B, hB, hc⟩
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      cases targets.find? (fun t => t.pipeId == B.absId) with
      | none => exact hc
      | some t =>
        simp only [RegionAbs.containsLoanShr] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
  | dropStaticMut hlook _ hnotInAbs hplain _ _ _ _ _ hupd =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr, treeSum_fLoanShr_zero_of_isPlainVal hplain ℓ'])
  | @dropStaticLoanMut Ω₀ A _ _ pre suf _ hA _ hvals _ _ huniq =>
    intro ℓ' hany'
    have hany₀ : Ω₀.AnyBorInLoanShr ℓ' := by
      rcases hany' with ⟨id, z, hg, hz⟩ | ⟨B', hB', z', hz', hzb'⟩
      · exact .inl ⟨id, z, hg, hz⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz'
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          refine .inr ⟨B, hB, z', ?_, hzb'⟩
          rw [hvals]
          rcases List.mem_append.mp hz' with hp | hs
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · exact List.mem_append_right _ hs
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
          exact .inr ⟨B, hB, z', hz', hzb'⟩
    rcases hshr ℓ' hany₀ with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        have hc_new : (pre ++ suf).any (·.containsLoanShr ℓ') = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
            List.any_nil, Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc' ⊢
          exact hc'
        exact .inr ⟨{ B with vals := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | @freezeStatic Ω₀ Ω₁ h_bor ℓ_leak ℓ_s v_plain A τ pre suf _
      hlook _ hnotInAbs hplainTy hupd _ hA _ hvals _ _ huniq _ _ =>
    have hplain := Val.isPlainVal_of_hasPlainTy hplainTy
    have hvp_no : ∀ {z : Val}, z.isPlainVal = Bool.true → ∀ ℓ', z.containsBorrowShrRes ℓ' = Bool.false := by
      intro z hz ℓ'; induction z <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]
    intro ℓ' hany'
    have hany_Ω : Ω₀.AnyBorInLoanShr ℓ' := by
      rcases hany' with ⟨id, z, hg, hz⟩ | ⟨B', hB', z', hz', hzb'⟩
      · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, z, hg, hz⟩) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        have hB₀ : B ∈ Ω₀.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd ▸ hB
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz'
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          rcases List.mem_append.mp hz' with hpre | hsuf
          · rcases List.mem_append.mp hpre with hp | hmid
            · exact .inr ⟨B, hB₀, z', by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hzb'⟩
            · simp only [List.mem_singleton] at hmid; subst hmid
              simp [Val.hasBorInLoanShr, hvp_no hplain ℓ'] at hzb'
          · exact .inr ⟨B, hB₀, z', by rw [hvals]; exact List.mem_append_right _ hsuf, hzb'⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
          exact .inr ⟨B, hB₀, z', hz', hzb'⟩
    exact freezeStatic_containsLoanShr hlook hnotInAbs hplainTy hupd hA hvals huniq (hshr ℓ' hany_Ω)
  | @clearStaticAbs Ω₀ A _ hA _ hempty _ _ huniq =>
    intro ℓ hany_r
    have hany_l : Ω₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hzm, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty.1] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩

theorem ReorgITreeM.preserves_sharedLoansBorrowsHaveLoan {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hu : Ω.UniqueLoanShr) (hno : Ω.EnvBorrowsHaveLoan)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) (hreorg : ReorgITreeM m Ω Ω' k e) :
    Ω'.SharedLoansBorrowsHaveLoan :=
  (State.allSharedLoansBorrowsHaveLoan_of_reorg hno (hshr.to_all hu) hreorg).to_sharedLoansBorrowsHaveLoan

theorem ReorgITreeM.preserves_borrowsHaveLoan {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hu : Ω.UniqueLoanShr) (hno : Ω.EnvBorrowsHaveLoan)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) (hreorg : ReorgITreeM m Ω Ω' k e) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan :=
  ⟨hreorg.preserves_envBorrowsHaveLoan hno,
   hreorg.preserves_sharedLoansBorrowsHaveLoan hu hno hshr⟩

private theorem ToAbs.hasBorInLoanShr_imp {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {z : Val} {ℓ : Loan}
    (hA : A ∈ As) (hz : z ∈ A.vals) (hzb : z.hasBorInLoanShr ℓ = Bool.true) :
    v.hasBorInLoanShr ℓ = Bool.true := by
  induction hto generalizing A z with
  | empty _ => cases hA
  | plain _ _ hpl =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    have hnb : ∀ u : Val, u.isPlainVal = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.hasBorInLoanShr]
    rw [hnb _ hpl] at hzb; cases hzb
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    simp [Val.hasBorInLoanShr] at hzb
  | sharedLoan _ _ _ _ =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    exact hzb
  | sumLeft _ ih | sumRight _ ih => exact ih hA hz hzb
  | pair _ _ _ iha ihb =>
    rcases List.mem_append.mp hA with ha | hb
    · simp [Val.hasBorInLoanShr, iha ha hz hzb]
    · simp [Val.hasBorInLoanShr, ihb hb hz hzb]
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    rw [List.mem_singleton.mp hA] at hz
    rcases List.mem_cons.mp hz with rfl | hflat
    · simp [Val.hasBorInLoanShr] at hzb
    · obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hflat
      exact ih hB hzB hzb
  | symB _ _ _ _ _ _ =>
    rw [List.mem_singleton.mp hA] at hz; cases hz

private theorem MergeAbs.mem_vals_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {z : Val} (hz : z ∈ A.vals) : z ∈ A₀.vals ∨ z ∈ A₁.vals := by
  induction hm with
  | union => exact List.mem_append.mp hz
  | mutCancel h₀ h₁ _ ih =>
    rcases ih hz with hm₀ | hm₁
    · rw [h₀]
      rcases List.mem_append.mp hm₀ with hp | hs
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inl (List.mem_append_right _ hs)
    · rw [h₁]
      rcases List.mem_append.mp hm₁ with hp | hs
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inr (List.mem_append_right _ hs)
  | sharedCancel _ h₁ _ ih =>
    rcases ih hz with hm₀ | hm₁
    · exact .inl hm₀
    · rw [h₁]
      rcases List.mem_append.mp hm₁ with hp | hs
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inr (List.mem_append_right _ hs)
  | projCancel _ _ _ _ _ ih => exact ih hz

private theorem State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals {Ω : State} {A : RegionAbs}
    {vals' : List Val} (hshr : Ω.AllSharedLoansBorrowsHaveLoan)
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hvals_bor : ∀ z' ∈ vals', ∀ ℓ, z'.hasBorInLoanShr ℓ = Bool.true →
      ∃ z ∈ A.vals, z.hasBorInLoanShr ℓ = Bool.true)
    (hle : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → List.any vals' (·.containsLoanShr ℓ) = Bool.true) :
    (Ω.updateAbsVals A.absId vals').AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hany₀ : Ω.AnyBorInLoanShr ℓ := by
    rcases hany' with ⟨id, z, hg, hz⟩ | ⟨B', hB', z', hz', hzb'⟩
    · exact .inl ⟨id, z, by simpa [State.updateAbsVals, State.get?] using hg, hz⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hz'
        obtain ⟨z, hz, hzb⟩ := hvals_bor z' hz' ℓ hzb'
        exact .inr ⟨A, List.mem_of_find?_eq_some hA, z, hz, hzb⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
        exact .inr ⟨B, hB, z', hz', hzb'⟩
  rcases hshr ℓ hany₀ with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
  · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact .inr ⟨{ B with vals := vals' },
        List.mem_map.mpr ⟨B, hB, by simp⟩, by simpa [RegionAbs.containsLoanShr] using hle ℓ hc'⟩
    · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩

private theorem RewriteBorrowShr.anyBorInLoanShr_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    ℓ = ℓ₁ ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | refl => exact .inr hany
  | step _ hlook hupd _ ih =>
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany with h₀ | hw | ⟨_, hw⟩
    · exact ih h₀
    · simp [Val.hasBorInLoanShr] at hw
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw; exact .inl hw

private theorem RewriteBorrowShrRes.anyBorInLoanShr_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    ℓ = ℓ₁ ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | refl => exact .inr hany
  | stepShr _ hlook hupd _ ih | stepRes _ hlook hupd _ ih =>
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany with h₀ | hw | ⟨_, hw⟩
    · exact ih h₀
    · simp [Val.hasBorInLoanShr] at hw
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw; exact .inl hw

private theorem RewriteBorrowShrList.anyBorInLoanShr_imp {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    (∃ p ∈ splits, ℓ = p.2) ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | nil => exact .inr hany
  | cons hs _ ih =>
    rcases ih hany with ⟨p, hp, rfl⟩ | h_mid
    · exact .inl ⟨p, .tail _ hp, rfl⟩
    · rcases hs.anyBorInLoanShr_imp h_mid with rfl | h₀
      · exact .inl ⟨_, .head _, rfl⟩
      · exact .inr h₀

private theorem State.allSharedLoansBorrowsHaveLoan_of_reborrowShared
    {Ω_l Ω₁ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_h ℓ_a : Loan}
    {v v_keep v_fresh v_h v_a : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {τ_b : Ty}
    (hshr : Ω_l.AllSharedLoansBorrowsHaveLoan)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn Ω_l) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ_h v_h) = some Ω₁)
    (hsym : (ℓ_h = ℓ₀ ∧ v_h = v_keep ∧ ℓ_a = ℓ₁ ∧ v_a = v_fresh) ∨
            (ℓ_h = ℓ₁ ∧ v_h = v_fresh ∧ ℓ_a = ℓ₀ ∧ v_a = v_keep))
    (hrew_any : ∀ {ℓ}, Ω₃.AnyBorInLoanShr ℓ →
      ℓ = ℓ₁ ∨ (∃ p ∈ splits, ℓ = p.2) ∨ Ω₁.AnyBorInLoanShr ℓ)
    (hrew_ls : ∀ ℓ, Ω₁.containsLoanShr ℓ → Ω₃.containsLoanShr ℓ) :
    (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a] [] [] [] Bool.false)).AllSharedLoansBorrowsHaveLoan := by
  have hpush : ∀ {ℓ'}, (Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ') →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a] [] [] [] Bool.false)).containsLoanShr ℓ' := by
    rintro ℓ' (hls₁ | hpos)
    · rcases hrew_ls ℓ' hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.any_eq_true.mpr
        ⟨.loanShr ℓ_a v_a, .tail _ (.head _), Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos⟩⟩
  have hsum : ∀ ℓ', (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' =
      (Val.loanShr ℓ₀ v).countLoanShr ℓ' + (if ℓ' == ℓ₁ then 1 else 0) + (splits.map Prod.snd).count ℓ' := by
    intro ℓ'; have hc := sharedReborrowVal_countLoanShr hpart ℓ'
    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [Val.countLoanShr] at hc ⊢ <;> omega
  have hfrom_sum : ∀ ℓ', 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' →
      Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ' := by
    intro ℓ' hle
    by_cases h1 : 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ'
    · left
      have hts : ∀ z : Val, z.treeSum (fLoanShr ℓ') = z.countLoanShr ℓ' := fun z => by
        induction z <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]
      exact (State.containsLoanShr_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup
        (State.lookup_of_update hupd) (by rw [hts]; exact h1))
    · right; omega
  have hfrom_Ωl : ∀ {ℓ'}, Ω_l.containsLoanShr ℓ' →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a] [] [] [] Bool.false)).containsLoanShr ℓ' := by
    intro ℓ' hls_Ω
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
    have hsplit : Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · by_cases he : id'' = id₀
          · subst he; rw [hid₀] at hg''; cases hg''
            have hup := Val.containsLoanShr_iff_countLoanShr_pos.mp hc''
            by_cases hvn : 1 ≤ v_new.countLoanShr ℓ'
            · left; exact .inl ⟨id'', v_new, by rw [hset, State.set_self],
                Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩
            · right; omega
          · left; exact .inl ⟨id'', u'', by rw [hset, State.set_ne _ _ he, hg''], hc''⟩
        · left; exact .inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hin hupd] using hB, hc''⟩
      | true =>
        obtain ⟨henv, _, hbal⟩ := ht hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · left; exact .inl ⟨id'', u'', by simpa [State.get?, henv] using hg'', hc''⟩
        · obtain ⟨u'', hu'', huc⟩ := List.any_eq_true.mp hc''
          have hu_pos := Val.containsLoanShr_iff_countLoanShr_pos.mp huc
          have hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω_l.abs :=
            Nat.le_trans hu_pos (Nat.le_trans (list_le_sum_of_mem (List.mem_map_of_mem hu''))
              (list_le_sum_of_mem (List.mem_map_of_mem hB)))
          by_cases hpa : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω₁.abs
          · left; right; exact Classical.byContradiction fun hnone => by
              have hzero : absSumCnt (Val.countLoanShr ℓ') Ω₁.abs = 0 := by
                simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
                intro x hx; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hx
                simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
                intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
                cases hc : z.containsLoanShr ℓ' with
                | false => rfl
                | true => exact False.elim (hnone ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, hc⟩⟩)
              omega
          · right; omega
    rcases hsplit with hls₁ | hpos₀
    · exact hpush (.inl hls₁)
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; omega))
  intro ℓ' hany_push
  have hany₃_or_va : Ω₃.AnyBorInLoanShr ℓ' ∨ v_a.containsBorrowShrRes ℓ' = Bool.true := by
    rcases hany_push with hE | ⟨B, hB, z, hz, hzb⟩
    · exact .inl (.inl hE)
    · rcases List.mem_append.mp hB with hB₃ | hnew
      · exact .inl (.inr ⟨B, hB₃, z, hz, hzb⟩)
      · rw [List.mem_singleton.mp hnew] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · simp [Val.hasBorInLoanShr] at hzb
        · rw [List.mem_singleton.mp hz'] at hzb
          exact .inr hzb
  rcases hany₃_or_va with hany₃ | hva_bor
  · rcases hrew_any hany₃ with rfl | ⟨p, hp, rfl⟩ | hany₁
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; simp at this; omega))
    · have hpos : 0 < (splits.map Prod.snd).count p.2 :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact hpush (hfrom_sum p.2 (by have := hsum p.2; omega))
    · have hany_l : Ω_l.AnyBorInLoanShr ℓ' := by
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany₁ with h₀ | hvh | ⟨_, hvh⟩
        · exact h₀
        · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
            · exact (hpart.containsBorrowShrRes_imp ℓ').1 hvh
            · exact (hpart.containsBorrowShrRes_imp ℓ').2 hvh
          exact State.anyBorInLoanShr_of_lookup_loanShr hlook hbv
        · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
            · exact (hpart.containsBorrowShrRes_imp ℓ').1 hvh
            · exact (hpart.containsBorrowShrRes_imp ℓ').2 hvh
          exact State.anyBorInLoanShr_of_lookup_loanShr hlook hbv
      exact hfrom_Ωl (hshr ℓ' hany_l)
  · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
      rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact (hpart.containsBorrowShrRes_imp ℓ').2 hva_bor
      · exact (hpart.containsBorrowShrRes_imp ℓ').1 hva_bor
    exact hfrom_Ωl (hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv))

private theorem State.allSharedLoansBorrowsHaveLoan_of_stateRel {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hshr : Ω_l.AllSharedLoansBorrowsHaveLoan)
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) :
    Ω_r.AllSharedLoansBorrowsHaveLoan := by
  induction hrel with
  | refl => exact hshr
  | trans h₀₁ _ ih₁ ih₂ => exact ih₂ (h₀₁.preserves_envBorrowsHaveLoan hno) (ih₁ hno hshr)
  | congr _ _ ih => exact ih hno hshr
  | toSymbolic hlook hplain _ hupd _ _ _ huniq =>
    have hno_pl : ∀ z : Val, z.isPlainVal = Bool.true → ∀ ℓ, z.treeSum (fLoanShr ℓ) = 0 := by
      intro z hz ℓ; induction z <;> simp_all [Val.isPlainVal, Val.treeSum, fLoanShr]
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' _ => by simp [hno_pl _ hplain ℓ', Val.treeSum, fLoanShr])
  | @moveValue Ω_l₀ Ω₁ h v u _ _ _ hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | hB
      · by_cases he : id = .unnamed u
        · subst he; rw [State.set_self] at hg; cases hg
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hz
        · rw [State.set_ne _ _ he] at hg
          rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, z, hg, hz⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
      · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr hB) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
    exact State.containsLoanShr_of_hole_relocate hnotInAbs hlook hupd hfresh rfl (Nat.le_refl _)
      (hshr ℓ hany_l)
  | @toAbs Ω_l u v As _ _ hlook htoAbs _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | ⟨B, hB, z, hzm, hzb⟩
      · simp only [State.pushAbsList_apply, State.erase_apply] at hg
        split at hg <;> try contradiction
        exact .inl ⟨id, z, hg, hz⟩
      · rcases List.mem_append.mp hB with hB_old | hB_new
        · exact .inr ⟨B, hB_old, z, hzm, hzb⟩
        · exact .inl ⟨.unnamed u, v, hlook, htoAbs.toToAbs.hasBorInLoanShr_imp hB_new hzm hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hlook] at hg'; cases hg'
        obtain ⟨A, hA, hcA⟩ := htoAbs.toToAbs.containsLoanShr hc'
        exact .inr ⟨A, List.mem_append_right _ hA, hcA⟩
      · exact .inl ⟨id', v', by simp [State.pushAbsList_apply, State.erase_apply,
          beq_false_of_ne heq, hg'], hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hrem | rfl
        · simp only [State.removeAbs, List.mem_filter] at hrem
          exact .inr ⟨B, hrem.1.1, z, hzm, hzb⟩
        · rcases hm.toMergeAbs.mem_vals_imp hzm with hz₀ | hz₁
          · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z, hz₀, hzb⟩
          · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z, hz₁, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨B, List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
              by simp [bne, Bool.eq_false_iff.mpr h₁]⟩), hc'⟩
  | @mergeAbsWaits Ω_l A₀ A₁ A _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hrem | rfl
        · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hrem
          obtain ⟨B₁, ⟨B₀, ⟨⟨hB₀, _⟩, _⟩, rfl⟩, rfl⟩ := hrem
          exact .inr ⟨B₀, hB₀, z, hzm, hzb⟩
        · rcases hm.mem_vals_imp hzm with hz₀ | hz₁
          · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z, hz₀, hzb⟩
          · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z, hz₁, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨((B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId),
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn A.absId A₀.absId,
                List.mem_map.mpr ⟨B, List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h₁]⟩, rfl⟩, rfl⟩), hc'⟩
  | @mergeParentChildWaits Ω_l A₀ A₁ A' _ hA₀ hA₁ _ _ _ _ _ hm huniq₀ huniq₁ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hrem | rfl
        · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hrem
          obtain ⟨B₁, ⟨B₀, ⟨⟨hB₀, _⟩, _⟩, rfl⟩, rfl⟩ := hrem
          exact .inr ⟨B₀, hB₀, z, hzm, hzb⟩
        · rcases hm.mem_vals_imp hzm with hz₀ | hz₁
          · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z, hz₀, hzb⟩
          · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z, hz₁, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀
        rw [hBA] at hc'
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
          List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁
          rw [hBA] at hc'
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
            List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn A'.absId A₀.absId,
                List.mem_map.mpr ⟨B, List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h₁]⟩, rfl⟩, rfl⟩), hc'⟩
  | @absTaintNoPureShr Ω_l A _ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B', hB', z, hzm, hzb⟩
      · exact .inl hE
      · simp only [State.updateAbsNoPureShr, List.mem_map] at hB'
        obtain ⟨B₀, hB₀, hEq⟩ := hB'
        split at hEq <;> subst hEq <;> exact .inr ⟨B₀, hB₀, z, hzm, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · have hc'' : (if B.absId == A.absId then { B with noPureShr := Bool.true } else B).containsLoanShr ℓ =
          Bool.true := by split <;> exact hc'
      exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc''⟩
  | @clearAbs Ω_l A _ hA hempty _ _ huniq =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hzm, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty.1] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | @freshMutLoan Ω_l₀ Ω₁ h v ℓ₀ τ u _ _ hlook _ hupd hfreshAnon _ _ _ hnotInAbs _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | hB
      · by_cases he : id = .unnamed u
        · subst he; rw [State.set_self] at hg; cases hg
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hz
        · rw [State.set_ne _ _ he] at hg
          rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, z, hg, hz⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
      · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr hB) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
    exact State.containsLoanShr_of_hole_relocate hnotInAbs hlook hupd hfreshAnon rfl
      (by simp [Val.countLoanShr]) (hshr ℓ hany_l)
  | freshSharedLoan hlook _ hupd _ huniq _ _ _ hnotInAbs _ =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hlook
        (hs.elim id And.right) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ _ huniq _ _ _ =>
    have hshr₁ := State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => by
        rcases hs with hw | ⟨hin, hw⟩
        · exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hw)
        · exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hlook hw))
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
    exact State.allSharedLoansBorrowsHaveLoan_set_of_none hshr₁ hfreshAnon
      (fun _ hb => by simp [Val.hasBorInLoanShr] at hb)
  | freshSharedBorrow _ hfreshAnon _ _ =>
    exact State.allSharedLoansBorrowsHaveLoan_set_of_none hshr hfreshAnon
      (fun _ hb => by simp [Val.hasBorInLoanShr] at hb)
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ huniq _ _ _ hrewSplits =>
    refine State.allSharedLoansBorrowsHaveLoan_of_reborrowShared hshr hlook huniq hpart hupd
      (.inr ⟨rfl, rfl, rfl, rfl⟩) (fun hany => ?_)
      (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.anyBorInLoanShr_imp hany with hm | hany₂
    · exact .inr (.inl hm)
    · rcases hrew.anyBorInLoanShr_imp hany₂ with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absEndSharedLoan Ω_l₀ Ω_r₀ h ℓ₀ v _ _ hlook hnoBor hupd _ huniq _ =>
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => ?_) (fun ℓ' hbsr' => ?_)
    · have hbv : v.containsBorrowShrRes ℓ' = Bool.true :=
        hs.elim Val.containsBorrowShrRes_of_hasBorInLoanShr And.right
      exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv)
    · have hne : ℓ' ≠ ℓ₀ := by
        rintro rfl; apply hnoBor
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
      simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @absEndSharedLoanDrop Ω_l A ℓ₀ v pre suf _ hA hvals hnoBor hdrop _ huniq _ =>
    intro ℓ' hany'
    have hany₀ : Ω_l.AnyBorInLoanShr ℓ' := by
      rcases hany' with ⟨id, z, hg, hz⟩ | ⟨B', hB', z', hz', hzb'⟩
      · exact .inl ⟨id, z, by simpa [State.updateAbsVals, State.get?] using hg, hz⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz'
          have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
          have hz_A : z' ∈ B.vals := by
            rw [hvals]
            rcases List.mem_append.mp hz' with hp | hs
            · exact List.mem_append_left _ (List.mem_append_left _ hp)
            · exact List.mem_append_right _ hs
          exact .inr ⟨B, hB, z', hz_A, hzb'⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
          exact .inr ⟨B, hB, z', hz', hzb'⟩
    have hne : ℓ' ≠ ℓ₀ := by
      rintro rfl; apply hnoBor
      rcases hany₀ with ⟨id, z, hg, hz⟩ | ⟨B, hB, z, hz, hzb⟩
      · exact .inl ⟨id, z, hg, Val.containsBorrowShrRes_of_hasBorInLoanShr hz⟩
      · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hz, Val.containsBorrowShrRes_of_hasBorInLoanShr hzb⟩⟩
    have hnv : v.containsLoanShr ℓ' = Bool.false := Val.isShrDropVal_containsLoanShr_false hdrop ℓ'
    rcases hshr ℓ' hany₀ with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        have hc_new : List.any (pre ++ suf) (·.containsLoanShr ℓ') = Bool.true := by
          simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
            Bool.or_eq_true, Val.containsLoanShr, beq_false_of_ne hne, hnv, Bool.or_false] at hc' ⊢
          exact hc'
        exact .inr ⟨{ B with vals := pre ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hc_new⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | @absEndDupSharedBorrow _ A ℓ₁ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' ℓ' hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
      rcases hz' with (hp | rfl) | hs
      · exact ⟨z', .inl (.inl hp), hzb⟩
      · simp [Val.hasBorInLoanShr] at hzb
      · exact ⟨z', .inr hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
        Bool.or_eq_true, Val.containsLoanShr, Bool.false_or] at hc ⊢
      rcases hc with (h | h) | h <;> simp [h]
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ _ huniq _ _ _ hrewSplits =>
    refine State.allSharedLoansBorrowsHaveLoan_of_reborrowShared hshr hloan huniq hpart hupd
      (.inl ⟨rfl, rfl, rfl, rfl⟩) (fun hany => ?_)
      (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.anyBorInLoanShr_imp hany with hm | hany₂
    · exact .inr (.inl hm)
    · rcases hrew.anyBorInLoanShr_imp hany₂ with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absClearValue _ A v pre suf _ hA hplain hvals huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      rcases List.mem_append.mp hz' with hp | hs
      · exact ⟨z', List.mem_append_left _ (List.mem_append_left _ hp), hzb⟩
      · exact ⟨z', List.mem_append_right _ hs, hzb⟩
    · have hnv : v.containsLoanShr ℓ' = Bool.false :=
        Val.containsLoanShr_false_of_hasNoLoansOrBorrows ℓ' hplain
      simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, hnv, Bool.or_false] at hc ⊢
      exact hc
  | @absClearSymB _ A σ τ pre suf _ hA hvals huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      rcases List.mem_append.mp hz' with hp | hs
      · exact ⟨z', List.mem_append_left _ (List.mem_append_left _ hp), hzb⟩
      · exact ⟨z', List.mem_append_right _ hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      exact hc
  | @absDeconstructPair _ A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' ℓ' hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
      rcases hz' with (hp | rfl | rfl) | hs
      · exact ⟨z', .inl (.inl hp), hzb⟩
      · exact ⟨.pair z' v₁, .inl (.inr rfl), by simp [Val.hasBorInLoanShr, hzb]⟩
      · exact ⟨.pair v₀ z', .inl (.inr rfl), by simp [Val.hasBorInLoanShr, hzb]⟩
      · exact ⟨z', .inr hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      rcases hc with (h | h₀ | h₁) | h <;> simp [*]
  | @absDeconstructSum _ A w v τ pre suf _ hA hw hvals _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rcases hw with rfl | rfl <;> {
        rw [hvals]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
        rcases hz' with (hp | rfl) | hs
        · exact ⟨z', .inl (.inl hp), hzb⟩
        · exact ⟨_, .inl (.inr rfl), hzb⟩
        · exact ⟨z', .inr hs, hzb⟩ }
    · rcases hw with rfl | rfl <;> {
        simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
          Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
        exact hc }
  | anonValue hfreshAnon hclear _ =>
    refine State.allSharedLoansBorrowsHaveLoan_set_of_none hshr hfreshAnon (fun ℓ' hb => ?_)
    have : ∀ u : Val, u.isAnonClearable = Bool.true → u.hasBorInLoanShr ℓ' = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isAnonClearable, Val.hasBorInLoanShr]
    rw [this _ hclear] at hb; cases hb
  | @absPerm _ A vals' _ hA hperm huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ⟨z', hperm.mem_iff.mpr hz', hzb⟩) (fun ℓ' hc => ?_)
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨z, hperm.mem_iff.mp hz, hzc⟩
  | @absPermProjs Ω_l₀ A projs' _ _ _ _ _ =>
    intro ℓ hany
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany with hE | ⟨B', hB', z, hzm, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨B, hB, z, by split at hzm <;> exact hzm, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsProjs, State.get?] using hg', hc'⟩
    · exact .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
        List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> simpa [RegionAbs.containsLoanShr] using hc'⟩
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hany
    rcases hshr ℓ (by
      rcases hany with hE | ⟨B', hB', z, hzm, hzb⟩
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨B, hB, z, by split at hzm <;> exact hzm, hzb⟩) with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', by simpa [State.updateAbsProjs, State.get?] using hg', hc'⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> simpa [RegionAbs.containsLoanShr] using hc'⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ _ =>
    have hbsr_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.containsBorrowShrRes ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.containsBorrowShrRes ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => simp [Val.substLoan, Val.containsBorrowShrRes] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substLoan, Val.containsBorrowShrRes] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | borrowShr ℓ' _ | borrowRes ℓ' _ =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, beq_iff_eq] at hu ⊢
        by_cases he : ℓ' = ℓ_old
        · subst he; simp_all
        · simp [he] at hu; exact .inr ⟨hu ▸ he, hu⟩
    have hbis_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).hasBorInLoanShr ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.hasBorInLoanShr ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.hasBorInLoanShr ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.substLoan, Val.hasBorInLoanShr] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.hasBorInLoanShr] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.hasBorInLoanShr, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | loanShr _ w _ =>
        exact hbsr_imp w ℓ hu
    have hls_map : ∀ (z : Val) ℓ, z.containsLoanShr ℓ = Bool.true →
        (z.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
      intro z ℓ hz; induction z with
      | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.containsLoanShr] at hz
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.containsLoanShr] using ih hz
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hz ⊢
        exact hz.imp iha ihb
      | loanShr ℓ' _ ih =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hz ⊢
        rcases hz with rfl | hz'
        · by_cases he : ℓ = ℓ_old <;> simp [he]
        · exact .inr (by simpa using ih hz')
    have lift : ∀ {ℓ₀ : Loan}, Ω_l.containsLoanShr ℓ₀ →
        (Ω_l.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
      rintro ℓ₀ (⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩)
      · exact .inl ⟨id', z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg], hls_map z ℓ₀ hz⟩
      · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
        exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
          List.any_eq_true.mpr ⟨z.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hz, hls_map z ℓ₀ hzc⟩⟩
    intro ℓ hany_r
    rcases hany_r with ⟨id, w, hid, hwb⟩ | ⟨B, hB, w, hwm, hwb⟩
    · rw [State.substLoan_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
      rcases hbis_imp u ℓ hwb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
      · simpa using lift (hshr ℓ_old (.inl ⟨id, u, hu, hbo⟩))
      · simpa [beq_false_of_ne hne] using lift (hshr ℓ (.inl ⟨id, u, hu, hbu⟩))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwm
      rcases hbis_imp u ℓ hwb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
      · simpa using lift (hshr ℓ_old (.inr ⟨A, hA, u, hu, hbo⟩))
      · simpa [beq_false_of_ne hne] using lift (hshr ℓ (.inr ⟨A, hA, u, hu, hbu⟩))
  | botCongr hlook hupd _ huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | borrowCongr hv hlook hupd _ huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => by
        rcases hs with hw | ⟨hin, hw⟩
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.hasBorInLoanShr] at hw
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hlook hw))
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId _ As _ _ hlook _ _ _ _ _ hnotInAbs _ _ hupd htoAbs _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, w, hid, hwb⟩ | ⟨B, hB, z, hzm, hzb⟩
      · rw [State.pushAbs_apply] at hid
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, w, hid, hwb⟩) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_mid | rfl
        · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr ⟨B, hB_mid, z, hzm, hzb⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
        · obtain ⟨A', hA', hzA'⟩ := List.mem_flatMap.mp hzm
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook (htoAbs.hasBorInLoanShr_imp hA' hzA' hzb)
    exact State.containsLoanShr_of_toSymbolicWithBorrows hnotInAbs hlook hupd htoAbs (hshr ℓ hany_l)
  | @substSymB Ω_l σ_new σ_old _ _ =>
    have hbsr_eq : ∀ (u : Val) ℓ, (u.substSymB σ_new σ_old).containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ :=
      fun u ℓ => by induction u <;> simp_all [Val.substSymB, Val.containsBorrowShrRes]
    have hbis_eq : ∀ (u : Val) ℓ, (u.substSymB σ_new σ_old).hasBorInLoanShr ℓ = u.hasBorInLoanShr ℓ :=
      fun u ℓ => by induction u <;> simp_all [Val.substSymB, Val.hasBorInLoanShr]
    have hls_eq : ∀ (z : Val) ℓ, (z.substSymB σ_new σ_old).containsLoanShr ℓ = z.containsLoanShr ℓ :=
      fun z ℓ => by induction z <;> simp_all [Val.substSymB, Val.containsLoanShr]
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, w, hid, hwb⟩ | ⟨B, hB, w, hwm, hwb⟩
      · rw [State.substSymB_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
        exact .inl ⟨id, u, hu, (hbis_eq u ℓ).symm.trans hwb⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwm
        exact .inr ⟨A, hA, u, hu, (hbis_eq u ℓ).symm.trans hwb⟩
    rcases hshr ℓ hany_l with ⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩
    · exact .inl ⟨id', z.substSymB σ_new σ_old, by simp [State.substSymB_apply, hg], by rw [hls_eq]; exact hz⟩
    · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
      exact .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA,
        List.any_eq_true.mpr ⟨z.substSymB σ_new σ_old, List.mem_map_of_mem hz, by rw [hls_eq]; exact hzc⟩⟩
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As
      _ _ hlook _ _ _ hnotInAbs _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, w, hid, hwb⟩ | ⟨B, hB, z, hzm, hzb⟩
      · simp only [State.pushAbs_apply] at hid
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, w, hid, hwb⟩) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hB_mid | rfl) | rfl) | rfl
        · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr ⟨B, hB_mid, z, hzm, hzb⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzm
          rcases hzm with rfl | rfl <;> simp [Val.hasBorInLoanShr] at hzb
        · cases hzm
        · obtain ⟨A', hA', hzA'⟩ := List.mem_flatMap.mp hzm
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook (htoAbs.hasBorInLoanShr_imp hA' hzA' hzb)
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    obtain ⟨hf, _⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
    obtain ⟨id₀, v₀', v_new, hid₀, hset, _, hbal⟩ := hf hnotInAbs
    have hpush_mid : Ω_mid.containsLoanShr ℓ →
        (((Ω_mid.pushAbs
          { absId := id_outer, regions := regions_outer,
            vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
            projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
          { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
            projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                     τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
            waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
          { absId := id_main, regions := τ_in.distinctRegions,
            vals := As.flatMap RegionAbs.vals,
            projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
            waitsOn := [id_pipe] }).containsLoanShr ℓ := by
      rintro (hE | ⟨B, hB, hc⟩)
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)), hc⟩
    rcases hshr ℓ hany_l with ⟨id', u', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
      by_cases he₀ : id' = id₀
      · subst he₀; rw [hid₀] at hg'; cases hg'
        by_cases hvn : 1 ≤ v_new.countLoanShr ℓ
        · exact hpush_mid (.inl ⟨id', v_new, by rw [hset, State.set_self],
            Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩)
        · have hvp : 1 ≤ v₀.countLoanShr ℓ := by simp only [Val.countLoanShr] at hbal; omega
          obtain ⟨A, hA, hcA⟩ := htoAbs.containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hvp)
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcA
          exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z, List.mem_flatMap.mpr ⟨A, hA, hz⟩, hzc⟩⟩
      · exact hpush_mid (.inl ⟨id', u', by rw [hset, State.set_ne _ _ he₀, hg'], hc'⟩)
    · exact hpush_mid (.inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hB, hc'⟩)
  | dropStaticMut hlook _ hnotInAbs hplain _ _ _ _ _ hupd =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr, treeSum_fLoanShr_zero_of_isPlainVal hplain ℓ'])
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      rcases List.mem_append.mp hz' with hp | hs
      · exact ⟨z', List.mem_append_left _ (List.mem_append_left _ hp), hzb⟩
      · exact ⟨z', List.mem_append_right _ hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      exact hc
  | dropStaticShr hlook _ hnotInAbs _ _ _ hupd =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | @introEmptyAbs Ω_l₀ _ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · rcases List.mem_append.mp hB with hB | hB
        · exact .inr ⟨B, hB, z, hzm, hzb⟩
        · simp only [List.mem_singleton] at hB; subst hB; cases hzm
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩

theorem StateRelITree.preserves_sharedLoansBorrowsHaveLoan {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hu : Ω_l.UniqueLoanShr) (hno : Ω_l.EnvBorrowsHaveLoan)
    (hshr : Ω_l.SharedLoansBorrowsHaveLoan) (hrel : StateRelITree Ω_l Ω_r k_r k_l) :
    Ω_r.SharedLoansBorrowsHaveLoan :=
  (State.allSharedLoansBorrowsHaveLoan_of_stateRel hno (hshr.to_all hu) hrel).to_sharedLoansBorrowsHaveLoan

end LeanDev.LLBCSharp
