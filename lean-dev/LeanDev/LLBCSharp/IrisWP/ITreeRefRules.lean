import LeanDev.LLBCSharp.Basic.RefinementITree
import LeanDev.ITree

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBCSharp

section EvalRules

theorem evalHoleITree_isSome_of_evalHolePrevData {E : Effect} {ρ : DataEnv} {h : Hole}
    {dv : DataVal} (he : evalHolePrevData? ρ h = some dv) :
    ∃ f, evalHoleITree (E := E) h = some f := by
  induction h generalizing dv with
  | id x => exact ⟨_, by rw [evalHoleITree.eq_def]⟩
  | abs absId idx => rw [evalHolePrevData?.eq_def] at he; cases he
  | step h δ ih =>
    rw [evalHolePrevData?.eq_def] at he
    cases δ with
    | fst | snd | left | right =>
      dsimp only at he
      cases hprev : evalHolePrevData? ρ h <;> rw [hprev] at he
      · simp [fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt] at he
      · rcases ih hprev with ⟨f, hf⟩
        exact ⟨_, by rw [evalHoleITree.eq_def]; dsimp only; rw [hf]; rfl⟩
    | borrowMut | loanShr =>
      dsimp only at he
      rcases ih he with ⟨f, hf⟩
      exact ⟨f, by rw [evalHoleITree.eq_def]; dsimp only; exact hf⟩

theorem evalHoleITree_eq_ret {E : Effect} {h : Hole}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hf : evalHoleITree (E := E) h = some f)
    (he : evalHolePrevData? ρ.vars h = some dv) :
    f ρ = ITree.ret dv := by
  induction h generalizing f dv with
  | id x =>
    rw [evalHoleITree.eq_def] at hf; rw [evalHolePrevData?.eq_def] at he
    dsimp only at hf he; cases hf; simp [SemEnv.getVar, he]
  | abs absId idx => rw [evalHolePrevData?.eq_def] at he; cases he
  | step h δ ih =>
    rw [evalHoleITree.eq_def] at hf; rw [evalHolePrevData?.eq_def] at he
    cases δ with
    | fst =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h <;> rw [hf_h] at hf
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        cases hp : evalHolePrevData? ρ.vars h <;> rw [hp] at he
        · simp [fstDataOpt] at he
        · rename_i w; cases w <;> simp [fstDataOpt] at he
          subst dv; subst hf; simp [ih hf_h hp]
    | snd =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h <;> rw [hf_h] at hf
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        cases hp : evalHolePrevData? ρ.vars h <;> rw [hp] at he
        · simp [sndDataOpt] at he
        · rename_i w; cases w <;> simp [sndDataOpt] at he
          subst dv; subst hf; simp [ih hf_h hp]
    | left =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h <;> rw [hf_h] at hf
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        cases hp : evalHolePrevData? ρ.vars h <;> rw [hp] at he
        · simp [inlDataOpt] at he
        · rename_i w; cases w <;> simp [inlDataOpt] at he
          subst dv; subst hf; simp [ih hf_h hp]
    | right =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h <;> rw [hf_h] at hf
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        cases hp : evalHolePrevData? ρ.vars h <;> rw [hp] at he
        · simp [inrDataOpt] at he
        · rename_i w; cases w <;> simp [inrDataOpt] at he
          subst dv; subst hf; simp [ih hf_h hp]
    | borrowMut | loanShr => dsimp only at hf he; exact ih hf he

theorem holeToITreeState_isSome_of_readHoleStateData {E : Effect} {Ω : State} {ρ : DataEnv}
    {h : Hole} {dv : DataVal} (he : readHoleStateData? Ω ρ h = some dv) :
    ∃ f, holeToITreeState (E := E) Ω h = some f := by
  simp only [holeToITreeState, readHoleStateData?] at he ⊢
  cases hst : Option.map Val.stripLoans (Ω.lookup h) with
  | none => rw [hst] at he; cases he
  | some w =>
    rw [hst] at he
    cases w with
    | sym σ τ | symB σ τ => exact ⟨_, rfl⟩
    | borrowMut ℓ w' =>
      cases w' with
      | sym σ τ | symB σ τ => exact ⟨_, rfl⟩
      | _ => exact evalHoleITree_isSome_of_evalHolePrevData (E := E) he
    | bot τ | loanMut ℓ τ => cases he
    | _ => exact evalHoleITree_isSome_of_evalHolePrevData (E := E) he

theorem holeToITreeState_eq_ret {E : Effect} {Ω : State} {h : Hole}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hf : holeToITreeState (E := E) Ω h = some f)
    (he : readHoleStateData? Ω ρ.vars h = some dv) :
    f ρ = ITree.ret dv := by
  simp only [holeToITreeState, readHoleStateData?] at hf he
  cases hst : Option.map Val.stripLoans (Ω.lookup h) with
  | none => rw [hst] at he; cases he
  | some w =>
    rw [hst] at hf he
    cases w with
    | sym σ τ | symB σ τ => cases hf; simp [SemEnv.getVar, he]
    | borrowMut ℓ w' =>
      cases w' with
      | sym σ τ | symB σ τ => cases hf; simp [SemEnv.getVar, he]
      | _ => exact evalHoleITree_eq_ret hf he
    | bot τ | loanMut ℓ τ => cases he
    | _ => exact evalHoleITree_eq_ret hf he

theorem TranslateValITree_eq_ret {E : Effect} {Ω : State} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (ht : TranslateValITree (E := E) Ω v f)
    (he : EvalValDefaultData Ω ρ.vars v (some dv)) :
    f ρ = ITree.ret dv := by
  induction ht generalizing dv with
  | lit l | rawPtr bi off τ | bot τ | loanMut ℓ τ | ignored τ => cases he; rfl
  | sym σ τ | symB σ τ =>
    generalize hopt : (some dv : Option DataVal) = opt at he
    cases he
    simp [SemEnv.getVar, ← hopt]
  | pair _ _ ih₀ ih₁ =>
    generalize hopt : (some dv : Option DataVal) = opt at he
    cases he with
    | pair he₀ he₁ =>
      rename_i dv₀? dv₁?
      cases dv₀? <;> cases dv₁? <;> simp [pairDataOpt] at hopt
      subst dv
      simp [ih₀ he₀, ih₁ he₁]
  | left τ _ ih =>
    generalize hopt : (some dv : Option DataVal) = opt at he
    cases he with
    | left _ he' =>
      rename_i dv?
      cases dv? <;> simp at hopt
      subst dv
      simp [ih he']
  | right τ _ ih =>
    generalize hopt : (some dv : Option DataVal) = opt at he
    cases he with
    | right _ he' =>
      rename_i dv?
      cases dv? <;> simp at hopt
      subst dv
      simp [ih he']
  | borrowMut ℓ _ ih =>
    cases he with
    | borrowMut _ he' => exact ih he'
  | loanShr ℓ _ ih =>
    cases he with
    | loanShr _ he' => exact ih he'
  | borrowShr τ hfind _ ih =>
    cases he with
    | borrowShr _ hfind' he' =>
      rw [hfind] at hfind'; cases hfind'
      exact ih he'
  | borrowRes τ hfind _ ih =>
    cases he with
    | borrowRes _ hfind' he' =>
      rw [hfind] at hfind'; cases hfind'
      exact ih he'

theorem TranslateValITree_eq_ret_of_evalValData {E : Effect} {Ω : State} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (ht : TranslateValITree (E := E) Ω v f)
    (he : EvalValData Ω ρ.vars v (some dv)) :
    f ρ = ITree.ret dv :=
  TranslateValITree_eq_ret ht (EvalValDefaultData.of_evalValData_some he)

theorem HoleOrValITree_eq_ret_some {E : Effect} {Ω : State} {h : Hole} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hov : HoleOrValITree (E := E) Ω h v f)
    (he : readHoleStateData? Ω ρ.vars h = some dv) :
    f ρ = ITree.ret dv := by
  cases hov with
  | someHole hf => exact holeToITreeState_eq_ret hf he
  | noneHole hf _ =>
    rcases holeToITreeState_isSome_of_readHoleStateData (E := E) he with ⟨_, hsome⟩
    rw [hf] at hsome; cases hsome

theorem HoleOrValITree_eq_ret_none {E : Effect} {Ω : State} {h : Hole} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hov : HoleOrValITree (E := E) Ω h v f)
    (hnone : holeToITreeState (E := E) Ω h = none)
    (he : EvalValDefaultData Ω ρ.vars v (some dv)) :
    f ρ = ITree.ret dv := by
  cases hov with
  | someHole hf => rw [hnone] at hf; cases hf
  | noneHole _ ht => exact TranslateValITree_eq_ret ht he

theorem HoleOrValITree_eq_ret {E : Effect} {Ω : State} {h : Hole} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hov : HoleOrValITree (E := E) Ω h v f)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValDefaultData Ω ρ.vars v (some dv)) :
    f ρ = ITree.ret dv := by
  cases hov with
  | someHole hf => rw [hf] at he; exact holeToITreeState_eq_ret hf he
  | noneHole hf ht => rw [hf] at he; exact TranslateValITree_eq_ret ht he

theorem HoleOrValITree_eq_ret_of_evalValData {E : Effect} {Ω : State} {h : Hole} {v : Val}
    {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (hov : HoleOrValITree (E := E) Ω h v f)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValData Ω ρ.vars v (some dv)) :
    f ρ = ITree.ret dv := by
  cases hov with
  | someHole hf => rw [hf] at he; exact holeToITreeState_eq_ret hf he
  | noneHole hf ht =>
    rw [hf] at he
    exact TranslateValITree_eq_ret_of_evalValData ht he

theorem holeUpdateITree_root_and_eq_ret {E : Effect} {h : Hole}
    {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {id_root id_root' : Ident}
    {f_upd : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv_v dv_upd : DataVal}
    (hf : holeUpdateITree (E := E) h rhs = some (id_root, f_upd))
    (hrhs : rhs ρ = ITree.ret dv_v)
    (he : holeUpdateData? ρ.vars h dv_v = some (id_root', dv_upd)) :
    id_root = id_root' ∧ f_upd ρ = ITree.ret dv_upd := by
  induction h generalizing rhs id_root f_upd dv_v with
  | id x =>
    rw [holeUpdateITree.eq_def] at hf; rw [holeUpdateData?.eq_def] at he
    dsimp only at hf he; cases hf; cases he
    exact ⟨rfl, by simp [hrhs]⟩
  | abs absId idx =>
    rw [holeUpdateData?.eq_def] at he; cases he
  | step h δ ih =>
    rw [holeUpdateITree.eq_def] at hf; rw [holeUpdateData?.eq_def] at he
    cases δ with
    | borrowMut | loanShr =>
      dsimp only at hf he; exact ih hf hrhs he
    | left =>
      dsimp only at hf he
      exact ih hf (by simp [hrhs]) he
    | right =>
      dsimp only at hf he
      exact ih hf (by simp [hrhs]) he
    | fst =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h with
      | none => rw [hf_h] at hf; cases hf
      | some f_h =>
        rw [hf_h] at hf; dsimp only at hf
        cases hp : evalHolePrevData? ρ.vars h with
        | none => rw [hp] at he; cases he
        | some w =>
          rw [hp] at he; cases w <;> simp at he
          exact ih hf (by simp [hrhs, evalHoleITree_eq_ret hf_h hp]) he
    | snd =>
      dsimp only at hf he
      cases hf_h : evalHoleITree (E := E) h with
      | none => rw [hf_h] at hf; cases hf
      | some f_h =>
        rw [hf_h] at hf; dsimp only at hf
        cases hp : evalHolePrevData? ρ.vars h with
        | none => rw [hp] at he; cases he
        | some w =>
          rw [hp] at he; cases w <;> simp at he
          exact ih hf (by simp [hrhs, evalHoleITree_eq_ret hf_h hp]) he

end EvalRules

section SpineAndBindRules

theorem valLiveAgreeData_of_evalValDefaultData {Ω : State} {ρ : DataEnv} {v : Val} {dv : DataVal}
    (he : EvalValDefaultData Ω ρ v (some dv)) :
    ValLiveAgreeData v dv dv := by
  generalize hopt : (some dv : Option DataVal) = opt at he
  induction he generalizing dv with
  | lit l => cases hopt; exact .lit l _
  | rawPtr bi off τ => cases hopt; exact .rawPtr bi off τ _
  | sym σ τ => exact .sym σ τ _
  | symB σ τ => exact .symB σ τ _
  | pair he₀ he₁ ih₀ ih₁ =>
    rename_i dv₀? dv₁?
    cases dv₀? <;> cases dv₁? <;> simp [pairDataOpt] at hopt
    subst dv
    exact .pair (ih₀ rfl) (ih₁ rfl)
  | left τ he' ih =>
    rename_i dv?
    cases dv? <;> simp at hopt
    subst dv
    exact .left τ (ih rfl)
  | right τ he' ih =>
    rename_i dv?
    cases dv? <;> simp at hopt
    subst dv
    exact .right τ (ih rfl)
  | borrowMut ℓ he' ih => exact .borrowMut ℓ (ih hopt)
  | loanShr ℓ he' ih => exact .loanShr ℓ (ih hopt)
  | borrowShr τ _ he' ih => exact .borrowShr _ τ _
  | borrowRes τ _ he' ih => exact .borrowRes _ τ _
  | bot τ => exact .bot τ _ _
  | loanMut ℓ τ => exact .loanMut ℓ τ _ _
  | ignored τ => exact .ignored τ _ _

theorem valLiveAgreeData_of_evalValData {Ω : State} {ρ : DataEnv} {v : Val} {dv : DataVal}
    (he : EvalValData Ω ρ v (some dv)) :
    ValLiveAgreeData v dv dv :=
  valLiveAgreeData_of_evalValDefaultData (EvalValDefaultData.of_evalValData_some he)

theorem bindValSymsValITree_eq_semEnv_left {E : Effect} {R : Type} {v : Val}
    {dv dv' : DataVal} (hag : ValLiveAgreeData v dv dv')
    (k : ContITree E R) (ρ : SemEnv E) :
    bindValSymsValITree v dv k ρ = k (SemEnv.bindValSyms v dv ρ) := by
  induction hag generalizing k ρ with
  | sym σ τ dv | symB σ τ dv =>
    rw [bindValSymsValITree.eq_def]
    simp only [SemEnv.bindValSyms, SemEnv.setVar]
    rw [bindValSymsData.eq_def]
  | pair h₀ h₁ ih₀ ih₁ =>
    rw [bindValSymsValITree.eq_def]; dsimp only
    rw [ih₀, ih₁]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]
  | left τ h ih =>
    rw [bindValSymsValITree.eq_def]; dsimp only
    rw [ih]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]
  | right τ h ih =>
    rw [bindValSymsValITree.eq_def]; dsimp only
    rw [ih]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]
  | borrowMut ℓ h ih =>
    rw [bindValSymsValITree.eq_def]; dsimp only
    rw [ih]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]
  | loanShr ℓ h ih =>
    rw [bindValSymsValITree.eq_def]; dsimp only
    rw [ih]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]
  | lit | rawPtr | borrowShr | borrowRes | bot | loanMut | ignored =>
    rw [bindValSymsValITree.eq_def]
    simp only [SemEnv.bindValSyms]
    conv => rhs; rw [bindValSymsData.eq_def]

theorem bindValSymsValITree_eq_semEnv {E : Effect} {R : Type} {v : Val} {dv : DataVal}
    (hag : ValLiveAgreeData v dv dv) (k : ContITree E R) (ρ : SemEnv E) :
    bindValSymsValITree v dv k ρ = k (SemEnv.bindValSyms v dv ρ) :=
  bindValSymsValITree_eq_semEnv_left hag k ρ

theorem bindValSymsITree_eq_semEnv {E : Effect} {R : Type} {v : Val}
    {m_val : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k : ContITree E R} {ρ : SemEnv E}
    {dv : DataVal} (hm : m_val ρ = ITree.ret dv) (hag : ValLiveAgreeData v dv dv) :
    bindValSymsITree v m_val k ρ = k (SemEnv.bindValSyms v dv ρ) := by
  simp only [bindValSymsITree, hm, ITree.bind_ret]
  exact bindValSymsValITree_eq_semEnv hag k ρ

end SpineAndBindRules

section AbsSynthRules

def reconstructBorrowedData : Val → DataVal → List ((Loan × DataTy) × DataVal) → DataVal
  | .loanMut ℓ τ, _, table => lookupLoanDataVal table (ℓ, eraseTyData τ)
  | .pair v₀ v₁, dv, table =>
    if (v₀.activeLoansMutI ++ v₁.activeLoansMutI).isEmpty then dv
    else match dv with
      | .pair dv₀ dv₁ =>
        .pair (reconstructBorrowedData v₀ dv₀ table) (reconstructBorrowedData v₁ dv₁ table)
      | _ => dv
  | .left v _, dv, table =>
    if v.activeLoansMutI.isEmpty then dv
    else match dv with
      | .inl dv' => .inl (reconstructBorrowedData v dv' table)
      | _ => dv
  | .right v _, dv, table =>
    if v.activeLoansMutI.isEmpty then dv
    else match dv with
      | .inr dv' => .inr (reconstructBorrowedData v dv' table)
      | _ => dv
  | .borrowMut _ v, dv, table => reconstructBorrowedData v dv table
  | .loanShr _ v, dv, table => reconstructBorrowedData v dv table
  | _, dv, _ => dv

theorem reconstructBorrowedValITree_eq_ret_left {E : Effect} {v : Val} {dv dv' : DataVal}
    (hag : ValLiveAgreeData v dv dv') (table : List ((Loan × DataTy) × DataVal)) :
    reconstructBorrowedValITree (E := E) v dv table =
      ITree.ret (reconstructBorrowedData v dv table) := by
  induction hag with
  | pair h₀ h₁ ih₀ ih₁ =>
    rename_i v₀ v₁ a₀ b₀ _ _
    rw [reconstructBorrowedValITree.eq_def, reconstructBorrowedData]
    by_cases he : (v₀.activeLoansMutI ++ v₁.activeLoansMutI).isEmpty <;> simp [he, ih₀, ih₁]
  | left τ h ih =>
    rename_i v a₀ _
    rw [reconstructBorrowedValITree.eq_def, reconstructBorrowedData]
    by_cases he : v.activeLoansMutI.isEmpty <;> simp [he, ih]
  | right τ h ih =>
    rename_i v a₀ _
    rw [reconstructBorrowedValITree.eq_def, reconstructBorrowedData]
    by_cases he : v.activeLoansMutI.isEmpty <;> simp [he, ih]
  | borrowMut ℓ h ih =>
    rw [reconstructBorrowedValITree.eq_def, reconstructBorrowedData]; exact ih
  | loanShr ℓ h ih =>
    rw [reconstructBorrowedValITree.eq_def, reconstructBorrowedData]; exact ih
  | lit | rawPtr | sym | symB | borrowShr | borrowRes | bot | loanMut | ignored =>
    rw [reconstructBorrowedValITree.eq_def]; rfl

theorem reconstructBorrowedValITree_eq_ret {E : Effect} {v : Val} {dv : DataVal}
    (hag : ValLiveAgreeData v dv dv) (table : List ((Loan × DataTy) × DataVal)) :
    reconstructBorrowedValITree (E := E) v dv table =
      ITree.ret (reconstructBorrowedData v dv table) :=
  reconstructBorrowedValITree_eq_ret_left hag table

def extractBorrowsMutData : Val → DataVal → List ((Loan × DataTy) × DataVal) → List DataVal
  | .borrowMut _ w, dv, table => [reconstructBorrowedData w dv table]
  | .pair v₀ v₁, .pair dv₀ dv₁, table =>
    extractBorrowsMutData v₀ dv₀ table ++ extractBorrowsMutData v₁ dv₁ table
  | .left v _, .inl dv', table => extractBorrowsMutData v dv' table
  | .right v _, .inr dv', table => extractBorrowsMutData v dv' table
  | .loanShr _ v, dv, table => extractBorrowsMutData v dv table
  | _, _, _ => []

theorem extractBorrowsMutITree_eq_ret_left {E : Effect} {v : Val} {dv dv' : DataVal}
    (hag : ValLiveAgreeData v dv dv') (table : List ((Loan × DataTy) × DataVal)) :
    extractBorrowsMutITree (E := E) v dv table =
      ITree.ret (extractBorrowsMutData v dv table) := by
  induction hag with
  | borrowMut ℓ h =>
    rw [extractBorrowsMutITree.eq_def, extractBorrowsMutData]
    simp [reconstructBorrowedValITree_eq_ret_left h table]
  | pair h₀ h₁ ih₀ ih₁ =>
    rw [extractBorrowsMutITree.eq_def, extractBorrowsMutData]; simp [ih₀, ih₁]
  | left τ h ih =>
    rw [extractBorrowsMutITree.eq_def, extractBorrowsMutData]; exact ih
  | right τ h ih =>
    rw [extractBorrowsMutITree.eq_def, extractBorrowsMutData]; exact ih
  | loanShr ℓ h ih =>
    rw [extractBorrowsMutITree.eq_def, extractBorrowsMutData]; exact ih
  | lit | rawPtr | sym | symB | borrowShr | borrowRes | bot | loanMut | ignored =>
    rw [extractBorrowsMutITree.eq_def]; rfl

theorem extractBorrowsMutITree_eq_ret {E : Effect} {v : Val} {dv : DataVal}
    (hag : ValLiveAgreeData v dv dv) (table : List ((Loan × DataTy) × DataVal)) :
    extractBorrowsMutITree (E := E) v dv table =
      ITree.ret (extractBorrowsMutData v dv table) :=
  extractBorrowsMutITree_eq_ret_left hag table

theorem extractBorrowsMutData_length_left {v : Val} {dv dv' : DataVal}
    (hag : ValLiveAgreeData v dv dv') (table : List ((Loan × DataTy) × DataVal)) :
    (extractBorrowsMutData v dv table).length = v.activeBorrowsMutI.length := by
  induction hag with
  | borrowMut ℓ h =>
    rw [extractBorrowsMutData]
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    rfl
  | pair h₀ h₁ ih₀ ih₁ =>
    rw [extractBorrowsMutData]
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    simp [List.length_append, ih₀, ih₁]
  | left τ h ih =>
    rw [extractBorrowsMutData]
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    exact ih
  | right τ h ih =>
    rw [extractBorrowsMutData]
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    exact ih
  | loanShr ℓ h ih =>
    rw [extractBorrowsMutData]
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    exact ih
  | lit | rawPtr | sym | symB | borrowShr | borrowRes | bot | loanMut | ignored =>
    conv => rhs; rw [Val.activeBorrowsMutI.eq_def]
    rfl

theorem extractBorrowsMutData_length {v : Val} {dv : DataVal}
    (hag : ValLiveAgreeData v dv dv) (table : List ((Loan × DataTy) × DataVal)) :
    (extractBorrowsMutData v dv table).length = v.activeBorrowsMutI.length :=
  extractBorrowsMutData_length_left hag table

private theorem valLiveAgree_inv_left {v : Val} {τ : Ty} {dv : DataVal}
    (h : ValLiveAgreeData (v.left τ) dv dv) :
    ∃ dv', dv = dv'.inl ∧ ValLiveAgreeData v dv' dv' := by
  generalize hdv : dv = dv₂ at h
  cases h with
  | left _ hv => cases hdv; exact ⟨_, rfl, hv⟩

private theorem valLiveAgree_inv_right {v : Val} {τ : Ty} {dv : DataVal}
    (h : ValLiveAgreeData (v.right τ) dv dv) :
    ∃ dv', dv = dv'.inr ∧ ValLiveAgreeData v dv' dv' := by
  generalize hdv : dv = dv₂ at h
  cases h with
  | right _ hv => cases hdv; exact ⟨_, rfl, hv⟩

private theorem valLiveAgree_inv_pair {v₀ v₁ : Val} {dv : DataVal}
    (h : ValLiveAgreeData (v₀.pair v₁) dv dv) :
    ∃ dv₀ dv₁, dv = dv₀.pair dv₁ ∧ ValLiveAgreeData v₀ dv₀ dv₀ ∧ ValLiveAgreeData v₁ dv₁ dv₁ := by
  generalize hdv : dv = dv₂ at h
  cases h with
  | pair h₀ h₁ => cases hdv; exact ⟨_, _, rfl, h₀, h₁⟩

private theorem valLiveAgree_inv_borrowMut {ℓ : Loan} {v : Val} {dv : DataVal}
    (h : ValLiveAgreeData (.borrowMut ℓ v) dv dv) : ValLiveAgreeData v dv dv := by
  generalize hdv : dv = dv₂ at h
  cases h with
  | borrowMut _ hv => cases hdv; exact hv

private theorem valLiveAgree_inv_loanShr {ℓ : Loan} {v : Val} {dv : DataVal}
    (h : ValLiveAgreeData (.loanShr ℓ v) dv dv) : ValLiveAgreeData v dv dv := by
  generalize hdv : dv = dv₂ at h
  cases h with
  | loanShr _ hv => cases hdv; exact hv

theorem synthesizeToAbsSharedLoanITree_eq {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {absId : AbsId}
    {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) :
    synthesizeToAbsSharedLoanITree m_u v absId k ρ =
      k (ρ.setBack absId fun inVals =>
        extractBorrowsMutITree v dv_u (v.activeLoansMutData.zip inVals)) := by
  simp only [synthesizeToAbsSharedLoanITree, hm, ITree.bind_ret]

theorem synthesizeToAbsSharedLoanITree_eq_ret {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {absId : AbsId}
    {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) (hag : ValLiveAgreeData v dv_u dv_u) :
    synthesizeToAbsSharedLoanITree m_u v absId k ρ =
      k (ρ.setBack absId fun inVals =>
        ITree.ret (extractBorrowsMutData v dv_u (v.activeLoansMutData.zip inVals))) := by
  rw [synthesizeToAbsSharedLoanITree_eq hm]
  congr 1; congr 1
  funext inVals
  exact extractBorrowsMutITree_eq_ret hag _

theorem synthesizeToAbsMutBorrowITree_eq {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {absId : AbsId} {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) :
    synthesizeToAbsMutBorrowITree m_u v As absId k ρ =
      k (ρ.setBack absId fun inVals =>
        (reconstructBorrowedValITree v dv_u
          ((As.flatMap RegionAbs.vals |>.flatMap Val.activeLoansMutData).zip inVals)).bind
          fun out_dv => ITree.ret [out_dv]) := by
  simp only [synthesizeToAbsMutBorrowITree, hm, ITree.bind_ret]

theorem synthesizeToAbsMutBorrowITree_eq_ret {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {absId : AbsId} {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) (hag : ValLiveAgreeData v dv_u dv_u) :
    synthesizeToAbsMutBorrowITree m_u v As absId k ρ =
      k (ρ.setBack absId fun inVals =>
        ITree.ret [reconstructBorrowedData v dv_u
          ((As.flatMap RegionAbs.vals |>.flatMap Val.activeLoansMutData).zip inVals)]) := by
  rw [synthesizeToAbsMutBorrowITree_eq hm]
  congr 1; congr 1
  funext inVals
  rw [reconstructBorrowedValITree_eq_ret hag _, ITree.bind_ret]

theorem synthesizeToAbsSymBITree_eq {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {τ : Ty} {absId : AbsId}
    {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) :
    synthesizeToAbsSymBITree m_u τ absId k ρ =
      k (ρ.setBack absId fun _ =>
        ITree.ret (τ.distinctRegions.filterMap (fun r => symGiveBackData? [r] τ dv_u))) := by
  simp only [synthesizeToAbsSymBITree, hm, ITree.bind_ret]

theorem symGiveBackData_filterMap_length (rs : List RegionVar) (σ : SymId) (τ : Ty)
    (dv : DataVal) :
    (rs.filterMap (fun r => symGiveBackData? [r] τ dv)).length =
      ((rs.map (fun r => AbsProj.projBorrows σ τ [r])).filterMap
        AbsProj.projBorrowsSlotData?).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
    have hsome := symGiveBackData?_isSome [r] τ dv
    cases hs : symGiveBackData? [r] τ dv <;> cases hg : giveBackDataTy? [r] τ <;> simp_all

theorem ToAbsITree_exec_backs {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (ht : ToAbsITree m_u v As k k_out)
    (hm : ∀ ρ_cur : SemEnv E, ρ_cur.vars = ρ.vars → m_u ρ_cur = ITree.ret dv_u)
    (hag : ValLiveAgreeData v dv_u dv_u) :
    ∃ ρ' : SemEnv E,
      k_out ρ = k ρ' ∧
      ρ'.vars = ρ.vars ∧
      (∀ a, a ∉ As.map RegionAbs.absId → ρ'.getBack a = ρ.getBack a) ∧
      (∀ A ∈ As, ∃ back, ρ'.getBack A.absId = some back ∧
        ∀ inVals, ∃ outVals, back inVals = ITree.ret outVals) := by
  induction ht generalizing ρ dv_u with
  | empty _ =>
    exact ⟨ρ, rfl, rfl, fun _ _ => rfl, fun _ hmem => by cases hmem⟩
  | plain absId regions _ =>
    refine ⟨ρ.setBack absId (fun _ => ITree.ret []), rfl, rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, by simp [SemEnv.getBack_setBack], fun _ => ⟨[], rfl⟩⟩
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨ρ.setBack absId (fun _ => ITree.ret []), rfl, rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, by simp [SemEnv.getBack_setBack], fun _ => ⟨[], rfl⟩⟩
  | mutLoan absId regions ℓ τ =>
    refine ⟨ρ.setBack absId (fun _ => ITree.ret []), rfl, rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, by simp [SemEnv.getBack_setBack], fun _ => ⟨[], rfl⟩⟩
  | sharedLoan absId regions ℓ v' =>
    have hag' := valLiveAgree_inv_loanShr hag
    refine ⟨ρ.setBack absId _, synthesizeToAbsSharedLoanITree_eq (hm ρ rfl), rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      refine ⟨_, by simp [SemEnv.getBack_setBack]; rfl, fun inVals => ?_⟩
      exact ⟨_, extractBorrowsMutITree_eq_ret hag' _⟩
  | mutBorrow absId regions _ _ _ =>
    have hag' := valLiveAgree_inv_borrowMut hag
    refine ⟨ρ.setBack absId _, synthesizeToAbsMutBorrowITree_eq (hm ρ rfl), rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      refine ⟨_, by simp [SemEnv.getBack_setBack]; rfl, fun inVals => ?_⟩
      exact ⟨_, by rw [reconstructBorrowedValITree_eq_ret hag' _, ITree.bind_ret]⟩
  | symB absId regions σ τ _ _ =>
    refine ⟨ρ.setBack absId _, synthesizeToAbsSymBITree_eq (hm ρ rfl), rfl, ?_, ?_⟩
    · intro a ha; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      simp [SemEnv.getBack_setBack, ha]
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, by simp [SemEnv.getBack_setBack]; rfl, fun _ => ⟨_, rfl⟩⟩
  | sumLeft _ ih =>
    rcases valLiveAgree_inv_left hag with ⟨dv', rfl, hag'⟩
    exact ih (fun ρ_cur hvars => by simp [hm ρ_cur hvars]) hag'
  | sumRight _ ih =>
    rcases valLiveAgree_inv_right hag with ⟨dv', rfl, hag'⟩
    exact ih (fun ρ_cur hvars => by simp [hm ρ_cur hvars]) hag'
  | pair _ _ hdisj ihl ihr =>
    rcases valLiveAgree_inv_pair hag with ⟨dv_l, dv_r, rfl, hag_l, hag_r⟩
    rcases ihl (fun ρ_cur hvars => by simp [hm ρ_cur hvars]) hag_l with
      ⟨ρ₁, hk₁, hvars₁, hpres₁, hbacks₁⟩
    rcases ihr (fun ρ_cur hvars => by simp [hm ρ_cur (hvars.trans hvars₁)]) hag_r with
      ⟨ρ₂, hk₂, hvars₂, hpres₂, hbacks₂⟩
    refine ⟨ρ₂, hk₁.trans hk₂, hvars₂.trans hvars₁, ?_, ?_⟩
    · intro a ha
      simp only [List.map_append, List.mem_append, not_or] at ha
      rw [hpres₂ a ha.2, hpres₁ a ha.1]
    · intro A hA
      simp only [List.mem_append] at hA
      cases hA with
      | inr hAr => exact hbacks₂ A hAr
      | inl hAl =>
        have hnot : A.absId ∉ List.map RegionAbs.absId _ :=
          hdisj A.absId (List.mem_map.mpr ⟨A, hAl, rfl⟩)
        rw [hpres₂ A.absId hnot]
        exact hbacks₁ A hAl

theorem ToAbsITree_exec {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (ht : ToAbsITree m_u v As k k_out)
    (hm : ∀ ρ_cur : SemEnv E, ρ_cur.vars = ρ.vars → m_u ρ_cur = ITree.ret dv_u)
    (hag : ValLiveAgreeData v dv_u dv_u) :
    ∃ ρ' : SemEnv E,
      k_out ρ = k ρ' ∧
      ρ'.vars = ρ.vars ∧
      (∀ a, a ∉ As.map RegionAbs.absId → ρ'.getBack a = ρ.getBack a) ∧
      (∀ A ∈ As, (ρ'.getBack A.absId).isSome = Bool.true) := by
  rcases ToAbsITree_exec_backs ht hm hag with ⟨ρ', hk, hvars, hpres, hbacks⟩
  refine ⟨ρ', hk, hvars, hpres, fun A hA => ?_⟩
  rcases hbacks A hA with ⟨_, hget, _⟩
  simp [hget]

theorem ToAbsITree_exec_var {E : Effect} {R : Type} {key : VarKey} {v : Val}
    {As : List RegionAbs} {k k_out : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (ht : ToAbsITree (fun ρ => match ρ.getVar key with | some dv => ITree.ret dv | none => ITree.ub)
      v As k k_out)
    (hvar : ρ.getVar key = some dv_u) (hag : ValLiveAgreeData v dv_u dv_u) :
    ∃ ρ' : SemEnv E,
      k_out ρ = k ρ' ∧
      ρ'.vars = ρ.vars ∧
      (∀ a, a ∉ As.map RegionAbs.absId → ρ'.getBack a = ρ.getBack a) ∧
      (∀ A ∈ As, (ρ'.getBack A.absId).isSome = Bool.true) :=
  ToAbsITree_exec ht (fun ρ_cur hvars => by
    simp only [SemEnv.getVar] at hvar ⊢
    rw [hvars, hvar]) hag

theorem ToAbsITree_sharedLoan_getBack {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {absId : AbsId}
    {v : Val} {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) (hag : ValLiveAgreeData v dv_u dv_u) :
    let ρ' := ρ.setBack absId fun inVals =>
      ITree.ret (extractBorrowsMutData v dv_u (v.activeLoansMutData.zip inVals))
    synthesizeToAbsSharedLoanITree m_u v absId k ρ = k ρ' ∧
      ρ'.getBack absId = some fun inVals =>
        ITree.ret (extractBorrowsMutData v dv_u (v.activeLoansMutData.zip inVals)) := by
  refine ⟨synthesizeToAbsSharedLoanITree_eq_ret hm hag, ?_⟩
  simp [SemEnv.getBack_setBack]

theorem ToAbsITree_mutBorrow_getBack {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {absId : AbsId} {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) (hag : ValLiveAgreeData v dv_u dv_u) :
    let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData
    let ρ' := ρ.setBack absId fun inVals =>
      ITree.ret [reconstructBorrowedData v dv_u (loansTyped.zip inVals)]
    synthesizeToAbsMutBorrowITree m_u v As absId k ρ = k ρ' ∧
      ρ'.getBack absId = some fun inVals =>
        ITree.ret [reconstructBorrowedData v dv_u (loansTyped.zip inVals)] := by
  refine ⟨synthesizeToAbsMutBorrowITree_eq_ret hm hag, ?_⟩
  simp [SemEnv.getBack_setBack]

theorem ToAbsITree_symB_getBack {E : Effect} {R : Type}
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {absId : AbsId}
    {τ : Ty} {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal}
    (hm : m_u ρ = ITree.ret dv_u) :
    let outVals := τ.distinctRegions.filterMap (fun r => symGiveBackData? [r] τ dv_u)
    let ρ' := ρ.setBack absId fun _ => ITree.ret outVals
    synthesizeToAbsSymBITree m_u τ absId k ρ = k ρ' ∧
      ρ'.getBack absId = some fun _ => ITree.ret outVals := by
  refine ⟨synthesizeToAbsSymBITree_eq hm, ?_⟩
  simp [SemEnv.getBack_setBack]

theorem cancelProjOutTable_projs_nil_left (A₀ A₁ : RegionAbs) (h : A₀.projs = [])
    (outTable₁ : List ((SlotKey × DataTy) × DataVal)) :
    cancelProjOutTable A₀ A₁ outTable₁ = [] := by
  simp [cancelProjOutTable, h]

theorem cancelProjOutTable_projs_nil_right (A₀ A₁ : RegionAbs) (h : A₁.projs = [])
    (outTable₁ : List ((SlotKey × DataTy) × DataVal)) :
    cancelProjOutTable A₀ A₁ outTable₁ = [] := by
  simp only [cancelProjOutTable, h, List.findSome?_nil]
  rw [List.filterMap_eq_nil_iff]
  intro p _
  cases p <;> simp <;> split <;> rfl

theorem mem_cancelProjOutTable_is_symProj {A₀ A₁ : RegionAbs}
    {outTable₁ : List ((SlotKey × DataTy) × DataVal)}
    {p : (SlotKey × DataTy) × DataVal}
    (hp : p ∈ cancelProjOutTable A₀ A₁ outTable₁) :
    ∃ σ R, p.1.1 = .symProj σ R := by
  simp only [cancelProjOutTable, List.mem_filterMap] at hp
  rcases hp with ⟨proj, _, hproj⟩
  cases proj with
  | projLoans σ τ R =>
    simp only at hproj
    cases hg : giveBackDataTy? R τ with
    | none => simp [hg] at hproj
    | some dty =>
      simp only [hg] at hproj
      split at hproj
      · cases hproj; exact ⟨σ, R, rfl⟩
      · cases hproj
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    cases hproj

theorem lookupSlotDataVal_append_of_forall_ne
    (xs ys : List ((SlotKey × DataTy) × DataVal)) (p : SlotKey × DataTy)
    (hne : ∀ q ∈ xs, q.1 ≠ p) :
    lookupSlotDataVal (xs ++ ys) p = lookupSlotDataVal ys p := by
  simp only [lookupSlotDataVal, List.findSome?_append]
  have hnone : xs.findSome? (fun (q, dv) => if q == p then some dv else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro q hq
    have hqne := hne q hq
    simp [hqne]
  rw [hnone]
  rfl

theorem lookupSlotDataVal_cancelProjOutTable_loan (A₀ A₁ : RegionAbs)
    (outTable₁ tbl : List ((SlotKey × DataTy) × DataVal)) (ℓ : Loan) (dty : DataTy) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ tbl) (.loan ℓ, dty) =
      lookupSlotDataVal tbl (.loan ℓ, dty) := by
  apply lookupSlotDataVal_append_of_forall_ne
  intro q hq hEq
  obtain ⟨σ, R, hsym⟩ := mem_cancelProjOutTable_is_symProj hq
  rw [hEq] at hsym
  cases hsym

theorem lookupSlotDataVal_map_loan (keys : List (Loan × DataTy)) (vals : List DataVal)
    (ℓ : Loan) (dty : DataTy) :
    lookupSlotDataVal ((keys.map fun (ℓ', τ') => (.loan ℓ', τ')).zip vals) (.loan ℓ, dty) =
      lookupLoanDataVal (keys.zip vals) (ℓ, dty) := by
  simp only [lookupSlotDataVal, lookupLoanDataVal]
  suffices h :
      ((keys.map fun (ℓ', τ') => (SlotKey.loan ℓ', τ')).zip vals).findSome?
        (fun (q, dv) => if q == (SlotKey.loan ℓ, dty) then some dv else none) =
      (keys.zip vals).findSome? (fun (q, dv) => if q == (ℓ, dty) then some dv else none) by
    rw [h]
  induction keys generalizing vals with
  | nil => simp
  | cons hd tl ih =>
    cases vals with
    | nil => simp
    | cons v vs =>
      rcases hd with ⟨ℓ', τ'⟩
      simp only [List.map_cons, List.zip_cons_cons, List.findSome?_cons]
      by_cases h₁ : ℓ' = ℓ <;> by_cases h₂ : τ' = dty <;> simp [h₁, h₂] <;>
        simpa using ih vs

theorem synthesizeMergeAbsITree_eq {E : Effect} {R : Type}
    (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E)
    {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    synthesizeMergeAbsITree A₀ A₁ A k ρ =
      k (ρ.setBack A.absId fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
        (back₁ argsFor₁).bind fun outVals₁ =>
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let argsFor₀ := A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
          (back₀ argsFor₀).bind fun outVals₀ =>
            let outTable₀ := A₀.outSlotData.zip outVals₀
            ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))) := by
  simp only [synthesizeMergeAbsITree, h₁, h₀]

theorem MergeAbsITree_eq {E : Effect} {R : Type}
    {A₀ A₁ A : RegionAbs} {k k_out : ContITree E R} (hm : MergeAbsITree A₀ A₁ A k k_out)
    {ρ : SemEnv E} {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    k_out ρ =
      k (ρ.setBack A.absId fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
        (back₁ argsFor₁).bind fun outVals₁ =>
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let argsFor₀ := A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
          (back₀ argsFor₀).bind fun outVals₀ =>
            let outTable₀ := A₀.outSlotData.zip outVals₀
            ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))) := by
  cases hm
  exact synthesizeMergeAbsITree_eq A₀ A₁ A k ρ h₁ h₀

theorem synthesizeAbsPermITree_eq {E : Effect} {R : Type}
    (A : RegionAbs) (vals' : List Val) (k : ContITree E R) (ρ : SemEnv E)
    {backA : BackClosure E} (hA : ρ.getBack A.absId = some backA) :
    let A' : RegionAbs := { A with vals := vals' }
    synthesizeAbsPermITree A vals' k ρ =
      k (ρ.setBack A.absId fun inVals' =>
        let inTable' := A'.inSlotData.zip inVals'
        let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
        (backA argsForA).bind fun outVals =>
          let outTable := A.outSlotData.zip outVals
          ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)) := by
  simp only [synthesizeAbsPermITree, hA]

theorem synthesizeAbsPermProjsITree_eq {E : Effect} {R : Type}
    (A : RegionAbs) (projs' : List AbsProj) (k : ContITree E R) (ρ : SemEnv E)
    {backA : BackClosure E} (hA : ρ.getBack A.absId = some backA) :
    let A' : RegionAbs := { A with projs := projs' }
    let inSlots := A.inSlotData ++ A.pendingProjLoansData
    let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
    let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
    let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
    synthesizeAbsPermProjsITree A projs' k ρ =
      k (ρ.setBack A.absId fun inVals' =>
        let inTable' := inSlots'.zip inVals'
        let argsForA := inSlots.map (lookupSlotDataVal inTable') ++ inVals'.drop inSlots'.length
        (backA argsForA).bind fun outVals =>
          let outTable := outSlots.zip outVals
          ITree.ret (outSlots'.map (lookupSlotDataVal outTable) ++ outVals.drop outSlots.length)) := by
  simp only [synthesizeAbsPermProjsITree, hA]

theorem synthesizeMergeAbsITree_eq_ret {E : Effect} {R : Type}
    (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E)
    {back₁ back₀ : BackClosure E} {f₁ f₀ : List DataVal → List DataVal}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀)
    (hf₁ : ∀ xs, back₁ xs = ITree.ret (f₁ xs)) (hf₀ : ∀ xs, back₀ xs = ITree.ret (f₀ xs)) :
    synthesizeMergeAbsITree A₀ A₁ A k ρ =
      k (ρ.setBack A.absId fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let outVals₁ := f₁ (A₁.inSlotData.map (lookupSlotDataVal inTable))
        let outTable₁ := A₁.outSlotData.zip outVals₁
        let outVals₀ := f₀ (A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))
        let outTable₀ := A₀.outSlotData.zip outVals₀
        ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))) := by
  rw [synthesizeMergeAbsITree_eq A₀ A₁ A k ρ h₁ h₀]
  congr 1; congr 1; funext inVals
  simp [hf₁, hf₀]

theorem MergeAbsITree_eq_ret {E : Effect} {R : Type}
    {A₀ A₁ A : RegionAbs} {k k_out : ContITree E R} (hm : MergeAbsITree A₀ A₁ A k k_out)
    {ρ : SemEnv E} {back₁ back₀ : BackClosure E} {f₁ f₀ : List DataVal → List DataVal}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀)
    (hf₁ : ∀ xs, back₁ xs = ITree.ret (f₁ xs)) (hf₀ : ∀ xs, back₀ xs = ITree.ret (f₀ xs)) :
    k_out ρ =
      k (ρ.setBack A.absId fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let outVals₁ := f₁ (A₁.inSlotData.map (lookupSlotDataVal inTable))
        let outTable₁ := A₁.outSlotData.zip outVals₁
        let outVals₀ := f₀ (A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))
        let outTable₀ := A₀.outSlotData.zip outVals₀
        ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))) := by
  cases hm
  exact synthesizeMergeAbsITree_eq_ret A₀ A₁ A k ρ h₁ h₀ hf₁ hf₀

theorem synthesizeAbsPermITree_eq_ret {E : Effect} {R : Type}
    (A : RegionAbs) (vals' : List Val) (k : ContITree E R) (ρ : SemEnv E)
    {backA : BackClosure E} {fA : List DataVal → List DataVal}
    (hA : ρ.getBack A.absId = some backA) (hfA : ∀ xs, backA xs = ITree.ret (fA xs)) :
    let A' : RegionAbs := { A with vals := vals' }
    synthesizeAbsPermITree A vals' k ρ =
      k (ρ.setBack A.absId fun inVals' =>
        let inTable' := A'.inSlotData.zip inVals'
        let outVals := fA (A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length)
        let outTable := A.outSlotData.zip outVals
        ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)) := by
  rw [synthesizeAbsPermITree_eq A vals' k ρ hA]
  congr 1; congr 1; funext inVals'
  simp [hfA]

theorem RegionAbs.inSlotData_eq_nil_of_empty {A : RegionAbs}
    (hempty : A.vals = [] ∧ A.projs = []) : A.inSlotData = [] := by
  simp [RegionAbs.inSlotData, RegionAbs.loansMutData, hempty.1, hempty.2]

theorem RegionAbs.outSlotData_eq_nil_of_empty {A : RegionAbs}
    (hempty : A.vals = [] ∧ A.projs = []) : A.outSlotData = [] := by
  simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hempty.1, hempty.2]

theorem synthesizeToAbsWithBorrowsITree_eq {E : Effect} {R : Type}
    (σ : SymId) (τ : Ty) (absId : AbsId) (v : Val) (As : List RegionAbs)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k_r : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal}
    (hf : f_v ρ = ITree.ret dv) (regions : List RegionVar := []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ =
      k_r ((ρ.setVar (.sym σ) dv).setBack absId fun inVals =>
        let inTable := A_helper.inSlotData.zip inVals
        let regVals := τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
          | none => none
        match collectHelperOutTable regVals v τ with
        | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
        | none => ITree.ub) := by
  simp only [synthesizeToAbsWithBorrowsITree, hf, ITree.bind_ret]
  rfl

theorem substSymBITree_eq {E : Effect} {R : Type}
    {σ_new σ_old : SymId} {k_r : ContITree E R} {ρ : SemEnv E} {dv : DataVal}
    (hlook : ρ.getVar (.sym σ_old) = some dv) :
    (match ρ.getVar (.sym σ_old) with
      | some dv => k_r (ρ.setVar (.sym σ_new) dv)
      | none => k_r ρ) =
      k_r (ρ.setVar (.sym σ_new) dv) := by
  simp [hlook]

end AbsSynthRules

section IrisWPRules

open Iris

theorem wpWithFail_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {t₁ t₂ : ITree (BaseE ⊕ₑ E) R} (h : t₁ = t₂) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail t₁ Φ = wpWithFail MSpecs M Φ_fail t₂ Φ := by
  subst h; rfl

theorem wpWith_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {t₁ t₂ : ITree (BaseE ⊕ₑ E) R} (h : t₁ = t₂) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic t₁ Φ = wpWith MSpecs M Φ_panic t₂ Φ :=
  wpWithFail_eval_ret MSpecs M (.unwindOnly Φ_panic) h Φ

theorem wp_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    {t₁ t₂ : ITree (BaseE ⊕ₑ E) R} (h : t₁ = t₂) (Φ : R → IProp GF) :
    wp MSpecs M t₁ Φ = wp MSpecs M t₂ Φ := by
  subst h; rfl

theorem wpWithFail_bind_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R S : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {t : ITree (BaseE ⊕ₑ E) R} {r : R} (ht : t = ITree.ret r)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpWithFail MSpecs M Φ_fail (t.bind k) Φ = wpWithFail MSpecs M Φ_fail (k r) Φ := by
  rw [ht, ITree.bind_ret]

theorem wpWith_bind_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R S : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {t : ITree (BaseE ⊕ₑ E) R} {r : R} (ht : t = ITree.ret r)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (t.bind k) Φ = wpWith MSpecs M Φ_panic (k r) Φ :=
  wpWithFail_bind_eval_ret MSpecs M (.unwindOnly Φ_panic) ht k Φ

theorem wp_bind_eval_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R S : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    {t : ITree (BaseE ⊕ₑ E) R} {r : R} (ht : t = ITree.ret r)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wp MSpecs M (t.bind k) Φ = wp MSpecs M (k r) Φ := by
  rw [ht, ITree.bind_ret]

theorem wpWithFail_evalHoleITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {h : Hole} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : evalHoleITree (E := E) h = some f) (he : evalHolePrevData? ρ.vars h = some dv) :
    wpWithFail MSpecs M Φ_fail ((f ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (evalHoleITree_eq_ret hf he) k Φ

theorem wpWith_evalHoleITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {h : Hole} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv : DataVal}
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : evalHoleITree (E := E) h = some f) (he : evalHolePrevData? ρ.vars h = some dv) :
    wpWith MSpecs M Φ_panic ((f ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_evalHoleITree MSpecs M (.unwindOnly Φ_panic) k Φ hf he

theorem wpWithFail_holeToITreeState {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {h : Hole} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : holeToITreeState (E := E) Ω h = some f) (he : readHoleStateData? Ω ρ.vars h = some dv) :
    wpWithFail MSpecs M Φ_fail ((f ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (holeToITreeState_eq_ret hf he) k Φ

theorem wpWith_holeToITreeState {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {h : Hole} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : holeToITreeState (E := E) Ω h = some f) (he : readHoleStateData? Ω ρ.vars h = some dv) :
    wpWith MSpecs M Φ_panic ((f ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_holeToITreeState MSpecs M (.unwindOnly Φ_panic) k Φ hf he

theorem wpWithFail_translateValITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (ht : TranslateValITree (E := E) Ω v f) (he : EvalValDefaultData Ω ρ.vars v (some dv)) :
    wpWithFail MSpecs M Φ_fail ((f ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (TranslateValITree_eq_ret ht he) k Φ

theorem wpWith_translateValITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (ht : TranslateValITree (E := E) Ω v f) (he : EvalValDefaultData Ω ρ.vars v (some dv)) :
    wpWith MSpecs M Φ_panic ((f ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_translateValITree MSpecs M (.unwindOnly Φ_panic) k Φ ht he

theorem wpWithFail_holeOrValITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {h : Hole} {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hov : HoleOrValITree (E := E) Ω h v f)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValDefaultData Ω ρ.vars v (some dv)) :
    wpWithFail MSpecs M Φ_fail ((f ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (HoleOrValITree_eq_ret hov he) k Φ

theorem wpWith_holeOrValITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {h : Hole} {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {ρ : SemEnv E} {dv : DataVal} (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hov : HoleOrValITree (E := E) Ω h v f)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValDefaultData Ω ρ.vars v (some dv)) :
    wpWith MSpecs M Φ_panic ((f ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_holeOrValITree MSpecs M (.unwindOnly Φ_panic) k Φ hov he

theorem wpWithFail_holeUpdateITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {h : Hole} {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {id_root id_root' : Ident}
    {f_upd : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv_v dv_upd : DataVal}
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : holeUpdateITree (E := E) h rhs = some (id_root, f_upd))
    (hrhs : rhs ρ = ITree.ret dv_v)
    (he : holeUpdateData? ρ.vars h dv_v = some (id_root', dv_upd)) :
    id_root = id_root' ∧
      wpWithFail MSpecs M Φ_fail ((f_upd ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv_upd) Φ :=
  let ⟨hid, hupd⟩ := holeUpdateITree_root_and_eq_ret hf hrhs he
  ⟨hid, wpWithFail_bind_eval_ret MSpecs M Φ_fail hupd k Φ⟩

theorem wpWith_holeUpdateITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {h : Hole} {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {id_root id_root' : Ident}
    {f_upd : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {ρ : SemEnv E} {dv_v dv_upd : DataVal}
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (hf : holeUpdateITree (E := E) h rhs = some (id_root, f_upd))
    (hrhs : rhs ρ = ITree.ret dv_v)
    (he : holeUpdateData? ρ.vars h dv_v = some (id_root', dv_upd)) :
    id_root = id_root' ∧
      wpWith MSpecs M Φ_panic ((f_upd ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv_upd) Φ :=
  wpWithFail_holeUpdateITree MSpecs M (.unwindOnly Φ_panic) k Φ hf hrhs he

theorem wpWithFail_bindValSymsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {v : Val} {m_val : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hm : m_val ρ = ITree.ret dv) (hag : ValLiveAgreeData v dv dv) :
    wpWithFail MSpecs M Φ_fail (bindValSymsITree v m_val k ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k (SemEnv.bindValSyms v dv ρ)) Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (bindValSymsITree_eq_semEnv hm hag) Φ

theorem wpWith_bindValSymsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {v : Val} {m_val : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hm : m_val ρ = ITree.ret dv) (hag : ValLiveAgreeData v dv dv) :
    wpWith MSpecs M Φ_panic (bindValSymsITree v m_val k ρ) Φ =
      wpWith MSpecs M Φ_panic (k (SemEnv.bindValSyms v dv ρ)) Φ :=
  wpWithFail_bindValSymsITree MSpecs M (.unwindOnly Φ_panic) Φ hm hag

theorem wpWithFail_toAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal} (Φ : R → IProp GF)
    (ht : ToAbsITree m_u v As k k_out)
    (hm : ∀ ρ_cur : SemEnv E, ρ_cur.vars = ρ.vars → m_u ρ_cur = ITree.ret dv_u)
    (hag : ValLiveAgreeData v dv_u dv_u) :
    ∃ ρ' : SemEnv E,
      wpWithFail MSpecs M Φ_fail (k_out ρ) Φ = wpWithFail MSpecs M Φ_fail (k ρ') Φ ∧
      ρ'.vars = ρ.vars ∧
      (∀ a, a ∉ As.map RegionAbs.absId → ρ'.getBack a = ρ.getBack a) ∧
      (∀ A ∈ As, (ρ'.getBack A.absId).isSome = Bool.true) := by
  rcases ToAbsITree_exec ht hm hag with ⟨ρ', hk, hvars, hpres, hbacks⟩
  exact ⟨ρ', wpWithFail_eval_ret MSpecs M Φ_fail hk Φ, hvars, hpres, hbacks⟩

theorem wpWith_toAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {v : Val} {As : List RegionAbs}
    {k k_out : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal} (Φ : R → IProp GF)
    (ht : ToAbsITree m_u v As k k_out)
    (hm : ∀ ρ_cur : SemEnv E, ρ_cur.vars = ρ.vars → m_u ρ_cur = ITree.ret dv_u)
    (hag : ValLiveAgreeData v dv_u dv_u) :
    ∃ ρ' : SemEnv E,
      wpWith MSpecs M Φ_panic (k_out ρ) Φ = wpWith MSpecs M Φ_panic (k ρ') Φ ∧
      ρ'.vars = ρ.vars ∧
      (∀ a, a ∉ As.map RegionAbs.absId → ρ'.getBack a = ρ.getBack a) ∧
      (∀ A ∈ As, (ρ'.getBack A.absId).isSome = Bool.true) :=
  wpWithFail_toAbsITree MSpecs M (.unwindOnly Φ_panic) Φ ht hm hag

theorem wpWithFail_synthesizeToAbsSymBITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {τ : Ty} {absId : AbsId}
    {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal} (Φ : R → IProp GF)
    (hm : m_u ρ = ITree.ret dv_u) :
    wpWithFail MSpecs M Φ_fail (synthesizeToAbsSymBITree m_u τ absId k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack absId fun _ =>
          ITree.ret (τ.distinctRegions.filterMap (fun r => symGiveBackData? [r] τ dv_u)))) Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeToAbsSymBITree_eq hm) Φ

theorem wpWith_synthesizeToAbsSymBITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {τ : Ty} {absId : AbsId}
    {k : ContITree E R} {ρ : SemEnv E} {dv_u : DataVal} (Φ : R → IProp GF)
    (hm : m_u ρ = ITree.ret dv_u) :
    wpWith MSpecs M Φ_panic (synthesizeToAbsSymBITree m_u τ absId k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack absId fun _ =>
          ITree.ret (τ.distinctRegions.filterMap (fun r => symGiveBackData? [r] τ dv_u)))) Φ :=
  wpWithFail_synthesizeToAbsSymBITree MSpecs M (.unwindOnly Φ_panic) Φ hm

theorem wpWithFail_synthesizeMergeAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E) (Φ : R → IProp GF)
    {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    wpWithFail MSpecs M Φ_fail (synthesizeMergeAbsITree A₀ A₁ A k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
          (back₁ argsFor₁).bind fun outVals₁ =>
            let outTable₁ := A₁.outSlotData.zip outVals₁
            let argsFor₀ := A₀.inSlotData.map
              (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
            (back₀ argsFor₀).bind fun outVals₀ =>
              let outTable₀ := A₀.outSlotData.zip outVals₀
              ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeMergeAbsITree_eq A₀ A₁ A k ρ h₁ h₀) Φ

theorem wpWith_synthesizeMergeAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E) (Φ : R → IProp GF)
    {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    wpWith MSpecs M Φ_panic (synthesizeMergeAbsITree A₀ A₁ A k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
          (back₁ argsFor₁).bind fun outVals₁ =>
            let outTable₁ := A₁.outSlotData.zip outVals₁
            let argsFor₀ := A₀.inSlotData.map
              (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
            (back₀ argsFor₀).bind fun outVals₀ =>
              let outTable₀ := A₀.outSlotData.zip outVals₀
              ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_synthesizeMergeAbsITree MSpecs M (.unwindOnly Φ_panic) A₀ A₁ A k ρ Φ h₁ h₀

theorem wpWithFail_synthesizeAbsPermITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (A : RegionAbs) (vals' : List Val) (k : ContITree E R) (ρ : SemEnv E) (Φ : R → IProp GF)
    {backA : BackClosure E} (hA : ρ.getBack A.absId = some backA) :
    let A' : RegionAbs := { A with vals := vals' }
    wpWithFail MSpecs M Φ_fail (synthesizeAbsPermITree A vals' k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack A.absId fun inVals' =>
          let inTable' := A'.inSlotData.zip inVals'
          let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
          (backA argsForA).bind fun outVals =>
            let outTable := A.outSlotData.zip outVals
            ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeAbsPermITree_eq A vals' k ρ hA) Φ

theorem wpWith_synthesizeAbsPermITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (A : RegionAbs) (vals' : List Val) (k : ContITree E R) (ρ : SemEnv E) (Φ : R → IProp GF)
    {backA : BackClosure E} (hA : ρ.getBack A.absId = some backA) :
    let A' : RegionAbs := { A with vals := vals' }
    wpWith MSpecs M Φ_panic (synthesizeAbsPermITree A vals' k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack A.absId fun inVals' =>
          let inTable' := A'.inSlotData.zip inVals'
          let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
          (backA argsForA).bind fun outVals =>
            let outTable := A.outSlotData.zip outVals
            ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)))
        Φ :=
  wpWithFail_synthesizeAbsPermITree MSpecs M (.unwindOnly Φ_panic) A vals' k ρ Φ hA

theorem wpWithFail_mergeAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {A₀ A₁ A : RegionAbs} {k k_out : ContITree E R} (hm : MergeAbsITree A₀ A₁ A k k_out)
    {ρ : SemEnv E} (Φ : R → IProp GF) {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    wpWithFail MSpecs M Φ_fail (k_out ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
          (back₁ argsFor₁).bind fun outVals₁ =>
            let outTable₁ := A₁.outSlotData.zip outVals₁
            let argsFor₀ := A₀.inSlotData.map
              (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
            (back₀ argsFor₀).bind fun outVals₀ =>
              let outTable₀ := A₀.outSlotData.zip outVals₀
              ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (MergeAbsITree_eq hm h₁ h₀) Φ

theorem wpWith_mergeAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {A₀ A₁ A : RegionAbs} {k k_out : ContITree E R} (hm : MergeAbsITree A₀ A₁ A k k_out)
    {ρ : SemEnv E} (Φ : R → IProp GF) {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    wpWith MSpecs M Φ_panic (k_out ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
          (back₁ argsFor₁).bind fun outVals₁ =>
            let outTable₁ := A₁.outSlotData.zip outVals₁
            let argsFor₀ := A₀.inSlotData.map
              (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
            (back₀ argsFor₀).bind fun outVals₀ =>
              let outTable₀ := A₀.outSlotData.zip outVals₀
              ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_mergeAbsITree MSpecs M (.unwindOnly Φ_panic) hm Φ h₁ h₀

theorem wpWithFail_synthesizeMergeAbsITree_ret {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E)
    (Φ : R → IProp GF) {back₁ back₀ : BackClosure E} {f₁ f₀ : List DataVal → List DataVal}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀)
    (hf₁ : ∀ xs, back₁ xs = ITree.ret (f₁ xs)) (hf₀ : ∀ xs, back₀ xs = ITree.ret (f₀ xs)) :
    wpWithFail MSpecs M Φ_fail (synthesizeMergeAbsITree A₀ A₁ A k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let outVals₁ := f₁ (A₁.inSlotData.map (lookupSlotDataVal inTable))
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let outVals₀ := f₀ (A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))
          let outTable₀ := A₀.outSlotData.zip outVals₀
          ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeMergeAbsITree_eq_ret A₀ A₁ A k ρ h₁ h₀ hf₁ hf₀) Φ

theorem wpWith_synthesizeMergeAbsITree_ret {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (A₀ A₁ A : RegionAbs) (k : ContITree E R) (ρ : SemEnv E)
    (Φ : R → IProp GF) {back₁ back₀ : BackClosure E} {f₁ f₀ : List DataVal → List DataVal}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀)
    (hf₁ : ∀ xs, back₁ xs = ITree.ret (f₁ xs)) (hf₀ : ∀ xs, back₀ xs = ITree.ret (f₀ xs)) :
    wpWith MSpecs M Φ_panic (synthesizeMergeAbsITree A₀ A₁ A k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack A.absId fun inVals =>
          let inTable := A.inSlotData.zip inVals
          let outVals₁ := f₁ (A₁.inSlotData.map (lookupSlotDataVal inTable))
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let outVals₀ := f₀ (A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))
          let outTable₀ := A₀.outSlotData.zip outVals₀
          ITree.ret (A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)))))
        Φ :=
  wpWithFail_synthesizeMergeAbsITree_ret MSpecs M (.unwindOnly Φ_panic) A₀ A₁ A k ρ Φ h₁ h₀ hf₁ hf₀

theorem wpWithFail_synthesizeAbsPermITree_ret {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (A : RegionAbs) (vals' : List Val) (k : ContITree E R)
    (ρ : SemEnv E) (Φ : R → IProp GF) {backA : BackClosure E}
    {fA : List DataVal → List DataVal} (hA : ρ.getBack A.absId = some backA)
    (hfA : ∀ xs, backA xs = ITree.ret (fA xs)) :
    let A' : RegionAbs := { A with vals := vals' }
    wpWithFail MSpecs M Φ_fail (synthesizeAbsPermITree A vals' k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack A.absId fun inVals' =>
          let inTable' := A'.inSlotData.zip inVals'
          let outVals := fA (A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length)
          let outTable := A.outSlotData.zip outVals
          ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeAbsPermITree_eq_ret A vals' k ρ hA hfA) Φ

theorem wpWith_synthesizeAbsPermITree_ret {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (A : RegionAbs) (vals' : List Val) (k : ContITree E R)
    (ρ : SemEnv E) (Φ : R → IProp GF) {backA : BackClosure E}
    {fA : List DataVal → List DataVal} (hA : ρ.getBack A.absId = some backA)
    (hfA : ∀ xs, backA xs = ITree.ret (fA xs)) :
    let A' : RegionAbs := { A with vals := vals' }
    wpWith MSpecs M Φ_panic (synthesizeAbsPermITree A vals' k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack A.absId fun inVals' =>
          let inTable' := A'.inSlotData.zip inVals'
          let outVals := fA (A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length)
          let outTable := A.outSlotData.zip outVals
          ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)))
        Φ :=
  wpWithFail_synthesizeAbsPermITree_ret MSpecs M (.unwindOnly Φ_panic) A vals' k ρ Φ hA hfA

theorem wpWithFail_synthesizeToAbsWithBorrowsITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (σ : SymId) (τ : Ty) (absId : AbsId) (v : Val) (As : List RegionAbs)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k_r : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hf : f_v ρ = ITree.ret dv) (regions : List RegionVar := []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    wpWithFail MSpecs M Φ_fail (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k_r ((ρ.setVar (.sym σ) dv).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => ITree.ub))
        Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (synthesizeToAbsWithBorrowsITree_eq σ τ absId v As hf regions) Φ

theorem wpWith_synthesizeToAbsWithBorrowsITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (σ : SymId) (τ : Ty) (absId : AbsId) (v : Val) (As : List RegionAbs)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k_r : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hf : f_v ρ = ITree.ret dv) (regions : List RegionVar := []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    wpWith MSpecs M Φ_panic (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k_r ((ρ.setVar (.sym σ) dv).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => ITree.ub))
        Φ :=
  wpWithFail_synthesizeToAbsWithBorrowsITree MSpecs M (.unwindOnly Φ_panic) σ τ absId v As Φ hf regions

theorem wpWithFail_synthesizeToAbsWithBorrowsITree_of_holeOrVal {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) {Ω : State} {h : Hole} (σ : SymId) (τ : Ty) (absId : AbsId)
    (v : Val) (As : List RegionAbs)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k_r : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hov : HoleOrValITree (E := E) Ω h v f_v)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValDefaultData Ω ρ.vars v (some dv))
    (regions : List RegionVar := []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    wpWithFail MSpecs M Φ_fail (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k_r ((ρ.setVar (.sym σ) dv).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => ITree.ub))
        Φ :=
  wpWithFail_synthesizeToAbsWithBorrowsITree MSpecs M Φ_fail σ τ absId v As Φ
    (HoleOrValITree_eq_ret hov he) regions

theorem wpWith_synthesizeToAbsWithBorrowsITree_of_holeOrVal {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) {Ω : State} {h : Hole} (σ : SymId) (τ : Ty) (absId : AbsId)
    (v : Val) (As : List RegionAbs)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {k_r : ContITree E R}
    {ρ : SemEnv E} {dv : DataVal} (Φ : R → IProp GF)
    (hov : HoleOrValITree (E := E) Ω h v f_v)
    (he : match holeToITreeState (E := E) Ω h with
      | some _ => readHoleStateData? Ω ρ.vars h = some dv
      | none => EvalValDefaultData Ω ρ.vars v (some dv))
    (regions : List RegionVar := []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    wpWith MSpecs M Φ_panic (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k_r ((ρ.setVar (.sym σ) dv).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => ITree.ub))
        Φ :=
  wpWithFail_synthesizeToAbsWithBorrowsITree_of_holeOrVal MSpecs M (.unwindOnly Φ_panic) σ τ absId v As Φ hov he regions

theorem wpWithFail_substSymBITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {σ_new σ_old : SymId} {k_r : ContITree E R} {ρ : SemEnv E} {dv : DataVal}
    (Φ : R → IProp GF) (hlook : ρ.getVar (.sym σ_old) = some dv) :
    wpWithFail MSpecs M Φ_fail
      (match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv)
        | none => k_r ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k_r (ρ.setVar (.sym σ_new) dv)) Φ :=
  wpWithFail_eval_ret MSpecs M Φ_fail (substSymBITree_eq hlook) Φ

theorem wpWith_substSymBITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {σ_new σ_old : SymId} {k_r : ContITree E R} {ρ : SemEnv E} {dv : DataVal}
    (Φ : R → IProp GF) (hlook : ρ.getVar (.sym σ_old) = some dv) :
    wpWith MSpecs M Φ_panic
      (match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv)
        | none => k_r ρ) Φ =
      wpWith MSpecs M Φ_panic (k_r (ρ.setVar (.sym σ_new) dv)) Φ :=
  wpWithFail_substSymBITree MSpecs M (.unwindOnly Φ_panic) Φ hlook

end IrisWPRules

end LeanDev.LLBCSharp.IrisWP
