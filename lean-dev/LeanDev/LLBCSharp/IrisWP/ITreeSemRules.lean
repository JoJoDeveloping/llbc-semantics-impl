import LeanDev.LLBCSharp.Basic.SemanticsITree
import LeanDev.LLBCSharp.IrisWP.ITreeRefRules

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBCSharp

section EvalSemRules

theorem translatePlaceITree_var {E : Effect} (Ω : State) (x : Var) (τ : Ty)
    {ρ : SemEnv E} {dv : DataVal} (hlook : ρ.getVar (.prog x) = some dv) :
    translatePlaceITree Ω (.var x τ) ρ = ITree.ret dv := by
  simp [translatePlaceITree, hlook]

theorem translatePlaceITree_deref {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translatePlaceITree Ω (.deref p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translatePlaceITree_proj_fst {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E)
    {dv₀ dv₁ : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.pair dv₀ dv₁)) :
    translatePlaceITree Ω (.proj p .fst) ρ = ITree.ret dv₀ := by
  simp [translatePlaceITree, hp]

theorem translatePlaceITree_proj_snd {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E)
    {dv₀ dv₁ : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.pair dv₀ dv₁)) :
    translatePlaceITree Ω (.proj p .snd) ρ = ITree.ret dv₁ := by
  simp [translatePlaceITree, hp]

theorem translatePlaceITree_proj_left {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E)
    {dv : DataVal}
    (hrd : ∀ v σ τ, readPlace? Ω .imm (.proj p .left) = some v →
      (v.stripLoans = .sym σ τ ∨ v.stripLoans = .symB σ τ) →
      ρ.getVar (.sym σ) = some dv)
    (hp : (∀ v σ τ, readPlace? Ω .imm (.proj p .left) = some v →
      v.stripLoans ≠ .sym σ τ ∧ v.stripLoans ≠ .symB σ τ) →
      translatePlaceITree Ω p ρ = ITree.ret (.inl dv)) :
    translatePlaceITree Ω (.proj p .left) ρ = ITree.ret dv := by
  dsimp only [translatePlaceITree]
  cases h : readPlace? Ω .imm (.proj p .left) with
  | none => simp [hp (fun _ _ _ h' => by simp [h] at h')]
  | some v =>
    cases hs : v.stripLoans with
    | sym σ τ => simp [hs, hrd v σ τ h (.inl hs)]
    | symB σ τ => simp [hs, hrd v σ τ h (.inr hs)]
    | _ =>
      have hne : ∀ v' σ τ, readPlace? Ω .imm (.proj p .left) = some v' →
          v'.stripLoans ≠ .sym σ τ ∧ v'.stripLoans ≠ .symB σ τ := by
        intro v' σ τ h'; rw [h] at h'; cases h'; simp [hs]
      simp [hs, hp hne]

theorem translatePlaceITree_proj_right {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E)
    {dv : DataVal}
    (hrd : ∀ v σ τ, readPlace? Ω .imm (.proj p .right) = some v →
      (v.stripLoans = .sym σ τ ∨ v.stripLoans = .symB σ τ) →
      ρ.getVar (.sym σ) = some dv)
    (hp : (∀ v σ τ, readPlace? Ω .imm (.proj p .right) = some v →
      v.stripLoans ≠ .sym σ τ ∧ v.stripLoans ≠ .symB σ τ) →
      translatePlaceITree Ω p ρ = ITree.ret (.inr dv)) :
    translatePlaceITree Ω (.proj p .right) ρ = ITree.ret dv := by
  dsimp only [translatePlaceITree]
  cases h : readPlace? Ω .imm (.proj p .right) with
  | none => simp [hp (fun _ _ _ h' => by simp [h] at h')]
  | some v =>
    cases hs : v.stripLoans with
    | sym σ τ => simp [hs, hrd v σ τ h (.inl hs)]
    | symB σ τ => simp [hs, hrd v σ τ h (.inr hs)]
    | _ =>
      have hne : ∀ v' σ τ, readPlace? Ω .imm (.proj p .right) = some v' →
          v'.stripLoans ≠ .sym σ τ ∧ v'.stripLoans ≠ .symB σ τ := by
        intro v' σ τ h'; rw [h] at h'; cases h'; simp [hs]
      simp [hs, hp hne]

/-- Walk a `Place` in `ρ : DataEnv` starting from `ρ.lookup? (.prog p.rootVar)`. -/
def evalPlacePrevData? (ρ : DataEnv) : Place → Option DataVal
  | .var x _ => ρ.lookup? (.prog x)
  | .deref p => evalPlacePrevData? ρ p
  | .proj p .fst => fstDataOpt (evalPlacePrevData? ρ p)
  | .proj p .snd => sndDataOpt (evalPlacePrevData? ρ p)
  | .proj p .left => inlDataOpt (evalPlacePrevData? ρ p)
  | .proj p .right => inrDataOpt (evalPlacePrevData? ρ p)

/-- Sum-symbolic coherence along `p`: at every `.left` / `.right` projection inside `p`,
    if `readPlace? Ω .imm` sees `.sym σ τ` or `.symB σ τ`, then `ρ` binds `.sym σ` to the projected value. -/
def PlaceSumSymsAgree (Ω : State) (ρ : DataEnv) : Place → Prop
  | .var _ _ => True
  | .deref p => PlaceSumSymsAgree Ω ρ p
  | .proj p .fst | .proj p .snd => PlaceSumSymsAgree Ω ρ p
  | .proj p .left =>
    (∀ v σ τ, readPlace? Ω .imm (.proj p .left) = some v →
      (v.stripLoans = .sym σ τ ∨ v.stripLoans = .symB σ τ) →
      ∀ dv, evalPlacePrevData? ρ (.proj p .left) = some dv → ρ.lookup? (.sym σ) = some dv) ∧
    PlaceSumSymsAgree Ω ρ p
  | .proj p .right =>
    (∀ v σ τ, readPlace? Ω .imm (.proj p .right) = some v →
      (v.stripLoans = .sym σ τ ∨ v.stripLoans = .symB σ τ) →
      ∀ dv, evalPlacePrevData? ρ (.proj p .right) = some dv → ρ.lookup? (.sym σ) = some dv) ∧
    PlaceSumSymsAgree Ω ρ p

theorem evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlace_ne_imm
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) (ρ : DataEnv) :
    evalPlacePrevData? ρ p = evalHolePrevData? ρ h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → evalPlacePrevData? ρ p = evalHolePrevData? ρ h)
    (fun k p h _ => k ≠ .imm → evalPlacePrevData? ρ p = evalHolePrevData? ρ h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; simp [evalPlacePrevData?, evalHolePrevData?, ih hk']
  · intro _ _ _ _ _ _ _ _ ih hk'; simp [evalPlacePrevData?, evalHolePrevData?, ih hk']
  · intro _ _ _ _ _ _ _ ih hk'; simp [evalPlacePrevData?, evalHolePrevData?, ih hk']
  · intro _ _ _ _ _ _ _ ih hk'; simp [evalPlacePrevData?, evalHolePrevData?, ih hk']
  · intro _ _ _ _ _ _ _ _ ih hk'; simp [evalPlacePrevData?, evalHolePrevData?, ih hk']
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem translatePlaceITree_eq_ret_of_prev {E : Effect} {Ω : State} {ρ : SemEnv E}
    {p : Place} {dv : DataVal} (hp : evalPlacePrevData? ρ.vars p = some dv)
    (hsym : PlaceSumSymsAgree Ω ρ.vars p) :
    translatePlaceITree Ω p ρ = ITree.ret dv := by
  induction p generalizing dv with
  | var x τ => exact translatePlaceITree_var Ω x τ hp
  | deref p ih => exact ih hp hsym
  | proj p f ih =>
    cases f with
    | fst =>
      dsimp only [evalPlacePrevData?] at hp
      cases hq : evalPlacePrevData? ρ.vars p with
      | none => simp [hq, fstDataOpt] at hp
      | some w =>
        cases w <;> simp [hq, fstDataOpt] at hp; subst dv
        exact translatePlaceITree_proj_fst Ω p ρ (ih hq hsym)
    | snd =>
      dsimp only [evalPlacePrevData?] at hp
      cases hq : evalPlacePrevData? ρ.vars p with
      | none => simp [hq, sndDataOpt] at hp
      | some w =>
        cases w <;> simp [hq, sndDataOpt] at hp; subst dv
        exact translatePlaceITree_proj_snd Ω p ρ (ih hq hsym)
    | left =>
      refine translatePlaceITree_proj_left Ω p ρ
        (fun v σ τ hrd hstrip => hsym.1 v σ τ hrd hstrip dv hp) (fun _ => ?_)
      dsimp only [evalPlacePrevData?] at hp
      cases hq : evalPlacePrevData? ρ.vars p with
      | none => simp [hq, inlDataOpt] at hp
      | some w =>
        cases w <;> simp [hq, inlDataOpt] at hp; subst dv
        exact ih hq hsym.2
    | right =>
      refine translatePlaceITree_proj_right Ω p ρ
        (fun v σ τ hrd hstrip => hsym.1 v σ τ hrd hstrip dv hp) (fun _ => ?_)
      dsimp only [evalPlacePrevData?] at hp
      cases hq : evalPlacePrevData? ρ.vars p with
      | none => simp [hq, inrDataOpt] at hp
      | some w =>
        cases w <;> simp [hq, inrDataOpt] at hp; subst dv
        exact ih hq hsym.2

theorem translatePlaceITree_eq_ret {E : Effect} {Ω : State} {ρ : SemEnv E}
    {perm : Cap} {p : Place} {v : Val} {dv : DataVal}
    (_hread : ReadPlace Ω perm p v) (_hev : EvalValData Ω ρ.vars v (some dv))
    (hp : evalPlacePrevData? ρ.vars p = some dv) (hsym : PlaceSumSymsAgree Ω ρ.vars p) :
    translatePlaceITree Ω p ρ = ITree.ret dv :=
  translatePlaceITree_eq_ret_of_prev hp hsym

theorem translatePlaceITree_eq_ret_of_hole {E : Effect} {Ω : State} {ρ : SemEnv E}
    {perm : Cap} {p : Place} {h : Hole} {dv : DataVal}
    (hperm : perm ≠ .imm) (hres : ResolvePlace Ω perm p h)
    (hh : evalHolePrevData? ρ.vars h = some dv) (hsym : PlaceSumSymsAgree Ω ρ.vars p) :
    translatePlaceITree Ω p ρ = ITree.ret dv :=
  translatePlaceITree_eq_ret_of_prev
    ((evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlace_ne_imm hres hperm ρ.vars).trans hh) hsym

theorem translatePlaceUpdateITree_congr {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E)
    {rhs₁ rhs₂ : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (he : rhs₁ ρ = rhs₂ ρ) :
    translatePlaceUpdateITree Ω p rhs₁ ρ = translatePlaceUpdateITree Ω p rhs₂ ρ := by
  induction p generalizing rhs₁ rhs₂ with
  | var _ _ => exact he
  | deref _ ih => exact ih he
  | proj q δ ih =>
    cases δ with
    | fst | snd | left | right => apply ih; rw [he]

theorem translatePlaceUpdateITree_var {E : Effect} (Ω : State) (x : Var) (τ : Ty)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) :
    translatePlaceUpdateITree Ω (.var x τ) rhs ρ = rhs ρ := rfl

theorem translatePlaceUpdateITree_deref {E : Effect} (Ω : State) (p : Place)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) :
    translatePlaceUpdateITree Ω (.deref p) rhs ρ = translatePlaceUpdateITree Ω p rhs ρ := rfl

theorem translatePlaceUpdateITree_proj_fst {E : Effect} (Ω : State) (p : Place)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) {dv dv₀ dv₁ : DataVal}
    (hr : rhs ρ = ITree.ret dv) (hp : translatePlaceITree Ω p ρ = ITree.ret (.pair dv₀ dv₁)) :
    translatePlaceUpdateITree Ω (.proj p .fst) rhs ρ =
      translatePlaceUpdateITree Ω p (fun _ => ITree.ret (.pair dv dv₁)) ρ :=
  translatePlaceUpdateITree_congr Ω p ρ (by simp [hr, hp])

theorem translatePlaceUpdateITree_proj_snd {E : Effect} (Ω : State) (p : Place)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) {dv dv₀ dv₁ : DataVal}
    (hr : rhs ρ = ITree.ret dv) (hp : translatePlaceITree Ω p ρ = ITree.ret (.pair dv₀ dv₁)) :
    translatePlaceUpdateITree Ω (.proj p .snd) rhs ρ =
      translatePlaceUpdateITree Ω p (fun _ => ITree.ret (.pair dv₀ dv)) ρ :=
  translatePlaceUpdateITree_congr Ω p ρ (by simp [hr, hp])

theorem translatePlaceUpdateITree_proj_left {E : Effect} (Ω : State) (p : Place)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) {dv : DataVal}
    (hr : rhs ρ = ITree.ret dv) :
    translatePlaceUpdateITree Ω (.proj p .left) rhs ρ =
      translatePlaceUpdateITree Ω p (fun _ => ITree.ret (.inl dv)) ρ :=
  translatePlaceUpdateITree_congr Ω p ρ (by simp [hr])

theorem translatePlaceUpdateITree_proj_right {E : Effect} (Ω : State) (p : Place)
    (rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) (ρ : SemEnv E) {dv : DataVal}
    (hr : rhs ρ = ITree.ret dv) :
    translatePlaceUpdateITree Ω (.proj p .right) rhs ρ =
      translatePlaceUpdateITree Ω p (fun _ => ITree.ret (.inr dv)) ρ :=
  translatePlaceUpdateITree_congr Ω p ρ (by simp [hr])

/-- Pure place-update evaluation on `ρ : DataEnv` (mirroring `holeUpdateData?` on `Place`). -/
def updatePlaceData? (ρ : DataEnv) : Place → DataVal → Option DataVal
  | .var _ _, dv => some dv
  | .deref p, dv => updatePlaceData? ρ p dv
  | .proj p .fst, dv =>
    match evalPlacePrevData? ρ p with
    | some (.pair _ p₁) => updatePlaceData? ρ p (.pair dv p₁)
    | _ => none
  | .proj p .snd, dv =>
    match evalPlacePrevData? ρ p with
    | some (.pair p₀ _) => updatePlaceData? ρ p (.pair p₀ dv)
    | _ => none
  | .proj p .left, dv => updatePlaceData? ρ p (.inl dv)
  | .proj p .right, dv => updatePlaceData? ρ p (.inr dv)

theorem evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlaceIn_ne_imm
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) (hk : k ≠ .imm) (ρ : DataEnv) :
    evalPlacePrevData? ρ p = evalHolePrevData? ρ h := by
  cases hres with
  | sub h' => exact evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlace_ne_imm h' hk ρ
  | sharedLoan _ _ => exact absurd rfl hk

theorem holeUpdateData?_eq_updatePlaceData? {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) (ρ : DataEnv) (dv : DataVal) :
    holeUpdateData? ρ h dv = (updatePlaceData? ρ p dv).map (fun u => (.var p.rootVar, u)) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → ∀ dv,
      holeUpdateData? ρ h dv = (updatePlaceData? ρ p dv).map (fun u => (.var p.rootVar, u)))
    (fun k p h _ => k ≠ .imm → ∀ dv,
      holeUpdateData? ρ h dv = (updatePlaceData? ρ p dv).map (fun u => (.var p.rootVar, u)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk dv
  · intro _ _ _ _ _ _; rfl
  · intro _ p h₀ _ _ hpin _ ih hk' dv'
    rw [holeUpdateData?.eq_def]; dsimp only
    rw [← evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlaceIn_ne_imm hpin hk' ρ]
    cases hp : evalPlacePrevData? ρ p with
    | none => simp [updatePlaceData?, hp]
    | some w => cases w <;> simp [updatePlaceData?, hp, ih hk']
  · intro _ p h₀ _ _ hpin _ _ ih hk' dv'
    rw [holeUpdateData?.eq_def]; dsimp only
    rw [← evalPlacePrevData?_eq_evalHolePrevData?_of_resolvePlaceIn_ne_imm hpin hk' ρ]
    cases hp : evalPlacePrevData? ρ p with
    | none => simp [updatePlaceData?, hp]
    | some w => cases w <;> simp [updatePlaceData?, hp, ih hk']
  · intro _ _ _ _ _ _ _ ih hk' dv'; exact ih hk' (.inl dv')
  · intro _ _ _ _ _ _ _ ih hk' dv'; exact ih hk' (.inr dv')
  · intro _ _ _ _ _ _ _ _ ih hk' dv'; exact ih hk' dv'
  · intro _ _ _ _ _ _ _ _ _ _ hk' _; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk' dv'; exact ih hk' dv'
  · intro _ _ _ _ _ _ _ hk' _; exact False.elim (hk' rfl)

theorem translatePlaceUpdateITree_eq_ret_of_updatePlaceData {E : Effect} {Ω : State} {ρ : SemEnv E}
    {p : Place} {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_rhs dv_upd : DataVal}
    (hr : rhs ρ = ITree.ret dv_rhs) (hupd : updatePlaceData? ρ.vars p dv_rhs = some dv_upd)
    (hsym : PlaceSumSymsAgree Ω ρ.vars p) :
    translatePlaceUpdateITree Ω p rhs ρ = ITree.ret dv_upd := by
  induction p generalizing rhs dv_rhs with
  | var x τ => simp [updatePlaceData?] at hupd; subst hupd; exact hr
  | deref p ih => exact ih hr hupd hsym
  | proj p f ih =>
    cases f with
    | fst =>
      dsimp only [updatePlaceData?] at hupd
      cases hp : evalPlacePrevData? ρ.vars p with
      | none => simp [hp] at hupd
      | some w =>
        cases w with
        | pair a b =>
          simp only [hp] at hupd
          rw [translatePlaceUpdateITree_proj_fst Ω p rhs ρ hr (translatePlaceITree_eq_ret_of_prev hp hsym)]
          exact ih rfl hupd hsym
        | _ => simp [hp] at hupd
    | snd =>
      dsimp only [updatePlaceData?] at hupd
      cases hp : evalPlacePrevData? ρ.vars p with
      | none => simp [hp] at hupd
      | some w =>
        cases w with
        | pair a b =>
          simp only [hp] at hupd
          rw [translatePlaceUpdateITree_proj_snd Ω p rhs ρ hr (translatePlaceITree_eq_ret_of_prev hp hsym)]
          exact ih rfl hupd hsym
        | _ => simp [hp] at hupd
    | left =>
      rw [translatePlaceUpdateITree_proj_left Ω p rhs ρ hr]
      exact ih rfl hupd hsym.2
    | right =>
      rw [translatePlaceUpdateITree_proj_right Ω p rhs ρ hr]
      exact ih rfl hupd hsym.2

theorem translatePlaceUpdateITree_eq_ret {E : Effect} {Ω : State} {ρ : SemEnv E}
    {p : Place} {h : Hole} {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {dv_rhs dv_upd : DataVal} {id_root : Ident}
    (hres : ResolvePlace Ω .mut p h) (hr : rhs ρ = ITree.ret dv_rhs)
    (hupd : holeUpdateData? ρ.vars h dv_rhs = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω ρ.vars p) :
    id_root = .var p.rootVar ∧ translatePlaceUpdateITree Ω p rhs ρ = ITree.ret dv_upd := by
  rw [holeUpdateData?_eq_updatePlaceData? hres (by decide) ρ.vars dv_rhs] at hupd
  cases hu : updatePlaceData? ρ.vars p dv_rhs with
  | none => simp [hu] at hupd
  | some u =>
    simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hupd
    exact ⟨hupd.1.symm, hupd.2 ▸ translatePlaceUpdateITree_eq_ret_of_updatePlaceData hr hu hsym⟩

theorem translateOperandITree_move {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateOperandITree Ω (.move p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translateOperandITree_copy {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateOperandITree Ω (.copy p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translateOperandITree_lit {E : Effect} (Ω : State) (l : Lit) (ρ : SemEnv E) :
    translateOperandITree Ω (.lit l) ρ = ITree.ret (.lit (evalLitData l)) := rfl

theorem translateOperandITree_left {E : Effect} (Ω : State) (op : Operand) (τ₁ : Ty) (ρ : SemEnv E)
    {dv : DataVal} (ho : translateOperandITree Ω op ρ = ITree.ret dv) :
    translateOperandITree Ω (.left op τ₁) ρ = ITree.ret (.inl dv) := by
  simp [translateOperandITree, ho]

theorem translateOperandITree_right {E : Effect} (Ω : State) (op : Operand) (τ₀ : Ty) (ρ : SemEnv E)
    {dv : DataVal} (ho : translateOperandITree Ω op ρ = ITree.ret dv) :
    translateOperandITree Ω (.right op τ₀) ρ = ITree.ret (.inr dv) := by
  simp [translateOperandITree, ho]

theorem translateOperandITree_pair {E : Effect} (Ω : State) (op₀ op₁ : Operand) (ρ : SemEnv E)
    {dv₀ dv₁ : DataVal} (ho₀ : translateOperandITree Ω op₀ ρ = ITree.ret dv₀)
    (ho₁ : translateOperandITree Ω op₁ ρ = ITree.ret dv₁) :
    translateOperandITree Ω (.pair op₀ op₁) ρ = ITree.ret (.pair dv₀ dv₁) := by
  simp [translateOperandITree, ho₀, ho₁]

theorem translateRvalITree_op {E : Effect} (Ω : State) (op : Operand) (ρ : SemEnv E) :
    translateRvalITree Ω (.op op) ρ = translateOperandITree Ω op ρ := rfl

theorem translateRvalITree_unop {E : Effect} (Ω : State) (uop : UnOp) (op : Operand) (ρ : SemEnv E)
    {dv dv' : DataVal} (ho : translateOperandITree Ω op ρ = ITree.ret dv)
    (hop : evalUnOpData (translateUnOpI uop) dv = some dv') :
    translateRvalITree Ω (.unop uop op) ρ = ITree.ret dv' := by
  simp [translateRvalITree, ho, hop]

theorem translateRvalITree_binop {E : Effect} (Ω : State) (bop : BinOp) (op₀ op₁ : Operand) (ρ : SemEnv E)
    {dv₀ dv₁ dv' : DataVal} (ho₀ : translateOperandITree Ω op₀ ρ = ITree.ret dv₀)
    (ho₁ : translateOperandITree Ω op₁ ρ = ITree.ret dv₁)
    (hop : evalBinOpData (translateBinOpI bop) dv₀ dv₁ = some dv') :
    translateRvalITree Ω (.binop bop op₀ op₁) ρ = ITree.ret dv' := by
  simp [translateRvalITree, ho₀, ho₁, hop]

theorem translateRvalITree_mutBorrow {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateRvalITree Ω (.mutBorrow p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translateRvalITree_sharedBorrow {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateRvalITree Ω (.sharedBorrow p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translateRvalITree_reservedBorrow {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateRvalITree Ω (.reservedBorrow p) ρ = translatePlaceITree Ω p ρ := rfl

theorem translateRvalITree_rawPtr {E : Effect} (Ω : State) (p : Place) (ρ : SemEnv E) :
    translateRvalITree Ω (.rawPtr p) ρ = translatePlaceITree Ω p ρ := rfl

@[simp] theorem EvalArgsListITree_nil {E : Effect} (Ω : State) (ρ : SemEnv E) :
    EvalArgsListITree Ω [] ρ = ITree.ret [] := rfl

theorem EvalArgsListITree_cons {E : Effect} (Ω : State) (op : Operand) (ops : List Operand)
    (ρ : SemEnv E) {dv : DataVal} {dvs : List DataVal}
    (hhead : translateOperandITree Ω op ρ = ITree.ret dv)
    (htail : EvalArgsListITree Ω ops ρ = ITree.ret dvs) :
    EvalArgsListITree Ω (op :: ops) ρ = ITree.ret (dv :: dvs) := by
  simp [EvalArgsListITree, hhead, htail]

theorem EvalArgsListITree_eq_ret_of_forall2 {E : Effect} (Ω : State) (ρ : SemEnv E)
    {ops : List Operand} {dvs : List DataVal}
    (h : List.Forall₂ (fun op dv => translateOperandITree Ω op ρ = ITree.ret dv) ops dvs) :
    EvalArgsListITree Ω ops ρ = ITree.ret dvs := by
  induction h with
  | nil => rfl
  | cons hhead _ ih => exact EvalArgsListITree_cons Ω _ _ ρ hhead ih

theorem evalValData_congr_vars {Ω : State} {ρ₀ ρ₁ : DataEnv} {v : Val} {dv? : Option DataVal}
    (heval : EvalValData Ω ρ₀ v dv?)
    (hv : ∀ σ, v.containsSym σ = Bool.true → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ))
    (hΩ : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    EvalValData Ω ρ₁ v dv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [hv σ (by simp [Val.containsSym])]; exact .sym σ τ
  | symB σ τ => rw [hv σ (by simp [Val.containsSym])]; exact .symB σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ h => hv σ (by simp [Val.containsSym, h]))
      (ih₁ fun σ h => hv σ (by simp [Val.containsSym, h]))
  | left τ _ ih => exact .left τ (ih fun σ h => hv σ (by simpa [Val.containsSym] using h))
  | right τ _ ih => exact .right τ (ih fun σ h => hv σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun σ h => hv σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun σ h => hv σ (by simpa [Val.containsSym] using h))
  | borrowShr τ hfind hev _ =>
    exact .borrowShr τ hfind (EvalValData.congr_sym hev
      (fun _ h hf => hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind h)) hΩ)
  | borrowRes τ hfind hev _ =>
    exact .borrowRes τ hfind (EvalValData.congr_sym hev
      (fun _ h hf => hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind h)) hΩ)
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem CopyValEnvI.lookup_sym_of_not_fresh {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (hc : CopyValEnvI m S v v' ρ')
    {σ : SymId} (hnot : ¬ S.Ω.FreshSym σ) :
    ρ'.vars.lookup? (.sym σ) = S.ρ.vars.lookup? (.sym σ) := by
  induction hc with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnot
  | pair _ _ _ ih₀ ih₁ => exact (ih₁ hnot).trans (ih₀ hnot)
  | @sym _ _ σ' _ dv _ hfresh _ =>
    have hne : VarKey.sym σ ≠ VarKey.sym σ' := fun he => hnot (by cases he; exact hfresh)
    simp [SemEnv.setVar, hne]

theorem CopyValEnvI.lookup_sym_eq_of_containsSym_false {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (hc : CopyValEnvI m S v v' ρ')
    {σ : SymId} (hnot : v'.containsSym σ = Bool.false) :
    ρ'.vars.lookup? (.sym σ) = S.ρ.vars.lookup? (.sym σ) := by
  induction hc with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.containsSym] using hnot)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ hnot.2).trans (ih₀ hnot.1)
  | @sym _ _ σ' _ dv _ _ _ =>
    simp only [Val.containsSym, beq_eq_false_iff_ne] at hnot
    have hne : VarKey.sym σ ≠ VarKey.sym σ' := fun he => hnot (by cases he; rfl)
    simp [SemEnv.setVar, hne]

theorem CopyValEnvI.evalValData {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} {dv? : Option DataVal}
    (hc : CopyValEnvI m S v v' ρ')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ)
    (hev : EvalValData S.Ω S.ρ.vars v dv?) :
    EvalValData S.Ω ρ'.vars v' dv? := by
  induction hc generalizing dv? with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => exact hev
  | sharedLoan _ ih =>
    cases hev with | loanShr _ hev_w => exact ih hsym hev_w
  | sumLeft _ ih =>
    cases hev with | left _ hev_w => exact .left _ (ih hsym hev_w)
  | sumRight _ ih =>
    cases hev with | right _ hev_w => exact .right _ (ih hsym hev_w)
  | @pair S₀ v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hc₀ hc₁ hdisj ih₀ ih₁ =>
    cases hev with
    | pair hev₀ hev₁ =>
      have hev'₀ := ih₀ (fun σ h => hsym σ (by simp [Val.containsSym, h])) hev₀
      have hev₁_mid : EvalValData S₀.Ω ρ₁.vars v₁ _ :=
        EvalValData.congr_sym hev₁ (fun σ h => hsym σ (by simp [Val.containsSym, h]))
          (fun σ hn => (CopyValEnvI.lookup_sym_of_not_fresh hc₀ hn).symm)
      have hev'₁ := ih₁ (fun σ h => hsym σ (by simp [Val.containsSym, h])) hev₁_mid
      have hev'₀_fin := evalValData_congr_vars hev'₀
        (fun σ h => (CopyValEnvI.lookup_sym_eq_of_containsSym_false hc₁ (hdisj σ h)).symm)
        (fun σ hn => (CopyValEnvI.lookup_sym_of_not_fresh hc₁ hn).symm)
      exact .pair hev'₀_fin hev'₁
  | @sym S₀ σ σ' τ dv _ _ hlook =>
    cases hev
    have h1 : S₀.ρ.vars.lookup? (.sym σ) = some dv := hlook
    have h2 : (S₀.ρ.setVar (.sym σ') dv).vars.lookup? (.sym σ') = some dv := by
      simp [SemEnv.setVar]
    rw [h1, ← h2]
    exact .sym σ' τ

theorem EvalOpEnvI.lookup_prog {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S') (x : Var) :
    S'.ρ.vars.lookup? (.prog x) = S.ρ.vars.lookup? (.prog x) := by
  induction h with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hc =>
    dsimp only [EnvStateITree.stepTo]
    clear ‹ReadPlace _ _ _ _›
    induction hc with
    | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
    | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
    | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
    | sym _ _ _ => simp [SemEnv.setVar]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOpEnvI.evalPlacePrevData?_eq {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S') (p : Place) :
    evalPlacePrevData? S'.ρ.vars p = evalPlacePrevData? S.ρ.vars p := by
  induction p with
  | var x _ => exact EvalOpEnvI.lookup_prog h x
  | deref _ ih => exact ih
  | proj _ f ih => cases f <;> simp [evalPlacePrevData?, ih]

theorem EvalOpEnvI.containsSym_back {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S') {σ : SymId}
    (hcon : S'.Ω.containsSym σ) : S.Ω.containsSym σ := by
  induction h with
  | move _ _ _ hupd _ =>
    rcases EnvStateITree.containsSym_of_update hupd hcon with hb | hΩ
    · simp [Val.containsSym] at hb
    · exact hΩ
  | copy _ _ | const _ => exact hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ih₀ ih₁ => exact ih₀ (ih₁ hcon)

theorem EvalOpEnvI.lookup_sym_of_containsSym {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S')
    {σ : SymId} (hcon : S'.Ω.containsSym σ) :
    S'.ρ.vars.lookup? (.sym σ) = S.ρ.vars.lookup? (.sym σ) := by
  induction h with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hc => exact CopyValEnvI.lookup_sym_of_not_fresh hc (fun hf => hf hcon)
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair h₀ h₁ _ ih₀ ih₁ =>
    have hcon₁ := EvalOpEnvI.containsSym_back h₁ hcon
    exact (ih₁ hcon).trans (ih₀ hcon₁)

/-- Leaf-place evaluation witness for `Operand` in `(Ω, ρ)`. -/
inductive OpPlacesEvalTo {E : Effect} (Ω : State) (ρ : SemEnv E) : Operand → DataVal → Prop where
  | move {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      OpPlacesEvalTo Ω ρ (.move p) dv
  | copy {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      OpPlacesEvalTo Ω ρ (.copy p) dv
  | lit (l : Lit) : OpPlacesEvalTo Ω ρ (.lit l) (.lit (evalLitData l))
  | left {op : Operand} {τ₁ : Ty} {dv : DataVal} (h : OpPlacesEvalTo Ω ρ op dv) :
      OpPlacesEvalTo Ω ρ (.left op τ₁) (.inl dv)
  | right {op : Operand} {τ₀ : Ty} {dv : DataVal} (h : OpPlacesEvalTo Ω ρ op dv) :
      OpPlacesEvalTo Ω ρ (.right op τ₀) (.inr dv)
  | pair {op₀ op₁ : Operand} {dv₀ dv₁ : DataVal}
      (h₀ : OpPlacesEvalTo Ω ρ op₀ dv₀) (h₁ : OpPlacesEvalTo Ω ρ op₁ dv₁) :
      OpPlacesEvalTo Ω ρ (.pair op₀ op₁) (.pair dv₀ dv₁)

theorem translateOperandITree_eq_ret {E : Effect} {Ω : State} {ρ : SemEnv E}
    {op : Operand} {dv : DataVal} (h : OpPlacesEvalTo Ω ρ op dv) :
    translateOperandITree Ω op ρ = ITree.ret dv := by
  induction h with
  | move hp | copy hp => exact hp
  | lit l => rfl
  | left _ ih => exact translateOperandITree_left Ω _ _ ρ ih
  | right _ ih => exact translateOperandITree_right Ω _ _ ρ ih
  | pair _ _ ih₀ ih₁ => exact translateOperandITree_pair Ω _ _ ρ ih₀ ih₁

theorem translateOperandITree_eq_ret_of_eval {E : Effect} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} {dv : DataVal}
    (_heval : EvalOpEnvI .llbcSharp S op v S')
    (hp : OpPlacesEvalTo S.Ω S.ρ op dv) :
    translateOperandITree S.Ω op S.ρ = ITree.ret dv :=
  translateOperandITree_eq_ret hp

theorem EvalArgsListITree_eq_ret {E : Effect} {S₀ S_n : EnvStateITree E}
    {ops : List Operand} {argVals : List Val} {dvs : List DataVal}
    (_hargs : EvalArgsEnvI .llbcSharp S₀ ops argVals S_n)
    (hp : List.Forall₂ (fun op dv => OpPlacesEvalTo S₀.Ω S₀.ρ op dv) ops dvs) :
    EvalArgsListITree S₀.Ω ops S₀.ρ = ITree.ret dvs :=
  EvalArgsListITree_eq_ret_of_forall2 S₀.Ω S₀.ρ (hp.imp fun h => translateOperandITree_eq_ret h)

/-- Leaf-place and operator evaluation witness for `Rval` in `(Ω, ρ)`. -/
inductive RvalPlacesEvalTo {E : Effect} (Ω : State) (ρ : SemEnv E) : Rval → DataVal → Prop where
  | op {o : Operand} {dv : DataVal} (ho : OpPlacesEvalTo Ω ρ o dv) :
      RvalPlacesEvalTo Ω ρ (.op o) dv
  | unop {uop : UnOp} {o : Operand} {dv dv' : DataVal}
      (ho : OpPlacesEvalTo Ω ρ o dv) (hop : evalUnOpData (translateUnOpI uop) dv = some dv') :
      RvalPlacesEvalTo Ω ρ (.unop uop o) dv'
  | binop {bop : BinOp} {o₀ o₁ : Operand} {dv₀ dv₁ dv' : DataVal}
      (ho₀ : OpPlacesEvalTo Ω ρ o₀ dv₀) (ho₁ : OpPlacesEvalTo Ω ρ o₁ dv₁)
      (hop : evalBinOpData (translateBinOpI bop) dv₀ dv₁ = some dv') :
      RvalPlacesEvalTo Ω ρ (.binop bop o₀ o₁) dv'
  | mutBorrow {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      RvalPlacesEvalTo Ω ρ (.mutBorrow p) dv
  | sharedBorrow {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      RvalPlacesEvalTo Ω ρ (.sharedBorrow p) dv
  | reservedBorrow {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      RvalPlacesEvalTo Ω ρ (.reservedBorrow p) dv
  | rawPtr {p : Place} {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret dv) :
      RvalPlacesEvalTo Ω ρ (.rawPtr p) dv

theorem translateRvalITree_eq_ret {E : Effect} {Ω : State} {ρ : SemEnv E}
    {rv : Rval} {dv : DataVal} (h : RvalPlacesEvalTo Ω ρ rv dv) :
    translateRvalITree Ω rv ρ = ITree.ret dv := by
  cases h with
  | op ho => exact translateOperandITree_eq_ret ho
  | unop ho hop => exact translateRvalITree_unop Ω _ _ ρ (translateOperandITree_eq_ret ho) hop
  | binop ho₀ ho₁ hop =>
    exact translateRvalITree_binop Ω _ _ _ ρ (translateOperandITree_eq_ret ho₀)
      (translateOperandITree_eq_ret ho₁) hop
  | mutBorrow hp | sharedBorrow hp | reservedBorrow hp | rawPtr hp => exact hp

theorem translateRvalITree_eq_ret_of_eval {E : Effect} {S S' : EnvStateITree E}
    {rv : Rval} {v : Val} {dv : DataVal}
    (_heval : EvalRvalEnvI .llbcSharp S rv v S') (hp : RvalPlacesEvalTo S.Ω S.ρ rv dv) :
    translateRvalITree S.Ω rv S.ρ = ITree.ret dv :=
  translateRvalITree_eq_ret hp

section IrisWP

open _root_.Iris

theorem wpWithFail_translatePlaceITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {ρ : SemEnv E} {p : Place} {dv : DataVal}
    (hp : evalPlacePrevData? ρ.vars p = some dv) (hsym : PlaceSumSymsAgree Ω ρ.vars p)
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail ((translatePlaceITree Ω p ρ).bind k) Φ =
      wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (translatePlaceITree_eq_ret_of_prev hp hsym) k Φ

theorem wpWith_translatePlaceITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {ρ : SemEnv E} {p : Place} {dv : DataVal}
    (hp : evalPlacePrevData? ρ.vars p = some dv) (hsym : PlaceSumSymsAgree Ω ρ.vars p)
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic ((translatePlaceITree Ω p ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_translatePlaceITree MSpecs M (.unwindOnly Φ_panic) hp hsym k Φ

theorem wpWithFail_translatePlaceUpdateITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {ρ : SemEnv E} {p : Place} {h : Hole}
    {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_rhs dv_upd : DataVal} {id_root : Ident}
    (hres : ResolvePlace Ω .mut p h) (hr : rhs ρ = ITree.ret dv_rhs)
    (hupd : holeUpdateData? ρ.vars h dv_rhs = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω ρ.vars p)
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    id_root = .var p.rootVar ∧
      wpWithFail MSpecs M Φ_fail ((translatePlaceUpdateITree Ω p rhs ρ).bind k) Φ =
        wpWithFail MSpecs M Φ_fail (k dv_upd) Φ :=
  let ⟨hid, heq⟩ := translatePlaceUpdateITree_eq_ret hres hr hupd hsym
  ⟨hid, wpWithFail_bind_eval_ret MSpecs M Φ_fail heq k Φ⟩

theorem wpWith_translatePlaceUpdateITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {ρ : SemEnv E} {p : Place} {h : Hole}
    {rhs : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_rhs dv_upd : DataVal} {id_root : Ident}
    (hres : ResolvePlace Ω .mut p h) (hr : rhs ρ = ITree.ret dv_rhs)
    (hupd : holeUpdateData? ρ.vars h dv_rhs = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω ρ.vars p)
    (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    id_root = .var p.rootVar ∧
      wpWith MSpecs M Φ_panic ((translatePlaceUpdateITree Ω p rhs ρ).bind k) Φ =
        wpWith MSpecs M Φ_panic (k dv_upd) Φ :=
  wpWithFail_translatePlaceUpdateITree MSpecs M (.unwindOnly Φ_panic) hres hr hupd hsym k Φ

theorem wpWithFail_translateOperandITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {ρ : SemEnv E} {op : Operand} {dv : DataVal}
    (hp : OpPlacesEvalTo Ω ρ op dv) (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail ((translateOperandITree Ω op ρ).bind k) Φ =
      wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (translateOperandITree_eq_ret hp) k Φ

theorem wpWith_translateOperandITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {ρ : SemEnv E} {op : Operand} {dv : DataVal}
    (hp : OpPlacesEvalTo Ω ρ op dv) (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic ((translateOperandITree Ω op ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_translateOperandITree MSpecs M (.unwindOnly Φ_panic) hp k Φ

theorem wpWithFail_translateRvalITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {ρ : SemEnv E} {rv : Rval} {dv : DataVal}
    (hp : RvalPlacesEvalTo Ω ρ rv dv) (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail ((translateRvalITree Ω rv ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dv) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail (translateRvalITree_eq_ret hp) k Φ

theorem wpWith_translateRvalITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {ρ : SemEnv E} {rv : Rval} {dv : DataVal}
    (hp : RvalPlacesEvalTo Ω ρ rv dv) (k : DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic ((translateRvalITree Ω rv ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dv) Φ :=
  wpWithFail_translateRvalITree MSpecs M (.unwindOnly Φ_panic) hp k Φ

theorem wpWithFail_evalArgsListITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω : State} {ρ : SemEnv E} {ops : List Operand} {dvs : List DataVal}
    (hp : List.Forall₂ (fun op dv => OpPlacesEvalTo Ω ρ op dv) ops dvs)
    (k : List DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail ((EvalArgsListITree Ω ops ρ).bind k) Φ = wpWithFail MSpecs M Φ_fail (k dvs) Φ :=
  wpWithFail_bind_eval_ret MSpecs M Φ_fail
    (EvalArgsListITree_eq_ret_of_forall2 Ω ρ (hp.imp fun h => translateOperandITree_eq_ret h)) k Φ

theorem wpWith_evalArgsListITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω : State} {ρ : SemEnv E} {ops : List Operand} {dvs : List DataVal}
    (hp : List.Forall₂ (fun op dv => OpPlacesEvalTo Ω ρ op dv) ops dvs)
    (k : List DataVal → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic ((EvalArgsListITree Ω ops ρ).bind k) Φ = wpWith MSpecs M Φ_panic (k dvs) Φ :=
  wpWithFail_evalArgsListITree MSpecs M (.unwindOnly Φ_panic) hp k Φ

end IrisWP

end EvalSemRules

section ReorgSemRules

private theorem Hole.root_ne_abs_of_insideAbs_false {h : Hole}
    (hna : h.insideAbs = Bool.false) : ∀ absId idx, h.root ≠ .abs absId idx := by
  induction h with
  | id _ => intro _ _ he; cases he
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h _ ih => exact ih hna

theorem applyReorgEndMutITree_env_eq {E : Effect} {R : Type} (Ω : State) (h_loan h_borrow : Hole)
    (k : ContITree E R) (ρ : SemEnv E) {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    {dv_v dv_upd : DataVal} {id_root : Ident}
    (hna : h_loan.insideAbs = Bool.false) (hf : holeToITreeState Ω h_borrow = some f_v)
    (hfρ : f_v ρ = ITree.ret dv_v)
    (hupd : holeUpdateData? ρ.vars h_loan dv_v = some (id_root, dv_upd)) :
    applyReorgEndMutITree Ω h_loan h_borrow k ρ = k (ρ.setVar (identKey id_root) dv_upd) := by
  obtain ⟨id', f_upd, hupd_tr⟩ := holeUpdateITree_ne_none (E := E) hna f_v
  obtain ⟨rfl, hf_upd_ρ⟩ := holeUpdateITree_root_and_eq_ret hupd_tr hfρ hupd
  dsimp only [applyReorgEndMutITree]
  rw [hf]; dsimp only
  cases hr : h_loan.root with
  | abs absId idx => exact absurd hr (Hole.root_ne_abs_of_insideAbs_false hna absId idx)
  | id _ => simp [hupd_tr, hf_upd_ρ]

theorem applyReorgEndMutITree_abs_eq {E : Effect} {R : Type} {Ω Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (k : ContITree E R) (ρ : SemEnv E)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_v : DataVal} {back : BackClosure E}
    (hf : holeToITreeState Ω h_borrow = some f_v) (hfρ : f_v ρ = ITree.ret dv_v)
    (hroot : h_loan.root = .abs absId idx) (hA : Ω.findAbs? absId = some A)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ' v))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω') (hA' : Ω'.findAbs? absId = some A')
    (hback : ρ.getBack absId = some back) :
    applyReorgEndMutITree Ω h_loan h_borrow k ρ =
      k (ρ.setBack absId fun remVals =>
        back (A.inSlotData.map (lookupSlotDataVal
          (((SlotKey.loan ℓ, eraseTyData τ), dv_v) :: A'.inSlotData.zip remVals)) ++
          remVals.drop A'.inSlotData.length)) := by
  simp [applyReorgEndMutITree, hf, hroot, hA, hloan, hbor, hupd₁, hupd₂, hA', hback, hfρ]

theorem applyReorgExpandPairITree_eq {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ₀ σ₁ : SymId) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁)) :
    applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ = k ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁) := by
  simp [applyReorgExpandPairITree, hf, hfρ]

theorem EvalValData.set_anon {E : Effect} {Ω : State} {ρ : SemEnv E} {u : Unnamed} {dv_u : DataVal}
    {v : Val} {dv? : Option DataVal} (hev : EvalValData Ω ρ.vars v dv?) :
    EvalValData Ω (ρ.setVar (.anon u) dv_u).vars v dv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ =>
    have hne : VarKey.sym σ ≠ VarKey.anon u := by intro h; cases h
    simpa [SemEnv.setVar, hne] using (EvalValData.sym (Ω := Ω) (ρ := (ρ.setVar (.anon u) dv_u).vars) σ τ)
  | symB σ τ =>
    have hne : VarKey.sym σ ≠ VarKey.anon u := by intro h; cases h
    simpa [SemEnv.setVar, hne] using (EvalValData.symB (Ω := Ω) (ρ := (ρ.setVar (.anon u) dv_u).vars) σ τ)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem BindShrReleasesITree_eq {E : Effect} {R : Type} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : ContITree E R} {ρ ρ_out : SemEnv E}
    (hrel : BindShrReleasesITree Ω_rem shrPairs k k_shr)
    (henv : BindShrReleasesEnvI Ω_rem shrPairs ρ ρ_out)
    (hlive : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ dv, EvalValData Ω_rem ρ.vars (.borrowShr ℓ τ) (some dv)) :
    k_shr ρ = k ρ_out := by
  induction hrel generalizing ρ with
  | nil _ => cases henv; rfl
  | @cons u ℓ τ rest k _ m_shr htr_shr hrest ih =>
    cases henv with
    | cons hev_hd henv_tl =>
      obtain ⟨dv, hev_some⟩ := hlive u ℓ τ List.mem_cons_self
      have hopt := EvalValData.det hev_hd hev_some
      subst hopt
      simp only [SemEnv.setVarOpt] at henv_tl
      dsimp only
      rw [TranslateValITree_eq_ret_of_evalValData htr_shr hev_some, ITree.bind_ret]
      refine ih henv_tl (fun u' ℓ' τ' hm => ?_)
      obtain ⟨dv', hev'⟩ := hlive u' ℓ' τ' (List.mem_cons_of_mem _ hm)
      exact ⟨dv', EvalValData.set_anon hev'⟩

@[simp] theorem getBack_bindEndAbsPairs {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv E) (a : AbsId) :
    (bindEndAbsPairs outVals pairs j ρ).getBack a = ρ.getBack a := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨u, σ, τ⟩; simp [bindEndAbsPairs, ih]

@[simp] theorem getVar_bindEndAbsPairs_prog {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv E) (x : Var) :
    (bindEndAbsPairs outVals pairs j ρ).getVar (.prog x) = ρ.getVar (.prog x) := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨u, σ, τ⟩; simp [bindEndAbsPairs, ih]

@[simp] theorem getVar_bindEndAbsPairs_sym_of_not_mem {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv E) {σ : SymId}
    (hnot : σ ∉ pairs.map (fun p => p.2.1)) :
    (bindEndAbsPairs outVals pairs j ρ).getVar (.sym σ) = ρ.getVar (.sym σ) := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, σ', τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [bindEndAbsPairs, ih (j + 1) _ hnot.2, hnot.1]

@[simp] theorem getVar_bindEndAbsPairs_anon_of_not_mem {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv E) {u : Unnamed}
    (hnot : u ∉ pairs.map Prod.fst) :
    (bindEndAbsPairs outVals pairs j ρ).getVar (.anon u) = ρ.getVar (.anon u) := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u', σ, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [bindEndAbsPairs, ih (j + 1) _ hnot.2, hnot.1]

@[simp] theorem getVar_bindEndAbsPairs_sym_of_nodup {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j k : Nat) (ρ : SemEnv E)
    {u : Unnamed} {σ : SymId} {τ : Ty}
    (hnodup : (pairs.map (fun p => p.2.1)).Nodup) (hk : pairs[k]? = some (u, σ, τ)) :
    (bindEndAbsPairs outVals pairs j ρ).getVar (.sym σ) =
      some (outVals[j + k]?.getD (defaultDataVal τ)) := by
  induction pairs generalizing j k ρ with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨u', σ', τ'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl, rfl⟩
      simp [bindEndAbsPairs, hnodup.1]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      rw [bindEndAbsPairs, ih (j + 1) k' _ hnodup.2 hk, Nat.add_right_comm, Nat.add_assoc]

@[simp] theorem getVar_bindEndAbsPairs_anon_of_nodup {E : Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j k : Nat) (ρ : SemEnv E)
    {u : Unnamed} {σ : SymId} {τ : Ty}
    (hnodup : (pairs.map Prod.fst).Nodup) (hk : pairs[k]? = some (u, σ, τ)) :
    (bindEndAbsPairs outVals pairs j ρ).getVar (.anon u) =
      some (outVals[j + k]?.getD (defaultDataVal τ)) := by
  induction pairs generalizing j k ρ with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨u', σ', τ'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl, rfl⟩
      simp [bindEndAbsPairs, hnodup.1]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      rw [bindEndAbsPairs, ih (j + 1) k' _ hnodup.2 hk, Nat.add_right_comm, Nat.add_assoc]

@[simp] theorem applyProjLinksITree_nil {E : Effect}
    (outTable : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    applyProjLinksITree outTable [] ρ = some ρ := rfl

theorem applyProjLinksITree_cons {E : Effect}
    (outTable : List ((SlotKey × DataTy) × DataVal))
    (link : ProjReleaseLink) (rest : List ProjReleaseLink) (ρ : SemEnv E)
    {backAnc : BackClosure E} (hback : ρ.getBack link.ancId = some backAnc) :
    applyProjLinksITree outTable (link :: rest) ρ =
      applyProjLinksITree outTable rest
        (ρ.setBack link.ancId
          (wrapBackSlot link (lookupSlotDataVal outTable (link.childSlot, link.dty)) backAnc)) := by
  simp [applyProjLinksITree, hback]

theorem applyProjLinksITree_append {E : Effect}
    (outTable : List ((SlotKey × DataTy) × DataVal))
    (l₁ l₂ : List ProjReleaseLink) (ρ : SemEnv E) :
    applyProjLinksITree outTable (l₁ ++ l₂) ρ =
      (applyProjLinksITree outTable l₁ ρ).bind (applyProjLinksITree outTable l₂) := by
  induction l₁ generalizing ρ with
  | nil => rfl
  | cons link rest ih =>
    dsimp only [List.cons_append, applyProjLinksITree]
    cases h : ρ.getBack link.ancId with
    | none => rfl
    | some backAnc => exact ih _

@[simp] theorem getVar_applyProjLinksITree {E : Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ ρ' : SemEnv E}
    (h : applyProjLinksITree outTable links ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction links generalizing ρ with
  | nil => simp at h; subst h; rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksITree] at h
    cases hback : ρ.getBack link.ancId with
    | none => simp [hback] at h
    | some backAnc =>
      simp only [hback] at h
      simpa [SemEnv.getVar, SemEnv.setBack] using ih h

theorem getBack_applyProjLinksITree_of_not_mem {E : Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ ρ' : SemEnv E}
    (h : applyProjLinksITree outTable links ρ = some ρ')
    {a : AbsId} (hnot : a ∉ links.map ProjReleaseLink.ancId) :
    ρ'.getBack a = ρ.getBack a := by
  induction links generalizing ρ with
  | nil => simp at h; subst h; rfl
  | cons link rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [applyProjLinksITree] at h
    cases hback : ρ.getBack link.ancId with
    | none => simp [hback] at h
    | some backAnc =>
      simp only [hback] at h
      rw [ih h hnot.2, SemEnv.getBack_setBack]
      simp [hnot.1]

theorem applyProjLinksITree_exists_of_backs {E : Effect}
    (outTable : List ((SlotKey × DataTy) × DataVal))
    (links : List ProjReleaseLink) (ρ : SemEnv E)
    (hbacks : ∀ link ∈ links, (ρ.getBack link.ancId).isSome = Bool.true) :
    ∃ ρ', applyProjLinksITree outTable links ρ = some ρ' := by
  induction links generalizing ρ with
  | nil => exact ⟨ρ, rfl⟩
  | cons link rest ih =>
    have hhd := hbacks link List.mem_cons_self
    cases hback : ρ.getBack link.ancId with
    | none => simp [hback] at hhd
    | some backAnc =>
      dsimp only [applyProjLinksITree]
      rw [hback]
      refine ih _ (fun l hl => ?_)
      have hmem := hbacks l (List.mem_cons_of_mem _ hl)
      by_cases he : l.ancId = link.ancId
      · simp [SemEnv.getBack_setBack, he]
      · simp [SemEnv.getBack_setBack, he, hmem]

theorem wrapBackSlot_eq {E : Effect} (link : ProjReleaseLink) (dv_child : DataVal)
    (backAnc : BackClosure E) (remVals : List DataVal) :
    wrapBackSlot link dv_child backAnc remVals =
      backAnc (link.inSlotsBefore.map (lookupSlotDataVal
        (((link.ancSlot, link.dty), dv_child) :: link.inSlotsAfter.zip remVals)) ++
        remVals.drop link.inSlotsAfter.length) := rfl

private theorem findAbs?_mem_absId {Ω : State} {ancId : AbsId} {A_anc : RegionAbs}
    (h : Ω.findAbs? ancId = some A_anc) :
    ancId ∈ Ω.abs.map RegionAbs.absId := by
  simp only [State.findAbs?] at h
  have hmem := List.mem_of_find?_eq_some h
  have hbeq := List.find?_some h
  simp only [beq_iff_eq] at hbeq
  exact List.mem_map.mpr ⟨A_anc, hmem, hbeq⟩

private theorem updateAbsProjs_abs_map_absId (Ω : State) (ancId : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs ancId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsProjs, List.map_map]
  congr 1; funext A; dsimp only [Function.comp_def]
  by_cases h : A.absId == ancId <;> simp [h]

theorem ReleaseAbsProjsI.links_ancId_mem {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps Ω' links) :
    ∀ link ∈ links, link.ancId ∈ Ω.abs.map RegionAbs.absId := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | projBorrows hanc _ _ _ _ _ _ _ _ _ ih =>
    intro link hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact findAbs?_mem_absId hanc
    · have hmem := ih link hm'
      rwa [updateAbsProjs_abs_map_absId] at hmem
  | projBorrowsEmpty hanc _ _ _ _ _ _ _ _ _ ih =>
    intro link hm
    have hmem := ih link hm
    rwa [updateAbsProjs_abs_map_absId] at hmem

theorem ReleaseAbsProjsI.applyProjLinksITree_exists {E : Effect} {Ω Ω' : State}
    {ps : List AbsProj} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps Ω' links)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E)
    (hbacks : ∀ A ∈ Ω.abs, (ρ.getBack A.absId).isSome = Bool.true) :
    ∃ ρ', applyProjLinksITree outTable links ρ = some ρ' := by
  refine applyProjLinksITree_exists_of_backs outTable links ρ (fun link hlink => ?_)
  have hmem := ReleaseAbsProjsI.links_ancId_mem h link hlink
  rcases List.mem_map.mp hmem with ⟨A, hA, hAid⟩
  rw [← hAid]
  exact hbacks A hA

theorem applyReorgEndAbsITree_eq {E : Effect} {R : Type} (A : RegionAbs)
    (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) :
    applyReorgEndAbsITree A links pairs k_shr ρ =
      ITree.bind (back []) (fun outVals =>
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
        | some ρ₂ => k_shr ρ₂
        | none => ITree.ub) := by
  dsimp only [applyReorgEndAbsITree]
  rw [hback]
  rfl

theorem applyReorgEndAbsITree_eq_nil_links {E : Effect} {R : Type} (A : RegionAbs)
    (pairs : List (Unnamed × SymId × Ty)) (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) :
    applyReorgEndAbsITree A [] pairs k_shr ρ =
      ITree.bind (back []) (fun outVals => k_shr (bindEndAbsPairs outVals pairs 0 ρ)) := by
  simp [applyReorgEndAbsITree, hback]

theorem applyReorgEndAbsITree_eq_ret {E : Effect} {R : Type} (A : RegionAbs)
    (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} {outVals : List DataVal} {ρ₂ : SemEnv E}
    (hback : ρ.getBack A.absId = some back) (hcall : back [] = ITree.ret outVals)
    (hlinks : applyProjLinksITree (A.outSlotData.zip outVals) links
      (bindEndAbsPairs outVals pairs 0 ρ) = some ρ₂) :
    applyReorgEndAbsITree A links pairs k_shr ρ = k_shr ρ₂ := by
  simp [applyReorgEndAbsITree, hback, hcall, hlinks]

@[simp] theorem applyAbsBackWrap?_nil {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E) (ρ : SemEnv E) :
    applyAbsBackWrap? σ wrapA [] ρ = some ρ := rfl

theorem getVar_applyAbsBackWrap? {E : Effect} {σ : SymId}
    {wrapA : RegionAbs → BackClosure E → BackClosure E}
    {As : List RegionAbs} {ρ ρ' : SemEnv E}
    (h : applyAbsBackWrap? σ wrapA As ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction As generalizing ρ with
  | nil => simp at h; subst h; rfl
  | cons A As ih =>
    dsimp only [applyAbsBackWrap?] at h
    split at h
    · cases hback : ρ.getBack A.absId with
      | none => simp [hback] at h
      | some backA =>
        simp only [hback] at h
        simpa [SemEnv.getVar, SemEnv.setBack] using ih h
    · exact ih h

theorem getBack_applyAbsBackWrap?_of_not_mem {E : Effect} {σ : SymId}
    {wrapA : RegionAbs → BackClosure E → BackClosure E}
    {As : List RegionAbs} {ρ ρ' : SemEnv E}
    (h : applyAbsBackWrap? σ wrapA As ρ = some ρ')
    {a : AbsId} (hnot : a ∉ As.map RegionAbs.absId) :
    ρ'.getBack a = ρ.getBack a := by
  induction As generalizing ρ with
  | nil => simp at h; subst h; rfl
  | cons A As ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [applyAbsBackWrap?] at h
    split at h
    · cases hback : ρ.getBack A.absId with
      | none => simp [hback] at h
      | some backA =>
        simp only [hback] at h
        rw [ih h hnot.2, SemEnv.getBack_setBack]
        simp [hnot.1]
    · exact ih h hnot.2

theorem getBack_applyAbsBackWrap?_of_no_projLoans {E : Effect} {σ : SymId}
    {wrapA : RegionAbs → BackClosure E → BackClosure E}
    {As : List RegionAbs} {ρ ρ' : SemEnv E}
    (h : applyAbsBackWrap? σ wrapA As ρ = some ρ')
    {a : AbsId}
    (hno : ∀ A ∈ As, A.absId = a →
      A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    ρ'.getBack a = ρ.getBack a := by
  induction As generalizing ρ with
  | nil => simp at h; subst h; rfl
  | cons A As ih =>
    dsimp only [applyAbsBackWrap?] at h
    have ih_no : ∀ B ∈ As, B.absId = a →
        B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
      fun B hB => hno B (List.mem_cons_of_mem _ hB)
    split at h
    · rename_i hany
      have hne : A.absId ≠ a := fun he => by
        have hfalse := hno A List.mem_cons_self he
        rw [hany] at hfalse; cases hfalse
      cases hback : ρ.getBack A.absId with
      | none => simp [hback] at h
      | some backA =>
        simp only [hback] at h
        rw [ih h ih_no, SemEnv.getBack_setBack]
        simp [hne.symm]
    · exact ih h ih_no

theorem getBack_applyAbsBackWrap?_of_nodup {E : Effect} {σ : SymId}
    {wrapA : RegionAbs → BackClosure E → BackClosure E}
    {As : List RegionAbs} {ρ ρ' : SemEnv E}
    (h : applyAbsBackWrap? σ wrapA As ρ = some ρ')
    (hnodup : (As.map RegionAbs.absId).Nodup)
    {A : RegionAbs} (hmem : A ∈ As)
    (hhas : A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true)
    {backA : BackClosure E} (hback : ρ.getBack A.absId = some backA) :
    ρ'.getBack A.absId = some (wrapA A backA) := by
  induction As generalizing ρ with
  | nil => cases hmem
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    dsimp only [applyAbsBackWrap?] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [hhas, ↓reduceIte, hback] at h
      rw [getBack_applyAbsBackWrap?_of_not_mem h hnodup.1, SemEnv.getBack_setBack]
      simp
    · split at h
      · cases hb : ρ.getBack B.absId with
        | none => simp [hb] at h
        | some backB =>
          simp only [hb] at h
          have hne : B.absId ≠ A.absId := fun he =>
            hnodup.1 (he ▸ List.mem_map_of_mem hmem')
          exact ih h hnodup.2 hmem' (by simpa [SemEnv.getBack_setBack, hne.symm] using hback)
      · exact ih h hnodup.2 hmem' hback

theorem applyAbsBackWrap?_exists_of_backs {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E)
    (As : List RegionAbs) (ρ : SemEnv E)
    (hbacks : ∀ A ∈ As, A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true →
      (ρ.getBack A.absId).isSome = Bool.true) :
    ∃ ρ', applyAbsBackWrap? σ wrapA As ρ = some ρ' := by
  induction As generalizing ρ with
  | nil => exact ⟨ρ, rfl⟩
  | cons A As ih =>
    dsimp only [applyAbsBackWrap?]
    split
    · rename_i hany
      have hhd := hbacks A List.mem_cons_self hany
      cases hback : ρ.getBack A.absId with
      | none => simp [hback] at hhd
      | some backA =>
        refine ih _ (fun B hB hB_any => ?_)
        have hb := hbacks B (List.mem_cons_of_mem _ hB) hB_any
        by_cases he : B.absId = A.absId
        · simp [SemEnv.getBack_setBack, he]
        · simp [SemEnv.getBack_setBack, he, hb]
    · exact ih ρ (fun B hB hB_any => hbacks B (List.mem_cons_of_mem _ hB) hB_any)

theorem filter_projLoans_symId_eq_append {pre suf : List AbsProj} {σ : SymId}
    {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
    (hnoOther : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ)) :
    ((pre ++ [AbsProj.projLoans σ (.refMut r τ₀) R_reg] ++ suf).filter
      fun p => !(p.isProjLoans && (p.symId == σ))) = pre ++ suf := by
  have hfilter : ∀ xs : List AbsProj,
      (∀ p ∈ xs, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ)) →
      xs.filter (fun p => !(p.isProjLoans && (p.symId == σ))) = xs := by
    intro xs hxs
    rw [List.filter_eq_self]
    intro p hp
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases hl : p.isProjLoans = Bool.true
    · exact .inr (fun he => hxs p hp ⟨hl, he⟩)
    · exact .inl (Bool.eq_false_iff.mpr hl)
  have hpre : pre.filter (fun p => !(p.isProjLoans && (p.symId == σ))) = pre :=
    hfilter pre (fun p hp => hnoOther p (List.mem_append_left _ hp))
  have hsuf : suf.filter (fun p => !(p.isProjLoans && (p.symId == σ))) = suf :=
    hfilter suf (fun p hp => hnoOther p (List.mem_append_right _ hp))
  rw [List.filter_append, List.filter_append, hpre, hsuf]
  simp [AbsProj.isProjLoans, AbsProj.symId]

theorem wrapBackExpandPair_eq {E : Effect} (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) (remVals : List DataVal) :
    wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA remVals =
      let A' := A.expandSymPair σ σ₀ σ₁ τ₀ τ₁
      let remTable := A'.inSlotData.zip remVals
      let extraTable := A.projs.flatMap (expandSymPairEntry σ σ₀ σ₁ τ₀ τ₁ remTable)
      backA (A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable)) ++
        remVals.drop A'.inSlotData.length) := rfl

theorem wrapBackExpandRefMut_eq {E : Effect} (σ : SymId) (R : List RegionVar)
    (ℓ : Loan) (τ₀ : Ty) (A A' : RegionAbs) (backA : BackClosure E)
    (remVals : List DataVal) :
    wrapBackExpandRefMut σ R ℓ τ₀ A A' backA remVals =
      let remTable := A'.inSlotData.zip remVals
      let dv := lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀)
      let fullTable := ((SlotKey.symProj σ R, eraseTyData τ₀), dv) :: remTable
      backA (A.inSlotData.map (lookupSlotDataVal fullTable) ++
        remVals.drop A'.inSlotData.length) := rfl

theorem wrapBackExpandRef_eq {E : Effect} (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty)
    (A : RegionAbs) (backA : BackClosure E) (remVals : List DataVal) :
    wrapBackExpandRef σ σ₀ ρ τ₀ A backA remVals =
      let A' := A.expandSymRef σ σ₀ ρ τ₀
      let remTable := A'.inSlotData.zip remVals
      backA (A.inSlotData.map (lookupSlotDataVal remTable) ++
        remVals.drop A'.inSlotData.length) := rfl

theorem applyReorgExpandSymPairITree_eq {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs
      ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁) = some ρ₂) :
    applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ = k ρ₂ := by
  simp [applyReorgExpandSymPairITree, hf, hfρ, hwrap]

theorem applyReorgExpandSymRefMutITree_eq {E : Effect} {R_eff : Type} (Ω : State) (h : Hole)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (R_reg : List RegionVar) (τ₀ : Ty)
    (k : ContITree E R_eff) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal}
    {A_owner : RegionAbs} {backA : BackClosure E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (howner : Ω.findAbs? ownerId = some A_owner) (hback : ρ.getBack ownerId = some backA) :
    let A_owner' : RegionAbs :=
      { A_owner with
        vals := A_owner.vals ++ [.loanMut ℓ τ₀]
        projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
    applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ =
      k ((ρ.setVar (.sym σ₀) dv).setBack ownerId
        (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner' backA)) := by
  simp [applyReorgExpandSymRefMutITree, hf, hfρ, howner, hback]

theorem applyReorgExpandSymRefITree_eq {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs
      (ρ.setVar (.sym σ₀) dv) = some ρ₂) :
    applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ = k ρ₂ := by
  simp [applyReorgExpandSymRefITree, hf, hfρ, hwrap]

section IrisWP

open _root_.Iris

theorem wpWithFail_applyReorgEndMutITree_env {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h_loan h_borrow : Hole) (k : ContITree E R) (ρ : SemEnv E)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_v dv_upd : DataVal} {id_root : Ident}
    (hna : h_loan.insideAbs = Bool.false) (hf : holeToITreeState Ω h_borrow = some f_v)
    (hfρ : f_v ρ = ITree.ret dv_v)
    (hupd : holeUpdateData? ρ.vars h_loan dv_v = some (id_root, dv_upd)) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k (ρ.setVar (identKey id_root) dv_upd)) Φ := by
  rw [applyReorgEndMutITree_env_eq Ω h_loan h_borrow k ρ hna hf hfρ hupd]

theorem wpWith_applyReorgEndMutITree_env {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h_loan h_borrow : Hole) (k : ContITree E R) (ρ : SemEnv E)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_v dv_upd : DataVal} {id_root : Ident}
    (hna : h_loan.insideAbs = Bool.false) (hf : holeToITreeState Ω h_borrow = some f_v)
    (hfρ : f_v ρ = ITree.ret dv_v)
    (hupd : holeUpdateData? ρ.vars h_loan dv_v = some (id_root, dv_upd)) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
      wpWith MSpecs M Φ_panic (k (ρ.setVar (identKey id_root) dv_upd)) Φ :=
  wpWithFail_applyReorgEndMutITree_env MSpecs M (.unwindOnly Φ_panic) Ω h_loan h_borrow k ρ hna hf hfρ hupd Φ

theorem wpWithFail_applyReorgEndMutITree_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (k : ContITree E R) (ρ : SemEnv E)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_v : DataVal} {back : BackClosure E}
    (hf : holeToITreeState Ω h_borrow = some f_v) (hfρ : f_v ρ = ITree.ret dv_v)
    (hroot : h_loan.root = .abs absId idx) (hA : Ω.findAbs? absId = some A)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ' v))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω') (hA' : Ω'.findAbs? absId = some A')
    (hback : ρ.getBack absId = some back) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k (ρ.setBack absId fun remVals =>
          back (A.inSlotData.map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), dv_v) :: A'.inSlotData.zip remVals)) ++
            remVals.drop A'.inSlotData.length))) Φ := by
  rw [applyReorgEndMutITree_abs_eq k ρ hf hfρ hroot hA hloan hbor hupd₁ hupd₂ hA' hback]

theorem wpWith_applyReorgEndMutITree_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
    {ℓ ℓ' : Loan} {τ : Ty} {v : Val} (k : ContITree E R) (ρ : SemEnv E)
    {f_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv_v : DataVal} {back : BackClosure E}
    (hf : holeToITreeState Ω h_borrow = some f_v) (hfρ : f_v ρ = ITree.ret dv_v)
    (hroot : h_loan.root = .abs absId idx) (hA : Ω.findAbs? absId = some A)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ' v))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω') (hA' : Ω'.findAbs? absId = some A')
    (hback : ρ.getBack absId = some back) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgEndMutITree Ω h_loan h_borrow k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k (ρ.setBack absId fun remVals =>
          back (A.inSlotData.map (lookupSlotDataVal
            (((SlotKey.loan ℓ, eraseTyData τ), dv_v) :: A'.inSlotData.zip remVals)) ++
            remVals.drop A'.inSlotData.length))) Φ :=
  wpWithFail_applyReorgEndMutITree_abs MSpecs M (.unwindOnly Φ_panic) k ρ hf hfρ hroot hA hloan hbor hupd₁ hupd₂ hA' hback Φ

theorem wpWithFail_applyReorgExpandPairITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁))
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁)) Φ := by
  rw [applyReorgExpandPairITree_eq Ω h σ₀ σ₁ k ρ hf hfρ]

theorem wpWith_applyReorgExpandPairITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁))
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ) Φ =
      wpWith MSpecs M Φ_panic (k ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁)) Φ :=
  wpWithFail_applyReorgExpandPairITree MSpecs M (.unwindOnly Φ_panic) Ω h σ₀ σ₁ k ρ hf hfρ Φ

theorem wpWithFail_applyReorgExpandSymPairITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs
      ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k ρ₂) Φ := by
  rw [applyReorgExpandSymPairITree_eq Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ hf hfρ hwrap]

theorem wpWith_applyReorgExpandSymPairITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.pair dv₀ dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs
      ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ) Φ =
      wpWith MSpecs M Φ_panic (k ρ₂) Φ :=
  wpWithFail_applyReorgExpandSymPairITree MSpecs M (.unwindOnly Φ_panic) Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ hf hfρ hwrap Φ

theorem wpWithFail_applyReorgExpandSymRefMutITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R_eff : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (R_reg : List RegionVar) (τ₀ : Ty) (k : ContITree E R_eff) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal}
    {A_owner : RegionAbs} {backA : BackClosure E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (howner : Ω.findAbs? ownerId = some A_owner) (hback : ρ.getBack ownerId = some backA)
    (Φ : R_eff → IProp GF) :
    let A_owner' : RegionAbs :=
      { A_owner with
        vals := A_owner.vals ++ [.loanMut ℓ τ₀]
        projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
    wpWithFail MSpecs M Φ_fail
        (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k ((ρ.setVar (.sym σ₀) dv).setBack ownerId
          (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner' backA))) Φ := by
  rw [applyReorgExpandSymRefMutITree_eq Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ hf hfρ howner hback]

theorem wpWith_applyReorgExpandSymRefMutITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R_eff : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (R_reg : List RegionVar) (τ₀ : Ty) (k : ContITree E R_eff) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal}
    {A_owner : RegionAbs} {backA : BackClosure E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (howner : Ω.findAbs? ownerId = some A_owner) (hback : ρ.getBack ownerId = some backA)
    (Φ : R_eff → IProp GF) :
    let A_owner' : RegionAbs :=
      { A_owner with
        vals := A_owner.vals ++ [.loanMut ℓ τ₀]
        projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
    wpWith MSpecs M Φ_panic
        (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k ((ρ.setVar (.sym σ₀) dv).setBack ownerId
          (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner' backA))) Φ :=
  wpWithFail_applyReorgExpandSymRefMutITree MSpecs M (.unwindOnly Φ_panic) Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ hf hfρ howner hback Φ

theorem wpWithFail_applyReorgExpandSymRefITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h : Hole) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty)
    (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs
      (ρ.setVar (.sym σ₀) dv) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k ρ₂) Φ := by
  rw [applyReorgExpandSymRefITree_eq Ω h σ σ₀ r τ₀ k ρ hf hfρ hwrap]

theorem wpWith_applyReorgExpandSymRefITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h : Hole) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty)
    (k : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret dv)
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs
      (ρ.setVar (.sym σ₀) dv) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ) Φ =
      wpWith MSpecs M Φ_panic (k ρ₂) Φ :=
  wpWithFail_applyReorgExpandSymRefITree MSpecs M (.unwindOnly Φ_panic) Ω h σ σ₀ r τ₀ k ρ hf hfρ hwrap Φ

theorem wpWithFail_bindShrReleasesITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : ContITree E R} {ρ ρ_out : SemEnv E}
    (hrel : BindShrReleasesITree Ω_rem shrPairs k k_shr)
    (henv : BindShrReleasesEnvI Ω_rem shrPairs ρ ρ_out)
    (hlive : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ dv, EvalValData Ω_rem ρ.vars (.borrowShr ℓ τ) (some dv))
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (k_shr ρ) Φ = wpWithFail MSpecs M Φ_fail (k ρ_out) Φ := by
  rw [BindShrReleasesITree_eq hrel henv hlive]

theorem wpWith_bindShrReleasesITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : ContITree E R} {ρ ρ_out : SemEnv E}
    (hrel : BindShrReleasesITree Ω_rem shrPairs k k_shr)
    (henv : BindShrReleasesEnvI Ω_rem shrPairs ρ ρ_out)
    (hlive : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ dv, EvalValData Ω_rem ρ.vars (.borrowShr ℓ τ) (some dv))
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (k_shr ρ) Φ = wpWith MSpecs M Φ_panic (k ρ_out) Φ :=
  wpWithFail_bindShrReleasesITree MSpecs M (.unwindOnly Φ_panic) hrel henv hlive Φ

theorem wpWithFail_applyReorgEndAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (A : RegionAbs) (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgEndAbsITree A links pairs k_shr ρ) Φ =
      wpWithFail MSpecs M Φ_fail (back []) (fun outVals =>
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
        | some ρ₂ => wpWithFail MSpecs M Φ_fail (k_shr ρ₂) Φ
        | none => iprop(|={M}=> False)) := by
  rw [applyReorgEndAbsITree_eq A links pairs k_shr ρ hback, wpWithFail_bind_eq]
  congr 1; funext outVals
  dsimp only
  cases h : applyProjLinksITree (A.outSlotData.zip outVals) links (bindEndAbsPairs outVals pairs 0 ρ) with
  | none => simp only [wpWithFail_ub]
  | some ρ₂ => rfl

theorem wpWith_applyReorgEndAbsITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (A : RegionAbs) (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgEndAbsITree A links pairs k_shr ρ) Φ =
      wpWith MSpecs M Φ_panic (back []) (fun outVals =>
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
        | some ρ₂ => wpWith MSpecs M Φ_panic (k_shr ρ₂) Φ
        | none => iprop(|={M}=> False)) :=
  wpWithFail_applyReorgEndAbsITree MSpecs M (.unwindOnly Φ_panic) A links pairs k_shr ρ hback Φ

theorem wpWithFail_applyReorgEndAbsITree_nil_links {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgEndAbsITree A [] pairs k_shr ρ) Φ =
      wpWithFail MSpecs M Φ_fail (back [])
        (fun outVals => wpWithFail MSpecs M Φ_fail (k_shr (bindEndAbsPairs outVals pairs 0 ρ)) Φ) := by
  rw [applyReorgEndAbsITree_eq_nil_links A pairs k_shr ρ hback, wpWithFail_bind_eq]

theorem wpWith_applyReorgEndAbsITree_nil_links {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} (hback : ρ.getBack A.absId = some back) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgEndAbsITree A [] pairs k_shr ρ) Φ =
      wpWith MSpecs M Φ_panic (back [])
        (fun outVals => wpWith MSpecs M Φ_panic (k_shr (bindEndAbsPairs outVals pairs 0 ρ)) Φ) :=
  wpWithFail_applyReorgEndAbsITree_nil_links MSpecs M (.unwindOnly Φ_panic) A pairs k_shr ρ hback Φ

theorem wpWithFail_applyReorgEndAbsITree_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (A : RegionAbs) (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} {outVals : List DataVal} {ρ₂ : SemEnv E}
    (hback : ρ.getBack A.absId = some back) (hcall : back [] = ITree.ret outVals)
    (hlinks : applyProjLinksITree (A.outSlotData.zip outVals) links
      (bindEndAbsPairs outVals pairs 0 ρ) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyReorgEndAbsITree A links pairs k_shr ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k_shr ρ₂) Φ := by
  rw [applyReorgEndAbsITree_eq_ret A links pairs k_shr ρ hback hcall hlinks]

theorem wpWith_applyReorgEndAbsITree_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (A : RegionAbs) (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E)
    {back : BackClosure E} {outVals : List DataVal} {ρ₂ : SemEnv E}
    (hback : ρ.getBack A.absId = some back) (hcall : back [] = ITree.ret outVals)
    (hlinks : applyProjLinksITree (A.outSlotData.zip outVals) links
      (bindEndAbsPairs outVals pairs 0 ρ) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyReorgEndAbsITree A links pairs k_shr ρ) Φ =
      wpWith MSpecs M Φ_panic (k_shr ρ₂) Φ :=
  wpWithFail_applyReorgEndAbsITree_ret MSpecs M (.unwindOnly Φ_panic) A links pairs k_shr ρ hback hcall hlinks Φ

end IrisWP

end ReorgSemRules

section StmtAndFnSemRules

@[simp] theorem translatePlaceITree_setVar_anon {E : Effect} (Ω : State) (p : Place)
    (ρ : SemEnv E) (u : Unnamed) (dv_u : DataVal) :
    translatePlaceITree Ω p (ρ.setVar (.anon u) dv_u) = translatePlaceITree Ω p ρ := by
  induction p with
  | var _ _ =>
    have hne : ∀ x : Var, VarKey.prog x ≠ VarKey.anon u := fun _ h => by cases h
    simp [translatePlaceITree, SemEnv.getVar, SemEnv.setVar, hne]
  | deref _ ih => exact ih
  | proj p δ ih =>
    cases δ with
    | fst | snd => simp [translatePlaceITree, ih]
    | left =>
      dsimp only [translatePlaceITree]
      cases readPlace? Ω .imm (.proj p .left) with
      | none => simp [ih]
      | some v =>
        cases hs : v.stripLoans with
        | sym σ _ | symB σ _ => simp [hs, SemEnv.getVar, SemEnv.setVar]
        | _ => simp [hs, ih]
    | right =>
      dsimp only [translatePlaceITree]
      cases readPlace? Ω .imm (.proj p .right) with
      | none => simp [ih]
      | some v =>
        cases hs : v.stripLoans with
        | sym σ _ | symB σ _ => simp [hs, SemEnv.getVar, SemEnv.setVar]
        | _ => simp [hs, ih]

theorem translatePlaceUpdateITree_setVar_anon {E : Effect} (Ω : State) (p : Place)
    (ρ : SemEnv E) (u : Unnamed) (dv_u : DataVal)
    {rhs₁ rhs₂ : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hr : rhs₁ (ρ.setVar (.anon u) dv_u) = rhs₂ ρ) :
    translatePlaceUpdateITree Ω p rhs₁ (ρ.setVar (.anon u) dv_u) =
      translatePlaceUpdateITree Ω p rhs₂ ρ := by
  induction p generalizing rhs₁ rhs₂ with
  | var _ _ => exact hr
  | deref _ ih => exact ih hr
  | proj q δ ih =>
    cases δ with
    | fst | snd => apply ih; rw [hr, translatePlaceITree_setVar_anon]
    | left | right => apply ih; rw [hr]

@[simp] theorem translateOperandITree_setVar_anon {E : Effect} (Ω : State) (op : Operand)
    (ρ : SemEnv E) (u : Unnamed) (dv_u : DataVal) :
    translateOperandITree Ω op (ρ.setVar (.anon u) dv_u) = translateOperandITree Ω op ρ := by
  induction op with
  | move _ | copy _ => simp [translateOperandITree]
  | lit _ => rfl
  | left _ _ ih | right _ _ ih => simp [translateOperandITree, ih]
  | pair _ _ ih₀ ih₁ => simp [translateOperandITree, ih₀, ih₁]

@[simp] theorem translateRvalITree_setVar_anon {E : Effect} (Ω : State) (rv : Rval)
    (ρ : SemEnv E) (u : Unnamed) (dv_u : DataVal) :
    translateRvalITree Ω rv (ρ.setVar (.anon u) dv_u) = translateRvalITree Ω rv ρ := by
  cases rv <;> simp [translateRvalITree]

@[simp] theorem EvalArgsListITree_setVar_anon {E : Effect} (Ω : State) (args : List Operand)
    (ρ : SemEnv E) (u : Unnamed) (dv_u : DataVal) :
    EvalArgsListITree Ω args (ρ.setVar (.anon u) dv_u) = EvalArgsListITree Ω args ρ := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [EvalArgsListITree, ih]

theorem bindValSymsData_lookup?_ne_sym (v : Val) (dv : DataVal) (vars : DataEnv)
    {k : VarKey} (hk : ∀ σ, k ≠ .sym σ) :
    (bindValSymsData v dv vars).lookup? k = vars.lookup? k := by
  induction v generalizing dv vars with
  | sym σ' _ | symB σ' _ =>
    simp only [bindValSymsData, DataEnv.lookup?_set]
    simp [hk σ']
  | pair _ _ ih₀ ih₁ => cases dv <;> exact (ih₁ _ _).trans (ih₀ _ _)
  | left _ _ ih | right _ _ ih => cases dv <;> exact ih _ _
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih _ _
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

@[simp] theorem getVar_bindValSyms_prog {E : Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) (x : Var) :
    (SemEnv.bindValSyms v dv ρ).getVar (.prog x) = ρ.getVar (.prog x) :=
  bindValSymsData_lookup?_ne_sym v dv ρ.vars fun _ h => by cases h

@[simp] theorem getVar_bindValSyms_anon {E : Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) (u : Unnamed) :
    (SemEnv.bindValSyms v dv ρ).getVar (.anon u) = ρ.getVar (.anon u) :=
  bindValSymsData_lookup?_ne_sym v dv ρ.vars fun _ h => by cases h

theorem bindValSymsData_lookup?_sym_of_containsSym_false (v : Val) (dv : DataVal) (vars : DataEnv)
    {σ : SymId} (hnot : v.containsSym σ = Bool.false) :
    (bindValSymsData v dv vars).lookup? (.sym σ) = vars.lookup? (.sym σ) := by
  induction v generalizing dv vars with
  | sym σ' _ | symB σ' _ =>
    simp only [Val.containsSym, beq_eq_false_iff_ne] at hnot
    have hne : VarKey.sym σ ≠ VarKey.sym σ' := fun hc => hnot (by cases hc; rfl)
    simp [bindValSymsData, DataEnv.lookup?_set, hne]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot
    cases dv <;> exact (ih₁ (hnot := hnot.2) _ _).trans (ih₀ (hnot := hnot.1) _ _)
  | left _ _ ih | right _ _ ih =>
    simp only [Val.containsSym] at hnot
    cases dv <;> exact ih (hnot := hnot) _ _
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsSym] at hnot
    exact ih (hnot := hnot) _ _
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem getVar_bindValSyms_sym_of_containsSym_false {E : Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) {σ : SymId} (hnot : v.containsSym σ = Bool.false) :
    (SemEnv.bindValSyms v dv ρ).getVar (.sym σ) = ρ.getVar (.sym σ) :=
  bindValSymsData_lookup?_sym_of_containsSym_false v dv ρ.vars hnot

theorem evalPlacePrevData?_congr_prog {vars₁ vars₂ : DataEnv}
    (h : ∀ x : Var, vars₁.lookup? (.prog x) = vars₂.lookup? (.prog x)) (p : Place) :
    evalPlacePrevData? vars₁ p = evalPlacePrevData? vars₂ p := by
  induction p with
  | var x _ => exact h x
  | deref _ ih => exact ih
  | proj _ f ih => cases f <;> simp [evalPlacePrevData?, ih]

theorem updatePlaceData?_congr_prog {vars₁ vars₂ : DataEnv}
    (h : ∀ x : Var, vars₁.lookup? (.prog x) = vars₂.lookup? (.prog x))
    (p : Place) (dv_rhs : DataVal) :
    updatePlaceData? vars₁ p dv_rhs = updatePlaceData? vars₂ p dv_rhs := by
  induction p generalizing dv_rhs with
  | var _ _ => rfl
  | deref _ ih => exact ih dv_rhs
  | proj p f ih =>
    cases f with
    | fst | snd => simp [updatePlaceData?, evalPlacePrevData?_congr_prog h p, ih]
    | left | right => exact ih _

@[simp] theorem evalPlacePrevData?_setVar_anon {E : Effect} (ρ : SemEnv E) (u : Unnamed)
    (dv_u : DataVal) (p : Place) :
    evalPlacePrevData? (ρ.setVar (.anon u) dv_u).vars p = evalPlacePrevData? ρ.vars p :=
  evalPlacePrevData?_congr_prog (fun _ => by simp [SemEnv.setVar]) p

@[simp] theorem evalPlacePrevData?_bindValSyms {E : Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) (p : Place) :
    evalPlacePrevData? (SemEnv.bindValSyms v dv ρ).vars p = evalPlacePrevData? ρ.vars p :=
  evalPlacePrevData?_congr_prog (fun x => getVar_bindValSyms_prog v dv ρ x) p

@[simp] theorem updatePlaceData?_setVar_anon {E : Effect} (ρ : SemEnv E) (u : Unnamed)
    (dv_u : DataVal) (p : Place) (dv_rhs : DataVal) :
    updatePlaceData? (ρ.setVar (.anon u) dv_u).vars p dv_rhs =
      updatePlaceData? ρ.vars p dv_rhs :=
  updatePlaceData?_congr_prog (fun _ => by simp [SemEnv.setVar]) p dv_rhs

@[simp] theorem updatePlaceData?_bindValSyms {E : Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) (p : Place) (dv_rhs : DataVal) :
    updatePlaceData? (SemEnv.bindValSyms v dv ρ).vars p dv_rhs =
      updatePlaceData? ρ.vars p dv_rhs :=
  updatePlaceData?_congr_prog (fun x => getVar_bindValSyms_prog v dv ρ x) p dv_rhs

theorem bindValSymsData_lookup?_sym_congr (v : Val) (dv : DataVal) {vars₁ vars₂ : DataEnv}
    (h : ∀ σ : SymId, vars₁.lookup? (.sym σ) = vars₂.lookup? (.sym σ)) :
    ∀ σ : SymId, (bindValSymsData v dv vars₁).lookup? (.sym σ) = (bindValSymsData v dv vars₂).lookup? (.sym σ) := by
  induction v generalizing dv vars₁ vars₂ with
  | sym σ' _ | symB σ' _ =>
    intro σ
    simp only [bindValSymsData, DataEnv.lookup?_set]
    by_cases he : VarKey.sym σ = VarKey.sym σ' <;> simp [he, h σ]
  | pair _ _ ih₀ ih₁ => intro σ; cases dv <;> exact ih₁ _ (ih₀ _ h) σ
  | left _ _ ih | right _ _ ih => intro σ; cases dv <;> exact ih _ h σ
  | borrowMut _ _ ih | loanShr _ _ ih => intro σ; exact ih _ h σ
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro σ; exact h σ

theorem PlaceSumSymsAgree_congr (Ω : State) {vars₁ vars₂ : DataEnv}
    (hprog : ∀ x : Var, vars₁.lookup? (.prog x) = vars₂.lookup? (.prog x))
    (hsym : ∀ σ : SymId, vars₁.lookup? (.sym σ) = vars₂.lookup? (.sym σ)) (p : Place) :
    PlaceSumSymsAgree Ω vars₁ p ↔ PlaceSumSymsAgree Ω vars₂ p := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => exact ih
  | proj p f ih =>
    cases f with
    | fst | snd => exact ih
    | left | right =>
      simp only [PlaceSumSymsAgree, evalPlacePrevData?_congr_prog hprog, hsym]
      exact and_congr_right fun _ => ih

theorem PlaceSumSymsAgree_bindValSyms {E : Effect} {Ω : State} {ρ : SemEnv E} {p : Place}
    {v : Val} {dv : DataVal}
    (hdisj : ∀ w σ τ, (∃ q, readPlace? Ω .imm q = some w) →
      (w.stripLoans = .sym σ τ ∨ w.stripLoans = .symB σ τ) → v.containsSym σ = Bool.false) :
    PlaceSumSymsAgree Ω (SemEnv.bindValSyms v dv ρ).vars p ↔ PlaceSumSymsAgree Ω ρ.vars p := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => exact ih
  | proj p f ih =>
    cases f with
    | fst | snd => exact ih
    | left =>
      simp only [PlaceSumSymsAgree, evalPlacePrevData?_bindValSyms]
      refine and_congr (forall_congr' fun w => forall_congr' fun σ => forall_congr' fun τ =>
        forall_congr' fun hrd => forall_congr' fun hst => forall_congr' fun _ =>
        forall_congr' fun _ => ?_) ih
      rw [show (SemEnv.bindValSyms v dv ρ).vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) from
        getVar_bindValSyms_sym_of_containsSym_false v dv ρ (hdisj w σ τ ⟨_, hrd⟩ hst)]
    | right =>
      simp only [PlaceSumSymsAgree, evalPlacePrevData?_bindValSyms]
      refine and_congr (forall_congr' fun w => forall_congr' fun σ => forall_congr' fun τ =>
        forall_congr' fun hrd => forall_congr' fun hst => forall_congr' fun _ =>
        forall_congr' fun _ => ?_) ih
      rw [show (SemEnv.bindValSyms v dv ρ).vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) from
        getVar_bindValSyms_sym_of_containsSym_false v dv ρ (hdisj w σ τ ⟨_, hrd⟩ hst)]

theorem PlaceSumSymsAgree_setVar_anon {E : Effect} (Ω : State) (ρ : SemEnv E) (p : Place)
    (u : Unnamed) (dv_u : DataVal) :
    PlaceSumSymsAgree Ω (ρ.setVar (.anon u) dv_u).vars p ↔ PlaceSumSymsAgree Ω ρ.vars p :=
  PlaceSumSymsAgree_congr Ω (fun _ => by simp [SemEnv.setVar]) (fun _ => by simp [SemEnv.setVar]) p

theorem translatePlaceITree_congr_sym_prog {E : Effect} (Ω : State) (p : Place) {ρ₁ ρ₂ : SemEnv E}
    (hprog : ∀ x : Var, ρ₁.getVar (.prog x) = ρ₂.getVar (.prog x))
    (hsym : ∀ σ : SymId, ρ₁.getVar (.sym σ) = ρ₂.getVar (.sym σ)) :
    translatePlaceITree Ω p ρ₁ = translatePlaceITree Ω p ρ₂ := by
  induction p with
  | var _ _ => simp [translatePlaceITree, hprog]
  | deref _ ih => exact ih
  | proj p f ih =>
    cases f with
    | fst | snd => simp [translatePlaceITree, ih]
    | left =>
      dsimp only [translatePlaceITree]
      cases readPlace? Ω .imm (.proj p .left) with
      | none => simp [ih]
      | some v => cases hs : v.stripLoans <;> simp [hs, ih, hsym]
    | right =>
      dsimp only [translatePlaceITree]
      cases readPlace? Ω .imm (.proj p .right) with
      | none => simp [ih]
      | some v => cases hs : v.stripLoans <;> simp [hs, ih, hsym]

theorem translatePlaceUpdateITree_congr_sym_prog {E : Effect} (Ω : State) (p : Place)
    {ρ₁ ρ₂ : SemEnv E}
    (hprog : ∀ x : Var, ρ₁.getVar (.prog x) = ρ₂.getVar (.prog x))
    (hsym : ∀ σ : SymId, ρ₁.getVar (.sym σ) = ρ₂.getVar (.sym σ))
    {rhs₁ rhs₂ : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (hr : rhs₁ ρ₁ = rhs₂ ρ₂) :
    translatePlaceUpdateITree Ω p rhs₁ ρ₁ = translatePlaceUpdateITree Ω p rhs₂ ρ₂ := by
  induction p generalizing rhs₁ rhs₂ with
  | var _ _ => exact hr
  | deref _ ih => exact ih hr
  | proj q f ih =>
    cases f with
    | fst | snd =>
      apply ih; rw [hr, translatePlaceITree_congr_sym_prog Ω q hprog hsym]
    | left | right => apply ih; rw [hr]

def assignBindsSyms : Rval → Bool
  | .op _ | .unop _ _ | .binop _ _ _ => Bool.true
  | _ => Bool.false

def assignSymEnv {E : Effect} (rv : Rval) (v : Val) (dv_rv : DataVal) (ρ : SemEnv E) : SemEnv E :=
  if assignBindsSyms rv then SemEnv.bindValSyms v dv_rv ρ else ρ

@[simp] theorem getBack_assignSymEnv {E : Effect} (rv : Rval) (v : Val) (dv_rv : DataVal)
    (ρ : SemEnv E) (a : AbsId) :
    (assignSymEnv rv v dv_rv ρ).getBack a = ρ.getBack a := by
  by_cases hb : assignBindsSyms rv <;> simp [assignSymEnv, hb]

@[simp] theorem getVar_assignSymEnv_prog {E : Effect} (rv : Rval) (v : Val) (dv_rv : DataVal)
    (ρ : SemEnv E) (x : Var) :
    (assignSymEnv rv v dv_rv ρ).getVar (.prog x) = ρ.getVar (.prog x) := by
  by_cases hb : assignBindsSyms rv <;> simp [assignSymEnv, hb]

private theorem applyAssignITree_k_eval_eq {E : Effect} {R : Type} (Ω : State) (p : Place)
    (rv : Rval) (v : Val) (k : ContITree E R) (ρ_in ρ_ref : SemEnv E)
    {dv_rv dv_upd : DataVal}
    (hrv : translateRvalITree Ω rv ρ_in = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hprog : ∀ x : Var, ρ_in.getVar (.prog x) = ρ_ref.getVar (.prog x))
    (hsym : ∀ σ : SymId, ρ_in.getVar (.sym σ) = ρ_ref.getVar (.sym σ))
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ_ref) = ITree.ret dv_upd) :
    ITree.bind (translateRvalITree Ω rv ρ_in) (fun dv =>
      let k_upd : ContITree E R := fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω p (fun _ => .ret dv) ρ_sym) fun dv_u =>
          k (ρ_sym.setVar (.prog p.rootVar) dv_u)
      match rv with
      | .op _ | .unop _ _ | .binop _ _ _ => bindValSymsValITree v dv k_upd ρ_in
      | _ => k_upd ρ_in) =
      k ((assignSymEnv rv v dv_rv ρ_in).setVar (.prog p.rootVar) dv_upd) := by
  rw [hrv, ITree.bind_ret]
  have hprog' : ∀ x : Var,
      (assignSymEnv rv v dv_rv ρ_in).getVar (.prog x) =
        (assignSymEnv rv v dv_rv ρ_ref).getVar (.prog x) := fun x => by
    simp only [getVar_assignSymEnv_prog, hprog x]
  have hsym' : ∀ σ : SymId,
      (assignSymEnv rv v dv_rv ρ_in).getVar (.sym σ) =
        (assignSymEnv rv v dv_rv ρ_ref).getVar (.sym σ) := fun σ => by
    by_cases hb : assignBindsSyms rv
    · simp only [assignSymEnv, hb, ↓reduceIte, SemEnv.getVar, SemEnv.bindValSyms]
      exact bindValSymsData_lookup?_sym_congr v dv_rv (fun σ' => hsym σ') σ
    · simp only [assignSymEnv, hb, Bool.false_eq_true, ↓reduceIte, hsym σ]
  have hupd' :=
    (translatePlaceUpdateITree_congr_sym_prog Ω p hprog' hsym'
      (rhs₁ := fun _ => .ret dv_rv) (rhs₂ := fun _ => .ret dv_rv) rfl).trans hupd
  cases rv <;> simp only [assignBindsSyms, assignSymEnv, ↓reduceIte, Bool.false_eq_true] at hag hupd' ⊢
  · rw [bindValSymsValITree_eq_semEnv (hag trivial) _ ρ_in]; simp [hupd']
  · rw [bindValSymsValITree_eq_semEnv (hag trivial) _ ρ_in]; simp [hupd']
  · rw [bindValSymsValITree_eq_semEnv (hag trivial) _ ρ_in]; simp [hupd']
  · simp [hupd']
  · simp [hupd']
  · simp [hupd']
  · simp [hupd']

theorem applyAssignITree_eq_bot {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) (k : ContITree E R) (ρ : SemEnv E) {dv_rv dv_upd : DataVal}
    (hbot : v_p.isBot = Bool.true) (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ) = ITree.ret dv_upd) :
    applyAssignITree Ω p rv v v_p u k ρ =
      k ((assignSymEnv rv v dv_rv ρ).setVar (.prog p.rootVar) dv_upd) := by
  simp only [applyAssignITree, hbot, ↓reduceIte]
  exact applyAssignITree_k_eval_eq Ω p rv v k ρ ρ hrv hag (fun _ => rfl) (fun _ => rfl) hupd

theorem applyAssignITree_eq_nonBot {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) (k : ContITree E R) (ρ : SemEnv E)
    {dv_p dv_rv dv_upd : DataVal} (hbot : v_p.isBot = Bool.false)
    (hp : translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ) = ITree.ret dv_upd) :
    applyAssignITree Ω p rv v v_p u k ρ =
      k ((assignSymEnv rv v dv_rv (ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd) := by
  simp only [applyAssignITree, hbot, Bool.false_eq_true, ↓reduceIte, hp, ITree.bind_ret]
  exact applyAssignITree_k_eval_eq Ω p rv v k (ρ.setVar (.anon u) dv_p) ρ
    ((translateRvalITree_setVar_anon Ω rv ρ u dv_p).trans hrv) hag
    (fun _ => by simp [SemEnv.getVar, SemEnv.setVar])
    (fun _ => by simp [SemEnv.getVar, SemEnv.setVar]) hupd

theorem applyAssignITree_eq {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) (k : ContITree E R) (ρ : SemEnv E)
    (dv_p : DataVal) {dv_rv dv_upd : DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ) = ITree.ret dv_upd) :
    applyAssignITree Ω p rv v v_p u k ρ =
      k ((assignSymEnv rv v dv_rv
        (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd) := by
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact applyAssignITree_eq_nonBot Ω p rv v v_p u k ρ hbot (hp hbot) hrv hag hupd
  · simp only [↓reduceIte]
    exact applyAssignITree_eq_bot Ω p rv v v_p u k ρ hbot hrv hag hupd

theorem applyAssignITree_eq_of_hole {E : Effect} {R : Type} (Ω : State) (p : Place) (h : Hole)
    (rv : Rval) (v v_p : Val) (u : Unnamed) (k : ContITree E R) (ρ : SemEnv E)
    (dv_p : DataVal) {dv_rv dv_upd : DataVal} {id_root : Ident}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hres : ResolvePlace Ω .mut p h)
    (hupd : holeUpdateData? ρ.vars h dv_rv = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω (assignSymEnv rv v dv_rv ρ).vars p) :
    id_root = .var p.rootVar ∧
      applyAssignITree Ω p rv v v_p u k ρ =
        k ((assignSymEnv rv v dv_rv
          (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd) := by
  have hupd_eq : holeUpdateData? (assignSymEnv rv v dv_rv ρ).vars h dv_rv = some (id_root, dv_upd) := by
    rw [holeUpdateData?_eq_updatePlaceData? hres (by decide),
      updatePlaceData?_congr_prog (fun x => getVar_assignSymEnv_prog rv v dv_rv ρ x),
      ← holeUpdateData?_eq_updatePlaceData? hres (by decide)]
    exact hupd
  obtain ⟨hid, htr⟩ := translatePlaceUpdateITree_eq_ret (ρ := assignSymEnv rv v dv_rv ρ)
    (rhs := fun _ => .ret dv_rv) hres rfl hupd_eq hsym
  exact ⟨hid, applyAssignITree_eq Ω p rv v v_p u k ρ dv_p hp hrv hag htr⟩

@[simp] theorem getVar_bindDefaultCallBacks {E : Effect} (As : List RegionAbs) (ρ : SemEnv E)
    (key : VarKey) :
    (bindDefaultCallBacks As ρ).getVar key = ρ.getVar key := by
  induction As generalizing ρ with
  | nil => rfl
  | cons _ _ ih => dsimp only [bindDefaultCallBacks]; rw [ih]; rfl

theorem getVar_bindCallBacks {E : Effect} {As : List RegionAbs} {backs : List (BackClosure E)}
    {ρ ρ' : SemEnv E} (h : bindCallBacks As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction As generalizing backs ρ with
  | nil => cases backs <;> simp_all [bindCallBacks]
  | cons A _ ih =>
    cases backs with
    | nil => simp [bindCallBacks] at h
    | cons b bs =>
      simpa [SemEnv.getVar, SemEnv.setBack] using ih (ρ := ρ.setBack A.absId b) h

theorem getBack_bindDefaultCallBacks_of_not_mem {E : Effect} (As : List RegionAbs) (ρ : SemEnv E)
    {a : AbsId} (hnot : a ∉ As.map RegionAbs.absId) :
    (bindDefaultCallBacks As ρ).getBack a = ρ.getBack a := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [bindDefaultCallBacks]
    rw [ih _ hnot.2]
    simp [SemEnv.getBack, SemEnv.setBack, hnot.1]

@[simp] theorem getBack_bindDefaultCallBacks_of_nodup {E : Effect} (As : List RegionAbs)
    (ρ : SemEnv E) {k : Nat} {A : RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup) (hk : As[k]? = some A) :
    (bindDefaultCallBacks As ρ).getBack A.absId =
      some (fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)) := by
  induction As generalizing k ρ with
  | nil => simp at hk
  | cons A' _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      dsimp only [bindDefaultCallBacks]
      rw [getBack_bindDefaultCallBacks_of_not_mem _ _ hnodup.1]
      simp [SemEnv.getBack, SemEnv.setBack]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      exact ih _ hnodup.2 hk

theorem getBack_bindCallBacks_of_not_mem {E : Effect} {As : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E}
    (h : bindCallBacks As backs ρ = some ρ') {a : AbsId} (hnot : a ∉ As.map RegionAbs.absId) :
    ρ'.getBack a = ρ.getBack a := by
  induction As generalizing backs ρ with
  | nil => cases backs <;> simp_all [bindCallBacks]
  | cons A _ ih =>
    cases backs with
    | nil => simp [bindCallBacks] at h
    | cons b bs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      have ih' := ih (ρ := ρ.setBack A.absId b) h hnot.2
      simpa [SemEnv.getBack, SemEnv.setBack, hnot.1] using ih'

theorem getBack_bindCallBacks_of_nodup {E : Effect} {As : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E} {k : Nat} {A : RegionAbs}
    {b : BackClosure E} (h : bindCallBacks As backs ρ = some ρ')
    (hnodup : (As.map RegionAbs.absId).Nodup) (hA : As[k]? = some A) (hb : backs[k]? = some b) :
    ρ'.getBack A.absId = some b := by
  induction As generalizing backs ρ k with
  | nil => simp at hA
  | cons A' _ ih =>
    cases backs with
    | nil => simp [bindCallBacks] at h
    | cons b' bs =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [bindCallBacks] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hA hb
        subst hA; subst hb
        rw [getBack_bindCallBacks_of_not_mem h hnodup.1]
        simp [SemEnv.getBack, SemEnv.setBack]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hA hb
        exact ih h hnodup.2 hA hb

theorem bindCallBacks_exists_of_length_eq {E : Effect} (As : List RegionAbs)
    (backs : List (BackClosure E)) (ρ : SemEnv E) (hlen : As.length = backs.length) :
    ∃ ρ', bindCallBacks As backs ρ = some ρ' := by
  induction As generalizing backs ρ with
  | nil => cases backs with | nil => exact ⟨ρ, rfl⟩ | cons _ _ => simp at hlen
  | cons A _ ih =>
    cases backs with
    | nil => simp at hlen
    | cons b bs => exact ih bs (ρ.setBack A.absId b) (by simpa using hlen)

@[simp] theorem getVar_bindStaticCallBacks {E : Effect} (As : List RegionAbs) (ρ : SemEnv E)
    (key : VarKey) : (bindStaticCallBacks As ρ).getVar key = ρ.getVar key := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A _ ih =>
    dsimp only [bindStaticCallBacks]
    split
    · exact (ih _).trans (by simp [SemEnv.getVar, SemEnv.setBack])
    · exact ih _

theorem getBack_bindStaticCallBacks_of_not_mem {E : Effect} (As : List RegionAbs) (ρ : SemEnv E)
    {a : AbsId} (hnot : a ∉ (As.filter RegionAbs.isStatic).map RegionAbs.absId) :
    (bindStaticCallBacks As ρ).getBack a = ρ.getBack a := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A As ih =>
    dsimp only [bindStaticCallBacks]
    by_cases hs : A.isStatic = Bool.true
    · simp only [List.filter_cons_of_pos hs, List.map_cons, List.mem_cons, not_or] at hnot
      simp only [hs, ↓reduceIte]
      rw [ih _ hnot.2]
      simp [SemEnv.getBack, SemEnv.setBack, hnot.1]
    · have hsf : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs
      simp only [List.filter_cons_of_neg hs] at hnot
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      exact ih _ hnot

theorem getBack_bindStaticCallBacks_of_isStatic {E : Effect} (As : List RegionAbs) (ρ : SemEnv E)
    {A : RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    (hmem : A ∈ As) (hs : A.isStatic = Bool.true) :
    (bindStaticCallBacks As ρ).getBack A.absId = some (fun _ => .ret []) := by
  induction As generalizing ρ with
  | nil => simp at hmem
  | cons A' As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · dsimp only [bindStaticCallBacks]
      simp only [hs, ↓reduceIte]
      rw [getBack_bindStaticCallBacks_of_not_mem]
      · simp [SemEnv.getBack, SemEnv.setBack]
      · intro hm
        rcases List.mem_map.mp hm with ⟨B, hB, hBid⟩
        exact hnodup.1 (List.mem_map.mpr ⟨B, (List.mem_filter.mp hB).1, hBid⟩)
    · dsimp only [bindStaticCallBacks]
      split
      · exact ih _ hnodup.2 hmem'
      · exact ih _ hnodup.2 hmem'

@[simp] theorem bindCallBacksFor_eq_bindCallBacks {E : Effect} (fd : FunDecl)
    (As : List RegionAbs) (backs : List (BackClosure E)) (ρ : SemEnv E)
    (h : fd.nestedInnerRegions.isEmpty = true) :
    bindCallBacksFor fd As backs ρ =
      bindCallBacks (As.filter (!·.isStatic)) backs (bindStaticCallBacks As ρ) := by
  simp [bindCallBacksFor, h]

@[simp] theorem bindCallBacksFor_of_empty {E : Effect} (fd : FunDecl)
    (As : List RegionAbs) (backs : List (BackClosure E)) (ρ : SemEnv E)
    (h : fd.nestedInnerRegions = []) :
    bindCallBacksFor fd As backs ρ =
      bindCallBacks (As.filter (!·.isStatic)) backs (bindStaticCallBacks As ρ) := by
  simp [bindCallBacksFor, h]

theorem getVar_bindCallBacksNestedAux {E : Effect} {fd : FunDecl}
    {rs : List RegionVar} {As : List RegionAbs} {backs : List (BackClosure E)}
    {ρ ρ' : SemEnv E} (h : bindCallBacksNestedAux fd rs As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction rs generalizing As backs ρ with
  | nil =>
    cases As <;> cases backs <;> simp_all [bindCallBacksNestedAux]
  | cons r rs ih =>
    dsimp only [bindCallBacksNestedAux] at h
    split at h
    · cases As with
      | nil => cases h
      | cons A_pipe As0 =>
        cases As0 with
        | nil => cases backs <;> cases h
        | cons A_main As' =>
          cases backs with
          | nil => cases h
          | cons b_pipe bs0 =>
            cases bs0 with
            | nil => cases h
            | cons b_main bs' =>
              exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])
    · cases As with
      | nil => cases h
      | cons A As' =>
        cases backs with
        | nil => cases h
        | cons b bs' =>
          exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])

theorem getVar_bindCallBacksFor {E : Effect} {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E}
    (h : bindCallBacksFor fd As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  dsimp only [bindCallBacksFor] at h
  split at h
  · exact (getVar_bindCallBacks h key).trans (getVar_bindStaticCallBacks As ρ key)
  · exact (getVar_bindCallBacksNestedAux h key).trans (getVar_bindStaticCallBacks As ρ key)

@[simp] theorem bindCallPanicBacksFor_eq_bindCallBacks {E : Effect} (fd : FunDecl)
    (As_panic : List RegionAbs) (backs : List (BackClosure E)) (ρ : SemEnv E)
    (h : fd.nestedInnerRegions.isEmpty = true) :
    bindCallPanicBacksFor fd As_panic backs ρ = bindCallBacks As_panic backs ρ := by
  simp [bindCallPanicBacksFor, h]

@[simp] theorem bindCallPanicBacksFor_of_empty {E : Effect} (fd : FunDecl)
    (As_panic : List RegionAbs) (backs : List (BackClosure E)) (ρ : SemEnv E)
    (h : fd.nestedInnerRegions = []) :
    bindCallPanicBacksFor fd As_panic backs ρ = bindCallBacks As_panic backs ρ := by
  simp [bindCallPanicBacksFor, h]

theorem getVar_bindCallPanicBacksNestedAux {E : Effect} {fd : FunDecl}
    {rs : List RegionVar} {As : List RegionAbs} {backs : List (BackClosure E)}
    {ρ ρ' : SemEnv E} (h : bindCallPanicBacksNestedAux fd rs As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction rs generalizing As backs ρ with
  | nil => cases As <;> cases backs <;> simp_all [bindCallPanicBacksNestedAux]
  | cons r rs ih =>
    dsimp only [bindCallPanicBacksNestedAux] at h; split at h
    · rcases As with _ | ⟨A_pipe, _ | ⟨A_main, As'⟩⟩ <;>
        rcases backs with _ | ⟨b_pipe, _ | ⟨b_main, bs'⟩⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])
    · rcases As with _ | ⟨A, As'⟩ <;> rcases backs with _ | ⟨b, bs'⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])

theorem getVar_bindCallPanicBacksFor {E : Effect} {fd : FunDecl} {As_panic : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E}
    (h : bindCallPanicBacksFor fd As_panic backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  dsimp only [bindCallPanicBacksFor] at h; split at h
  · exact getVar_bindCallBacks h key
  · exact getVar_bindCallPanicBacksNestedAux h key

theorem getVar_bindCallBacksDagAux {E : Effect} {fd : FunDecl}
    {rs : List RegionVar} {As : List RegionAbs} {backs : List (BackClosure E)}
    {ρ ρ' : SemEnv E} (h : bindCallBacksDagAux fd rs As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction rs generalizing As backs ρ with
  | nil => cases As <;> cases backs <;> simp_all [bindCallBacksDagAux]
  | cons r rs ih =>
    dsimp only [bindCallBacksDagAux] at h; split at h
    · rcases As with _ | ⟨A_pipe, _ | ⟨A_main, As'⟩⟩ <;>
        rcases backs with _ | ⟨b_pipe, _ | ⟨b_main, bs'⟩⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])
    · rcases As with _ | ⟨A, As'⟩ <;> rcases backs with _ | ⟨b, bs'⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])

theorem getVar_bindCallBacksDagFor {E : Effect} {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E}
    (h : bindCallBacksDagFor fd As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key :=
  (getVar_bindCallBacksDagAux h key).trans (getVar_bindStaticCallBacks As ρ key)

theorem getVar_bindCallPanicBacksDagAux {E : Effect} {fd : FunDecl}
    {rs : List RegionVar} {As : List RegionAbs} {backs : List (BackClosure E)}
    {ρ ρ' : SemEnv E} (h : bindCallPanicBacksDagAux fd rs As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key := by
  induction rs generalizing As backs ρ with
  | nil => cases As <;> cases backs <;> simp_all [bindCallPanicBacksDagAux]
  | cons r rs ih =>
    dsimp only [bindCallPanicBacksDagAux] at h; split at h
    · rcases As with _ | ⟨A_pipe, _ | ⟨A_main, As'⟩⟩ <;>
        rcases backs with _ | ⟨b_pipe, _ | ⟨b_main, bs'⟩⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])
    · rcases As with _ | ⟨A, As'⟩ <;> rcases backs with _ | ⟨b, bs'⟩ <;> try cases h
      exact (ih h).trans (by simp [SemEnv.getVar, SemEnv.setBack])

theorem getVar_bindCallPanicBacksDagFor {E : Effect} {fd : FunDecl} {As_panic : List RegionAbs}
    {backs : List (BackClosure E)} {ρ ρ' : SemEnv E}
    (h : bindCallPanicBacksDagFor fd As_panic backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key :=
  getVar_bindCallPanicBacksDagAux h key

theorem applyCallSymbolicITree_eq_none {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ = ITree.ub := by
  dsimp only [applyCallSymbolicITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]

theorem applyCallSymbolicITree_eq {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun
        | .inl (dv_ret, backs) =>
          runCallOkBranch Ω dest fd As v_out dv_ret backs k ρ_anon
        | .inr _ => ITree.ub) := by
  dsimp only [applyCallSymbolicITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
    exact ITree.bind_later _ _
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]
    exact ITree.bind_later _ _

theorem applyCallSymbolicWithPanicITree_eq_none {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) (ρ : SemEnv E) {argDvs : List DataVal}
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ =
      ITree.ub := by
  simp [applyCallSymbolicWithPanicITree, hargs, hfn]

theorem applyCallSymbolicWithPanicITree_eq {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal)
    {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω₀ dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun
        | .inl (dv_ret, okBacks) =>
          runCallOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_anon
        | .inr panicBacks =>
          if fd.hasNonStaticMutSignature then
            match bindCallPanicBacksFor fd As_panic panicBacks ρ with
            | some ρ_p => k_unw ρ_p
            | none => ITree.ub
          else
            k_unw (bindDefaultCallBacks As_panic ρ)) := by
  dsimp only [applyCallSymbolicWithPanicITree]
  rw [hargs, ITree.bind_ret, hfn]
  dsimp only
  rw [ITree.bind_later]
  congr 1; congr 1; funext out
  cases out with
  | inl p =>
    rcases p with ⟨dv_ret, okBacks⟩
    cases hbot : v_p.isBot
    · simp [hp hbot]
    · simp
  | inr _ => rfl

theorem applyCallSymbolicDagITree_eq_none {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ = ITree.ub := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]

theorem applyCallSymbolicDagITree_eq {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun
        | .inl (dv_ret, backs) =>
          runCallDagOkBranch Ω dest fd As v_out dv_ret backs k ρ_anon
        | .inr _ => ITree.ub) := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
    exact ITree.bind_later _ _
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]
    exact ITree.bind_later _ _

theorem applyCallSymbolicDagWithPanicITree_eq_none {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) (ρ : SemEnv E) {argDvs : List DataVal}
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ =
      ITree.ub := by
  simp [applyCallSymbolicDagWithPanicITree, hargs, hfn]

theorem applyCallSymbolicDagWithPanicITree_eq {E : Effect} {R : Type}
    (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal)
    {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω₀ dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun
        | .inl (dv_ret, okBacks) =>
          runCallDagOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_anon
        | .inr panicBacks =>
          if fd.hasNonStaticMutSignature then
            match bindCallPanicBacksDagFor fd As_panic panicBacks ρ with
            | some ρ_p => k_unw ρ_p
            | none => ITree.ub
          else
            k_unw (bindDefaultCallBacks As_panic ρ)) := by
  dsimp only [applyCallSymbolicDagWithPanicITree]
  rw [hargs, ITree.bind_ret, hfn]
  dsimp only
  rw [ITree.bind_later]
  congr 1; congr 1; funext out
  cases out with
  | inl p =>
    rcases p with ⟨dv_ret, okBacks⟩
    cases hbot : v_p.isBot
    · simp [hp hbot]
    · simp
  | inr _ => rfl

theorem callRunContITree_eq {E : Effect} {R : Type} (Ω : State) (dest : Place)
    (As : List RegionAbs) (v_out : Val) (k : ContITree E R)
    (ρ ρ_backs : SemEnv E) {dv_ret dv_upd : DataVal}
    (hag : ValLiveAgreeData (v_out.expandShrLoans As) dv_ret dv_ret)
    (hprog : ∀ x : Var, ρ_backs.getVar (.prog x) = ρ.getVar (.prog x))
    (hsym : ∀ σ : SymId, ρ_backs.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hupd : translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret)
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ) = ITree.ret dv_upd) :
    bindValSymsValITree (v_out.expandShrLoans As) dv_ret
      (fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
          fun dv_u => k (ρ_sym.setVar (.prog dest.rootVar) dv_u))
      ρ_backs =
      k ((SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).setVar (.prog dest.rootVar) dv_upd) := by
  rw [bindValSymsValITree_eq_semEnv hag _ ρ_backs]
  have hprog' : ∀ x : Var,
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).getVar (.prog x) =
        (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ).getVar (.prog x) := fun x => by
    simp only [getVar_bindValSyms_prog, hprog x]
  have hsym' : ∀ σ : SymId,
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).getVar (.sym σ) =
        (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ).getVar (.sym σ) := fun σ => by
    simp only [SemEnv.getVar, SemEnv.bindValSyms]
    exact bindValSymsData_lookup?_sym_congr (v_out.expandShrLoans As) dv_ret hsym σ
  have hupd' :=
    (translatePlaceUpdateITree_congr_sym_prog Ω dest hprog' hsym'
      (rhs₁ := fun _ => .ret dv_ret) (rhs₂ := fun _ => .ret dv_ret) rfl).trans hupd
  rw [hupd', ITree.bind_ret]

theorem applyCallSymbolicITree_eq_ret {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    {dv_ret dv_upd : DataVal} {backs : List (BackClosure E)} {ρ_backs : SemEnv E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem)
    (hcall : fnSem argDvs = ITree.ret (.inl (dv_ret, backs)))
    (hag : ValLiveAgreeData (v_out.expandShrLoans As) dv_ret dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then
        bindCallBacksFor fd As backs (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p) = some ρ_backs
      else ρ_backs = bindDefaultCallBacks As (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p))
    (hupd : translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret)
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ) = ITree.ret dv_upd) :
    applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      ITree.later (k ((SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).setVar
        (.prog dest.rootVar) dv_upd)) := by
  rw [applyCallSymbolicITree_eq fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn]
  rw [hcall, ITree.bind_ret]
  dsimp only [runCallOkBranch]
  have hprog_anon : ∀ x : Var,
      (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p).getVar (.prog x) = ρ.getVar (.prog x) := by
    intro x; cases v_p.isBot <;> simp [SemEnv.getVar, SemEnv.setVar]
  have hsym_anon : ∀ σ : SymId,
      (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p).getVar (.sym σ) = ρ.getVar (.sym σ) := by
    intro σ; cases v_p.isBot <;> simp [SemEnv.getVar, SemEnv.setVar]
  cases hmut : fd.hasNonStaticMutSignature <;> simp only [hmut, ↓reduceIte, Bool.false_eq_true] at hbacks ⊢
  · subst hbacks
    exact congrArg ITree.later (callRunContITree_eq Ω dest As v_out k ρ _ hag
      (fun x => by simp [getVar_bindDefaultCallBacks, hprog_anon x])
      (fun σ => by simp [getVar_bindDefaultCallBacks, hsym_anon σ]) hupd)
  · rw [hbacks]
    exact congrArg ITree.later (callRunContITree_eq Ω dest As v_out k ρ ρ_backs hag
      (fun x => (getVar_bindCallBacksFor hbacks _).trans (hprog_anon x))
      (fun σ => (getVar_bindCallBacksFor hbacks _).trans (hsym_anon σ)) hupd)

theorem ifSymbolicCont_eq_true {E : Effect} {R : Type} (Ω : State) (op : Operand)
    (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool true))) :
    (ITree.bind (translateOperandITree Ω op ρ) fun
      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) = k₀ ρ := by
  simp [hop]

theorem ifSymbolicCont_eq_false {E : Effect} {R : Type} (Ω : State) (op : Operand)
    (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool false))) :
    (ITree.bind (translateOperandITree Ω op ρ) fun
      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) = k₁ ρ := by
  simp [hop]

theorem matchSymbolicCont_eq_inl {E : Effect} {R : Type} (Ω : State) (p : Place)
    (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E) {dv : DataVal}
    (hp : translatePlaceITree Ω p ρ = ITree.ret (.inl dv)) :
    (ITree.bind (translatePlaceITree Ω p ρ) fun
      | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
      | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
      | _ => ITree.ub) = k₀ (ρ.setVar (.sym σ₀) dv) := by
  simp [hp]

theorem matchSymbolicCont_eq_inr {E : Effect} {R : Type} (Ω : State) (p : Place)
    (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E) {dv : DataVal}
    (hp : translatePlaceITree Ω p ρ = ITree.ret (.inr dv)) :
    (ITree.bind (translatePlaceITree Ω p ρ) fun
      | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
      | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
      | _ => ITree.ub) = k₁ (ρ.setVar (.sym σ₁) dv) := by
  simp [hp]

theorem wrapBackExpandSumLeft_eq {E : Effect} (σ σ₀ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) (remVals : List DataVal) :
    wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A backA remVals =
      let A' := A.expandSymSumLeft σ σ₀ τ₀
      let remTable := A'.inSlotData.zip remVals
      let extraTable := A.projs.flatMap (expandSymSumLeftEntry σ σ₀ τ₀ τ₁ remTable)
      backA (A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable)) ++
        remVals.drop A'.inSlotData.length) := rfl

theorem wrapBackExpandSumRight_eq {E : Effect} (σ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (A : RegionAbs) (backA : BackClosure E) (remVals : List DataVal) :
    wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A backA remVals =
      let A' := A.expandSymSumRight σ σ₁ τ₁
      let remTable := A'.inSlotData.zip remVals
      let extraTable := A.projs.flatMap (expandSymSumRightEntry σ σ₁ τ₀ τ₁ remTable)
      backA (A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable)) ++
        remVals.drop A'.inSlotData.length) := rfl

theorem applyExpandSymSumITree_eq_inl {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inl dv₀))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₀) dv₀) = some ρ₂) :
    applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ = k₀ ρ₂ := by
  simp [applyExpandSymSumITree, hf, hfρ, hwrap]

theorem applyExpandSymSumITree_eq_inr {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inr dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₁) dv₁) = some ρ₂) :
    applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ = k₁ ρ₂ := by
  simp [applyExpandSymSumITree, hf, hfρ, hwrap]

def initParamsEnv {E : Effect} (params : List Var) (argVals : List DataVal) : SemEnv E :=
  (params.zip argVals).foldl (fun acc (x, dv) => acc.setVar (.prog x) dv) SemEnv.empty

def initSymsEnv {E : Effect} (paramVals : List Val) (argVals : List DataVal) (As : List RegionAbs)
    (ρ : SemEnv E) : SemEnv E :=
  (paramVals.zip argVals).foldl
    (fun acc (v_param, dv_param) => SemEnv.bindValSyms (v_param.expandShrLoans As) dv_param acc) ρ

def initAbsEnv {E : Effect} (absIds : List AbsId) (As : List RegionAbs) (ρ : SemEnv E) : SemEnv E :=
  absIds.foldl (fun acc absId =>
    let b : BackClosure E :=
      if (As.find? (·.absId == absId)).any RegionAbs.isStatic then
        fun _ => .ret []
      else
        fun vals => .ret vals
    acc.setBack absId b) ρ

def initSymEnv {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal) : SemEnv E :=
  initAbsEnv absIds As (initSymsEnv paramVals argVals As (initParamsEnv (fd.params.map Prod.fst) argVals))

@[simp] theorem getVar_initAbsEnv {E : Effect} (absIds : List AbsId) (As : List RegionAbs)
    (ρ : SemEnv E) (key : VarKey) :
    (initAbsEnv absIds As ρ).getVar key = ρ.getVar key := by
  induction absIds generalizing ρ with
  | nil => rfl
  | cons a bs ih =>
    dsimp only [initAbsEnv, List.foldl_cons]
    exact ih _

@[simp] theorem getBack_initAbsEnv_of_not_mem {E : Effect} (absIds : List AbsId) (As : List RegionAbs)
    (ρ : SemEnv E) {a : AbsId} (hnot : a ∉ absIds) :
    (initAbsEnv absIds As ρ).getBack a = ρ.getBack a := by
  induction absIds generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hnot
    change (initAbsEnv bs As _).getBack a = ρ.getBack a
    rw [ih _ hnot.2]
    simp [SemEnv.getBack, SemEnv.setBack, hnot.1]

@[simp] theorem getBack_initAbsEnv_of_mem {E : Effect} (absIds : List AbsId) (As : List RegionAbs)
    (ρ : SemEnv E) {a : AbsId} (hmem : a ∈ absIds) :
    (initAbsEnv absIds As ρ).getBack a =
      some (if (As.find? (·.absId == a)).any RegionAbs.isStatic then
        fun _ => .ret []
      else
        fun vals => .ret vals) := by
  induction absIds generalizing ρ with
  | nil => simp at hmem
  | cons b bs ih =>
    change (initAbsEnv bs As _).getBack a = _
    by_cases htail : a ∈ bs
    · exact ih _ htail
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [getBack_initAbsEnv_of_not_mem _ _ _ htail]; simp [SemEnv.getBack, SemEnv.setBack]
      · exact absurd hmem' htail

@[simp] theorem getVar_initSymsEnv_prog {E : Effect} (paramVals : List Val)
    (argVals : List DataVal) (As : List RegionAbs) (ρ : SemEnv E) (x : Var) :
    (initSymsEnv paramVals argVals As ρ).getVar (.prog x) = ρ.getVar (.prog x) := by
  dsimp only [initSymsEnv]
  generalize paramVals.zip argVals = pairs
  induction pairs generalizing ρ with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.foldl_cons]; rw [ih]; exact getVar_bindValSyms_prog _ _ _ _

@[simp] theorem getBack_initSymsEnv {E : Effect} (paramVals : List Val)
    (argVals : List DataVal) (As : List RegionAbs) (ρ : SemEnv E) (a : AbsId) :
    (initSymsEnv paramVals argVals As ρ).getBack a = ρ.getBack a := by
  dsimp only [initSymsEnv]
  generalize paramVals.zip argVals = pairs
  induction pairs generalizing ρ with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.foldl_cons]; rw [ih]; rfl

@[simp] theorem getBack_initParamsEnv {E : Effect} (params : List Var) (argVals : List DataVal)
    (a : AbsId) :
    (initParamsEnv (E := E) params argVals).getBack a = none := by
  dsimp only [initParamsEnv]
  generalize params.zip argVals = pairs
  have : ∀ (ρ : SemEnv E), (pairs.foldl (fun acc (x, dv) => acc.setVar (.prog x) dv) ρ).getBack a = ρ.getBack a := by
    induction pairs with
    | nil => intro _; rfl
    | cons _ _ ih => intro ρ; dsimp only [List.foldl_cons]; rw [ih]; rfl
  exact this SemEnv.empty

private theorem getVar_foldl_setVar_prog_of_not_mem {E : Effect} (pairs : List (Var × DataVal))
    (ρ : SemEnv E) {x : Var} (hnot : x ∉ pairs.map Prod.fst) :
    (pairs.foldl (fun acc (y, dv) => acc.setVar (.prog y) dv) ρ).getVar (.prog x) =
      ρ.getVar (.prog x) := by
  induction pairs generalizing ρ with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [List.foldl_cons]
    rw [ih _ hnot.2]; simp [SemEnv.getVar, SemEnv.setVar, hnot.1]

private theorem not_mem_map_fst_zip {α β : Type} {x : α} {xs : List α} (ys : List β)
    (h : x ∉ xs) : x ∉ (xs.zip ys).map Prod.fst := by
  induction xs generalizing ys with
  | nil => simp
  | cons _ _ ih =>
    cases ys with
    | nil => simp
    | cons _ _ =>
      simp only [List.mem_cons, not_or] at h
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons, not_or]
      exact ⟨h.1, ih _ h.2⟩

private theorem getVar_foldl_zip_setVar_prog {E : Effect} (params : List Var)
    (argVals : List DataVal) (ρ : SemEnv E) {k : Nat} {x : Var} {dv : DataVal}
    (hnodup : params.Nodup) (hp : params[k]? = some x) (ha : argVals[k]? = some dv) :
    ((params.zip argVals).foldl (fun acc (y, dv') => acc.setVar (.prog y) dv') ρ).getVar (.prog x) =
      some dv := by
  induction params generalizing argVals ρ k with
  | nil => simp at hp
  | cons x' xs ih =>
    cases argVals with
    | nil => simp at ha
    | cons dv' dvs =>
      simp only [List.nodup_cons] at hnodup
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha
        subst hp; subst ha
        dsimp only [List.zip_cons_cons, List.foldl_cons]
        rw [getVar_foldl_setVar_prog_of_not_mem _ _ (not_mem_map_fst_zip dvs hnodup.1)]
        simp [SemEnv.getVar, SemEnv.setVar]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hp ha
        dsimp only [List.zip_cons_cons, List.foldl_cons]
        exact ih dvs _ hnodup.2 hp ha

@[simp] theorem getVar_initSymEnv_prog {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    {k : Nat} {x : Var} {τ : Ty} {dv : DataVal}
    (hnodup : (fd.params.map Prod.fst).Nodup) (hp : fd.params[k]? = some (x, τ))
    (ha : argVals[k]? = some dv) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getVar (.prog x) = some dv := by
  dsimp only [initSymEnv]
  rw [getVar_initAbsEnv, getVar_initSymsEnv_prog]
  exact getVar_foldl_zip_setVar_prog _ argVals SemEnv.empty hnodup (by simp [hp]) ha

@[simp] theorem getVar_initSymEnv_anon {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal) (u : Unnamed) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getVar (.anon u) = none := by
  dsimp only [initSymEnv]
  rw [getVar_initAbsEnv]
  have hsyms : ∀ (pairs : List (Val × DataVal)) (ρ : SemEnv E),
      (pairs.foldl (fun acc (vp, dvp) =>
        SemEnv.bindValSyms (vp.expandShrLoans As) dvp acc) ρ).getVar (.anon u) =
        ρ.getVar (.anon u) := by
    intro pairs
    induction pairs with
    | nil => intro _; rfl
    | cons _ _ ih => intro ρ; dsimp only [List.foldl_cons]; rw [ih]; exact getVar_bindValSyms_anon _ _ _ _
  have hparams : ∀ (pairs : List (Var × DataVal)) (ρ : SemEnv E),
      (pairs.foldl (fun acc (y, dv') => acc.setVar (.prog y) dv') ρ).getVar (.anon u) =
        ρ.getVar (.anon u) := by
    intro pairs
    induction pairs with
    | nil => intro _; rfl
    | cons _ _ ih =>
      intro ρ; dsimp only [List.foldl_cons]; rw [ih]
      simp [SemEnv.getVar, SemEnv.setVar]
  dsimp only [initSymsEnv, initParamsEnv]
  rw [hsyms, hparams]; rfl

@[simp] theorem getBack_initSymEnv_of_mem {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    {a : AbsId} (hmem : a ∈ absIds) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getBack a =
      some (if (As.find? (·.absId == a)).any RegionAbs.isStatic then
        fun _ => .ret []
      else
        fun vals => .ret vals) :=
  getBack_initAbsEnv_of_mem absIds As _ hmem

theorem getBack_initSymEnv_of_mem_nonStatic {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    {a : AbsId} (hmem : a ∈ absIds)
    (hns : (As.find? (·.absId == a)).any RegionAbs.isStatic = Bool.false) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getBack a =
      some (fun vals => .ret vals) := by
  rw [getBack_initSymEnv_of_mem fd absIds paramVals As argVals hmem, hns]; rfl

theorem getBack_initSymEnv_of_mem_static {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    {a : AbsId} (hmem : a ∈ absIds)
    (hs : (As.find? (·.absId == a)).any RegionAbs.isStatic = Bool.true) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getBack a =
      some (fun _ => .ret []) := by
  rw [getBack_initSymEnv_of_mem fd absIds paramVals As argVals hmem, hs]; rfl

@[simp] theorem getBack_initSymEnv_of_not_mem {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    {a : AbsId} (hnot : a ∉ absIds) :
    (initSymEnv (E := E) fd absIds paramVals As argVals).getBack a = none := by
  dsimp only [initSymEnv]
  rw [getBack_initAbsEnv_of_not_mem _ _ _ hnot, getBack_initSymsEnv, getBack_initParamsEnv]

private theorem forall_mem_zip_of_forall₂ {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ p ∈ xs.zip ys, R p.1 p.2 := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons hr _ ih =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hr
    · exact ih p hp

private theorem foldr_bindValSymsValITree_eq {E : Effect} {R : Type} (As : List RegionAbs)
    (pairs : List (Val × DataVal)) (k : ContITree E R) (ρ : SemEnv E)
    (hag : ∀ p ∈ pairs, ValLiveAgreeData (p.1.expandShrLoans As) p.2 p.2) :
    (pairs.foldr (fun (v, dv) acc => bindValSymsValITree (v.expandShrLoans As) dv acc) k) ρ =
      k (pairs.foldl (fun acc (v, dv) => SemEnv.bindValSyms (v.expandShrLoans As) dv acc) ρ) := by
  induction pairs generalizing ρ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨v, dv⟩
    dsimp only [List.foldr_cons, List.foldl_cons]
    rw [bindValSymsValITree_eq_semEnv (hag (v, dv) List.mem_cons_self)]
    exact ih _ (fun p hp => hag p (List.mem_cons_of_mem _ hp))

theorem initSymWrapITree_eq {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs) (k_body : ContITree E (FnOutcome E))
    (argVals : List DataVal)
    (hag : List.Forall₂
      (fun v_param dv_param => ValLiveAgreeData (v_param.expandShrLoans As) dv_param dv_param)
      paramVals argVals) :
    initSymWrapITree fd absIds paramVals As k_body argVals =
      k_body (initSymEnv fd absIds paramVals As argVals) := by
  dsimp only [initSymWrapITree, initSymEnv, initAbsEnv, initSymsEnv, initParamsEnv]
  exact foldr_bindValSymsValITree_eq As (paramVals.zip argVals) _ _
    (forall_mem_zip_of_forall₂ hag)

@[simp] theorem lookupBacksITree_nil {E : Effect} (ρ : SemEnv E) :
    lookupBacksITree ρ [] = some [] := rfl

theorem lookupBacksITree_cons {E : Effect} (ρ : SemEnv E) (id : AbsId) (ids : List AbsId)
    {b : BackClosure E} {bs : List (BackClosure E)}
    (hb : ρ.getBack id = some b) (hbs : lookupBacksITree ρ ids = some bs) :
    lookupBacksITree ρ (id :: ids) = some (b :: bs) := by
  simp [lookupBacksITree, hb, hbs]

theorem lookupBacksITree_eq_some_of_forall₂ {E : Effect} (ρ : SemEnv E)
    {ids : List AbsId} {backs : List (BackClosure E)}
    (h : List.Forall₂ (fun id b => ρ.getBack id = some b) ids backs) :
    lookupBacksITree ρ ids = some backs := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => exact lookupBacksITree_cons ρ _ _ hhd ih

@[simp] theorem normalizeFinalBacks_nil {E : Effect} (fd : FunDecl) :
    normalizeFinalBacks (E := E) fd [] = [] := by
  cases fd.regions <;> simp [normalizeFinalBacks]

@[simp] theorem normalizeFinalBacksPanic_nil {E : Effect} (fd : FunDecl) :
    normalizeFinalBacksPanic (E := E) fd [] = [] := by
  cases fd.regions <;> simp [normalizeFinalBacksPanic]

theorem finalContITree_eq {E : Effect} (fd : FunDecl) (absIds : List AbsId) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ absIds = some backs else backs = []) :
    finalContITree fd absIds ρ = ITree.ret (.inl (dv_ret, normalizeFinalBacks fd backs)) := by
  dsimp only [finalContITree]
  cases hu : fd.retTy == .unit <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret ⊢
  · simp [hret]; cases hm : fd.hasNonStaticMutSignature <;> simp_all
  · subst hret; simp; cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem finalContPanicITree_eq {E : Effect} (fd : FunDecl) (absIds : List AbsId) (ρ : SemEnv E)
    {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ absIds = some backs else backs = []) :
    finalContPanicITree fd absIds ρ = ITree.ret (.inr (normalizeFinalBacksPanic fd backs)) := by
  dsimp only [finalContPanicITree]
  cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem finalContNestedITree_eq {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State)
    (ρ : SemEnv E) {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContNestedITree fd allAbsIds Ω₁ ρ =
      ITree.ret (.inl (dv_ret,
        if fd.hasNonStaticMutSignature then
          normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs)
        else [])) := by
  dsimp only [finalContNestedITree]
  cases hu : fd.retTy == .unit <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret ⊢
  · simp [hret]; cases hm : fd.hasNonStaticMutSignature <;> simp_all
  · subst hret; simp; cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem finalContNestedPanicITree_eq {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId)
    (Ω₁_p : State) (ρ : SemEnv E) {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContNestedPanicITree fd allAbsIds Ω₁_p ρ =
      ITree.ret (.inr
        (if fd.hasNonStaticMutSignature then
          normalizeFinalBacksNestedPanic fd (adaptFinalBacksNestedPanic fd Ω₁_p allAbsIds backs)
        else [])) := by
  dsimp only [finalContNestedPanicITree]
  cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem finalContDagITree_eq {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State)
    (ρ : SemEnv E) {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContDagITree fd allAbsIds Ω₁ ρ =
      ITree.ret (.inl (dv_ret,
        if fd.hasNonStaticMutSignature then
          normalizeFinalBacksDag fd (adaptFinalBacksDag fd Ω₁ allAbsIds backs)
        else [])) := by
  dsimp only [finalContDagITree]
  cases hu : fd.retTy == .unit <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret ⊢
  · simp [hret]; cases hm : fd.hasNonStaticMutSignature <;> simp_all
  · subst hret; simp; cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem finalContDagPanicITree_eq {E : Effect} (fd : FunDecl) (allAbsIds : List AbsId)
    (Ω₁_p : State) (ρ : SemEnv E) {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContDagPanicITree fd allAbsIds Ω₁_p ρ =
      ITree.ret (.inr
        (if fd.hasNonStaticMutSignature then
          normalizeFinalBacksDagPanic fd (adaptFinalBacksDagPanic fd Ω₁_p allAbsIds backs)
        else [])) := by
  dsimp only [finalContDagPanicITree]
  cases hm : fd.hasNonStaticMutSignature <;> simp_all

section IrisWP

open _root_.Iris

theorem wpWithFail_applyAssignITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {dv_rv dv_upd : DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ) = ITree.ret dv_upd)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyAssignITree Ω p rv v v_p u k ρ) Φ =
      wpWithFail MSpecs M Φ_fail
        (k ((assignSymEnv rv v dv_rv
          (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd))
        Φ := by
  rw [applyAssignITree_eq Ω p rv v v_p u k ρ dv_p hp hrv hag hupd]

theorem wpWith_applyAssignITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {dv_rv dv_upd : DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hupd : translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv)
      (assignSymEnv rv v dv_rv ρ) = ITree.ret dv_upd)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyAssignITree Ω p rv v v_p u k ρ) Φ =
      wpWith MSpecs M Φ_panic
        (k ((assignSymEnv rv v dv_rv
          (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd))
        Φ :=
  wpWithFail_applyAssignITree MSpecs M (.unwindOnly Φ_panic) Ω p rv v v_p u k ρ dv_p hp hrv hag hupd Φ

theorem wpWithFail_applyAssignITree_of_hole {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (p : Place) (h : Hole) (rv : Rval) (v v_p : Val) (u : Unnamed)
    (k : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal) {dv_rv dv_upd : DataVal}
    {id_root : Ident}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hres : ResolvePlace Ω .mut p h)
    (hupd : holeUpdateData? ρ.vars h dv_rv = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω (assignSymEnv rv v dv_rv ρ).vars p) (Φ : R → IProp GF) :
    id_root = .var p.rootVar ∧
      wpWithFail MSpecs M Φ_fail (applyAssignITree Ω p rv v v_p u k ρ) Φ =
        wpWithFail MSpecs M Φ_fail
          (k ((assignSymEnv rv v dv_rv
            (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd))
          Φ := by
  obtain ⟨hid, heq⟩ := applyAssignITree_eq_of_hole Ω p h rv v v_p u k ρ dv_p hp hrv hag hres hupd hsym
  exact ⟨hid, congrArg (fun t => wpWithFail MSpecs M Φ_fail t Φ) heq⟩

theorem wpWith_applyAssignITree_of_hole {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (p : Place) (h : Hole) (rv : Rval) (v v_p : Val) (u : Unnamed)
    (k : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal) {dv_rv dv_upd : DataVal}
    {id_root : Ident}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω p ρ = ITree.ret dv_p)
    (hrv : translateRvalITree Ω rv ρ = ITree.ret dv_rv)
    (hag : assignBindsSyms rv = Bool.true → ValLiveAgreeData v dv_rv dv_rv)
    (hres : ResolvePlace Ω .mut p h)
    (hupd : holeUpdateData? ρ.vars h dv_rv = some (id_root, dv_upd))
    (hsym : PlaceSumSymsAgree Ω (assignSymEnv rv v dv_rv ρ).vars p) (Φ : R → IProp GF) :
    id_root = .var p.rootVar ∧
      wpWith MSpecs M Φ_panic (applyAssignITree Ω p rv v v_p u k ρ) Φ =
        wpWith MSpecs M Φ_panic
          (k ((assignSymEnv rv v dv_rv
            (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p)).setVar (.prog p.rootVar) dv_upd))
          Φ :=
  wpWithFail_applyAssignITree_of_hole MSpecs M (.unwindOnly Φ_panic) Ω p h rv v v_p u k ρ dv_p hp hrv hag hres hupd hsym Φ

theorem wpWithFail_applyCallSymbolicITree_none {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicITree_eq_none fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWithFail_ub]

theorem wpWith_applyCallSymbolicITree_none {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> False) :=
  wpWithFail_applyCallSymbolicITree_none MSpecs M (.unwindOnly Φ_panic) fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn Φ

theorem wpWithFail_applyCallSymbolicITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail (fnSem argDvs) (fun
        | .inl (dv_ret, backs) =>
          wpWithFail MSpecs M Φ_fail (runCallOkBranch Ω dest fd As v_out dv_ret backs k ρ_anon) Φ
        | .inr _ => iprop(|={M}=> False))) := by
  rw [applyCallSymbolicITree_eq fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWithFail_later, wpWithFail_bind_eq]
  congr 1; congr 1; congr 1; funext out
  cases out with
  | inl p => rcases p with ⟨_, _⟩; rfl
  | inr _ => exact wpWithFail_ub Φ

theorem wpWith_applyCallSymbolicITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic (fnSem argDvs) (fun
        | .inl (dv_ret, backs) =>
          wpWith MSpecs M Φ_panic (runCallOkBranch Ω dest fd As v_out dv_ret backs k ρ_anon) Φ
        | .inr _ => iprop(|={M}=> False))) :=
  wpWithFail_applyCallSymbolicITree MSpecs M (.unwindOnly Φ_panic) fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn Φ

theorem wpWithFail_applyCallSymbolicWithPanicITree_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val)
    (u : Unnamed) (k_ok k_unw : ContITree E R) (ρ : SemEnv E) {argDvs : List DataVal}
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicWithPanicITree_eq_none fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ hargs hfn,
    wpWithFail_ub]

theorem wpWithFail_applyCallSymbolicWithPanicITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val)
    (u : Unnamed) (k_ok k_unw : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal)
    {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω₀ dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail (fnSem argDvs) (fun
        | .inl (dv_ret, okBacks) =>
          wpWithFail MSpecs M Φ_fail (runCallOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_anon) Φ
        | .inr panicBacks =>
          wpWithFail MSpecs M Φ_fail
            (if fd.hasNonStaticMutSignature then
              match bindCallPanicBacksFor fd As_panic panicBacks ρ with
              | some ρ_p => k_unw ρ_p
              | none => ITree.ub
            else
              k_unw (bindDefaultCallBacks As_panic ρ)) Φ)) := by
  rw [applyCallSymbolicWithPanicITree_eq fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ dv_p hp hargs hfn,
    wpWithFail_later, wpWithFail_bind_eq]
  congr 1; congr 1; congr 1; funext out
  cases out with
  | inl p => rcases p with ⟨_, _⟩; rfl
  | inr _ => rfl

theorem wpWithFail_applyCallSymbolicDagITree_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicDagITree_eq_none fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWithFail_ub]

theorem wpWithFail_applyCallSymbolicDagITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail (fnSem argDvs) (fun
        | .inl (dv_ret, backs) =>
          wpWithFail MSpecs M Φ_fail (runCallDagOkBranch Ω dest fd As v_out dv_ret backs k ρ_anon) Φ
        | .inr _ => iprop(|={M}=> False))) := by
  rw [applyCallSymbolicDagITree_eq fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWithFail_later, wpWithFail_bind_eq]
  congr 1; congr 1; congr 1; funext out
  cases out with
  | inl p => rcases p with ⟨_, _⟩; rfl
  | inr _ => exact wpWithFail_ub Φ

theorem wpWithFail_applyCallSymbolicDagWithPanicITree_none {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val)
    (u : Unnamed) (k_ok k_unw : ContITree E R) (ρ : SemEnv E) {argDvs : List DataVal}
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicDagWithPanicITree_eq_none fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ hargs hfn,
    wpWithFail_ub]

theorem wpWithFail_applyCallSymbolicDagWithPanicITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As_ok As_panic : List RegionAbs) (v_out v_p : Val)
    (u : Unnamed) (k_ok k_unw : ContITree E R) (ρ : SemEnv E) (dv_p : DataVal)
    {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω₀ dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω₀ args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail (fnSem argDvs) (fun
        | .inl (dv_ret, okBacks) =>
          wpWithFail MSpecs M Φ_fail (runCallDagOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_anon) Φ
        | .inr panicBacks =>
          wpWithFail MSpecs M Φ_fail
            (if fd.hasNonStaticMutSignature then
              match bindCallPanicBacksDagFor fd As_panic panicBacks ρ with
              | some ρ_p => k_unw ρ_p
              | none => ITree.ub
            else
              k_unw (bindDefaultCallBacks As_panic ρ)) Φ)) := by
  rw [applyCallSymbolicDagWithPanicITree_eq fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw ρ dv_p hp hargs hfn,
    wpWithFail_later, wpWithFail_bind_eq]
  congr 1; congr 1; congr 1; funext out
  cases out with
  | inl p => rcases p with ⟨_, _⟩; rfl
  | inr _ => rfl

theorem wpWithFail_applyCallSymbolicITree_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    {dv_ret dv_upd : DataVal} {backs : List (BackClosure E)} {ρ_backs : SemEnv E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (hcall : fnSem argDvs = ITree.ret (.inl (dv_ret, backs)))
    (hag : ValLiveAgreeData (v_out.expandShrLoans As) dv_ret dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then
        bindCallBacksFor fd As backs (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p) = some ρ_backs
      else ρ_backs = bindDefaultCallBacks As (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p))
    (hupd : translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret)
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ) = ITree.ret dv_upd)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWithFail MSpecs M Φ_fail
        (k ((SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).setVar
          (.prog dest.rootVar) dv_upd)) Φ) := by
  rw [applyCallSymbolicITree_eq_ret fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p
    hp hargs hfn hcall hag hbacks hupd, wpWithFail_later]

theorem wpWith_applyCallSymbolicITree_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    {dv_ret dv_upd : DataVal} {backs : List (BackClosure E)} {ρ_backs : SemEnv E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (hcall : fnSem argDvs = ITree.ret (.inl (dv_ret, backs)))
    (hag : ValLiveAgreeData (v_out.expandShrLoans As) dv_ret dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then
        bindCallBacksFor fd As backs (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p) = some ρ_backs
      else ρ_backs = bindDefaultCallBacks As (if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p))
    (hupd : translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret)
      (SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ) = ITree.ret dv_upd)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic
        (k ((SemEnv.bindValSyms (v_out.expandShrLoans As) dv_ret ρ_backs).setVar
          (.prog dest.rootVar) dv_upd)) Φ) :=
  wpWithFail_applyCallSymbolicITree_ret MSpecs M (.unwindOnly Φ_panic) fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn hcall hag hbacks hupd Φ

theorem wpWithFail_initSymWrapITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (k_body : ContITree E (FnOutcome E)) (argVals : List DataVal)
    (hag : List.Forall₂
      (fun v_param dv_param => ValLiveAgreeData (v_param.expandShrLoans As) dv_param dv_param)
      paramVals argVals)
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (initSymWrapITree fd absIds paramVals As k_body argVals) Φ =
      wpWithFail MSpecs M Φ_fail (k_body (initSymEnv fd absIds paramVals As argVals)) Φ := by
  rw [initSymWrapITree_eq fd absIds paramVals As k_body argVals hag]

theorem wpWith_initSymWrapITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (k_body : ContITree E (FnOutcome E)) (argVals : List DataVal)
    (hag : List.Forall₂
      (fun v_param dv_param => ValLiveAgreeData (v_param.expandShrLoans As) dv_param dv_param)
      paramVals argVals)
    (Φ : FnOutcome E → IProp GF) :
    wpWith MSpecs M Φ_panic (initSymWrapITree fd absIds paramVals As k_body argVals) Φ =
      wpWith MSpecs M Φ_panic (k_body (initSymEnv fd absIds paramVals As argVals)) Φ :=
  wpWithFail_initSymWrapITree MSpecs M (.unwindOnly Φ_panic) fd absIds paramVals As k_body argVals hag Φ

theorem wpWithFail_finalContITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (absIds : List AbsId) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ absIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContITree fd absIds ρ) Φ =
      iprop(|={M}=> Φ (.inl (dv_ret, normalizeFinalBacks fd backs))) := by
  rw [finalContITree_eq fd absIds ρ hret hbacks, wpWithFail_ret]

theorem wpWith_finalContITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fd : FunDecl) (absIds : List AbsId) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ absIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWith MSpecs M Φ_panic (finalContITree fd absIds ρ) Φ =
      iprop(|={M}=> Φ (.inl (dv_ret, normalizeFinalBacks fd backs))) :=
  wpWithFail_finalContITree MSpecs M (.unwindOnly Φ_panic) fd absIds ρ hret hbacks Φ

theorem wpWithFail_finalContPanicITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (absIds : List AbsId) (ρ : SemEnv E)
    {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ absIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContPanicITree fd absIds ρ) Φ =
      iprop(|={M}=> Φ (.inr (normalizeFinalBacksPanic fd backs))) := by
  rw [finalContPanicITree_eq fd absIds ρ hbacks, wpWithFail_ret]

theorem wpWithFail_finalContNestedITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContNestedITree fd allAbsIds Ω₁ ρ) Φ =
      iprop(|={M}=> Φ (.inl (dv_ret,
        if fd.hasNonStaticMutSignature then
          normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs)
        else []))) := by
  rw [finalContNestedITree_eq fd allAbsIds Ω₁ ρ hret hbacks, wpWithFail_ret]

theorem wpWithFail_finalContNestedPanicITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁_p : State) (ρ : SemEnv E)
    {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContNestedPanicITree fd allAbsIds Ω₁_p ρ) Φ =
      iprop(|={M}=> Φ (.inr
        (if fd.hasNonStaticMutSignature then
          normalizeFinalBacksNestedPanic fd (adaptFinalBacksNestedPanic fd Ω₁_p allAbsIds backs)
        else []))) := by
  rw [finalContNestedPanicITree_eq fd allAbsIds Ω₁_p ρ hbacks, wpWithFail_ret]

theorem wpWithFail_finalContDagITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContDagITree fd allAbsIds Ω₁ ρ) Φ =
      iprop(|={M}=> Φ (.inl (dv_ret,
        if fd.hasNonStaticMutSignature then
          normalizeFinalBacksDag fd (adaptFinalBacksDag fd Ω₁ allAbsIds backs)
        else []))) := by
  rw [finalContDagITree_eq fd allAbsIds Ω₁ ρ hret hbacks, wpWithFail_ret]

theorem wpWithFail_finalContDagPanicITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁_p : State) (ρ : SemEnv E)
    {backs : List (BackClosure E)}
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnOutcome E → IProp GF) :
    wpWithFail MSpecs M Φ_fail (finalContDagPanicITree fd allAbsIds Ω₁_p ρ) Φ =
      iprop(|={M}=> Φ (.inr
        (if fd.hasNonStaticMutSignature then
          normalizeFinalBacksDagPanic fd (adaptFinalBacksDagPanic fd Ω₁_p allAbsIds backs)
        else []))) := by
  rw [finalContDagPanicITree_eq fd allAbsIds Ω₁_p ρ hbacks, wpWithFail_ret]

theorem wpWithFail_ifSymbolicCont_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (op : Operand) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool true))) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) Φ =
      wpWithFail MSpecs M Φ_fail (k₀ ρ) Φ := by
  rw [ifSymbolicCont_eq_true Ω op k₀ k₁ ρ hop]

theorem wpWith_ifSymbolicCont_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (op : Operand) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool true))) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) Φ =
      wpWith MSpecs M Φ_panic (k₀ ρ) Φ :=
  wpWithFail_ifSymbolicCont_true MSpecs M (.unwindOnly Φ_panic) Ω op k₀ k₁ ρ hop Φ

theorem wpWithFail_ifSymbolicCont_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (op : Operand) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool false))) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) Φ =
      wpWithFail MSpecs M Φ_fail (k₁ ρ) Φ := by
  rw [ifSymbolicCont_eq_false Ω op k₀ k₁ ρ hop]

theorem wpWith_ifSymbolicCont_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (op : Operand) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    (hop : translateOperandITree Ω op ρ = ITree.ret (.lit (.bool false))) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) Φ =
      wpWith MSpecs M Φ_panic (k₁ ρ) Φ :=
  wpWithFail_ifSymbolicCont_false MSpecs M (.unwindOnly Φ_panic) Ω op k₀ k₁ ρ hop Φ

theorem wpWithFail_matchSymbolicCont_inl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.inl dv)) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
          | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
          | _ => ITree.ub) Φ =
      wpWithFail MSpecs M Φ_fail (k₀ (ρ.setVar (.sym σ₀) dv)) Φ := by
  rw [matchSymbolicCont_eq_inl Ω p σ₀ σ₁ k₀ k₁ ρ hp]

theorem wpWith_matchSymbolicCont_inl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.inl dv)) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
          | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
          | _ => ITree.ub) Φ =
      wpWith MSpecs M Φ_panic (k₀ (ρ.setVar (.sym σ₀) dv)) Φ :=
  wpWithFail_matchSymbolicCont_inl MSpecs M (.unwindOnly Φ_panic) Ω p σ₀ σ₁ k₀ k₁ ρ hp Φ

theorem wpWithFail_matchSymbolicCont_inr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.inr dv)) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
        (ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
          | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
          | _ => ITree.ub) Φ =
      wpWithFail MSpecs M Φ_fail (k₁ (ρ.setVar (.sym σ₁) dv)) Φ := by
  rw [matchSymbolicCont_eq_inr Ω p σ₀ σ₁ k₀ k₁ ρ hp]

theorem wpWith_matchSymbolicCont_inr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (p : Place) (σ₀ σ₁ : SymId) (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {dv : DataVal} (hp : translatePlaceITree Ω p ρ = ITree.ret (.inr dv)) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
          | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
          | _ => ITree.ub) Φ =
      wpWith MSpecs M Φ_panic (k₁ (ρ.setVar (.sym σ₁) dv)) Φ :=
  wpWithFail_matchSymbolicCont_inr MSpecs M (.unwindOnly Φ_panic) Ω p σ₀ σ₁ k₀ k₁ ρ hp Φ

theorem wpWithFail_applyExpandSymSumITree_inl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R)
    (ρ : SemEnv E) {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inl dv₀))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₀) dv₀) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k₀ ρ₂) Φ := by
  rw [applyExpandSymSumITree_eq_inl Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf hfρ hwrap]

theorem wpWith_applyExpandSymSumITree_inl {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R)
    (ρ : SemEnv E) {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₀ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inl dv₀))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₀) dv₀) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Φ =
      wpWith MSpecs M Φ_panic (k₀ ρ₂) Φ :=
  wpWithFail_applyExpandSymSumITree_inl MSpecs M (.unwindOnly Φ_panic) Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf hfρ hwrap Φ

theorem wpWithFail_applyExpandSymSumITree_inr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R)
    (ρ : SemEnv E) {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inr dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₁) dv₁) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Φ =
      wpWithFail MSpecs M Φ_fail (k₁ ρ₂) Φ := by
  rw [applyExpandSymSumITree_eq_inr Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf hfρ hwrap]

theorem wpWith_applyExpandSymSumITree_inr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R)
    (ρ : SemEnv E) {f_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} {dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = ITree.ret (.inr dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₁) dv₁) = some ρ₂)
    (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Φ =
      wpWith MSpecs M Φ_panic (k₁ ρ₂) Φ :=
  wpWithFail_applyExpandSymSumITree_inr MSpecs M (.unwindOnly Φ_panic) Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf hfρ hwrap Φ

theorem wpWithFail_buildLoopITree_unfold {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) (ρ : SemEnv E) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (buildLoopITree e_body K_exit ρ) Φ =
      wpWithFail MSpecs M Φ_fail (e_body ρ) (fun
        | .inl ρ' => iprop(▷ wpWithFail MSpecs M Φ_fail (buildLoopITree e_body K_exit ρ') Φ)
        | .inr (j, ρ_exit) =>
          match K_exit[j]? with
          | some k_j => wpWithFail MSpecs M Φ_fail (k_j ρ_exit) Φ
          | none => iprop(|={M}=> False)) := by
  dsimp only [buildLoopITree]
  rw [wpWithFail_bind_eq, wpWithFail_loop_unfold]
  congr 1; funext x
  cases x with
  | inl ρ' => dsimp only [buildLoopITree]; rw [wpWithFail_bind_eq]
  | inr p =>
    rcases p with ⟨j, ρ_exit⟩
    cases hkj : K_exit[j]? <;> simp [hkj]

theorem wpWith_buildLoopITree_unfold {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) (ρ : SemEnv E) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (buildLoopITree e_body K_exit ρ) Φ =
      wpWith MSpecs M Φ_panic (e_body ρ) (fun
        | .inl ρ' => iprop(▷ wpWith MSpecs M Φ_panic (buildLoopITree e_body K_exit ρ') Φ)
        | .inr (j, ρ_exit) =>
          match K_exit[j]? with
          | some k_j => wpWith MSpecs M Φ_panic (k_j ρ_exit) Φ
          | none => iprop(|={M}=> False)) :=
  wpWithFail_buildLoopITree_unfold MSpecs M (.unwindOnly Φ_panic) e_body K_exit ρ Φ

theorem wpWithFail_buildLoopITree_invariant {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (I : SemEnv E → IProp GF) (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) (ρ₀ : SemEnv E) (Φ : R → IProp GF) :
    ⊢ □ (∀ ρ, I ρ -∗ wpWithFail MSpecs M Φ_fail (e_body ρ) (fun
          | .inl ρ' => iprop(▷ I ρ')
          | .inr (j, ρ_exit) =>
            match K_exit[j]? with
            | some k_j => wpWithFail MSpecs M Φ_fail (k_j ρ_exit) Φ
            | none => iprop(|={M}=> False))) -∗
      I ρ₀ -∗ wpWithFail MSpecs M Φ_fail (buildLoopITree e_body K_exit ρ₀) Φ := by
  iintro #Hbody HI
  dsimp only [buildLoopITree]
  rw [wpWithFail_bind_eq]
  iapply (wpWithFail_loop_invariant (MSpecs := MSpecs) (M := M) (Φ_fail := Φ_fail) I e_body ρ₀)
    $$ [] HI
  iintro !> %ρ Hρ
  ihave Hb := Hbody $$ %ρ Hρ
  iapply (wpWithFail_wand (MSpecs := MSpecs) (M := M)) $$ [] Hb
  iintro %x Hx
  cases x with
  | inl ρ' => iexact Hx
  | inr p =>
    rcases p with ⟨j, ρ_exit⟩
    cases hkj : K_exit[j]? with
    | some k_j => irevert Hx; simp only [hkj]; iintro Hx; iexact Hx
    | none => irevert Hx; simp only [hkj, wpWithFail_ub]; iintro Hx; iexact Hx

theorem wpWith_buildLoopITree_invariant {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (I : SemEnv E → IProp GF) (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) (ρ₀ : SemEnv E) (Φ : R → IProp GF) :
    ⊢ □ (∀ ρ, I ρ -∗ wpWith MSpecs M Φ_panic (e_body ρ) (fun
          | .inl ρ' => iprop(▷ I ρ')
          | .inr (j, ρ_exit) =>
            match K_exit[j]? with
            | some k_j => wpWith MSpecs M Φ_panic (k_j ρ_exit) Φ
            | none => iprop(|={M}=> False))) -∗
      I ρ₀ -∗ wpWith MSpecs M Φ_panic (buildLoopITree e_body K_exit ρ₀) Φ :=
  wpWithFail_buildLoopITree_invariant MSpecs M (.unwindOnly Φ_panic) I e_body K_exit ρ₀ Φ

theorem buildLoopITree_hom {E : Effect} {R : Type} {A₁ B₁ : Type}
    (g : A₁ → SemEnv E) (h : B₁ → Nat × SemEnv E)
    (body₁ : A₁ → ITree (BaseE ⊕ₑ E) (A₁ ⊕ B₁))
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = e_body (g a))
    (a₀ : A₁) :
    buildLoopITree e_body K_exit (g a₀) =
      ITree.bind (ITree.loop body₁ a₀) fun b =>
        let (j, ρ_exit) := h b
        match K_exit[j]? with | some k_j => k_j ρ_exit | none => ITree.ub := by
  dsimp only [buildLoopITree]
  rw [← loop_hom_bind g h body₁ e_body hstep a₀, ITree.bind_assoc]
  congr 1; funext b; rw [ITree.bind_ret]; rcases h b with ⟨_, _⟩; rfl

theorem wpWithFail_buildLoopITree_hom {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} {A₁ B₁ : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_fail : FailPost GF) (g : A₁ → SemEnv E) (h : B₁ → Nat × SemEnv E)
    (body₁ : A₁ → ITree (BaseE ⊕ₑ E) (A₁ ⊕ B₁))
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = e_body (g a))
    (a₀ : A₁) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail (buildLoopITree e_body K_exit (g a₀)) Φ =
      wpWithFail MSpecs M Φ_fail (ITree.loop body₁ a₀) (fun b =>
        let (j, ρ_exit) := h b
        match K_exit[j]? with
        | some k_j => wpWithFail MSpecs M Φ_fail (k_j ρ_exit) Φ
        | none => iprop(|={M}=> False)) := by
  rw [buildLoopITree_hom g h body₁ e_body K_exit hstep a₀, wpWithFail_bind_eq]
  congr 1; funext b; dsimp only
  rcases h b with ⟨j, ρ_exit⟩
  cases K_exit[j]? <;> simp

theorem wpWith_buildLoopITree_hom {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} {A₁ B₁ : Type} (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_panic : IProp GF) (g : A₁ → SemEnv E) (h : B₁ → Nat × SemEnv E)
    (body₁ : A₁ → ITree (BaseE ⊕ₑ E) (A₁ ⊕ B₁))
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = e_body (g a))
    (a₀ : A₁) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (buildLoopITree e_body K_exit (g a₀)) Φ =
      wpWith MSpecs M Φ_panic (ITree.loop body₁ a₀) (fun b =>
        let (j, ρ_exit) := h b
        match K_exit[j]? with
        | some k_j => wpWith MSpecs M Φ_panic (k_j ρ_exit) Φ
        | none => iprop(|={M}=> False)) :=
  wpWithFail_buildLoopITree_hom MSpecs M (.unwindOnly Φ_panic) g h body₁ e_body K_exit hstep a₀ Φ

end IrisWP

end StmtAndFnSemRules

end LeanDev.LLBCSharp.IrisWP