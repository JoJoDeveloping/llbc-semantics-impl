/-
  Equivalence between the base LLBC# semantics (`LeanDev.LLBCSharp.Basic.Semantics`)
  and the HLLC-instrumented semantics (`LeanDev.LLBCSharp.HLLC.Basic.Semantics`).
-/
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-! ## 0. Type-Compatibility Bridge Lemmas (`eraseTySharp` ↔ `Ty.stripRefs`) -/

theorem Ty.hasBorrows_stripRefs (τ : Ty) : τ.stripRefs.hasBorrows = Bool.false := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ iha ihb | sum _ _ iha ihb => simp [Ty.stripRefs, Ty.hasBorrows, iha, ihb]
  | ref _ _ ih | refMut _ _ ih => simpa [Ty.stripRefs] using ih

theorem eraseTySharp_stripRefs (τ : Ty) : eraseTySharp τ.stripRefs = eraseTySharp τ := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ iha ihb | sum _ _ iha ihb => simp [Ty.stripRefs, eraseTySharp, iha, ihb]
  | ref _ _ ih | refMut _ _ ih => simpa [Ty.stripRefs, eraseTySharp] using ih

theorem eraseTySharp_inj_of_hasBorrows_false {τ₁ τ₂ : Ty}
    (h₁ : τ₁.hasBorrows = Bool.false) (h₂ : τ₂.hasBorrows = Bool.false)
    (heq : eraseTySharp τ₁ = eraseTySharp τ₂) : τ₁ = τ₂ := by
  induction τ₁ generalizing τ₂ with
  | bool =>
    cases τ₂ <;> simp [Ty.hasBorrows, eraseTySharp] at h₂ heq ⊢
  | int =>
    cases τ₂ <;> simp [Ty.hasBorrows, eraseTySharp] at h₂ heq ⊢
  | unit =>
    cases τ₂ <;> simp [Ty.hasBorrows, eraseTySharp] at h₂ heq ⊢
  | pair a₁ b₁ iha ihb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h₁
    cases τ₂ with
    | pair a₂ b₂ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h₂
      simp only [eraseTySharp, HLLC.Ty.pair.injEq] at heq
      rw [iha h₁.1 h₂.1 heq.1, ihb h₁.2 h₂.2 heq.2]
    | _ => simp [Ty.hasBorrows, eraseTySharp] at h₂ heq
  | sum a₁ b₁ iha ihb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h₁
    cases τ₂ with
    | sum a₂ b₂ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h₂
      simp only [eraseTySharp, HLLC.Ty.sum.injEq] at heq
      rw [iha h₁.1 h₂.1 heq.1, ihb h₁.2 h₂.2 heq.2]
    | _ => simp [Ty.hasBorrows, eraseTySharp] at h₂ heq
  | ref _ _ _ | refMut _ _ _ =>
    simp [Ty.hasBorrows] at h₁

theorem eraseTySharp_eq_iff_stripRefs_eq {τ₁ τ₂ : Ty} :
    eraseTySharp τ₁ = eraseTySharp τ₂ ↔ τ₁.stripRefs = τ₂.stripRefs := by
  constructor
  · intro heq
    apply eraseTySharp_inj_of_hasBorrows_false τ₁.hasBorrows_stripRefs τ₂.hasBorrows_stripRefs
    rw [eraseTySharp_stripRefs, eraseTySharp_stripRefs, heq]
  · intro heq
    rw [← eraseTySharp_stripRefs τ₁, ← eraseTySharp_stripRefs τ₂, heq]

theorem eraseTySharp_eq_int_iff_stripRefs_eq_int {τ : Ty} :
    eraseTySharp τ = .int ↔ τ.stripRefs = .int :=
  eraseTySharp_eq_iff_stripRefs_eq (τ₁ := τ) (τ₂ := .int)

/-! ## 1. Equivalence for Refinement Building Blocks (`ToAbs`, `MergeAbs`) -/

theorem ToAbs.exists_hllc {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (e_u k_in : HLLC.Expr) (idx : Nat) :
    ∃ k_out, ToAbsHLLC e_u v As k_in idx k_out := by
  induction h generalizing e_u k_in idx with
  | empty hplain => exact ⟨k_in, .empty hplain⟩
  | plain absId regions hplain => exact ⟨_, .plain absId regions hplain⟩
  | sumLeft _ ih =>
    obtain ⟨k_out, ih'⟩ := ih (.var (tmpVar idx)) k_in (idx + 2)
    exact ⟨_, .sumLeft ih'⟩
  | sumRight _ ih =>
    obtain ⟨k_out, ih'⟩ := ih (.var (tmpVar idx)) k_in (idx + 2)
    exact ⟨_, .sumRight ih'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨k_mid, ihr'⟩ := ihr (.var (tmpVar (idx + 1))) k_in (idx + 2)
    obtain ⟨k_out, ihl'⟩ := ihl (.var (tmpVar idx)) k_mid (idx + 2)
    exact ⟨_, .pair ihl' ihr' hdisj⟩
  | sharedBorrow absId regions ℓ τ => exact ⟨_, .sharedBorrow absId regions ℓ τ⟩
  | sharedLoan absId regions ℓ v => exact ⟨_, .sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => exact ⟨_, .mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor hinner hfresh hsize hty _ =>
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hfresh hsize hty⟩

theorem toAbs_iff_exists_toAbsHLLC {v : Val} {As : List RegionAbs} :
    ToAbs v As ↔ ∀ e_u k_in idx, ∃ k_out, ToAbsHLLC e_u v As k_in idx k_out :=
  ⟨fun h e_u k_in idx => h.exists_hllc e_u k_in idx,
   fun h => let ⟨_, h'⟩ := h (.val (.lit .unit)) (.val (.lit .unit)) 0; h'.toToAbs⟩

theorem ToAbs.exists_env {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (e_u : HLLC.Expr) (ρ_in : HLLCEnv) (idx : Nat) :
    ∃ ρ_out, ToAbsEnv e_u v As ρ_in idx ρ_out := by
  induction h generalizing e_u ρ_in idx with
  | empty hplain => exact ⟨ρ_in, .empty hplain⟩
  | plain absId regions hplain => exact ⟨_, .plain absId regions hplain⟩
  | sumLeft _ ih =>
    obtain ⟨ρ_out, ih'⟩ := ih (projectSumLeftExpr e_u idx) ρ_in (idx + 2)
    exact ⟨ρ_out, .sumLeft ih'⟩
  | sumRight _ ih =>
    obtain ⟨ρ_out, ih'⟩ := ih (projectSumRightExpr e_u idx) ρ_in (idx + 2)
    exact ⟨ρ_out, .sumRight ih'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_mid, ihl'⟩ := ihl (projectFstExpr e_u) ρ_in (idx + 2)
    obtain ⟨ρ_out, ihr'⟩ := ihr (projectSndExpr e_u) ρ_mid (idx + 2)
    exact ⟨ρ_out, .pair ihl' ihr' hdisj⟩
  | sharedBorrow absId regions ℓ τ => exact ⟨_, .sharedBorrow absId regions ℓ τ⟩
  | sharedLoan absId regions ℓ v => exact ⟨_, .sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => exact ⟨_, .mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor hinner hfresh hsize hty _ =>
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hfresh hsize hty⟩

theorem toAbs_iff_exists_toAbsEnv {v : Val} {As : List RegionAbs} :
    ToAbs v As ↔ ∀ e_u ρ_in idx, ∃ ρ_out, ToAbsEnv e_u v As ρ_in idx ρ_out :=
  ⟨fun h e_u ρ_in idx => h.exists_env e_u ρ_in idx,
   fun h => let ⟨_, h'⟩ := h (.val (.lit .unit)) HLLCEnv.empty 0; h'.toToAbs⟩

theorem MergeAbs.exists_hllc {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) (k_in : HLLC.Expr) :
    ∃ k_out, MergeAbsHLLC A₀ A₁ A k_in k_out :=
  ⟨_, .mk h⟩

theorem mergeAbs_iff_exists_mergeAbsHLLC {A₀ A₁ A : RegionAbs} :
    MergeAbs A₀ A₁ A ↔ ∀ k_in, ∃ k_out, MergeAbsHLLC A₀ A₁ A k_in k_out :=
  ⟨fun h k_in => h.exists_hllc k_in, fun h => let ⟨_, h'⟩ := h (.val (.lit .unit)); h'.toMergeAbs⟩

theorem MergeAbs.exists_env {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) (ρ_in : HLLCEnv) :
    ∃ ρ_out, MergeAbsEnv A₀ A₁ A ρ_in ρ_out :=
  ⟨_, .mk h⟩

theorem mergeAbs_iff_exists_mergeAbsEnv {A₀ A₁ A : RegionAbs} :
    MergeAbs A₀ A₁ A ↔ ∀ ρ_in, ∃ ρ_out, MergeAbsEnv A₀ A₁ A ρ_in ρ_out :=
  ⟨fun h ρ_in => h.exists_env ρ_in, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toMergeAbs⟩

/-! ## 2. Equivalence for State Refinement (`StateRel` ↔ `StateRelHLLC` ↔ `StateRelEnv`) -/

theorem StateRelHLLC.toStateRel {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k₁ k₀) : StateRel Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq =>
    exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty =>
    exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ =>
    exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq =>
    exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid =>
    exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq =>
    exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq =>
    exact .borrowCongr hv hlook hupd hty huniq

theorem StateRelEnv.toStateRel {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    StateRel S₀.Ω S₁.Ω := by
  induction h with
  | refl => exact .refl _
  | envEquiv => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook _ htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq =>
    exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty =>
    exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ =>
    exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq =>
    exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid =>
    exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq =>
    exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq =>
    exact .borrowCongr hv hlook hupd hty huniq

theorem StateRelMEnv.toStateRelM {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelM m S₀.Ω S₁.Ω := by
  induction h with
  | refl => exact .refl _
  | envEquiv => exact .refl _
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook _ htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq =>
    exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty =>
    exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ =>
    exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq =>
    exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid =>
    exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq =>
    exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq =>
    exact .borrowCongr hv hlook hupd hty huniq

/-! ## 3. Equivalence for Value Copy, Operands, Rvalues, and Arguments (`CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`) -/

theorem CopyValEnv.toCopyVal {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar _ l => exact .scalar l
  | sharedBorrow _ ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh _ => exact .sym hm hfresh

theorem EvalOpEnv.toEvalOp {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S₀ op v S₁) : EvalOp m S₀.Ω op v S₁.Ω := by
  induction h with
  | move hres hlook hmove hupd hsize => exact .move hres hlook hmove hupd hsize
  | copy hread hcopy => exact .copy hread hcopy.toCopyVal
  | const c => exact .const c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalRvalEnv.toEvalRval {m : SymMode} {S₀ S₁ : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S₀ rv v S₁) : EvalRval m S₀.Ω rv v S₁.Ω := by
  cases h with
  | op hop => exact .op hop.toEvalOp
  | unOpNeg hop => exact .unOpNeg hop.toEvalOp
  | unOpNot hop => exact .unOpNot hop.toEvalOp
  | unOpNegSym hm hop hfresh => exact .unOpNegSym hm hop.toEvalOp hfresh
  | unOpNotSym hm hop hfresh => exact .unOpNotSym hm hop.toEvalOp hfresh
  | binOpAdd hop₀ hop₁ => exact .binOpAdd hop₀.toEvalOp hop₁.toEvalOp
  | binOpSub hop₀ hop₁ => exact .binOpSub hop₀.toEvalOp hop₁.toEvalOp
  | binOpMul hop₀ hop₁ => exact .binOpMul hop₀.toEvalOp hop₁.toEvalOp
  | binOpLe hop₀ hop₁ => exact .binOpLe hop₀.toEvalOp hop₁.toEvalOp
  | binOpEq hop₀ hop₁ => exact .binOpEq hop₀.toEvalOp hop₁.toEvalOp
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpArithSym hm hbop hop₀.toEvalOp hop₁.toEvalOp hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpCmpSym hm hbop hop₀.toEvalOp hop₁.toEvalOp hv₀ hv₁ hsym hfresh
  | mutBorrow hres hlook hvalid hfresh hupd hsize _ =>
    exact .mutBorrow hres hlook hvalid hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact .reservedBorrow hres hlook hvalid hloan hupd

theorem EvalArgsEnv.toEvalArgs {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (h : EvalArgsEnv m S₀ ops vs S₁) : EvalArgs m S₀.Ω ops vs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hhead _ ih => exact .cons hhead.toEvalOp ih

theorem TranslateValHLLC.of_isPlainVal (Ω : State) {v : Val} (hplain : v.isPlainVal = Bool.true) :
    ∃ e, TranslateValHLLC Ω v e := by
  induction v with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨e₀, h₀⟩ := ih₀ hplain.1
    obtain ⟨e₁, h₁⟩ := ih₁ hplain.2
    exact ⟨_, .pair h₀ h₁⟩
  | left v τ ih =>
    obtain ⟨e, hv⟩ := ih hplain
    exact ⟨_, .left τ hv⟩
  | right v τ ih =>
    obtain ⟨e, hv⟩ := ih hplain
    exact ⟨_, .right τ hv⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem TranslateValHLLC.of_isAnonClearable (Ω : State) {v : Val} (hclear : v.isAnonClearable = Bool.true) :
    ∃ e, TranslateValHLLC Ω v e := by
  induction v with
  | lit l => exact ⟨_, .lit l⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | left v τ ih =>
    obtain ⟨e, he⟩ := ih hclear
    exact ⟨_, .left τ he⟩
  | right v τ ih =>
    obtain ⟨e, he⟩ := ih hclear
    exact ⟨_, .right τ he⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    obtain ⟨e₀, h₀⟩ := ih₀ hclear.1
    obtain ⟨e₁, h₁⟩ := ih₁ hclear.2
    exact ⟨_, .pair h₀ h₁⟩
  | sym _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hclear

theorem HoleOrValToExprHLLC.of_translate {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) :
    ∃ e', HoleOrValToExprHLLC Ω h v e' := by
  cases hsome : holeToExprStateHLLC Ω h with
  | some e' => exact ⟨e', .someHole hsome⟩
  | none => exact ⟨e, .noneHole hsome htr⟩

theorem HoleOrValToExprHLLC.exists_of_isPlainVal (Ω : State) (h : Hole) {v : Val}
    (hplain : v.isPlainVal = Bool.true) :
    ∃ e, HoleOrValToExprHLLC Ω h v e := by
  obtain ⟨e, he⟩ := TranslateValHLLC.of_isPlainVal Ω hplain
  exact HoleOrValToExprHLLC.of_translate he

theorem holeToExprHLLC_ne_none {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ e, holeToExprHLLC h = some e := by
  induction h with
  | id x => exact ⟨.var (identToHLLC x), rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h step ih =>
    simp only [Hole.insideAbs] at hnot
    obtain ⟨e, he⟩ := ih hnot
    cases step with
    | fst => exact ⟨.fst e, by simp [holeToExprHLLC, he]⟩
    | snd => exact ⟨.snd e, by simp [holeToExprHLLC, he]⟩
    | borrowMut => exact ⟨e, by simp [holeToExprHLLC, he]⟩
    | loanShr => exact ⟨e, by simp [holeToExprHLLC, he]⟩
    | left => exact ⟨.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic, by simp [holeToExprHLLC, he]⟩
    | right => exact ⟨.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)), by simp [holeToExprHLLC, he]⟩

theorem TranslateValHLLC.of_stripLoans_bot {Ω : State} {v : Val} {τ : Ty}
    (hbot : v.stripLoans = .bot τ) :
    TranslateValHLLC Ω v (.val (defaultHLLCVal τ)) := by
  induction v with
  | bot τ' =>
    simp only [Val.stripLoans] at hbot
    cases hbot
    exact .bot τ
  | loanShr ℓ w ih =>
    simp only [Val.stripLoans] at hbot
    exact .loanShr ℓ (ih hbot)
  | lit _ | sym _ _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.stripLoans] at hbot

theorem TranslateValHLLC.of_stripLoans_loanMut {Ω : State} {v : Val} {ℓ : Loan} {τ : Ty}
    (hloan : v.stripLoans = .loanMut ℓ τ) :
    TranslateValHLLC Ω v (.val (defaultHLLCVal τ)) := by
  induction v with
  | loanMut ℓ' τ' =>
    simp only [Val.stripLoans] at hloan
    cases hloan
    exact .loanMut ℓ τ
  | loanShr ℓ' w ih =>
    simp only [Val.stripLoans] at hloan
    exact .loanShr ℓ' (ih hloan)
  | lit _ | sym _ _ | bot _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hloan

theorem HoleOrValToExprHLLC.exists_of_lookup_not_insideAbs (Ω : State) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hnotInAbs : h.insideAbs = Bool.false) :
    ∃ e, HoleOrValToExprHLLC Ω h v e := by
  cases hsome : holeToExprStateHLLC Ω h with
  | some e => exact ⟨e, .someHole hsome⟩
  | none =>
    obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
    have h_unfold := hsome
    dsimp [holeToExprStateHLLC] at h_unfold
    rw [hlook, Option.map_some] at h_unfold
    generalize hstrip : v.stripLoans = w at h_unfold
    cases w with
    | bot τ =>
      exact ⟨_, .noneHole hsome (TranslateValHLLC.of_stripLoans_bot hstrip)⟩
    | loanMut ℓ τ =>
      exact ⟨_, .noneHole hsome (TranslateValHLLC.of_stripLoans_loanMut hstrip)⟩
    | sym σ τ =>
      contradiction
    | borrowMut ℓ' u =>
      cases u with
      | sym σ τ => contradiction
      | _ =>
        rw [he_h] at h_unfold
        contradiction
    | _ =>
      rw [he_h] at h_unfold
      contradiction

theorem HoleOrValToExprHLLC.exists_of_lookup_borrowMut_not_insideAbs (Ω : State) {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.borrowMut ℓ v)) (hnotInAbs : h.insideAbs = Bool.false) :
    ∃ e, HoleOrValToExprHLLC Ω h v e := by
  cases hsome : holeToExprStateHLLC Ω h with
  | some e => exact ⟨e, .someHole hsome⟩
  | none =>
    obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
    have h_unfold := hsome
    dsimp [holeToExprStateHLLC] at h_unfold
    rw [hlook, Option.map_some] at h_unfold
    cases v with
    | sym σ τ => contradiction
    | _ =>
      rw [he_h] at h_unfold
      contradiction

theorem HoleOrValToExprHLLC.exists_of_lookup_loanShr_not_insideAbs (Ω : State) {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnotInAbs : h.insideAbs = Bool.false) :
    ∃ e, HoleOrValToExprHLLC Ω h v e := by
  cases hsome : holeToExprStateHLLC Ω h with
  | some e => exact ⟨e, .someHole hsome⟩
  | none =>
    obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
    have h_unfold := hsome
    dsimp [holeToExprStateHLLC] at h_unfold
    rw [hlook, Option.map_some] at h_unfold
    simp only [Val.stripLoans] at h_unfold
    generalize hstrip : v.stripLoans = w at h_unfold
    cases w with
    | bot τ =>
      exact ⟨_, .noneHole hsome (TranslateValHLLC.of_stripLoans_bot hstrip)⟩
    | loanMut ℓ' τ =>
      exact ⟨_, .noneHole hsome (TranslateValHLLC.of_stripLoans_loanMut hstrip)⟩
    | sym σ τ => contradiction
    | borrowMut ℓ' u =>
      cases u with
      | sym σ τ => contradiction
      | _ =>
        rw [he_h] at h_unfold
        contradiction
    | _ =>
      rw [he_h] at h_unfold
      contradiction

theorem TranslateValHLLC.exists {Ω : State} (v : Val)
    (hfind : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ w e, Ω.findSharedLoanVal? ℓ = some w ∧ TranslateValHLLC Ω w e) :
    ∃ e, TranslateValHLLC Ω v e := by
  induction v with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | loanMut ℓ τ => exact ⟨_, .loanMut ℓ τ⟩
  | ignored τ => exact ⟨_, .ignored τ⟩
  | left v τ ih =>
    obtain ⟨e, he⟩ := ih (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨_, .left τ he⟩
  | right v τ ih =>
    obtain ⟨e, he⟩ := ih (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨_, .right τ he⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨e₀, h₀⟩ := ih₀ (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨e₁, h₁⟩ := ih₁ (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨_, .pair h₀ h₁⟩
  | borrowMut ℓ v ih =>
    obtain ⟨e, he⟩ := ih (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨_, .borrowMut ℓ he⟩
  | loanShr ℓ v ih =>
    obtain ⟨e, he⟩ := ih (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨_, .loanShr ℓ he⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, e, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨e, .borrowShr τ hfind_w hw⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, e, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨e, .borrowRes τ hfind_w hw⟩

theorem EvalVal.exists {Ω : State} (ρ : HLLCEnv) (v : Val)
    (hfind : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ w hv?, Ω.findSharedLoanVal? ℓ = some w ∧ EvalVal Ω ρ w hv?) :
    ∃ hv?, EvalVal Ω ρ v hv? := by
  induction v with
  | lit l => exact ⟨some (.lit (evalLit l)), .lit l⟩
  | sym σ τ => exact ⟨ρ.lookup? (symVar σ), .sym σ τ⟩
  | bot τ => exact ⟨none, .bot τ⟩
  | loanMut ℓ τ => exact ⟨none, .loanMut ℓ τ⟩
  | ignored τ => exact ⟨none, .ignored τ⟩
  | left v τ ih =>
    obtain ⟨hv?, he⟩ := ih (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?.map .inl, .left τ he⟩
  | right v τ ih =>
    obtain ⟨hv?, he⟩ := ih (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?.map .inr, .right τ he⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨hv₀?, h₀⟩ := ih₀ (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨hv₁?, h₁⟩ := ih₁ (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨pairHLLCOpt hv₀? hv₁?, .pair h₀ h₁⟩
  | borrowMut ℓ v ih =>
    obtain ⟨hv?, he⟩ := ih (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?, .borrowMut ℓ he⟩
  | loanShr ℓ v ih =>
    obtain ⟨hv?, he⟩ := ih (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?, .loanShr ℓ he⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, hv?, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨hv?, .borrowShr τ hfind_w hw⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, hv?, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨hv?, .borrowRes τ hfind_w hw⟩

theorem EvalValWithPrev.exists {Ω : State} (ρ : HLLCEnv) (v : Val) (prev? : Option HLLC.Val)
    (hfind : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ w hv?, Ω.findSharedLoanVal? ℓ = some w ∧ EvalVal Ω ρ w hv?) :
    ∃ hv?, EvalValWithPrev Ω ρ v prev? hv? := by
  induction v generalizing prev? with
  | lit l => exact ⟨some (.lit (evalLit l)), .lit l prev?⟩
  | sym σ τ => exact ⟨ρ.lookup? (symVar σ), .sym σ τ prev?⟩
  | bot τ => exact ⟨prev?, .bot τ prev?⟩
  | loanMut ℓ τ => exact ⟨prev?, .loanMut ℓ τ prev?⟩
  | ignored τ => exact ⟨none, .ignored τ prev?⟩
  | left v τ ih =>
    obtain ⟨hv?, he⟩ := ih (inlPrevHLLCOpt prev?) (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?.map .inl, .left τ he⟩
  | right v τ ih =>
    obtain ⟨hv?, he⟩ := ih (inrPrevHLLCOpt prev?) (fun ℓ h => hfind ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?.map .inr, .right τ he⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨hv₀?, h₀⟩ := ih₀ (fstHLLCOpt prev?) (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨hv₁?, h₁⟩ := ih₁ (sndHLLCOpt prev?) (fun ℓ h => hfind ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨pairHLLCOpt hv₀? hv₁?, .pair h₀ h₁⟩
  | borrowMut ℓ v ih =>
    obtain ⟨hv?, he⟩ := ih prev? (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?, .borrowMut ℓ he⟩
  | loanShr ℓ v ih =>
    obtain ⟨hv?, he⟩ := ih prev? (fun ℓ' h => hfind ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨hv?, .loanShr ℓ he⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, hv?, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨hv?, .borrowShr τ prev? hfind_w hw⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, hv?, hfind_w, hw⟩ := hfind ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨hv?, .borrowRes τ prev? hfind_w hw⟩

theorem RefreshIdentEnv.exists (Ω : State) (id : Ident) (ρ : HLLCEnv)
    (heval : ∀ w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv?, EvalValWithPrev Ω ρ w (ρ.lookup? (identToHLLC id)) hv?) :
    ∃ ρ', RefreshIdentEnv Ω id ρ ρ' := by
  by_cases hlook : ∃ w, Ω id = some w ∧ w.isBot = Bool.false
  · obtain ⟨w, hw, hnotBot⟩ := hlook
    obtain ⟨hv?, he⟩ := heval w hw hnotBot
    exact ⟨ρ.setOpt (identToHLLC id) hv?, .active hw hnotBot he⟩
  · refine ⟨ρ, .inactive ?_⟩
    by_cases hsome : ∃ w, Ω id = some w
    · obtain ⟨w, hw⟩ := hsome
      have hbot : w.isBot = Bool.true := by
        cases hb : w.isBot
        · exfalso; apply hlook; exact ⟨w, hw, hb⟩
        · rfl
      exact Or.inr ⟨w, hw, hbot⟩
    · left
      cases hnone : Ω id with
      | none => rfl
      | some w => exfalso; apply hsome; exact ⟨w, hnone⟩

theorem BindShrReleasesHLLC.exists {Ω : State}
    (shrPairs : List (Unnamed × Loan × Ty)) (k : HLLC.Expr)
    (he : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ e_shr, TranslateValHLLC Ω (.borrowShr ℓ τ) e_shr) :
    ∃ k_shr, BindShrReleasesHLLC Ω shrPairs k k_shr := by
  induction shrPairs with
  | nil => exact ⟨k, .nil k⟩
  | cons p rest ih =>
    obtain ⟨u, ℓ, τ⟩ := p
    obtain ⟨e_shr, he_shr⟩ := he u ℓ τ (by simp)
    obtain ⟨k_rest, hrest⟩ := ih (fun u' ℓ' τ' hmem => he u' ℓ' τ' (List.mem_cons_of_mem _ hmem))
    exact ⟨.letIn (anonVar u) e_shr k_rest, .cons he_shr hrest⟩

/-! ## 4. Equivalence for Reorganization (`ReleaseAbsVals`, `Reorg`, `ReorgStar`) -/

theorem ReleaseAbsVals.exists_hllc {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsVals Ω vs Ω') :
    ∃ pairs shrPairs, ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs := by
  induction h with
  | nil Ω => exact ⟨[], [], .nil Ω⟩
  | plain hplain _ ih =>
    obtain ⟨pairs, shrPairs, ih'⟩ := ih
    exact ⟨pairs, shrPairs, .plain hplain ih'⟩
  | sharedBorrow hloan _ ih =>
    obtain ⟨pairs, shrPairs, ih'⟩ := ih
    exact ⟨pairs, _, .sharedBorrow hloan ih'⟩
  | mutBorrow hfreshAnon hfreshSym _ hsize hty hplain ih =>
    obtain ⟨pairs, shrPairs, ih'⟩ := ih
    exact ⟨_, shrPairs, .mutBorrow hfreshAnon hfreshSym ih' hsize hty hplain⟩

theorem ReleaseAbsValsHLLC.toReleaseAbsVals {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) : ReleaseAbsVals Ω vs Ω' := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow hloan _ ih => exact .sharedBorrow hloan ih
  | mutBorrow hfreshAnon hfreshSym _ hsize hty hplain ih =>
    exact .mutBorrow hfreshAnon hfreshSym ih hsize hty hplain

theorem releaseAbsVals_iff_exists_releaseAbsValsHLLC {Ω Ω' : State} {vs : List Val} :
    ReleaseAbsVals Ω vs Ω' ↔ ∃ pairs shrPairs, ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs :=
  ⟨ReleaseAbsVals.exists_hllc, fun ⟨_, _, h⟩ => h.toReleaseAbsVals⟩

theorem ReorgHLLCM.toReorg {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : ReorgHLLCM m Ω₀ Ω₁ k₁ k₀) : Reorg m Ω₀ Ω₁ := by
  induction h with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfresh_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm hA hrel _ huniq =>
    exact .endAbstraction hm hA hrel.toReleaseAbsVals huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none _

theorem ReorgHLLC.toReorg {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : ReorgHLLC Ω₀ Ω₁ k₁ k₀) : Reorg .llbcSharp Ω₀ Ω₁ :=
  ReorgHLLCM.toReorg h

theorem ReorgEnv.toReorg {m : SymMode} {S₀ S₁ : EnvState}
    (h : ReorgEnv m S₀ S₁) : Reorg m S₀.Ω S₁.Ω := by
  induction h with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ _ hsize hplain_abs huniq hty =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfresh_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ hsize hty =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm hA hrel _ huniq =>
    exact .endAbstraction hm hA hrel.toReleaseAbsVals huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none _

theorem ReorgStarEnv.toReorgStar {m : SymMode} {S₀ S₁ : EnvState}
    (h : ReorgStarEnv m S₀ S₁) : ReorgStar m S₀.Ω S₁.Ω := by
  induction h with
  | refl S => exact .refl S.Ω
  | step hhead _ ih => exact .step hhead.toReorg ih

/-! ## 5. Equivalence for Operational Evaluation (`InitVars`, `PassArgs`, `DropVars`, `PopReturn`, `AssignWrite`, `AssignSwapVar`, `StepEvalStmt`) -/

theorem InitVarsEnv.toInitVars {S₀ S₁ : EnvState} {xs : List (Var × Ty)}
    (h : InitVarsEnv S₀ xs S₁) : InitVars S₀.Ω xs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hfresh _ ih => exact .cons hfresh ih

theorem PassArgsEnv.toPassArgs {m : SymMode} {S₀ S₁ : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (h : PassArgsEnv m S₀ xs ops S₁) : PassArgs m S₀.Ω xs ops S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hop _ hfresh _ hsize hdisj ih =>
    exact .cons hop.toEvalOp hfresh ih hsize hdisj

theorem DropVarsEnv.toDropVars {m : SymMode} {S₀ S₁ : EnvState} {xs : List (Var × Ty)}
    (h : DropVarsEnv m S₀ xs S₁) : DropVars m S₀.Ω xs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hres hlook hoverwrite hupd hfresh _ _ hsize_p ih =>
    exact .cons hres hlook hoverwrite hupd hfresh ih hsize_p

theorem PopReturnEnv.toPopReturn {m : SymMode} {S₀ S₁ : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S₁) : PopReturn m S₀.Ω retVar retTy dest S₁.Ω := by
  cases h with
  | mk hmove hres hlook hoverwrite hupd hfresh _ hsize_p hsize_v hty_bor =>
    exact .mk hmove.toEvalOp hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor

theorem AssignWriteEnv.toAssignWrite {S₀ S₁ : EnvState} {p : Place} {v : Val}
    (h : AssignWriteEnv S₀ p v S₁) : AssignWrite S₀.Ω p v S₁.Ω := by
  cases h with
  | mk hres hlook hoverwrite hupd hfresh _ hsize_p hsize_v hty_bor =>
    exact ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v, hty_bor⟩

theorem AssignWrite.exists_assignWriteEnv {Ω₀ Ω₁ : State} {p : Place} {v : Val}
    (h : AssignWrite Ω₀ p v Ω₁) (ρ₀ : HLLCEnv)
    (hwrite_env : ∀ (h_hole : Hole) (v_p : Val) (Ω₂ : State) (u : Unnamed),
      ResolvePlace Ω₀ .mut p h_hole → Ω₀.lookup h_hole = some v_p →
      Ω₀.update h_hole v = some Ω₂ → Ω₁ = Ω₂.set (.unnamed u) v_p →
      ∃ ρ', ApplyAssignWriteEnv Ω₀ Ω₂ p v_p u ρ₀ ρ') :
    ∃ ρ₁, AssignWriteEnv { Ω := Ω₀, ρ := ρ₀ } p v { Ω := Ω₁, ρ := ρ₁ } := by
  obtain ⟨h_hole, v_p, Ω₂, u, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v, hty_bor⟩ := h
  obtain ⟨ρ', hwrite⟩ := hwrite_env h_hole v_p Ω₂ u hres hlook hupd rfl
  exact ⟨ρ', .mk hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor⟩

theorem AssignSwapVarEnv.toAssignSwapVar {x : Var} {p : Place} {S_in S₃ : EnvState}
    (h : AssignSwapVarEnv x p S_in S₃) : AssignSwapVar x p S_in.Ω S₃.Ω := by
  cases h with
  | mk hfresh hres hlook hoverwrite hupd _ _ href hsize_p hsize_v hty_bor =>
    exact ⟨_, _, _, _, _, rfl, hfresh, hres, hlook, hoverwrite, hupd, rfl, hsize_p, hsize_v, hty_bor⟩

theorem AssignSwapVar.exists_assignSwapVarEnv {x : Var} {p : Place} {Ω_in Ω₃ : State}
    (h : AssignSwapVar x p Ω_in Ω₃) (ρ₁ : HLLCEnv)
    (hswap_env : ∀ (v : Val) (Ω₁ : State) (h_hole : Hole) (v_p : Val) (Ω₂ : State),
      Ω_in = Ω₁.set (.var x) v →
      ResolvePlace Ω₁ .mut p h_hole →
      Ω₁.lookup h_hole = some v_p →
      Ω₁.update h_hole v = some Ω₂ →
      Ω₃ = Ω₂.set (.var x) v_p →
      ∃ hv? hv_p? ρ₃,
        EvalVal Ω₁ ρ₁ v hv? ∧
        EvalVal Ω₁ ρ₁ v_p hv_p? ∧
        RefreshIdentEnv Ω₂ (.var p.rootVar) (ρ₁.setOpt (progVar x) hv_p?) ρ₃) :
    ∃ ρ_in ρ₃, AssignSwapVarEnv x p { Ω := Ω_in, ρ := ρ_in } { Ω := Ω₃, ρ := ρ₃ } := by
  obtain ⟨v, Ω₁, h_hole, v_p, Ω₂, rfl, hfresh, hres, hlook, hoverwrite, hupd, rfl, hsize_p, hsize_v, hty_bor⟩ := h
  obtain ⟨hv?, hv_p?, ρ₃, hev_v, hev_vp, href⟩ := hswap_env v Ω₁ h_hole v_p Ω₂ rfl hres hlook hupd rfl
  exact ⟨_, ρ₃, AssignSwapVarEnv.mk (S₁ := { Ω := Ω₁, ρ := ρ₁ }) hfresh hres hlook hoverwrite hupd hev_v hev_vp href hsize_p hsize_v hty_bor⟩

/-- Project a `StepResultEnv` to `StepResult` by projecting `S.Ω`. -/
def StepResultEnv.toStepResult : StepResultEnv → StepResult
  | .done r S => .done r S.Ω
  | .div => .div

@[simp]
theorem StepResultEnv.toStepResult_done (r : Outcome) (S : EnvState) :
    (StepResultEnv.done r S).toStepResult = .done r S.Ω := rfl

@[simp]
theorem StepResultEnv.toStepResult_div :
    StepResultEnv.div.toStepResult = .div := rfl

theorem StepResultEnv.toStepResult_eq_div_iff {res_env : StepResultEnv} :
    res_env.toStepResult = .div ↔ res_env = .div := by
  cases res_env <;> simp [StepResultEnv.toStepResult]

theorem StepResultEnv.toStepResult_eq_done_iff {res_env : StepResultEnv} {r : Outcome} {Ω : State} :
    res_env.toStepResult = .done r Ω ↔ ∃ ρ, res_env = .done r { Ω := Ω, ρ := ρ } := by
  cases res_env with
  | div => simp [StepResultEnv.toStepResult]
  | done r' S =>
    cases S with
    | mk Ω' ρ' =>
      simp only [StepResultEnv.toStepResult, StepResult.done.injEq, StepResultEnv.done.injEq,
        EnvState.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨ρ', rfl, rfl, rfl⟩
      · rintro ⟨ρ, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl⟩

theorem StepResultRelEnv.toStepResultRel {res₀ res₁ : StepResultEnv}
    (h : StepResultRelEnv res₀ res₁) : StepResultRel res₀.toStepResult res₁.toStepResult := by
  cases h with
  | done hrel => exact .done hrel.toStateRel
  | div => exact .div

theorem StepEvalStmtEnv.toStepEvalStmt {m : SymMode} {prog : Prog} {n : Nat}
    {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (h : StepEvalStmtEnv m prog n S s res) :
    StepEvalStmt m prog n S.Ω s res.toStepResult := by
  induction h with
  | zero S s => exact .zero S.Ω s
  | reorg hreorg _ ih => exact .reorg hreorg.toReorg ih
  | postReorg _ hreorg ih => exact .postReorg ih hreorg.toReorg
  | skip n S => exact .skip n S.Ω
  | seqUnit _ _ ih₀ ih₁ => exact .seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr ih₀
  | seqDiv _ ih₀ => exact .seqDiv ih₀
  | ifTrue hcond _ ih => exact .ifTrue hcond.toEvalOp ih
  | ifFalse hcond _ ih => exact .ifFalse hcond.toEvalOp ih
  | matchSum hread hbranch _ ih => exact .matchSum hread hbranch ih
  | output hread hcopy => exact .output hread hcopy.toCopyVal
  | assign hrv hres hlook hoverwrite hupd hfresh _ hsize_p hsize_v hty_bor =>
    exact .assign hrv.toEvalRval hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor
  | ret n S => exact .ret n S.Ω
  | panic n S => exact .panic n S.Ω
  | brk n S i => exact .brk n S.Ω i
  | cont n S i => exact .cont n S.Ω i
  | loopBreakInner _ ih => exact .loopBreakInner ih
  | loopBreakOuter _ ih => exact .loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ => exact .loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih => exact .loopContinueOuter ih
  | loopPanic _ ih => exact .loopPanic ih
  | loopReturn _ ih => exact .loopReturn ih
  | loopDiv _ ih => exact .loopDiv ih
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    exact .callRet hfd hargs.toPassArgs hinit.toInitVars ih hdrop.toDropVars hpop.toPopReturn
  | callPanic hfd hargs hinit _ ih =>
    exact .callPanic hfd hargs.toPassArgs hinit.toInitVars ih
  | callDiv hfd hargs hinit _ ih =>
    exact .callDiv hfd hargs.toPassArgs hinit.toInitVars ih


/-! ## 6. Equivalence for Symbolic Evaluation (`SymEvalStmt` ↔ `SymEvalStmtHLLC`) -/

theorem symEvalStmt_of_hllc {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    SymEvalStmt prog Ω s S := by
  refine @SymEvalStmtHLLC.rec prog prog_hllc
    (fun Ω s S _ _ _ => SymEvalStmt prog Ω s S)
    (fun S₀ s₁ S _ _ _ => SymEvalCont prog S₀ s₁ S)
    (fun S_body s S _ _ _ => SymEvalLoopCont prog S_body s S)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S K e heval
  · intro Ω₀ Ω₁ s S K e₀ e₁ hreorg _ ih
    exact .reorg hreorg.toReorg ih
  · intro Ω k
    exact .skip Ω
  · intro Ω s₀ s₁ S₀ S K₀ K e₀ _ _ ih₀ ih_cont
    exact .seq ih₀ ih_cont
  · intro Ω Ω' op s₀ s₁ S K e hcond _ htys ih
    exact .ifTrue hcond ih htys
  · intro Ω Ω' op s₀ s₁ S K e hcond _ htys ih
    exact .ifFalse hcond ih htys
  · intro Ω Ω' op v σ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hcond hsym _ _ htys ih₀ ih₁
    exact .ifSymbolic hcond hsym ih₀ ih₁ htys
  · intro Ω p s₀ s₁ s v S K e hread hbranch _ ih
    exact .matchSum hread hbranch ih
  · intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁
    exact .matchSymbolic hread hsym hfresh₀ hfresh₁ ih₀ ih₁
  · intro Ω p v v' k hread hcopy
    exact .output hread hcopy
  · intro Ω Ω' Ω'' p rv h v v_p u k hrv hres hlook hover hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor
    exact .assign hrv hres hlook hover hupd hfresh hsize_p hsize_v htys_rv hty_v
      (fun hcond => eraseTySharp_eq_iff_stripRefs_eq.mp (hty_p hcond)) hty_bor
  · intro Ω k; exact .ret Ω
  · intro Ω k; exact .panic Ω
  · intro Ω i k; exact .brk Ω i
  · intro Ω i k; exact .cont Ω i
  · intro Ω s S_body S K_body K e_body _ _ ih_body ih_cont
    exact .loop ih_body ih_cont
  · intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u k
      hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v htys_args hret_regs hret_noMut hty_out hty_p hty_bor
    exact .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v
      htys_args hret_regs hret_noMut hty_out
      (fun hcond => eraseTySharp_eq_iff_stripRefs_eq.mp (hty_p hcond)) hty_bor
  · intro Ω s S₀ S K₀ K e _ hlen₀ hlen hjoin hback ih
    refine .join ih ?_ ?_
    · intro r Ω₀ hmem
      obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.mp hmem
      obtain ⟨j, hj, hr_eq, hrel⟩ := hjoin i hi
      have hget_i : S₀[i]'hi = (r, Ω₀) := hget
      refine ⟨(S[j]'hj).2, ?_, ?_⟩
      · have hmem_j : S[j]'hj ∈ S := List.getElem_mem hj
        have hpair : (r, (S[j]'hj).2) = S[j]'hj := by
          apply Prod.ext
          · simp [← hr_eq, hget_i]
          · rfl
        rw [hpair]
        exact hmem_j
      · have hΩ₀ : (S₀[i]'hi).2 = Ω₀ := by rw [hget_i]
        rw [← hΩ₀]
        exact hrel.toStateRel
    · intro r Ω₁ hmem
      obtain ⟨Ω₀', k₁, k₀, hmem₀, hrel⟩ := hback r Ω₁ hmem
      exact ⟨Ω₀', hmem₀, hrel.toStateRel⟩
  · intro Ω₀ Ω_inv s S_body S_exit S K_body K_exit K e_body e_loop
      hinit _ hlen_body hinv hexit _ ih_body ih_cont
    refine .loopFixpoint hinit.toStateRel ih_body ?_ hexit ih_cont
    intro r Ω' hmem
    obtain ⟨⟨i, hi⟩, heq⟩ := List.mem_iff_get.mp hmem
    have hget : S_body[i]'hi = (r, Ω') := heq
    rcases hinv i hi with ⟨hr, hrel⟩ | ⟨j, hj, hSj, _⟩
    · rw [hget] at hr hrel
      exact Or.inl ⟨hr, hrel.toStateRel⟩
    · right
      rw [← hget, hSj]
      exact List.getElem_mem hj
  · intro Ω s S₀ S K₀ K e _ hlen₀ hlen hreorg hback ih
    refine .postReorg ih ?_ ?_
    · intro r Ω₀ hmem
      obtain ⟨⟨i, hi⟩, hget⟩ := List.mem_iff_get.mp hmem
      obtain ⟨j, hj, hr_eq, hrel⟩ := hreorg i hi
      have hget_i : S₀[i]'hi = (r, Ω₀) := hget
      refine ⟨(S[j]'hj).2, ?_, ?_⟩
      · have hmem_j : S[j]'hj ∈ S := List.getElem_mem hj
        have hpair : (r, (S[j]'hj).2) = S[j]'hj := by
          apply Prod.ext
          · simp [← hr_eq, hget_i]
          · rfl
        rw [hpair]
        exact hmem_j
      · have hΩ₀ : (S₀[i]'hi).2 = Ω₀ := by rw [hget_i]
        rw [← hΩ₀]
        exact hrel.toReorg
    · intro r Ω₁ hmem
      obtain ⟨Ω₀', k₁, k₀, hmem₀, hrel⟩ := hback r Ω₁ hmem
      exact ⟨Ω₀', hmem₀, hrel.toReorg⟩
  · intro s₁; exact .nil s₁
  · intro Ω rest S₁ S_rest s₁ K₁ K_rest K₀_rest k_unit _ _ ih₁ ih_rest
    exact .consUnit ih₁ ih_rest
  · intro r Ω rest S_rest s₁ K_rest K₀_rest k hr _ ih_rest
    exact .consNonUnit hr ih_rest
  · intro s; exact .nil s
  · intro Ω rest S_rest s K_rest K_exit_rest k _ ih_rest
    exact .consBreakInner ih_rest
  · intro i Ω rest S_rest s K_rest K_exit_rest k _ ih_rest
    exact .consBreakOuter ih_rest
  · intro Ω rest S_loop S_rest s K_loop K_rest K_exit_rest e_loop _ _ ih_loop ih_rest
    exact .consContinueInner ih_loop ih_rest
  · intro i Ω rest S_rest s K_rest K_exit_rest k _ ih_rest
    exact .consContinueOuter ih_rest
  · intro Ω rest S_rest s K_rest K_exit_rest k _ ih_rest
    exact .consPanic ih_rest
  · intro Ω rest S_rest s K_rest K_exit_rest k _ ih_rest
    exact .consReturn ih_rest

/-! ## 7. Top-Level Projection and Equivalence Theorems (`StateRel`, `Reorg`, `SymEvalStmt`, `BorrowChecks`) -/

theorem stateRel_of_hllc {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω₀ Ω₁ k e) :
    StateRel Ω₀ Ω₁ :=
  hrel.toStateRel

theorem reorg_of_hllcM {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e) :
    Reorg m Ω₀ Ω₁ :=
  hreorg.toReorg

theorem borrowChecks_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecks prog fd := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, _hlen,
    hparam_regs, hret_regs, _, _, _, _, hres⟩ := hbc
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, symEvalStmt_of_hllc heval,
    hparam_regs, hret_regs, ?_⟩
  intro res hmem
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp hmem
  rcases hres i hi with ⟨Ω', hpanic, _⟩ | ⟨Ω', Ω₁, hret, hfinal, hrel⟩
  · exact Or.inl ⟨Ω', hpanic⟩
  · exact Or.inr ⟨Ω', Ω₁, hret, hfinal, hrel.toStateRel⟩

end LeanDev.LLBCSharp
