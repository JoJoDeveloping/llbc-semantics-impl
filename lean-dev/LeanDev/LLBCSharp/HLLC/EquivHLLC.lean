/-
  Equivalence between the base LLBC# semantics (`LeanDev.LLBCSharp.Basic.Semantics`)
  and the HLLC-instrumented semantics (`LeanDev.LLBCSharp.HLLC.Basic.Semantics`).
-/
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-! ## 1. Equivalence for Refinement Building Blocks (`ToAbs`, `MergeAbs`, `RewriteBorrowShr*`, `SharedReborrowVal`) -/

theorem ToAbs.exists_hllc {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    Nonempty (ToAbsHLLC v As) := by
  induction h with
  | empty hplain => exact ⟨.empty hplain⟩
  | plain absId regions hplain => exact ⟨.plain absId regions hplain⟩
  | sumLeft _ ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.sumLeft ih'⟩
  | sumRight _ ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.sumRight ih'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ihl'⟩ := ihl
    obtain ⟨ihr'⟩ := ihr
    exact ⟨.pair ihl' ihr' hdisj⟩
  | sharedBorrow absId regions ℓ => exact ⟨.sharedBorrow absId regions ℓ⟩
  | sharedLoan absId regions ℓ v => exact ⟨.sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => exact ⟨.mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor _ hfresh hsize hty ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.mutBorrow absId regions hnoBor ih' hfresh hsize hty⟩

noncomputable def ToAbs.toHLLC {v : Val} {As : List RegionAbs} (h : ToAbs v As) : ToAbsHLLC v As :=
  Classical.choice h.exists_hllc

theorem ToAbsHLLC.toToAbs {v : Val} {As : List RegionAbs} : ToAbsHLLC v As → ToAbs v As
  | .empty hplain => .empty hplain
  | .plain absId regions hplain => .plain absId regions hplain
  | .sumLeft hinner => .sumLeft hinner.toToAbs
  | .sumRight hinner => .sumRight hinner.toToAbs
  | .pair hl hr hdisj => .pair hl.toToAbs hr.toToAbs hdisj
  | .sharedBorrow absId regions ℓ => .sharedBorrow absId regions ℓ
  | .sharedLoan absId regions ℓ v => .sharedLoan absId regions ℓ v
  | .mutLoan absId regions ℓ τ => .mutLoan absId regions ℓ τ
  | .mutBorrow absId regions hnoBor hinner hfresh hsize hty =>
    .mutBorrow absId regions hnoBor hinner.toToAbs hfresh hsize hty

theorem toAbs_iff_nonempty_toAbsHLLC {v : Val} {As : List RegionAbs} :
    ToAbs v As ↔ Nonempty (ToAbsHLLC v As) :=
  ⟨ToAbs.exists_hllc, fun ⟨h⟩ => h.toToAbs⟩

theorem MergeAbs.toHLLC {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) :
    MergeAbsHLLC A₀ A₁ A := by
  induction h with
  | union A₀ A₁ absId => exact .union A₀ A₁ absId
  | mutCancel hvals₀ hvals₁ _ ih => exact .mutCancel hvals₀ hvals₁ ih
  | sharedCancel hloan hvals₁ _ ih => exact .sharedCancel hloan hvals₁ ih

theorem MergeAbsHLLC.toMergeAbs {A₀ A₁ A : RegionAbs} (h : MergeAbsHLLC A₀ A₁ A) :
    MergeAbs A₀ A₁ A := by
  induction h with
  | union A₀ A₁ absId => exact .union A₀ A₁ absId
  | mutCancel hvals₀ hvals₁ _ ih => exact .mutCancel hvals₀ hvals₁ ih
  | sharedCancel hloan hvals₁ _ ih => exact .sharedCancel hloan hvals₁ ih

theorem mergeAbs_iff_mergeAbsHLLC {A₀ A₁ A : RegionAbs} :
    MergeAbs A₀ A₁ A ↔ MergeAbsHLLC A₀ A₁ A :=
  ⟨MergeAbs.toHLLC, MergeAbsHLLC.toMergeAbs⟩

theorem RewriteBorrowShr.toHLLC {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .step ih hlook hupd huniq

theorem RewriteBorrowShrHLLC.toRewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .step ih hlook hupd huniq

theorem rewriteBorrowShr_iff_rewriteBorrowShrHLLC {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁ ↔ RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁ :=
  ⟨RewriteBorrowShr.toHLLC, RewriteBorrowShrHLLC.toRewriteBorrowShr⟩

theorem RewriteBorrowShrRes.toHLLC {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | stepShr _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  | stepRes _ hlook hupd huniq ih => exact .stepRes ih hlook hupd huniq

theorem RewriteBorrowShrResHLLC.toRewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | stepShr _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  | stepRes _ hlook hupd huniq ih => exact .stepRes ih hlook hupd huniq

theorem rewriteBorrowShrRes_iff_rewriteBorrowShrResHLLC {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁ ↔ RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁ :=
  ⟨RewriteBorrowShrRes.toHLLC, RewriteBorrowShrResHLLC.toRewriteBorrowShrRes⟩

theorem RewriteBorrowShrList.toHLLC {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrList splits Ω₀ Ω₁) :
    RewriteBorrowShrListHLLC splits Ω₀ Ω₁ := by
  induction h with
  | nil Ω => exact .nil Ω
  | cons hstep _ ih => exact .cons hstep.toHLLC ih

theorem RewriteBorrowShrListHLLC.toRewriteBorrowShrList {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrListHLLC splits Ω₀ Ω₁) :
    RewriteBorrowShrList splits Ω₀ Ω₁ := by
  induction h with
  | nil Ω => exact .nil Ω
  | cons hstep _ ih => exact .cons hstep.toRewriteBorrowShr ih

theorem rewriteBorrowShrList_iff_rewriteBorrowShrListHLLC {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} :
    RewriteBorrowShrList splits Ω₀ Ω₁ ↔ RewriteBorrowShrListHLLC splits Ω₀ Ω₁ :=
  ⟨RewriteBorrowShrList.toHLLC, RewriteBorrowShrListHLLC.toRewriteBorrowShrList⟩

theorem SharedReborrowVal.toHLLC {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    SharedReborrowValHLLC Ω v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
  | sym hplain hfresh hsize hty => exact .sym hplain hfresh hsize hty
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ hdisj ih_a ih_b => exact .pair ih_a ih_b hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem SharedReborrowValHLLC.toSharedReborrowVal {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowValHLLC Ω v v_k v_f splits) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
  | sym hplain hfresh hsize hty => exact .sym hplain hfresh hsize hty
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ hdisj ih_a ih_b => exact .pair ih_a ih_b hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem sharedReborrowVal_iff_sharedReborrowValHLLC {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} :
    SharedReborrowVal Ω v v_k v_f splits ↔ SharedReborrowValHLLC Ω v v_k v_f splits :=
  ⟨SharedReborrowVal.toHLLC, SharedReborrowValHLLC.toSharedReborrowVal⟩

/-! ## 2. Equivalence for State Refinement (`StateRel` ↔ `StateRelHLLC` ↔ `StateRelEnv`) -/

theorem StateRelHLLC.toStateRel {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k₁ k₀) : StateRel Ω₀ Ω₁ := by
  induction h with
  | refl Ω _ => exact .refl Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq =>
    exact .moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq
  | toAbs hget htoAbs hnodup hfresh =>
    exact .toAbs hget htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hemp huniq => exact .clearAbs hA hemp huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  | freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs =>
    exact .freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  | freshSharedBorrow hloan hfreshAnon => exact .freshSharedBorrow hloan hfreshAnon
  | reborrowSharedLoan hlook hreb hfreshLoan hfreshAbs hupd hnoLoanShr hrew hexhaust
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedLoan hlook hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew.toRewriteBorrowShrRes hexhaust hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absEndSharedLoan hA hlook hnoBor hupd huniq huniqA =>
    exact .absEndSharedLoan hA hlook hnoBor hupd huniq huniqA
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hreb hfreshLoan hfreshAbs hupd_loan hrew
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedBorrow hloan hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd_loan
      hrew.toRewriteBorrowShr hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absClearValue hA hvals hplain huniq => exact .absClearValue hA hvals hplain huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid

theorem StateRel.exists_hllc {Ω₀ Ω₁ : State} (k₁ : HLLC.Expr)
    (h : StateRel Ω₀ Ω₁) : ∃ k₀, StateRelHLLC Ω₀ Ω₁ k₁ k₀ := by
  induction h generalizing k₁ with
  | refl Ω => exact ⟨k₁, .refl Ω k₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k_mid, h₂⟩ := ih₂ k₁
    obtain ⟨k₀, h₁⟩ := ih₁ k_mid
    exact ⟨k₀, .trans h₁ h₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact ⟨_, .toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
  | moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq =>
    exact ⟨_, .moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq⟩
  | toAbs hget htoAbs hnodup hfresh =>
    exact ⟨_, .toAbs hget htoAbs.toHLLC hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨_, .mergeAbs hA₀ hA₁ hne hmerge.toHLLC huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hemp huniq => exact ⟨_, .clearAbs hA hemp huniq⟩
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact ⟨_, .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs⟩
  | freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs =>
    exact ⟨_, .freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact ⟨_, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
  | freshSharedBorrow hloan hfreshAnon =>
    exact ⟨_, .freshSharedBorrow hloan hfreshAnon⟩
  | reborrowSharedLoan hlook hreb hfreshLoan hfreshAbs hupd hnoLoanShr hrew hexhaust
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact ⟨_, .reborrowSharedLoan hlook hreb.toHLLC hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew.toHLLC hexhaust hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toHLLC⟩
  | absEndSharedLoan hA hlook hnoBor hupd huniq huniqA =>
    exact ⟨_, .absEndSharedLoan hA hlook hnoBor hupd huniq huniqA⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact ⟨_, .absEndDupSharedBorrow hA hvals hloan huniq⟩
  | reborrowSharedBorrow hloan hreb hfreshLoan hfreshAbs hupd_loan hrew
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact ⟨_, .reborrowSharedBorrow hloan hreb.toHLLC hfreshLoan hfreshAbs hupd_loan
      hrew.toHLLC hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toHLLC⟩
  | absClearValue hA hvals hplain huniq => exact ⟨_, .absClearValue hA hvals hplain huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨_, .absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact ⟨_, .absDeconstructSum hA hw hvals hplain huniq⟩
  | anonValue hfreshAnon hclear => exact ⟨_, .anonValue hfreshAnon hclear⟩
  | absPerm hA hperm huniq => exact ⟨_, .absPerm hA hperm huniq⟩
  | substLoan hfresh hvalid => exact ⟨_, .substLoan hfresh hvalid⟩

theorem StateRelEnv.toStateRel {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    StateRel S₀.Ω S₁.Ω := by
  induction h with
  | refl S => exact .refl S.Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq =>
    exact .moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq
  | toAbs hget htoAbs hnodup hfresh =>
    exact .toAbs hget htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hemp huniq => exact .clearAbs hA hemp huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  | freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs =>
    exact .freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  | freshSharedBorrow hloan hfreshAnon => exact .freshSharedBorrow hloan hfreshAnon
  | reborrowSharedLoan hlook hreb hfreshLoan hfreshAbs hupd hnoLoanShr hrew hexhaust
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedLoan hlook hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew.toRewriteBorrowShrRes hexhaust hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absEndSharedLoan hA hlook hnoBor hupd huniq huniqA =>
    exact .absEndSharedLoan hA hlook hnoBor hupd huniq huniqA
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hreb hfreshLoan hfreshAbs hupd_loan hrew
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedBorrow hloan hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd_loan
      hrew.toRewriteBorrowShr hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absClearValue hA hvals hplain huniq => exact .absClearValue hA hvals hplain huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid

theorem StateRel.exists_stateRelEnv {Ω₀ Ω₁ : State} (h : StateRel Ω₀ Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, StateRelEnv { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | refl Ω => exact ⟨ρ₀, .refl { Ω := Ω, ρ := ρ₀ }⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ρ_mid, h₁⟩ := ih₁ ρ₀
    obtain ⟨ρ₁, h₂⟩ := ih₂ ρ_mid
    exact ⟨ρ₁, .trans h₁ h₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact ⟨_, .toSymbolic (S_l := { Ω := _, ρ := ρ₀ }) hlook hplain hfresh hupd hsize hty huniq⟩
  | moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq =>
    exact ⟨_, .moveValue (S_l := { Ω := _, ρ := ρ₀ }) hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq⟩
  | toAbs hget htoAbs hnodup hfresh =>
    exact ⟨_, .toAbs (S_l := { Ω := _, ρ := ρ₀ }) hget htoAbs.toHLLC hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨_, .mergeAbs (S_l := { Ω := _, ρ := ρ₀ }) hA₀ hA₁ hne hmerge.toHLLC huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hemp huniq =>
    exact ⟨_, .clearAbs (S_l := { Ω := _, ρ := ρ₀ }) hA hemp huniq⟩
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact ⟨_, .freshMutLoan (S_l := { Ω := _, ρ := ρ₀ }) hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs⟩
  | freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs =>
    exact ⟨_, .freshSharedLoan (S_l := { Ω := _, ρ := ρ₀ }) hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact ⟨_, .reborrowMutBorrow (S_l := { Ω := _, ρ := ρ₀ }) hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
  | freshSharedBorrow hloan hfreshAnon =>
    exact ⟨_, .freshSharedBorrow (S_l := { Ω := _, ρ := ρ₀ }) hloan hfreshAnon⟩
  | reborrowSharedLoan hlook hreb hfreshLoan hfreshAbs hupd hnoLoanShr hrew hexhaust
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact ⟨_, .reborrowSharedLoan (S_l := { Ω := _, ρ := ρ₀ }) hlook hreb.toHLLC hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew.toHLLC hexhaust hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toHLLC⟩
  | absEndSharedLoan hA hlook hnoBor hupd huniq huniqA =>
    exact ⟨_, .absEndSharedLoan (S_l := { Ω := _, ρ := ρ₀ }) hA hlook hnoBor hupd huniq huniqA⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact ⟨_, .absEndDupSharedBorrow (S_l := { Ω := _, ρ := ρ₀ }) hA hvals hloan huniq⟩
  | reborrowSharedBorrow hloan hreb hfreshLoan hfreshAbs hupd_loan hrew
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact ⟨_, .reborrowSharedBorrow (S_l := { Ω := _, ρ := ρ₀ }) hloan hreb.toHLLC hfreshLoan hfreshAbs hupd_loan
      hrew.toHLLC hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toHLLC⟩
  | absClearValue hA hvals hplain huniq =>
    exact ⟨_, .absClearValue (S_l := { Ω := _, ρ := ρ₀ }) hA hvals hplain huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨_, .absDeconstructPair (S_l := { Ω := _, ρ := ρ₀ }) hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact ⟨_, .absDeconstructSum (S_l := { Ω := _, ρ := ρ₀ }) hA hw hvals hplain huniq⟩
  | anonValue hfreshAnon hclear =>
    exact ⟨_, .anonValue (S_l := { Ω := _, ρ := ρ₀ }) hfreshAnon hclear⟩
  | absPerm hA hperm huniq =>
    exact ⟨_, .absPerm (S_l := { Ω := _, ρ := ρ₀ }) hA hperm huniq⟩
  | substLoan hfresh hvalid =>
    exact ⟨_, .substLoan (S_l := { Ω := _, ρ := ρ₀ }) hfresh hvalid⟩

theorem StateRelMEnv.toStateRelM {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelM m S₀.Ω S₁.Ω := by
  induction h with
  | refl S => exact .refl S.Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq =>
    exact .moveValue hlook hnotInBor hnotInAbs hfreshAnon hupd hsize huniq
  | toAbs hget htoAbs hnodup hfresh => exact .toAbs hget htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hemp huniq => exact .clearAbs hA hemp huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  | freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs =>
    exact .freshSharedLoan hlook hnoMutBorBot hupd hfreshLoan huniq hnotInAbs
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  | freshSharedBorrow hloan hfreshAnon => exact .freshSharedBorrow hloan hfreshAnon
  | reborrowSharedLoan hlook hreb hfreshLoan hfreshAbs hupd hnoLoanShr hrew hexhaust
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedLoan hlook hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew.toRewriteBorrowShrRes hexhaust hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absEndSharedLoan hA hlook hnoBor hupd huniq huniqA =>
    exact .absEndSharedLoan hA hlook hnoBor hupd huniq huniqA
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hreb hfreshLoan hfreshAbs hupd_loan hrew
      hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀ hsplits_exhaust huniq hrewSplits =>
    exact .reborrowSharedBorrow hloan hreb.toSharedReborrowVal hfreshLoan hfreshAbs hupd_loan
      hrew.toRewriteBorrowShr hsplits_fresh hsplits_nodup hsplits_ne₁ hsplits_ne₀
      hsplits_exhaust huniq hrewSplits.toRewriteBorrowShrList
  | absClearValue hA hvals hplain huniq => exact .absClearValue hA hvals hplain huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid

/-! ## 3. Equivalence for Value Copy, Operands, Rvalues, and Arguments (`CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`) -/

theorem CopyValEnv.toCopyVal {m : SymMode} {S : EnvState} {v v' : Val}
    (h : CopyValEnv m S v v') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh => exact .sym hm hfresh

theorem CopyVal.toCopyValEnv {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') (ρ : HLLCEnv) : CopyValEnv m { Ω := Ω, ρ := ρ } v v' := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh => exact .sym hm hfresh

theorem CopyValHLLC.toCopyVal {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyValHLLC m Ω v v') : CopyVal m Ω v v' :=
  CopyValEnv.toCopyVal h

theorem CopyVal.toCopyValHLLC {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : CopyValHLLC m Ω v v' :=
  h.toCopyValEnv HLLCEnv.empty

theorem copyVal_iff_copyValHLLC {m : SymMode} {Ω : State} {v v' : Val} :
    CopyVal m Ω v v' ↔ CopyValHLLC m Ω v v' :=
  ⟨CopyVal.toCopyValHLLC, CopyValHLLC.toCopyVal⟩

theorem copyVal_iff_copyValEnv {m : SymMode} {S : EnvState} {v v' : Val} :
    CopyVal m S.Ω v v' ↔ CopyValEnv m S v v' :=
  ⟨fun h => (h.toCopyValEnv S.ρ), CopyValEnv.toCopyVal⟩

theorem EvalOpEnv.toEvalOp {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S₀ op v S₁) : EvalOp m S₀.Ω op v S₁.Ω := by
  induction h with
  | move hres hlook hmove hupd hsize => exact .move hres hlook hmove hupd hsize
  | copy hread hcopy => exact .copy hread hcopy.toCopyVal
  | const c => exact .const c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalOp.toEvalOpEnv {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (h : EvalOp m Ω₀ op v Ω₁) (ρ : HLLCEnv) :
    EvalOpEnv m { Ω := Ω₀, ρ := ρ } op v { Ω := Ω₁, ρ := ρ } := by
  induction h with
  | move hres hlook hmove hupd hsize =>
    exact .move (S := { Ω := _, ρ := ρ }) hres hlook hmove hupd hsize
  | copy hread hcopy =>
    exact .copy (S := { Ω := _, ρ := ρ }) hread (hcopy.toCopyValEnv ρ)
  | const c => exact .const (S := { Ω := _, ρ := ρ }) c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalOpHLLC.toEvalOp {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (h : EvalOpHLLC m Ω₀ op v Ω₁) : EvalOp m Ω₀ op v Ω₁ :=
  EvalOpEnv.toEvalOp h

theorem EvalOp.toEvalOpHLLC {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (h : EvalOp m Ω₀ op v Ω₁) : EvalOpHLLC m Ω₀ op v Ω₁ :=
  h.toEvalOpEnv HLLCEnv.empty

theorem evalOp_iff_evalOpHLLC {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val} :
    EvalOp m Ω₀ op v Ω₁ ↔ EvalOpHLLC m Ω₀ op v Ω₁ :=
  ⟨EvalOp.toEvalOpHLLC, EvalOpHLLC.toEvalOp⟩

theorem evalOp_iff_evalOpEnv {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val} :
    EvalOp m Ω₀ op v Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, EvalOpEnv m { Ω := Ω₀, ρ := ρ₀ } op v { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro heval ρ₀
    exact ⟨ρ₀, heval.toEvalOpEnv ρ₀⟩
  · intro h
    obtain ⟨_, heval⟩ := h HLLCEnv.empty
    exact heval.toEvalOp

@[simp]
theorem Val.isIntOrSymIntHLLC_eq (v : Val) : v.isIntOrSymIntHLLC = v.isIntOrSymInt := by
  cases v <;> rfl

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
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpArithSym hm hbop hop₀.toEvalOp hop₁.toEvalOp
      (by simpa using hv₀) (by simpa using hv₁) hsym hfresh
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpCmpSym hm hbop hop₀.toEvalOp hop₁.toEvalOp
      (by simpa using hv₀) (by simpa using hv₁) hsym hfresh
  | mutBorrow hres hlook hnoLoans hfresh hupd hsize =>
    exact .mutBorrow hres hlook hnoLoans hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact .reservedBorrow hres hlook hvalid hloan hupd

theorem EvalRval.toEvalRvalEnv {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (h : EvalRval m Ω₀ rv v Ω₁) (ρ : HLLCEnv) :
    EvalRvalEnv m { Ω := Ω₀, ρ := ρ } rv v { Ω := Ω₁, ρ := ρ } := by
  cases h with
  | op hop => exact .op (hop.toEvalOpEnv ρ)
  | unOpNeg hop => exact .unOpNeg (hop.toEvalOpEnv ρ)
  | unOpNot hop => exact .unOpNot (hop.toEvalOpEnv ρ)
  | unOpNegSym hm hop hfresh => exact .unOpNegSym hm (hop.toEvalOpEnv ρ) hfresh
  | unOpNotSym hm hop hfresh => exact .unOpNotSym hm (hop.toEvalOpEnv ρ) hfresh
  | binOpAdd hop₀ hop₁ => exact .binOpAdd (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
  | binOpSub hop₀ hop₁ => exact .binOpSub (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
  | binOpMul hop₀ hop₁ => exact .binOpMul (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
  | binOpLe hop₀ hop₁ => exact .binOpLe (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
  | binOpEq hop₀ hop₁ => exact .binOpEq (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpArithSym hm hbop (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
      (by simpa using hv₀) (by simpa using hv₁) hsym hfresh
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpCmpSym hm hbop (hop₀.toEvalOpEnv ρ) (hop₁.toEvalOpEnv ρ)
      (by simpa using hv₀) (by simpa using hv₁) hsym hfresh
  | mutBorrow hres hlook hnoLoans hfresh hupd hsize =>
    exact .mutBorrow (S := { Ω := _, ρ := ρ }) hres hlook hnoLoans hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact .sharedBorrow (S := { Ω := _, ρ := ρ }) hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact .reservedBorrow (S := { Ω := _, ρ := ρ }) hres hlook hvalid hloan hupd

theorem EvalRvalHLLC.toEvalRval {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (h : EvalRvalHLLC m Ω₀ rv v Ω₁) : EvalRval m Ω₀ rv v Ω₁ :=
  EvalRvalEnv.toEvalRval h

theorem EvalRval.toEvalRvalHLLC {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (h : EvalRval m Ω₀ rv v Ω₁) : EvalRvalHLLC m Ω₀ rv v Ω₁ :=
  h.toEvalRvalEnv HLLCEnv.empty

theorem evalRval_iff_evalRvalHLLC {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val} :
    EvalRval m Ω₀ rv v Ω₁ ↔ EvalRvalHLLC m Ω₀ rv v Ω₁ :=
  ⟨EvalRval.toEvalRvalHLLC, EvalRvalHLLC.toEvalRval⟩

theorem evalRval_iff_evalRvalEnv {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val} :
    EvalRval m Ω₀ rv v Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, EvalRvalEnv m { Ω := Ω₀, ρ := ρ₀ } rv v { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro heval ρ₀
    exact ⟨ρ₀, heval.toEvalRvalEnv ρ₀⟩
  · intro h
    obtain ⟨_, heval⟩ := h HLLCEnv.empty
    exact heval.toEvalRval

theorem EvalArgsEnv.toEvalArgs {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (h : EvalArgsEnv m S₀ ops vs S₁) : EvalArgs m S₀.Ω ops vs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hhead _ ih => exact .cons hhead.toEvalOp ih

theorem EvalArgs.toEvalArgsEnv {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (h : EvalArgs m Ω₀ ops vs Ω₁) (ρ : HLLCEnv) :
    EvalArgsEnv m { Ω := Ω₀, ρ := ρ } ops vs { Ω := Ω₁, ρ := ρ } := by
  induction h with
  | nil Ω => exact .nil { Ω := Ω, ρ := ρ }
  | cons hhead _ ih => exact .cons (hhead.toEvalOpEnv ρ) ih

theorem EvalArgsHLLC.toEvalArgs {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (h : EvalArgsHLLC m Ω₀ ops vs Ω₁) : EvalArgs m Ω₀ ops vs Ω₁ :=
  EvalArgsEnv.toEvalArgs h

theorem EvalArgs.toEvalArgsHLLC {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (h : EvalArgs m Ω₀ ops vs Ω₁) : EvalArgsHLLC m Ω₀ ops vs Ω₁ :=
  h.toEvalArgsEnv HLLCEnv.empty

theorem evalArgs_iff_evalArgsHLLC {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val} :
    EvalArgs m Ω₀ ops vs Ω₁ ↔ EvalArgsHLLC m Ω₀ ops vs Ω₁ :=
  ⟨EvalArgs.toEvalArgsHLLC, EvalArgsHLLC.toEvalArgs⟩

theorem evalArgs_iff_evalArgsEnv {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val} :
    EvalArgs m Ω₀ ops vs Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, EvalArgsEnv m { Ω := Ω₀, ρ := ρ₀ } ops vs { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro h ρ₀
    exact ⟨ρ₀, h.toEvalArgsEnv ρ₀⟩
  · intro h
    obtain ⟨_, heval⟩ := h HLLCEnv.empty
    exact heval.toEvalArgs

/-! ## 4. Equivalence for Reorganization (`ReleaseAbsVals`, `Reorg`, `ReorgStar`) -/

theorem ReleaseAbsVals.exists_hllc {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsVals Ω vs Ω') : Nonempty (ReleaseAbsValsHLLC Ω vs Ω') := by
  induction h with
  | nil Ω => exact ⟨.nil Ω⟩
  | plain hplain _ ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.plain hplain ih'⟩
  | sharedBorrow hloan _ ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.sharedBorrow hloan ih'⟩
  | mutBorrow hfreshAnon hfreshSym _ hsize hty hplain ih =>
    obtain ⟨ih'⟩ := ih
    exact ⟨.mutBorrow hfreshAnon hfreshSym ih' hsize hty hplain⟩

noncomputable def ReleaseAbsVals.toReleaseAbsValsHLLC {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsVals Ω vs Ω') : ReleaseAbsValsHLLC Ω vs Ω' :=
  Classical.choice h.exists_hllc

theorem ReleaseAbsValsHLLC.toReleaseAbsVals {Ω Ω' : State} {vs : List Val} :
    ReleaseAbsValsHLLC Ω vs Ω' → ReleaseAbsVals Ω vs Ω'
  | .nil Ω => .nil Ω
  | .plain hplain hrest => .plain hplain hrest.toReleaseAbsVals
  | .sharedBorrow hloan hrest => .sharedBorrow hloan hrest.toReleaseAbsVals
  | .mutBorrow hfreshAnon hfreshSym hrest hsize hty hplain =>
    .mutBorrow hfreshAnon hfreshSym hrest.toReleaseAbsVals hsize hty hplain

theorem releaseAbsVals_iff_nonempty_releaseAbsValsHLLC {Ω Ω' : State} {vs : List Val} :
    ReleaseAbsVals Ω vs Ω' ↔ Nonempty (ReleaseAbsValsHLLC Ω vs Ω') :=
  ⟨ReleaseAbsVals.exists_hllc, fun ⟨h⟩ => h.toReleaseAbsVals⟩

theorem ReorgHLLCM.toReorg {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : ReorgHLLCM m Ω₀ Ω₁ k₁ k₀) : Reorg m Ω₀ Ω₁ := by
  induction h with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfresh_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm hA hrel huniq =>
    exact .endAbstraction hm hA hrel.toReleaseAbsVals huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none _

theorem Reorg.exists_hllcM {m : SymMode} {Ω₀ Ω₁ : State} (k₁ : HLLC.Expr)
    (h : Reorg m Ω₀ Ω₁) : ∃ k₀, ReorgHLLCM m Ω₀ Ω₁ k₁ k₀ := by
  induction h generalizing k₁ with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact ⟨_, .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact ⟨_, .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact ⟨_, .endSharedLoan hlook hnoBor hupd hfresh_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact ⟨_, .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact ⟨_, .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq⟩
  | endAbstraction hm hA hrel huniq =>
    exact ⟨_, .endAbstraction hm hA hrel.toReleaseAbsValsHLLC huniq⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k_mid, h₂⟩ := ih₂ k₁
    obtain ⟨k₀, h₁⟩ := ih₁ k_mid
    exact ⟨k₀, .seq h₁ h₂⟩
  | none => exact ⟨k₁, .none⟩

theorem Reorg.exists_hllc {Ω₀ Ω₁ : State} (k₁ : HLLC.Expr)
    (h : Reorg .llbcSharp Ω₀ Ω₁) : ∃ k₀, ReorgHLLC Ω₀ Ω₁ k₁ k₀ :=
  h.exists_hllcM k₁

theorem ReorgHLLC.toReorg {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : ReorgHLLC Ω₀ Ω₁ k₁ k₀) : Reorg .llbcSharp Ω₀ Ω₁ :=
  ReorgHLLCM.toReorg h

theorem ReorgEnv.toReorg {m : SymMode} {S₀ S₁ : EnvState}
    (h : ReorgEnv m S₀ S₁) : Reorg m S₀.Ω S₁.Ω := by
  induction h with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfresh_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm hA hrel huniq =>
    exact .endAbstraction hm hA hrel.toReleaseAbsVals huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none _

theorem Reorg.exists_reorgEnv {m : SymMode} {Ω₀ Ω₁ : State}
    (h : Reorg m Ω₀ Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, ReorgEnv m { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact ⟨_, .endMutBorrow (S := { Ω := _, ρ := ρ₀ }) hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact ⟨_, .endSharedReservedBorrow (S := { Ω := _, ρ := ρ₀ }) hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfresh_abs huniq =>
    exact ⟨_, .endSharedLoan (S := { Ω := _, ρ := ρ₀ }) hlook hnoBor hupd hfresh_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact ⟨_, .activateReserved (S := { Ω := _, ρ := ρ₀ }) hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact ⟨_, .expandPair (S := { Ω := _, ρ := ρ₀ }) hm hlook hfresh₀ hfresh₁ hne hupd huniq⟩
  | endAbstraction hm hA hrel huniq =>
    exact ⟨_, .endAbstraction (S := { Ω := _, ρ := ρ₀ }) hm hA hrel.toReleaseAbsValsHLLC huniq⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨ρ_mid, h₁⟩ := ih₁ ρ₀
    obtain ⟨ρ₁, h₂⟩ := ih₂ ρ_mid
    exact ⟨ρ₁, .seq h₁ h₂⟩
  | none => exact ⟨ρ₀, .none⟩

theorem ReorgStarEnv.toReorgStar {m : SymMode} {S₀ S₁ : EnvState}
    (h : ReorgStarEnv m S₀ S₁) : ReorgStar m S₀.Ω S₁.Ω := by
  induction h with
  | refl S => exact .refl S.Ω
  | step hhead _ ih => exact .step hhead.toReorg ih

theorem ReorgStar.exists_reorgStarEnv {m : SymMode} {Ω₀ Ω₁ : State}
    (h : ReorgStar m Ω₀ Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, ReorgStarEnv m { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | refl Ω => exact ⟨ρ₀, .refl { Ω := Ω, ρ := ρ₀ }⟩
  | step hhead _ ih =>
    obtain ⟨ρ_mid, hhead'⟩ := hhead.exists_reorgEnv ρ₀
    obtain ⟨ρ₁, hrest'⟩ := ih ρ_mid
    exact ⟨ρ₁, .step hhead' hrest'⟩

theorem reorgStar_iff_reorgStarEnv {m : SymMode} {Ω₀ Ω₁ : State} :
    ReorgStar m Ω₀ Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, ReorgStarEnv m { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro h ρ₀
    exact h.exists_reorgStarEnv ρ₀
  · intro h
    obtain ⟨_, h'⟩ := h HLLCEnv.empty
    exact h'.toReorgStar

/-! ## 5. Equivalence for Operational Evaluation (`InitVars`, `PassArgs`, `DropVars`, `PopReturn`, `AssignWrite`, `AssignSwapVar`, `StepEvalStmt`) -/

theorem InitVarsEnv.toInitVars {S₀ S₁ : EnvState} {xs : List (Var × Ty)}
    (h : InitVarsEnv S₀ xs S₁) : InitVars S₀.Ω xs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hfresh _ ih => exact .cons hfresh ih

theorem InitVars.exists_initVarsEnv {Ω₀ Ω₁ : State} {xs : List (Var × Ty)}
    (h : InitVars Ω₀ xs Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, InitVarsEnv { Ω := Ω₀, ρ := ρ₀ } xs { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | nil Ω => exact ⟨ρ₀, .nil { Ω := Ω, ρ := ρ₀ }⟩
  | cons hfresh _ ih =>
    obtain ⟨ρ₁, hrest⟩ := ih _
    exact ⟨ρ₁, .cons (S := { Ω := _, ρ := ρ₀ }) hfresh hrest⟩

theorem initVars_iff_initVarsEnv {Ω₀ Ω₁ : State} {xs : List (Var × Ty)} :
    InitVars Ω₀ xs Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, InitVarsEnv { Ω := Ω₀, ρ := ρ₀ } xs { Ω := Ω₁, ρ := ρ₁ } :=
  ⟨fun h ρ₀ => h.exists_initVarsEnv ρ₀, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toInitVars⟩

theorem PassArgsEnv.toPassArgs {m : SymMode} {S₀ S₁ : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (h : PassArgsEnv m S₀ xs ops S₁) : PassArgs m S₀.Ω xs ops S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hop hfresh _ hsize hdisj ih =>
    exact .cons hop.toEvalOp hfresh ih hsize hdisj

theorem PassArgs.exists_passArgsEnv {m : SymMode} {Ω₀ Ω₁ : State} {xs : List (Var × Ty)} {ops : List Operand}
    (h : PassArgs m Ω₀ xs ops Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, PassArgsEnv m { Ω := Ω₀, ρ := ρ₀ } xs ops { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | nil Ω => exact ⟨ρ₀, .nil { Ω := Ω, ρ := ρ₀ }⟩
  | cons hop hfresh _ hsize hdisj ih =>
    obtain ⟨ρ₁, hrest⟩ := ih _
    exact ⟨ρ₁, .cons (hop.toEvalOpEnv ρ₀) hfresh hrest hsize hdisj⟩

theorem passArgs_iff_passArgsEnv {m : SymMode} {Ω₀ Ω₁ : State} {xs : List (Var × Ty)} {ops : List Operand} :
    PassArgs m Ω₀ xs ops Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, PassArgsEnv m { Ω := Ω₀, ρ := ρ₀ } xs ops { Ω := Ω₁, ρ := ρ₁ } :=
  ⟨fun h ρ₀ => h.exists_passArgsEnv ρ₀, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toPassArgs⟩

theorem DropVarsEnv.toDropVars {m : SymMode} {S₀ S₁ : EnvState} {xs : List (Var × Ty)}
    (h : DropVarsEnv m S₀ xs S₁) : DropVars m S₀.Ω xs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    exact .cons hres hlook hoverwrite hupd hfresh ih hsize_p

theorem DropVars.exists_dropVarsEnv {m : SymMode} {Ω₀ Ω₁ : State} {xs : List (Var × Ty)}
    (h : DropVars m Ω₀ xs Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, DropVarsEnv m { Ω := Ω₀, ρ := ρ₀ } xs { Ω := Ω₁, ρ := ρ₁ } := by
  induction h generalizing ρ₀ with
  | nil Ω => exact ⟨ρ₀, .nil { Ω := Ω, ρ := ρ₀ }⟩
  | cons hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    obtain ⟨ρ₁, hrest⟩ := ih _
    exact ⟨ρ₁, .cons (S₀ := { Ω := _, ρ := ρ₀ }) hres hlook hoverwrite hupd hfresh hrest hsize_p⟩

theorem dropVars_iff_dropVarsEnv {m : SymMode} {Ω₀ Ω₁ : State} {xs : List (Var × Ty)} :
    DropVars m Ω₀ xs Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, DropVarsEnv m { Ω := Ω₀, ρ := ρ₀ } xs { Ω := Ω₁, ρ := ρ₁ } :=
  ⟨fun h ρ₀ => h.exists_dropVarsEnv ρ₀, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toDropVars⟩

theorem PopReturnEnv.toPopReturn {m : SymMode} {S₀ S₁ : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S₁) : PopReturn m S₀.Ω retVar retTy dest S₁.Ω := by
  cases h with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .mk hmove.toEvalOp hres hlook hoverwrite hupd hfresh hsize_p hsize_v

theorem PopReturn.exists_popReturnEnv {m : SymMode} {Ω₀ Ω₁ : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturn m Ω₀ retVar retTy dest Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, PopReturnEnv m { Ω := Ω₀, ρ := ρ₀ } retVar retTy dest { Ω := Ω₁, ρ := ρ₁ } := by
  cases h with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact ⟨_, .mk (hmove.toEvalOpEnv ρ₀) hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩

theorem popReturn_iff_popReturnEnv {m : SymMode} {Ω₀ Ω₁ : State} {retVar : Var} {retTy : Ty} {dest : Place} :
    PopReturn m Ω₀ retVar retTy dest Ω₁ ↔
      ∀ ρ₀, ∃ ρ₁, PopReturnEnv m { Ω := Ω₀, ρ := ρ₀ } retVar retTy dest { Ω := Ω₁, ρ := ρ₁ } :=
  ⟨fun h ρ₀ => h.exists_popReturnEnv ρ₀, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toPopReturn⟩

theorem AssignWriteEnv.toAssignWrite {S₀ S₁ : EnvState} {p : Place} {v : Val}
    (h : AssignWriteEnv S₀ p v S₁) : AssignWrite S₀.Ω p v S₁.Ω := by
  cases h with
  | @mk h_hole v_p Ω₂ u hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact ⟨h_hole, v_p, Ω₂, u, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩

theorem AssignWrite.exists_assignWriteEnv {Ω₀ Ω₁ : State} {p : Place} {v : Val}
    (h : AssignWrite Ω₀ p v Ω₁) (ρ₀ : HLLCEnv) :
    ∃ ρ₁, AssignWriteEnv { Ω := Ω₀, ρ := ρ₀ } p v { Ω := Ω₁, ρ := ρ₁ } := by
  obtain ⟨h_hole, v_p, Ω₂, u, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩ := h
  exact ⟨_, .mk (S₁ := { Ω := Ω₀, ρ := ρ₀ }) hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩

theorem assignWrite_iff_assignWriteEnv {Ω₀ Ω₁ : State} {p : Place} {v : Val} :
    AssignWrite Ω₀ p v Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, AssignWriteEnv { Ω := Ω₀, ρ := ρ₀ } p v { Ω := Ω₁, ρ := ρ₁ } :=
  ⟨fun h ρ₀ => h.exists_assignWriteEnv ρ₀, fun h => let ⟨_, h'⟩ := h HLLCEnv.empty; h'.toAssignWrite⟩

theorem AssignSwapVarEnv.toAssignSwapVar {x : Var} {p : Place} {S_in S₃ : EnvState}
    (h : AssignSwapVarEnv x p S_in S₃) : AssignSwapVar x p S_in.Ω S₃.Ω := by
  cases h with
  | @mk v v_p S₁ h_hole Ω₂ hfresh hres hlook hoverwrite hupd hsize_p hsize_v =>
    exact ⟨v, S₁.Ω, h_hole, v_p, Ω₂, rfl, hfresh, hres, hlook, hoverwrite, hupd, rfl, hsize_p, hsize_v⟩

theorem AssignSwapVar.exists_assignSwapVarEnv {x : Var} {p : Place} {Ω_in Ω₃ : State}
    (h : AssignSwapVar x p Ω_in Ω₃) (ρ₁ : HLLCEnv) :
    ∃ ρ_in ρ₃, AssignSwapVarEnv x p { Ω := Ω_in, ρ := ρ_in } { Ω := Ω₃, ρ := ρ₃ } := by
  obtain ⟨v, Ω₁, h_hole, v_p, Ω₂, rfl, hfresh, hres, hlook, hoverwrite, hupd, rfl, hsize_p, hsize_v⟩ := h
  exact ⟨_, _, .mk (S₁ := { Ω := Ω₁, ρ := ρ₁ }) hfresh hres hlook hoverwrite hupd hsize_p hsize_v⟩

theorem assignSwapVar_iff_assignSwapVarEnv {x : Var} {p : Place} {Ω_in Ω₃ : State} :
    AssignSwapVar x p Ω_in Ω₃ ↔
      ∃ ρ_in ρ₃, AssignSwapVarEnv x p { Ω := Ω_in, ρ := ρ_in } { Ω := Ω₃, ρ := ρ₃ } :=
  ⟨fun h => h.exists_assignSwapVarEnv HLLCEnv.empty, fun ⟨_, _, h⟩ => h.toAssignSwapVar⟩

/-- Project a `StepResultEnv` to `StepResult` by projecting `S.Ω`. -/
def StepResultEnv.toStepResult : StepResultEnv → StepResult
  | .done r S => .done r S.Ω
  | .div => .div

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
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .assign hrv.toEvalRval hres hlook hoverwrite hupd hfresh hsize_p hsize_v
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

theorem StepEvalStmt.exists_stepEvalStmtEnv {m : SymMode} {prog : Prog} {n : Nat}
    {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt m prog n Ω s res) (ρ : HLLCEnv) :
    ∃ res_env : StepResultEnv,
      res_env.toStepResult = res ∧
      StepEvalStmtEnv m prog n { Ω := Ω, ρ := ρ } s res_env := by
  induction h generalizing ρ with
  | zero Ω s => exact ⟨.div, rfl, .zero { Ω := Ω, ρ := ρ } s⟩
  | reorg hreorg _ ih =>
    obtain ⟨ρ₁, hreorg'⟩ := hreorg.exists_reorgEnv ρ
    obtain ⟨res_env, hres, heval'⟩ := ih ρ₁
    exact ⟨res_env, hres, .reorg hreorg' heval'⟩
  | postReorg _ hreorg ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S₁ =>
      cases hres
      obtain ⟨ρ', hreorg'⟩ := hreorg.exists_reorgEnv S₁.ρ
      exact ⟨.done _ { Ω := _, ρ := ρ' }, rfl, .postReorg heval' hreorg'⟩
  | skip n Ω => exact ⟨.done .unit { Ω := Ω, ρ := ρ }, rfl, .skip n { Ω := Ω, ρ := ρ }⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀, hres₀, heval₀'⟩ := ih₀ ρ
    cases res₀ with
    | div => cases hres₀
    | done r₀ S₁ =>
      cases hres₀
      obtain ⟨res₁, hres₁, heval₁'⟩ := ih₁ S₁.ρ
      exact ⟨res₁, hres₁, .seqUnit heval₀' heval₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀, hres₀, heval₀'⟩ := ih₀ ρ
    cases res₀ with
    | div => cases hres₀
    | done r₀ S₁ =>
      cases hres₀
      exact ⟨.done _ S₁, rfl, .seqPropagate hr heval₀'⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀, hres₀, heval₀'⟩ := ih₀ ρ
    cases res₀ with
    | div => exact ⟨.div, rfl, .seqDiv heval₀'⟩
    | done _ _ => cases hres₀
  | ifTrue hcond _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    exact ⟨res_env, hres, .ifTrue (hcond.toEvalOpEnv ρ) heval'⟩
  | ifFalse hcond _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    exact ⟨res_env, hres, .ifFalse (hcond.toEvalOpEnv ρ) heval'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    exact ⟨res_env, hres, .matchSum (S := { Ω := _, ρ := ρ }) hread hbranch heval'⟩
  | output hread hcopy =>
    exact ⟨.done .unit { Ω := _, ρ := ρ }, rfl, .output (S := { Ω := _, ρ := ρ }) hread (hcopy.toCopyValEnv ρ)⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact ⟨.done .unit _, rfl,
      .assign (hrv.toEvalRvalEnv ρ) hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩
  | ret n Ω => exact ⟨.done .ret { Ω := Ω, ρ := ρ }, rfl, .ret n { Ω := Ω, ρ := ρ }⟩
  | panic n Ω => exact ⟨.done .panic { Ω := Ω, ρ := ρ }, rfl, .panic n { Ω := Ω, ρ := ρ }⟩
  | brk n Ω i => exact ⟨.done (.brk i) { Ω := Ω, ρ := ρ }, rfl, .brk n { Ω := Ω, ρ := ρ } i⟩
  | cont n Ω i => exact ⟨.done (.cont i) { Ω := Ω, ρ := ρ }, rfl, .cont n { Ω := Ω, ρ := ρ } i⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S' =>
      cases hres
      exact ⟨.done .unit S', rfl, .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S' =>
      cases hres
      exact ⟨.done (.brk _) S', rfl, .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁, hres₁, heval₁'⟩ := ih₁ ρ
    cases res₁ with
    | div => cases hres₁
    | done r₁ S₁ =>
      cases hres₁
      obtain ⟨res₂, hres₂, heval₂'⟩ := ih₂ S₁.ρ
      exact ⟨res₂, hres₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S' =>
      cases hres
      exact ⟨.done (.cont _) S', rfl, .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S' =>
      cases hres
      exact ⟨.done .panic S', rfl, .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => cases hres
    | done r S' =>
      cases hres
      exact ⟨.done .ret S', rfl, .loopReturn heval'⟩
  | loopDiv _ ih =>
    obtain ⟨res_env, hres, heval'⟩ := ih ρ
    cases res_env with
    | div => exact ⟨.div, rfl, .loopDiv heval'⟩
    | done _ _ => cases hres
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨ρ₁, hargs'⟩ := hargs.exists_passArgsEnv ρ
    obtain ⟨ρ₂, hinit'⟩ := hinit.exists_initVarsEnv ρ₁
    obtain ⟨res_body, hres_body, hbody'⟩ := ih ρ₂
    cases res_body with
    | div => cases hres_body
    | done r_body S₃ =>
      cases hres_body
      obtain ⟨ρ₄, hdrop'⟩ := hdrop.exists_dropVarsEnv S₃.ρ
      obtain ⟨ρ₅, hpop'⟩ := hpop.exists_popReturnEnv ρ₄
      exact ⟨.done .unit { Ω := _, ρ := ρ₅ }, rfl,
        .callRet hfd hargs' hinit' hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨ρ₁, hargs'⟩ := hargs.exists_passArgsEnv ρ
    obtain ⟨ρ₂, hinit'⟩ := hinit.exists_initVarsEnv ρ₁
    obtain ⟨res_body, hres_body, hbody'⟩ := ih ρ₂
    cases res_body with
    | div => cases hres_body
    | done r_body S₃ =>
      cases hres_body
      exact ⟨.done .panic S₃, rfl, .callPanic hfd hargs' hinit' hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨ρ₁, hargs'⟩ := hargs.exists_passArgsEnv ρ
    obtain ⟨ρ₂, hinit'⟩ := hinit.exists_initVarsEnv ρ₁
    obtain ⟨res_body, hres_body, hbody'⟩ := ih ρ₂
    cases res_body with
    | div => exact ⟨.div, rfl, .callDiv hfd hargs' hinit' hbody'⟩
    | done _ _ => cases hres_body

theorem StepEvalStmt.exists_done_stepEvalStmtEnv {m : SymMode} {prog : Prog} {n : Nat}
    {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (h : StepEvalStmt m prog n Ω s (.done r Ω')) (ρ : HLLCEnv) :
    ∃ ρ', StepEvalStmtEnv m prog n { Ω := Ω, ρ := ρ } s (.done r { Ω := Ω', ρ := ρ' }) := by
  obtain ⟨res_env, hres, heval⟩ := h.exists_stepEvalStmtEnv ρ
  cases res_env with
  | div => cases hres
  | done r' S' =>
    cases hres
    exact ⟨S'.ρ, heval⟩

theorem stepEvalStmt_iff_stepEvalStmtEnv {m : SymMode} {prog : Prog} {n : Nat}
    {Ω : State} {s : Stmt} {r : Outcome} {Ω' : State} :
    StepEvalStmt m prog n Ω s (.done r Ω') ↔
      ∀ ρ, ∃ ρ', StepEvalStmtEnv m prog n { Ω := Ω, ρ := ρ } s (.done r { Ω := Ω', ρ := ρ' }) := by
  constructor
  · intro heval ρ
    exact heval.exists_done_stepEvalStmtEnv ρ
  · intro h
    obtain ⟨_, heval⟩ := h HLLCEnv.empty
    exact heval.toStepEvalStmt

theorem diverges_iff_divergesEnv {m : SymMode} {prog : Prog} {Ω : State} {s : Stmt} :
    Diverges m prog Ω s ↔ ∀ ρ, DivergesEnv m prog { Ω := Ω, ρ := ρ } s := by
  constructor
  · intro hdiv ρ n
    obtain ⟨res_env, hres, heval⟩ := (hdiv n).exists_stepEvalStmtEnv ρ
    cases res_env with
    | div => exact heval
    | done _ _ => cases hres
  · intro hdiv n
    exact (hdiv HLLCEnv.empty n).toStepEvalStmt

/-! ## 6. Equivalence for Symbolic Call Instantiation (`ProjInput*`, `WellTypedArg`, `ProjOutput*`, `InitExtern*`, `InstSig`, `InitSym`, `FinalSym`, `FunBorrowSpec`) -/

theorem ProjInput.toHLLC {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (h : ProjInput ρ v τ v') : ProjInputHLLC ρ v τ v' := by
  induction h with
  | ignore hnoReg => exact .ignore hnoReg
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | shared hnoBor => exact .shared hnoBor
  | «mut» hnoBor => exact .mut hnoBor

theorem ProjInputHLLC.toProjInput {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (h : ProjInputHLLC ρ v τ v') : ProjInput ρ v τ v' := by
  induction h with
  | ignore hnoReg => exact .ignore hnoReg
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | shared hnoBor => exact .shared hnoBor
  | «mut» hnoBor => exact .mut hnoBor

theorem projInput_iff_projInputHLLC {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val} :
    ProjInput ρ v τ v' ↔ ProjInputHLLC ρ v τ v' :=
  ⟨ProjInput.toHLLC, ProjInputHLLC.toProjInput⟩

theorem ProjInputs.toHLLC {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val}
    (h : ProjInputs ρ vs τs vs') : ProjInputsHLLC ρ vs τs vs' := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih => exact .cons hhead.toHLLC ih

theorem ProjInputsHLLC.toProjInputs {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val}
    (h : ProjInputsHLLC ρ vs τs vs') : ProjInputs ρ vs τs vs' := by
  induction h with
  | nil => exact .nil
  | cons hhead _ ih => exact .cons hhead.toProjInput ih

theorem projInputs_iff_projInputsHLLC {ρ : RegionVar} {vs : List Val} {τs : List Ty} {vs' : List Val} :
    ProjInputs ρ vs τs vs' ↔ ProjInputsHLLC ρ vs τs vs' :=
  ⟨ProjInputs.toHLLC, ProjInputsHLLC.toProjInputs⟩

@[simp]
theorem Val.flattenProjInputHLLC_eq (v : Val) :
    v.flattenProjInputHLLC = v.flattenProjInput := by
  induction v with
  | ignored _ => rfl
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.flattenProjInputHLLC, Val.flattenProjInput, ih₀, ih₁]
  | _ => rfl

@[simp]
theorem Val.flattenProjInputHLLC_eq_fun :
    Val.flattenProjInputHLLC = Val.flattenProjInput :=
  funext Val.flattenProjInputHLLC_eq

theorem WellTypedArg.toHLLC {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : WellTypedArgHLLC Ω regions v τ := by
  induction h with
  | symbolic hnoBor hplain hsize hty => exact .symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty => exact .shared hmem hnoBor hloan hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty => exact .mut hmem hnoBor hplain hsize hty

theorem WellTypedArgHLLC.toWellTypedArg {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArgHLLC Ω regions v τ) : WellTypedArg Ω regions v τ := by
  induction h with
  | symbolic hnoBor hplain hsize hty => exact .symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty => exact .shared hmem hnoBor hloan hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty => exact .mut hmem hnoBor hplain hsize hty

theorem wellTypedArg_iff_wellTypedArgHLLC {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty} :
    WellTypedArg Ω regions v τ ↔ WellTypedArgHLLC Ω regions v τ :=
  ⟨WellTypedArg.toHLLC, WellTypedArgHLLC.toWellTypedArg⟩

theorem ProjOutput.toHLLC {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) : ProjOutputHLLC Ω τ v A := by
  induction h with
  | symbolic hnoBor hfresh => exact .symbolic hnoBor hfresh
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hnoBor hfreshSym hfreshLoan => exact .shared hnoBor hfreshSym hfreshLoan
  | «mut» hnoBor hfreshSym hfreshLoan => exact .mut hnoBor hfreshSym hfreshLoan

theorem ProjOutputHLLC.toProjOutput {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutputHLLC Ω τ v A) : ProjOutput Ω τ v A := by
  induction h with
  | symbolic hnoBor hfresh => exact .symbolic hnoBor hfresh
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hnoBor hfreshSym hfreshLoan => exact .shared hnoBor hfreshSym hfreshLoan
  | «mut» hnoBor hfreshSym hfreshLoan => exact .mut hnoBor hfreshSym hfreshLoan

theorem projOutput_iff_projOutputHLLC {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val} :
    ProjOutput Ω τ v A ↔ ProjOutputHLLC Ω τ v A :=
  ⟨ProjOutput.toHLLC, ProjOutputHLLC.toProjOutput⟩

theorem ProjOutputList.toHLLC {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (h : ProjOutputList Ω τs vs A) : ProjOutputListHLLC Ω τs vs A := by
  induction h with
  | nil => exact .nil
  | cons hhead _ hdisj ih => exact .cons hhead.toHLLC ih hdisj

theorem ProjOutputListHLLC.toProjOutputList {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (h : ProjOutputListHLLC Ω τs vs A) : ProjOutputList Ω τs vs A := by
  induction h with
  | nil => exact .nil
  | cons hhead _ hdisj ih => exact .cons hhead.toProjOutput ih hdisj

theorem projOutputList_iff_projOutputListHLLC {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val} :
    ProjOutputList Ω τs vs A ↔ ProjOutputListHLLC Ω τs vs A :=
  ⟨ProjOutputList.toHLLC, ProjOutputListHLLC.toProjOutputList⟩

theorem InitExtern.toHLLC {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (h : InitExtern Ω τ A) : InitExternHLLC Ω τ A := by
  induction h with
  | symbolic hnoBor => exact .symbolic hnoBor
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hnoBor hfreshLoan => exact .shared hnoBor hfreshLoan
  | «mut» hnoBor hfreshLoan => exact .mut hnoBor hfreshLoan

theorem InitExternHLLC.toInitExtern {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (h : InitExternHLLC Ω τ A) : InitExtern Ω τ A := by
  induction h with
  | symbolic hnoBor => exact .symbolic hnoBor
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hnoBor hfreshLoan => exact .shared hnoBor hfreshLoan
  | «mut» hnoBor hfreshLoan => exact .mut hnoBor hfreshLoan

theorem initExtern_iff_initExternHLLC {Ω : State} {τ : Ty} {A : RegionVar → List Val} :
    InitExtern Ω τ A ↔ InitExternHLLC Ω τ A :=
  ⟨InitExtern.toHLLC, InitExternHLLC.toInitExtern⟩

theorem InitExternList.toHLLC {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (h : InitExternList Ω τs A) : InitExternListHLLC Ω τs A := by
  induction h with
  | nil => exact .nil
  | cons hhead _ hdisj ih => exact .cons hhead.toHLLC ih hdisj

theorem InitExternListHLLC.toInitExternList {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (h : InitExternListHLLC Ω τs A) : InitExternList Ω τs A := by
  induction h with
  | nil => exact .nil
  | cons hhead _ hdisj ih => exact .cons hhead.toInitExtern ih hdisj

theorem initExternList_iff_initExternListHLLC {Ω : State} {τs : List Ty} {A : RegionVar → List Val} :
    InitExternList Ω τs A ↔ InitExternListHLLC Ω τs A :=
  ⟨InitExternList.toHLLC, InitExternListHLLC.toInitExternList⟩

theorem InstSig.toHLLC {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (h : InstSig Ω regions paramTys argVals retTy As v_out) :
    InstSigHLLC Ω regions paramTys argVals retTy As v_out := by
  cases h with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have htyped' : List.Forall₂ (WellTypedArgHLLC Ω regions) argVals paramTys :=
      htyped.imp (fun h => WellTypedArg.toHLLC h)
    have hin' : ∀ ρ ∈ regions, ProjInputsHLLC ρ argVals paramTys (A_in ρ) :=
      fun ρ hρ => (hin ρ hρ).toHLLC
    have hstep := InstSigHLLC.mk hlen hnodupAbs hfreshAbs htyped' hin' hout.toHLLC hshrValid hdisjOut
    simpa only [Val.flattenProjInputHLLC_eq_fun] using hstep

theorem InstSigHLLC.toInstSig {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (h : InstSigHLLC Ω regions paramTys argVals retTy As v_out) :
    InstSig Ω regions paramTys argVals retTy As v_out := by
  cases h with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have htyped' : List.Forall₂ (WellTypedArg Ω regions) argVals paramTys :=
      htyped.imp (fun h => WellTypedArgHLLC.toWellTypedArg h)
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ argVals paramTys (A_in ρ) :=
      fun ρ hρ => (hin ρ hρ).toProjInputs
    have hstep := InstSig.mk hlen hnodupAbs hfreshAbs htyped' hin' hout.toProjOutput hshrValid hdisjOut
    simpa only [← Val.flattenProjInputHLLC_eq_fun] using hstep

theorem instSig_iff_instSigHLLC {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val} :
    InstSig Ω regions paramTys argVals retTy As v_out ↔
      InstSigHLLC Ω regions paramTys argVals retTy As v_out :=
  ⟨InstSig.toHLLC, InstSigHLLC.toInstSig⟩

@[simp]
theorem State.bindVarsHLLC_eq (Ω : State) (vars : List (Var × Val)) :
    Ω.bindVarsHLLC vars = Ω.bindVars vars := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    exact ih (Ω.set (.var x) v)

@[simp]
theorem State.bindBotVarsHLLC_eq (Ω : State) (vars : List (Var × Ty)) :
    Ω.bindBotVarsHLLC vars = Ω.bindBotVars vars := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (Ω.set (.var x) (.bot τ))

@[simp]
theorem FunDecl.initSymStateHLLC_eq (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    fd.initSymStateHLLC paramVals A_in = fd.initSymState paramVals A_in := by
  simp [FunDecl.initSymStateHLLC, FunDecl.initSymState]

@[simp]
theorem FunDecl.finalSymStateHLLC_eq (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    fd.finalSymStateHLLC v_out A_sig = fd.finalSymState v_out A_sig := by
  simp [FunDecl.finalSymStateHLLC, FunDecl.finalSymState]

theorem InitSym.toHLLC {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    InitSymHLLC fd absIds A_ext paramVals Ω₀ := by
  cases h with
  | mk hlenAbs hnodupAbs hext hparams hdisj hA_in hnodupVars hnodupRegions =>
    rw [← FunDecl.initSymStateHLLC_eq]
    exact .mk hlenAbs hnodupAbs hext.toHLLC hparams.toHLLC hdisj hA_in hnodupVars hnodupRegions

theorem InitSymHLLC.toInitSym {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State}
    (h : InitSymHLLC fd absIds A_ext paramVals Ω₀) :
    InitSym fd absIds A_ext paramVals Ω₀ := by
  cases h with
  | mk hlenAbs hnodupAbs hext hparams hdisj hA_in hnodupVars hnodupRegions =>
    rw [FunDecl.initSymStateHLLC_eq]
    exact .mk hlenAbs hnodupAbs hext.toInitExternList hparams.toProjOutputList hdisj hA_in hnodupVars hnodupRegions

theorem initSym_iff_initSymHLLC {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State} :
    InitSym fd absIds A_ext paramVals Ω₀ ↔ InitSymHLLC fd absIds A_ext paramVals Ω₀ :=
  ⟨InitSym.toHLLC, InitSymHLLC.toInitSym⟩

theorem FinalSym.toHLLC {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State}
    (h : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSymHLLC fd absIds A_ext Ω₀ Ω' Ω₁ := by
  cases h with
  | mk hret₀ hret' hA_sig =>
    rw [← FunDecl.finalSymStateHLLC_eq]
    exact .mk hret₀.toHLLC hret'.toHLLC hA_sig

theorem FinalSymHLLC.toFinalSym {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State}
    (h : FinalSymHLLC fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ := by
  cases h with
  | mk hret₀ hret' hA_sig =>
    rw [FunDecl.finalSymStateHLLC_eq]
    exact .mk hret₀.toProjOutput hret'.toProjOutput hA_sig

theorem finalSym_iff_finalSymHLLC {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State} :
    FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ↔ FinalSymHLLC fd absIds A_ext Ω₀ Ω' Ω₁ :=
  ⟨FinalSym.toHLLC, FinalSymHLLC.toFinalSym⟩

/-! ## 7. Equivalence for Symbolic Evaluation (`SymEvalStmt` ↔ `SymEvalStmtHLLC`) -/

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
  · intro Ω Ω' op s₀ s₁ S K e hcond _ ih
    exact .ifTrue hcond.toEvalOp ih
  · intro Ω Ω' op s₀ s₁ S K e hcond _ ih
    exact .ifFalse hcond.toEvalOp ih
  · intro Ω Ω' op v σ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hcond hsym _ _ ih₀ ih₁
    exact .ifSymbolic hcond.toEvalOp hsym ih₀ ih₁
  · intro Ω p s₀ s₁ s v S K e hread hbranch _ ih
    exact .matchSum hread hbranch ih
  · intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁
    exact .matchSymbolic hread hsym hfresh₀ hfresh₁ ih₀ ih₁
  · intro Ω p v v' k hread hcopy
    exact .output hread hcopy.toCopyVal
  · intro Ω Ω' Ω'' p rv h v v_p u k hrv hres hlook hover hupd hfresh hsize_p hsize_v
    exact .assign hrv.toEvalRval hres hlook hover hupd hfresh hsize_p hsize_v
  · intro Ω k; exact .ret Ω
  · intro Ω k; exact .panic Ω
  · intro Ω i k; exact .brk Ω i
  · intro Ω i k; exact .cont Ω i
  · intro Ω s S_body S K_body K e_body _ _ ih_body ih_cont
    exact .loop ih_body ih_cont
  · intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u k
      hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v
    exact .callSymbolic hfd hargs.toEvalArgs hinst.toInstSig habs hres hlook hover hupd hfresh hsize_p hsize_v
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
  · intro Ω₀ Ω_inv s S_body S_exit S K_body K_exit K e_body e_loop accVars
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

/-! ## Helper Lemmas for List Splitting -/

theorem list_split_len {α : Type _} (l : List α) (n m : Nat) (hlen : l.length = n + m) :
    (l.take n).length = n ∧ (l.drop n).length = m ∧ l.take n ++ l.drop n = l := by
  have hle : n ≤ l.length := by omega
  refine ⟨by simp [hle], by simp [hlen], List.take_append_drop n l⟩

theorem list_singleton {α : Type _} (l : List α) (hlen : l.length = 1) :
    ∃ x, l = [x] := by
  match l with
  | [x] => exact ⟨x, rfl⟩
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

/-! ## Step Splitting Helpers for Branching Judgments -/

theorem symEvalStmtHLLC_ifSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    {K : List HLLC.Expr} (hK : K.length = (S₀ ++ S₁).length)
    (ih₀ : ∀ (K₀ : List HLLC.Expr), K₀.length = S₀.length →
      ∃ e₀, SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ e₁, SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
    ∃ e, SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) K e := by
  have ⟨hlen₀, hlen₁, hcat⟩ := list_split_len K S₀.length S₁.length (by simpa using hK)
  obtain ⟨e₀, he₀⟩ := ih₀ (K.take S₀.length) hlen₀
  obtain ⟨e₁, he₁⟩ := ih₁ (K.drop S₀.length) hlen₁
  have hstep := SymEvalStmtHLLC.ifSymbolic hcond.toEvalOpHLLC hsym he₀ he₁
  rw [hcat] at hstep
  exact ⟨_, hstep⟩

theorem symEvalStmtHLLC_matchSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    {K : List HLLC.Expr} (hK : K.length = (S₀ ++ S₁).length)
    (ih₀ : ∀ (K₀ : List HLLC.Expr), K₀.length = S₀.length →
      ∃ e₀, SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ e₁, SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
    ∃ e, SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K e := by
  have ⟨hlen₀, hlen₁, hcat⟩ := list_split_len K S₀.length S₁.length (by simpa using hK)
  obtain ⟨e₀, he₀⟩ := ih₀ (K.take S₀.length) hlen₀
  obtain ⟨e₁, he₁⟩ := ih₁ (K.drop S₀.length) hlen₁
  have hstep := SymEvalStmtHLLC.matchSymbolic
    hread hsym hfresh₀ hfresh₁ he₀ he₁
  rw [hcat] at hstep
  exact ⟨_, hstep⟩

theorem symEvalContHLLC_consUnit {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K : List HLLC.Expr} (hK : K.length = (S₁ ++ S_rest).length)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ k_unit, SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K₀_rest, K₀_rest.length = rest.length ∧
        SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∃ K₀, K₀.length = ((Outcome.unit, Ω) :: rest).length ∧
      SymEvalContHLLC prog prog_hllc ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) K K₀ := by
  have ⟨hlen₁, hlen_rest, hcat⟩ := list_split_len K S₁.length S_rest.length (by simpa using hK)
  obtain ⟨k_unit, hk₁⟩ := ih₁ (K.take S₁.length) hlen₁
  obtain ⟨K₀_rest, hlen₀, hrest⟩ := ih_rest (K.drop S₁.length) hlen_rest
  refine ⟨k_unit :: K₀_rest, by simp [hlen₀], ?_⟩
  have hstep := SymEvalContHLLC.consUnit hk₁ hrest
  rw [hcat] at hstep
  exact hstep

theorem symEvalLoopContHLLC_consContinueInner {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = (S_loop ++ S_rest).length)
    (ih_loop : ∀ (K_loop : List HLLC.Expr), K_loop.length = S_loop.length →
      ∃ e_loop, SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.cont 0, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) K K_body := by
  have ⟨hlen_loop, hlen_rest, hcat⟩ := list_split_len K S_loop.length S_rest.length (by simpa using hK)
  obtain ⟨e_loop, hloop⟩ := ih_loop (K.take S_loop.length) hlen_loop
  obtain ⟨K_exit_rest, hlen_exit, hrest⟩ := ih_rest (K.drop S_loop.length) hlen_rest
  refine ⟨e_loop :: K_exit_rest, by simp [hlen_exit], ?_⟩
  have hstep := SymEvalLoopContHLLC.consContinueInner hloop hrest
  rw [hcat] at hstep
  exact hstep

theorem symEvalContHLLC_consNonUnit {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    (hr : r ≠ .unit) {K : List HLLC.Expr} (hK : K.length = ((r, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K₀_rest, K₀_rest.length = rest.length ∧
        SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∃ K₀, K₀.length = ((r, Ω) :: rest).length ∧
      SymEvalContHLLC prog prog_hllc ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) K K₀ := by
  match K with
  | k :: K_rest =>
    obtain ⟨K₀_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K₀_rest, by simp [hlen_rest], .consNonUnit hr hrest⟩

theorem symEvalLoopContHLLC_consBreakInner {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.unit, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.brk 0, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consBreakInner hrest⟩

theorem symEvalLoopContHLLC_consBreakOuter {prog : Prog} {prog_hllc : HLLC.Prog}
    {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.brk i, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.brk (i + 1), Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consBreakOuter hrest⟩

theorem symEvalLoopContHLLC_consContinueOuter {prog : Prog} {prog_hllc : HLLC.Prog}
    {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.cont i, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.cont (i + 1), Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consContinueOuter hrest⟩

theorem symEvalLoopContHLLC_consPanic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.panic, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.panic, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consPanic hrest⟩

theorem symEvalLoopContHLLC_consReturn {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.ret, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.ret, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consReturn hrest⟩

/-! ## Completeness of HLLC Translation (`symEvalStmt_to_hllc`) -/

/-- Converse direction: any valid symbolic execution in LLBC# can be extracted to a
    corresponding HLLC expression for any continuation vector `K` of matching length. -/
theorem symEvalStmt_to_hllc {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr), K.length = S.length →
      ∃ e, SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ e, SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (fun S₀ s₁ S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ K₀, K₀.length = S₀.length ∧ SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (fun S_body s S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ K_body, K_body.length = S_body.length ∧ SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · intro Ω₀ Ω₁ s S hreorg _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    obtain ⟨e_reorg, hreorg_hllc⟩ := hreorg.exists_hllc e
    exact ⟨e_reorg, .reorg hreorg_hllc he⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .skip Ω k⟩
  · intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont prog_hllc K hK
    obtain ⟨K₀, hlen₀, hcont⟩ := ih_cont prog_hllc K hK
    obtain ⟨e₀, he₀⟩ := ih₀ prog_hllc K₀ hlen₀
    exact ⟨e₀, .seq he₀ hcont⟩
  · intro Ω Ω' op s₀ s₁ S hcond _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .ifTrue hcond.toEvalOpHLLC he⟩
  · intro Ω Ω' op s₀ s₁ S hcond _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .ifFalse hcond.toEvalOpHLLC he⟩
  · intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ prog_hllc K hK
    exact symEvalStmtHLLC_ifSymbolic hcond hsym hK (ih₀ prog_hllc) (ih₁ prog_hllc)
  · intro Ω p s₀ s₁ s v S hread hbranch _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .matchSum hread hbranch he⟩
  · intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ prog_hllc K hK
    exact symEvalStmtHLLC_matchSymbolic hread hsym hfresh₀ hfresh₁ hK (ih₀ prog_hllc) (ih₁ prog_hllc)
  · intro Ω p v v' hread hcopy prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .output hread hcopy.toCopyValHLLC⟩
  · intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hover hupd hfresh hsize_p hsize_v prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨_, .assign hrv.toEvalRvalHLLC hres hlook hover hupd hfresh hsize_p hsize_v⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .ret Ω k⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨.panic, .panic Ω k⟩
  · intro Ω i prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .brk Ω i k⟩
  · intro Ω i prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .cont Ω i k⟩
  · intro Ω s S_body S _ _ ih_body ih_cont prog_hllc K hK
    obtain ⟨K_body, hlen_body, hcont⟩ := ih_cont prog_hllc K hK
    obtain ⟨e_body, hbody⟩ := ih_body prog_hllc K_body hlen_body
    exact ⟨e_body, .loop hbody hcont⟩
  · intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨_, .callSymbolic hfd hargs.toEvalArgsHLLC hinst.toHLLC habs hres hlook hover hupd hfresh hsize_p hsize_v⟩
  · intro Ω s S₀ S _ hjoin hback ih prog_hllc K hK
    have hjoin_idx : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length) (k₀ : HLLC.Expr),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) k₀ := by
      intro i hi
      have hmem : (S₀[i]'hi) ∈ S₀ := List.getElem_mem hi
      obtain ⟨Ω₁, hmem', hrel⟩ := hjoin (S₀[i]'hi).1 (S₀[i]'hi).2 hmem
      generalize hd : ((S₀[i]'hi).1, Ω₁) = d at hmem'
      have ex_j := List.mem_iff_get.mp hmem'
      obtain ⟨j, heq⟩ := ex_j
      rw [← hd] at heq
      have heq_get : S[j.1]'j.2 = S.get j := rfl
      have heq2 : S[j.1]'j.2 = ((S₀[i]'hi).1, Ω₁) := by rw [heq_get, heq]
      have h1 : (S₀[i]'hi).1 = (S[j.1]'j.2).1 := by rw [heq2]
      have h2 : StateRel (S₀[i]'hi).2 (S[j.1]'j.2).2 := by rw [heq2]; exact hrel
      obtain ⟨k₀, hk₀⟩ := h2.exists_hllc (K[j.1]'(by omega))
      exact ⟨j.1, j.2, k₀, h1, hk₀⟩
    let K₀ := (List.finRange S₀.length).map (fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hjoin_idx i.1 i.2))))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    obtain ⟨e, he⟩ := ih prog_hllc K₀ hlen₀.symm
    refine ⟨e, .join he hlen₀ hK.symm ?_ ?_⟩
    · intro i hi
      let j := Classical.choose (hjoin_idx i hi)
      let hj := Classical.choose (Classical.choose_spec (hjoin_idx i hi))
      let k₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hjoin_idx i hi)))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hjoin_idx i hi)))
      have hK₀_i : K₀[i]'(by omega) = k₀ := by simp [K₀, k₀]
      refine ⟨j, hj, hspec.1, ?_⟩
      rw [hK₀_i]
      exact hspec.2
    · intro r Ω₁ hmem
      obtain ⟨Ω₀', hmem₀, hrel⟩ := hback r Ω₁ hmem
      obtain ⟨k₀, hk₀⟩ := hrel.exists_hllc (.val (.lit .unit))
      exact ⟨Ω₀', .val (.lit .unit), k₀, hmem₀, hk₀⟩
  · intro Ω₀ Ω_inv s S_body S_exit S hinit _ hinv hexit _ ih_body ih_cont prog_hllc K hK
    obtain ⟨K_exit, hlen_exit, hcont⟩ := ih_cont prog_hllc K hK
    let accVars := Ω_inv.loopAccVars
    have hbody_idx : ∀ (i : Nat) (hi : i < S_body.length),
        ∃ (k_b : HLLC.Expr),
          ((S_body[i]'hi).1 = .cont 0 ∧
            StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr accVars)) k_b) ∨
          (∃ (j : Nat) (hj : j < S_exit.length),
            S_body[i]'hi = S_exit[j]'hj ∧
            k_b = .inr (sumInj j S_exit.length (accTupleExpr accVars))) := by
      intro i hi
      rcases hinv (S_body[i]'hi).1 (S_body[i]'hi).2 (List.getElem_mem hi) with ⟨hr, hrel⟩ | hex
      · obtain ⟨k_b, hk_b⟩ := hrel.exists_hllc (.inl (accTupleExpr accVars))
        exact ⟨k_b, Or.inl ⟨hr, hk_b⟩⟩
      · obtain ⟨⟨j, hj⟩, heq⟩ := List.mem_iff_get.mp hex
        have hSj : S_exit[j]'hj = S_body[i]'hi := heq
        exact ⟨.inr (sumInj j S_exit.length (accTupleExpr accVars)),
          Or.inr ⟨j, hj, hSj.symm, rfl⟩⟩
    let K_body := (List.finRange S_body.length).map (fun i => Classical.choose (hbody_idx i.1 i.2))
    have hlen_body : K_body.length = S_body.length := by simp [K_body]
    obtain ⟨e_body, hbody⟩ := ih_body prog_hllc K_body hlen_body
    obtain ⟨e_loop, hinit_hllc⟩ := hinit.exists_hllc (buildLoopExpr accVars e_body K_exit)
    refine ⟨e_loop, .loopFixpoint hinit_hllc hbody hlen_body.symm ?_ hexit hcont⟩
    intro i hi
    have hspec := Classical.choose_spec (hbody_idx i hi)
    have hK_body_i : K_body[i]'(by omega) = Classical.choose (hbody_idx i hi) := by simp [K_body]
    rcases hspec with ⟨hr, hrel⟩ | ⟨j, hj, hSj, hk⟩
    · left
      rw [hK_body_i]
      exact ⟨hr, hrel⟩
    · right
      refine ⟨j, hj, hSj, ?_⟩
      rw [hK_body_i, hk]
  · intro Ω s S₀ S _ hreorg hback ih prog_hllc K hK
    have hreorg_idx : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length) (k₀ : HLLC.Expr),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) k₀ := by
      intro i hi
      have hmem : (S₀[i]'hi) ∈ S₀ := List.getElem_mem hi
      obtain ⟨Ω₁, hmem', hrel⟩ := hreorg (S₀[i]'hi).1 (S₀[i]'hi).2 hmem
      generalize hd : ((S₀[i]'hi).1, Ω₁) = d at hmem'
      have ex_j := List.mem_iff_get.mp hmem'
      obtain ⟨j, heq⟩ := ex_j
      rw [← hd] at heq
      have heq_get : S[j.1]'j.2 = S.get j := rfl
      have heq2 : S[j.1]'j.2 = ((S₀[i]'hi).1, Ω₁) := by rw [heq_get, heq]
      have h1 : (S₀[i]'hi).1 = (S[j.1]'j.2).1 := by rw [heq2]
      have h2 : Reorg .llbcSharp (S₀[i]'hi).2 (S[j.1]'j.2).2 := by rw [heq2]; exact hrel
      obtain ⟨k₀, hk₀⟩ := h2.exists_hllc (K[j.1]'(by omega))
      exact ⟨j.1, j.2, k₀, h1, hk₀⟩
    let K₀ := (List.finRange S₀.length).map (fun i =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hreorg_idx i.1 i.2))))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    obtain ⟨e, he⟩ := ih prog_hllc K₀ hlen₀.symm
    refine ⟨e, .postReorg he hlen₀ hK.symm ?_ ?_⟩
    · intro i hi
      let j := Classical.choose (hreorg_idx i hi)
      let hj := Classical.choose (Classical.choose_spec (hreorg_idx i hi))
      let k₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hreorg_idx i hi)))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreorg_idx i hi)))
      have hK₀_i : K₀[i]'(by omega) = k₀ := by simp [K₀, k₀]
      refine ⟨j, hj, hspec.1, ?_⟩
      rw [hK₀_i]
      exact hspec.2
    · intro r Ω₁ hmem
      obtain ⟨Ω₀', hmem₀, hrel⟩ := hback r Ω₁ hmem
      obtain ⟨k₀, hk₀⟩ := hrel.exists_hllc (.val (.lit .unit))
      exact ⟨Ω₀', .val (.lit .unit), k₀, hmem₀, hk₀⟩
  · intro s₁ prog_hllc K hK
    cases K with | nil => exact ⟨[], rfl, .nil s₁⟩ | cons _ _ => simp at hK
  · intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest prog_hllc K hK
    exact symEvalContHLLC_consUnit hK (ih₁ prog_hllc) (ih_rest prog_hllc)
  · intro r Ω rest S_rest s₁ hr _ ih_rest prog_hllc K hK
    exact symEvalContHLLC_consNonUnit hr hK (ih_rest prog_hllc)
  · intro s prog_hllc K hK
    cases K with | nil => exact ⟨[], rfl, .nil s⟩ | cons _ _ => simp at hK
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consBreakInner hK (ih_rest prog_hllc)
  · intro i Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consBreakOuter hK (ih_rest prog_hllc)
  · intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consContinueInner hK (ih_loop prog_hllc) (ih_rest prog_hllc)
  · intro i Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consContinueOuter hK (ih_rest prog_hllc)
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consPanic hK (ih_rest prog_hllc)
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consReturn hK (ih_rest prog_hllc)

/-! ## 8. Top-Level Equivalence Theorems (`StateRel`, `Reorg`, `SymEvalStmt`, `BorrowChecks`) -/

/-- State refinement `StateRel` is equivalent to `StateRelHLLC` for any continuation `k`. -/
theorem stateRel_to_hllc {Ω₀ Ω₁ : State} (hrel : StateRel Ω₀ Ω₁) (k : HLLC.Expr) :
    ∃ e, StateRelHLLC Ω₀ Ω₁ k e :=
  hrel.exists_hllc k

theorem stateRel_of_hllc {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω₀ Ω₁ k e) :
    StateRel Ω₀ Ω₁ :=
  hrel.toStateRel

theorem stateRel_iff_stateRelHLLC {Ω₀ Ω₁ : State} :
    StateRel Ω₀ Ω₁ ↔ ∃ k e, StateRelHLLC Ω₀ Ω₁ k e := by
  constructor
  · intro hrel
    obtain ⟨e, he⟩ := hrel.exists_hllc (.val (.lit .unit))
    exact ⟨.val (.lit .unit), e, he⟩
  · rintro ⟨_, _, hrel⟩
    exact hrel.toStateRel

theorem stateRel_iff_stateRelEnv {Ω₀ Ω₁ : State} :
    StateRel Ω₀ Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, StateRelEnv { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro hrel ρ₀
    exact hrel.exists_stateRelEnv ρ₀
  · intro h
    obtain ⟨_, hrel_env⟩ := h HLLCEnv.empty
    exact hrel_env.toStateRel

/-- Reorganization `Reorg` is equivalent to `ReorgHLLCM` for any continuation `k`. -/
theorem reorg_to_hllcM {m : SymMode} {Ω₀ Ω₁ : State} (hreorg : Reorg m Ω₀ Ω₁) (k : HLLC.Expr) :
    ∃ e, ReorgHLLCM m Ω₀ Ω₁ k e :=
  hreorg.exists_hllcM k

theorem reorg_of_hllcM {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e) :
    Reorg m Ω₀ Ω₁ :=
  hreorg.toReorg

theorem reorg_iff_reorgHLLCM {m : SymMode} {Ω₀ Ω₁ : State} :
    Reorg m Ω₀ Ω₁ ↔ ∃ k e, ReorgHLLCM m Ω₀ Ω₁ k e := by
  constructor
  · intro hreorg
    obtain ⟨e, he⟩ := hreorg.exists_hllcM (.val (.lit .unit))
    exact ⟨.val (.lit .unit), e, he⟩
  · rintro ⟨_, _, hreorg⟩
    exact hreorg.toReorg

theorem reorg_iff_reorgHLLC {Ω₀ Ω₁ : State} :
    Reorg .llbcSharp Ω₀ Ω₁ ↔ ∃ k e, ReorgHLLC Ω₀ Ω₁ k e :=
  reorg_iff_reorgHLLCM

theorem reorg_iff_reorgEnv {m : SymMode} {Ω₀ Ω₁ : State} :
    Reorg m Ω₀ Ω₁ ↔ ∀ ρ₀, ∃ ρ₁, ReorgEnv m { Ω := Ω₀, ρ := ρ₀ } { Ω := Ω₁, ρ := ρ₁ } := by
  constructor
  · intro hreorg ρ₀
    exact hreorg.exists_reorgEnv ρ₀
  · intro h
    obtain ⟨_, hreorg_env⟩ := h HLLCEnv.empty
    exact hreorg_env.toReorg

/-- Equivalence between standard LLBC# symbolic evaluation `SymEvalStmt`
    and the HLLC-extracting symbolic evaluation `SymEvalStmtHLLC`. -/
theorem symEvalStmt_iff_symEvalStmtHLLC {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} :
    SymEvalStmt prog Ω s S ↔ ∃ prog_hllc K e, SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  constructor
  · intro heval
    have hlen : (List.replicate S.length (HLLC.Expr.val (.lit .unit))).length = S.length := by simp
    obtain ⟨e, heval_hllc⟩ := symEvalStmt_to_hllc heval [] (List.replicate S.length (.val (.lit .unit))) hlen
    exact ⟨[], List.replicate S.length (.val (.lit .unit)), e, heval_hllc⟩
  · rintro ⟨prog_hllc, K, e, heval_hllc⟩
    exact symEvalStmt_of_hllc heval_hllc

theorem borrowChecks_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecks prog fd := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, _hlen, _, _, _, _, hres⟩ := hbc
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, hinit.toInitSym, symEvalStmt_of_hllc heval, ?_⟩
  intro res hmem
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp hmem
  rcases hres i hi with ⟨Ω', hpanic⟩ | ⟨Ω', Ω₁, hret, hfinal, hrel⟩
  · exact Or.inl ⟨Ω', hpanic⟩
  · exact Or.inr ⟨Ω', Ω₁, hret, hfinal.toFinalSym, hrel.toStateRel⟩

/-- Any function `fd` that borrow-checks in LLBC# (`BorrowChecks prog fd`) can be translated
    to an HLLC function declaration `fd_hllc` satisfying `BorrowChecksHLLC prog prog_hllc fd fd_hllc`. -/
theorem borrowChecks_to_hllc {prog : Prog} {fd : FunDecl}
    (hbc : BorrowChecks prog fd) (prog_hllc : HLLC.Prog) :
    ∃ fd_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval, hres⟩ := hbc
  have hbranch : ∀ (i : Nat) (hi : i < S.length),
      ∃ (k : HLLC.Expr),
        (∃ Ω', S[i]'hi = (.panic, Ω')) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymHLLC fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) k) := by
    intro i hi
    rcases hres (S[i]'hi) (List.getElem_mem hi) with ⟨Ω', hp⟩ | ⟨Ω', Ω₁, hr, hfin, hrel⟩
    · exact ⟨.panic, Or.inl ⟨Ω', hp⟩⟩
    · obtain ⟨k, hk⟩ := hrel.exists_hllc (finalContHLLC fd absIds)
      exact ⟨k, Or.inr ⟨Ω', Ω₁, hr, hfin.toHLLC, hk⟩⟩
  let K := (List.finRange S.length).map (fun i => Classical.choose (hbranch i.1 i.2))
  have hlen : K.length = S.length := by simp [K]
  obtain ⟨e_body, heval_hllc⟩ := symEvalStmt_to_hllc heval prog_hllc K hlen
  let fd_hllc : HLLC.FunDecl := {
    name := fd.name
    params := fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ))
    retTy := eraseReturnTy fd
    body := initSymWrapHLLC fd absIds paramVals e_body
  }
  refine ⟨fd_hllc, absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit.toHLLC, heval_hllc, hlen.symm, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  have hspec := Classical.choose_spec (hbranch i hi)
  have hK_i : K[i]'(by omega) = Classical.choose (hbranch i hi) := by simp [K]
  rw [hK_i]
  exact hspec

theorem borrowChecks_iff_borrowChecksHLLC {prog : Prog} {fd : FunDecl} :
    BorrowChecks prog fd ↔ ∃ prog_hllc fd_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  constructor
  · intro hbc
    obtain ⟨fd_hllc, hbc_hllc⟩ := borrowChecks_to_hllc hbc []
    exact ⟨[], fd_hllc, hbc_hllc⟩
  · rintro ⟨_, _, hbc_hllc⟩
    exact borrowChecks_of_borrowChecksHLLC hbc_hllc

end LeanDev.LLBCSharp
