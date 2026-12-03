import LeanDev.LLBCSharp.IrisWP.StateRelSoundProj
import LeanDev.LLBCSharp.IrisWP.LLBCBridgeRules

/-!
# `StateRelITree` Soundness (`StateRelSound`)

Bridges `StateRelITree` state refinement steps (`Ω_l ≤ Ω_r`, `k_r ↦ k_l`) to Iris soundness
over `ReorgWF` + `OwnStateFrame` and `ITree.Iris.wpMWith`.
-/

namespace LeanDev.LLBCSharp

/-- Non-nested fragment of `StateRelITree` (excluding `.mergeAbsWaits` and `.joinNestedMutBor`). -/
inductive StateRelITree.IsNonNested {E : LeanDev.ITree.Effect} {R : Type} :
    ∀ {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R}, StateRelITree Ω₀ Ω₁ k₁ k₀ → Prop where
  | refl (Ω : State) (k : ContITree E R) :
      IsNonNested (.refl (E := E) (R := R) Ω k)
  | trans {Ω₀ Ω₁ Ω₂ : State} {k₀ k₁ k₂ : ContITree E R}
      {h₀₁ : StateRelITree Ω₀ Ω₁ k₁ k₀} {h₁₂ : StateRelITree Ω₁ Ω₂ k₂ k₁}
      (hnn₀₁ : IsNonNested h₀₁) (hnn₁₂ : IsNonNested h₁₂) :
      IsNonNested (.trans h₀₁ h₁₂)
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof) (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l) :
      IsNonNested (.toSymbolic (k_r := k_r) hlook hplain hfresh hupd he hsize hty huniq)
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof) (hnotBot : v.isBot = Bool.false)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ) :
      IsNonNested (.moveValue (k_r := k_r) hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r k_l : ContITree E R}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbsITree
        (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => LeanDev.ITree.ITree.panic)
        v As k_r k_l)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true) :
      IsNonNested (.toAbs hlook htoAbs hnodup hfresh hnonNested)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree E R}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsITree A₀ A₁ A k_r k_l)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
      (hnoUncancMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
          A.containsLoanMut ℓ = Bool.false)
      (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
        AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
        AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
          AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
          AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
      (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true)
      (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
          A.containsLoanMut ℓ = Bool.true)
      (hwaits₀ : A₀.waitsOn = [])
      (hwaits₁ : A₁.waitsOn = [])
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
      (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
      (hchild₀ : A₀.childOutTys = [])
      (hchild₁ : A₁.childOutTys = []) :
      IsNonNested (.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut
        hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hnoWaiter
        hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁)
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [])
      (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.clearAbs (k_r := k_r) hA hempty hwaits hnoWaiter huniq)
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
      (hnotInShr : h.insideSharedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ)
      (hhasAddr : h.hasLLBCAddr = Bool.true) :
      IsNonNested (.freshMutLoan (k_r := k_r) hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr)
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
      (huniq : h.UniqueAbsIn Ω_l)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
      (hcan : v.canTakeImmBor = Bool.true)
      (hnotInShr : h.insideSharedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hhasAddr : h.hasLLBCAddr = Bool.true) :
      IsNonNested (.freshSharedLoan (k_r := k_r) hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
      (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
      (hnotInShr : h.insideSharedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false) :
      IsNonNested (.reborrowMutBorrow (k_r := k_r) hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs)
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none)
      (he : HoleOrValITree Ω_l h v f_v)
      (hty : EqUpToRegions v.ty τ) :
      IsNonNested (.freshSharedBorrow (k_r := k_r) hlook hfreshAnon he hty)
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (he : HoleOrValITree Ω_l h_loan v f_v)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
      (hnodupInner : v.allLoansShr.Nodup)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
      (huniq : h_loan.UniqueAbsIn Ω_l)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
      (hnodupSplits : (splits.map Prod.snd).Nodup)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
      IsNonNested (.reborrowSharedLoan (k_r := k_r) (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
        hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : ContITree E R}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l) :
      IsNonNested (.absEndSharedLoan (k_r := k_r) hinAbs hlook hnoBor hupd hfreshLoan huniq)
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty}
      {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absEndDupSharedBorrow (k_r := k_r) hA hvals hloan huniq)
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValITree Ω_l h_loan v f_v)
      (hnodupInner : v.allLoansShr.Nodup)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
      (huniq : h_loan.UniqueAbsIn Ω_l)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
      (hnodupSplits : (splits.map Prod.snd).Nodup)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r) :
      IsNonNested (.reborrowSharedBorrow (k_r := k_r) (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd
        hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absClearValue (k_r := k_r) hA hplain hvals huniq)
  | absClearSymB {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val}
      {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.symB σ τ] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absClearSymB (k_r := k_r) hA hvals huniq)
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true) (hplain₁ : v₁.hasNoBorrows = Bool.true)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absDeconstructPair (k_r := k_r) hA hvals hplain₀ hplain₁ huniq)
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absDeconstructSum (k_r := k_r) hA hw hvals hplain huniq)
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val} {k_r : ContITree E R}
      {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true)
      (he : TranslateValITree Ω_l v f_v) :
      IsNonNested (.anonValue (k_r := k_r) hfreshAnon hclear he)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absPerm (k_r := k_r) hA hperm huniq)
  | absPermProjs {Ω_l : State} {A : RegionAbs} {projs' : List AbsProj} {k_r : ContITree E R}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.projs.Perm projs')
      (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
      (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      IsNonNested (.absPermProjs (k_r := k_r) hA hperm huniqKp hpendNodup huniq)
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : ContITree E R}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      IsNonNested (.substLoan (k_r := k_r) hfresh hvalid)
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {k_r : ContITree E R}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
      IsNonNested (.botCongr (k_r := k_r) hlook hupd hty huniq hnotInBor)
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {k_r : ContITree E R}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
      (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
      IsNonNested (.borrowCongr (k_r := k_r) hv hlook hupd hty huniq hnotInBor)
  | toSymbolicWithBorrows {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      {k_r : ContITree E R} {f_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
      (hlook : Ω_l.lookup h = some v) (hmove : v.canMove = Bool.true)
      (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true) (hflat : τ.flatMut = Bool.true)
      (hhb : τ.hasBorrows = Bool.true) (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false) (hfreshSym : Ω_l.FreshSym σ)
      (hfreshAbs : Ω_l.FreshAbsId absId) (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
      (htoAbs : ToAbs v As) (he : HoleOrValITree Ω_l h v f_v)
      (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
      (huniq : h.UniqueAbsIn Ω_l) (hnoRefInRef : τ.noRefInRef = Bool.true)
      (hnoSymB : v.hasNoSymB = Bool.true) (haddr : h.hasLLBCAddr = Bool.true)
      (hnr : τ.noRawPtrRegions = Bool.true) :
      IsNonNested (.toSymbolicWithBorrows (k_r := k_r) (regions := regions) hlook hmove hmutPlain hflat hhb
        hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs he hsize hty huniq hnoRefInRef hnoSymB haddr hnr)
  | substSymB {Ω_l : State} {σ_new σ_old : SymId} {k_r : ContITree E R}
      (hbound : Ω_l.containsSym σ_old = Bool.true) (hfresh : Ω_l.FreshSym σ_new)
      (hvals : Ω_l.hasValsSym σ_old = Bool.true) :
      IsNonNested (.substSymB (k_r := k_r) hbound hfresh hvals)
  | congr {Ω_l Ω_r : State} {k_r k_l k_l' : ContITree E R}
      {hrel : StateRelITree Ω_l Ω_r k_r k_l} (hnn : IsNonNested hrel)
      (heq : ∀ ρ, k_l' ρ = k_l ρ) :
      IsNonNested (.congr hrel heq)

private theorem ToAbs.noPendingProjs {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl A h
    · exact ihr A h
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp; exact ih B hB p hpB
  | symB _ _ _ _ _ _ =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl

private theorem ToAbs.noWaitsOn {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, A.waitsOn = [] := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _
  | mutBorrow _ _ _ _ _ _ _ _ | symB _ _ _ _ _ _ =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl A h
    · exact ihr A h

private theorem MergeAbs.noPendingProjs {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hnp₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnp₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false) :
    ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction hm with
  | union =>
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact hnp₀ p h
    · exact hnp₁ p h
  | mutCancel _ _ _ ih => exact ih hnp₀ hnp₁
  | sharedCancel _ _ _ ih => exact ih hnp₀ hnp₁
  | projCancel hp₀ hp₁ _ _ _ ih =>
    refine ih (fun p hp => hnp₀ p ?_) (fun p hp => hnp₁ p ?_)
    · rw [hp₀]; rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · rw [hp₁]; rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h

private theorem MergeAbs.noWaitsOn {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hw₀ : A₀.waitsOn = []) (hw₁ : A₁.waitsOn = []) : A.waitsOn = [] := by
  induction hm with
  | union => simp [hw₀, hw₁]; rfl
  | mutCancel _ _ _ ih => exact ih hw₀ hw₁
  | sharedCancel _ _ _ ih => exact ih hw₀ hw₁
  | projCancel _ _ _ _ _ ih => exact ih hw₀ hw₁

private theorem state_abs_map_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem state_abs_map_waitsOn_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.waitsOn = Ω.abs.map RegionAbs.waitsOn := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem RewriteBorrowShr.abs_map_projs {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction h with
  | refl => rfl
  | step _ _ hupd _ ih => exact (state_abs_map_projs_update hupd).trans ih

private theorem RewriteBorrowShr.abs_map_waitsOn {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.waitsOn = Ω₀.abs.map RegionAbs.waitsOn := by
  induction h with
  | refl => rfl
  | step _ _ hupd _ ih => exact (state_abs_map_waitsOn_update hupd).trans ih

private theorem RewriteBorrowShrRes.abs_map_projs {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction h with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact (state_abs_map_projs_update hupd).trans ih

private theorem RewriteBorrowShrRes.abs_map_waitsOn {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.waitsOn = Ω₀.abs.map RegionAbs.waitsOn := by
  induction h with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact (state_abs_map_waitsOn_update hupd).trans ih

private theorem RewriteBorrowShrList.abs_map_projs {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrList splits Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans hs.abs_map_projs

private theorem RewriteBorrowShrList.abs_map_waitsOn {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrList splits Ω₀ Ω₁) :
    Ω₁.abs.map RegionAbs.waitsOn = Ω₀.abs.map RegionAbs.waitsOn := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans hs.abs_map_waitsOn

theorem StateRelITree.IsNonNested.preserves_noPendingProjs {E : LeanDev.ITree.Effect} {R : Type}
    {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R} {hrel : StateRelITree Ω₀ Ω₁ k₁ k₀}
    (hnn : hrel.IsNonNested)
    (hnp : ∀ A ∈ Ω₀.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction hnn with
  | refl => exact hnp
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hnp)
  | congr _ _ ih => exact ih hnp
  | toSymbolic _ _ _ hupd _ _ _ _ | freshSharedLoan _ _ hupd _ _ _ _ _ _ _
  | absEndSharedLoan _ _ _ hupd _ _ | botCongr _ hupd _ _ _ | borrowCongr _ _ hupd _ _ _ =>
    intro A hA
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (state_abs_map_projs_update hupd ▸ List.mem_map_of_mem hA)
    rw [← hpeq]; exact hnp A₀ hA₀
  | moveValue _ _ _ _ hupd _ _ _ _ _ | freshMutLoan _ _ hupd _ _ _ _ _ _ _
  | reborrowMutBorrow _ _ hupd _ _ _ _ _ _ _ =>
    intro A hA
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (state_abs_map_projs_update hupd ▸ List.mem_map_of_mem hA)
    rw [← hpeq]; exact hnp A₀ hA₀
  | freshSharedBorrow _ _ _ _ | anonValue _ _ _ => exact hnp
  | clearAbs _ _ _ _ _ =>
    intro A hA; simp only [State.removeAbs, List.mem_filter] at hA; exact hnp A hA.1
  | absClearValue _ _ _ _ | absClearSymB _ _ _ | absDeconstructPair _ _ _ _ _
  | absDeconstructSum _ _ _ _ _ | absEndDupSharedBorrow _ _ _ _ | absPerm _ _ _ =>
    intro B hB p hp
    simp only [State.updateAbsVals, List.mem_map] at hB
    obtain ⟨A₀, hA₀, rfl⟩ := hB
    split at hp <;> exact hnp A₀ hA₀ p hp
  | @absPermProjs _ A projs' _ hA hperm _ _ _ =>
    intro B hB p hp
    simp only [State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨A₀, hA₀, rfl⟩ := hB
    split at hp
    · exact hnp A (List.mem_of_find?_eq_some hA) p (hperm.mem_iff.mpr hp)
    · exact hnp A₀ hA₀ p hp
  | substLoan _ _ =>
    intro B hB p hp
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have h := hnp A₀ hA₀ p₀ hp₀
    cases p₀ <;> exact h
  | substSymB _ _ _ =>
    intro B hB p hp
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have h := hnp A₀ hA₀ p₀ hp₀
    cases p₀ <;> exact h
  | toAbs _ htoAbs _ _ _ =>
    intro B hB p hp
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact hnp B hB₀ p hp
    · exact ToAbs.noPendingProjs htoAbs.toToAbs B hBn p hp
  | @mergeAbs _ A₀ A₁ A _ _ hA₀ hA₁ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro B hB p hp
    rcases List.mem_append.mp hB with hB₂ | hBm
    · simp only [State.removeAbs, List.mem_filter] at hB₂
      exact hnp B hB₂.1.1 p hp
    · rcases List.mem_singleton.mp hBm with rfl
      exact hmerge.toMergeAbs.noPendingProjs
        (hnp A₀ (List.mem_of_find?_eq_some hA₀))
        (hnp A₁ (List.mem_of_find?_eq_some hA₁)) p hp
  | reborrowSharedLoan _ _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    intro B hB p hp
    rcases List.mem_append.mp hB with hB₃ | hBn
    · have hprojs : _ := hrewSplits.abs_map_projs.trans (hrew.abs_map_projs.trans (state_abs_map_projs_update hupd))
      obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem hB₃)
      rw [← hpeq] at hp; exact hnp A₀ hA₀ p hp
    · rcases List.mem_singleton.mp hBn with rfl
      cases hp
  | reborrowSharedBorrow _ _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    intro B hB p hp
    rcases List.mem_append.mp hB with hBr | hBn
    · have hprojs : _ := hrewSplits.abs_map_projs.trans (hrew.abs_map_projs.trans (state_abs_map_projs_update hupd))
      obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem hBr)
      rw [← hpeq] at hp; exact hnp A₀ hA₀ p hp
    · rcases List.mem_singleton.mp hBn with rfl
      cases hp
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ =>
    intro B hB p hp
    rcases List.mem_append.mp hB with hBm | hBn
    · obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (state_abs_map_projs_update hupd ▸ List.mem_map_of_mem hBm)
      rw [← hpeq] at hp; exact hnp A₀ hA₀ p hp
    · rcases List.mem_singleton.mp hBn with rfl
      rcases List.mem_append.mp hp with hp_a | hp_r
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hp_a
        exact ToAbs.noPendingProjs htoAbs C hC p hpC
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_r; rfl

theorem StateRelITree.IsNonNested.preserves_noWaitsOn {E : LeanDev.ITree.Effect} {R : Type}
    {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R} {hrel : StateRelITree Ω₀ Ω₁ k₁ k₀}
    (hnn : hrel.IsNonNested)
    (hnw : ∀ A ∈ Ω₀.abs, A.waitsOn = []) :
    ∀ A ∈ Ω₁.abs, A.waitsOn = [] := by
  induction hnn with
  | refl => exact hnw
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hnw)
  | congr _ _ ih => exact ih hnw
  | toSymbolic _ _ _ hupd _ _ _ _ | freshSharedLoan _ _ hupd _ _ _ _ _ _ _
  | absEndSharedLoan _ _ _ hupd _ _ | botCongr _ hupd _ _ _ | borrowCongr _ _ hupd _ _ _ =>
    intro A hA
    obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (state_abs_map_waitsOn_update hupd ▸ List.mem_map_of_mem hA)
    rw [← hweq]; exact hnw A₀ hA₀
  | moveValue _ _ _ _ hupd _ _ _ _ _ | freshMutLoan _ _ hupd _ _ _ _ _ _ _
  | reborrowMutBorrow _ _ hupd _ _ _ _ _ _ _ =>
    intro A hA
    obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (state_abs_map_waitsOn_update hupd ▸ List.mem_map_of_mem hA)
    rw [← hweq]; exact hnw A₀ hA₀
  | freshSharedBorrow _ _ _ _ | anonValue _ _ _ => exact hnw
  | clearAbs _ _ _ _ _ =>
    intro A hA; simp only [State.removeAbs, List.mem_filter] at hA; exact hnw A hA.1
  | absClearValue _ _ _ _ | absClearSymB _ _ _ | absDeconstructPair _ _ _ _ _
  | absDeconstructSum _ _ _ _ _ | absEndDupSharedBorrow _ _ _ _ | absPerm _ _ _ =>
    intro B hB
    simp only [State.updateAbsVals, List.mem_map] at hB
    obtain ⟨A₀, hA₀, rfl⟩ := hB
    split <;> exact hnw A₀ hA₀
  | absPermProjs _ _ _ _ _ =>
    intro B hB
    simp only [State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨A₀, hA₀, rfl⟩ := hB
    split <;> exact hnw A₀ hA₀
  | substLoan _ _ | substSymB _ _ _ =>
    intro B hB
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hB
    exact hnw A₀ hA₀
  | toAbs _ htoAbs _ _ _ =>
    intro B hB
    rcases List.mem_append.mp hB with hB₀ | hBn
    · exact hnw B hB₀
    · exact ToAbs.noWaitsOn htoAbs.toToAbs B hBn
  | @mergeAbs _ A₀ A₁ A _ _ hA₀ hA₁ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro B hB
    rcases List.mem_append.mp hB with hB₂ | hBm
    · simp only [State.removeAbs, List.mem_filter] at hB₂
      exact hnw B hB₂.1.1
    · rcases List.mem_singleton.mp hBm with rfl
      exact hmerge.toMergeAbs.noWaitsOn
        (hnw A₀ (List.mem_of_find?_eq_some hA₀))
        (hnw A₁ (List.mem_of_find?_eq_some hA₁))
  | reborrowSharedLoan _ _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    intro B hB
    rcases List.mem_append.mp hB with hB₃ | hBn
    · have hw : _ := hrewSplits.abs_map_waitsOn.trans (hrew.abs_map_waitsOn.trans (state_abs_map_waitsOn_update hupd))
      obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (hw ▸ List.mem_map_of_mem hB₃)
      rw [← hweq]; exact hnw A₀ hA₀
    · rcases List.mem_singleton.mp hBn with rfl; rfl
  | reborrowSharedBorrow _ _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    intro B hB
    rcases List.mem_append.mp hB with hBr | hBn
    · have hw : _ := hrewSplits.abs_map_waitsOn.trans (hrew.abs_map_waitsOn.trans (state_abs_map_waitsOn_update hupd))
      obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (hw ▸ List.mem_map_of_mem hBr)
      rw [← hweq]; exact hnw A₀ hA₀
    · rcases List.mem_singleton.mp hBn with rfl; rfl
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ _ hupd _ _ _ _ _ _ _ _ _ =>
    intro B hB
    rcases List.mem_append.mp hB with hBm | hBn
    · obtain ⟨A₀, hA₀, hweq⟩ := List.mem_map.mp (state_abs_map_waitsOn_update hupd ▸ List.mem_map_of_mem hBm)
      rw [← hweq]; exact hnw A₀ hA₀
    · rcases List.mem_singleton.mp hBn with rfl; rfl

end LeanDev.LLBCSharp

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

private theorem NestedShrTriple.middle {pre suf mid mid' : List LLBCSharp.Val}
    (h : ∀ z ∈ mid', ∃ y ∈ mid, ∀ ℓs p ℓ, valShrTriples z ℓs p ℓ → valShrTriples y ℓs p ℓ) :
    ∀ ℓs p ℓ, NestedShrTriple (pre ++ mid' ++ suf) ℓs p ℓ → NestedShrTriple (pre ++ mid ++ suf) ℓs p ℓ := by
  rintro ℓs p ℓ ⟨z, hz, hT⟩
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hz), hT⟩
    · obtain ⟨y, hy, hle⟩ := h z hz
      exact ⟨y, List.mem_append_left _ (List.mem_append_right _ hy), hle _ _ _ hT⟩
  · exact ⟨z, List.mem_append_right _ hz, hT⟩









/-! ## Section 1: Pure `ReorgWF` Preservation Across `StateRelITree` Constructors -/

section StateRelWFPreservation

private theorem stateContainsSymWithTy_of_updateAbsVals
    {Ω : State} {absId : AbsId} {vals' : List Val} {σ : SymId} {τ : Ty}
    (hc : stateContainsSymWithTy (Ω.updateAbsVals absId vals') σ τ) :
    stateContainsSymWithTy Ω σ τ ∨ ∃ w ∈ vals', valContainsSymWithTy w σ τ = Bool.true := by
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨A, hA, w, hw, hws⟩
  · exact .inl (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    split at hw
    · exact .inr ⟨w, hw, hws⟩
    · exact .inl (.inr ⟨B, hB, w, hw, hws⟩)

private theorem stateNoNestedRef_updateAbsVals
    {Ω : State} (hnn : StateNoNestedRef Ω) (absId : AbsId) (vals' : List Val)
    (hvals' : ∀ w ∈ vals', absValNoNestedRef w = Bool.true) :
    StateNoNestedRef (Ω.updateAbsVals absId vals') := by
  refine ⟨fun id v hid => hnn.1 id v hid, fun A hA w hw => ?_⟩
  simp only [State.updateAbsVals, List.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  split at hw
  · exact hvals' w hw
  · exact hnn.2 B hB w hw

private theorem StateRelITree.preserves_partialWF {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hΩ : PartialStateWF Ω_l) : PartialStateWF Ω_r :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal,
   hrel.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩

theorem reorgWF_of_stateRel {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hnonNested : hrel.IsNonNested)
    (hsym : StateSymWT Ω_r ρ') (hnn : StateNoNestedRef Ω_r) (hproj : StateProjWF Ω_r) :
    ReorgWF Ω_r ρ' :=
  { wf := StateRelITree.preserves_partialWF hrel hwf.wf
    uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
    envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
    sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
      hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    symWT := hsym
    noNestedRef := hnn
    projWF := hproj
    noPendingProjs := hnonNested.preserves_noPendingProjs hwf.noPendingProjs
    noWaitsOn := hnonNested.preserves_noWaitsOn hwf.noWaitsOn }

private theorem ReorgWF.preserves_clearAbs {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [] ∧ A.projs = []) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.removeAbs A.absId) ρ := by
  have hwaits : A.waitsOn = [] := hwf.noWaitsOn A (List.mem_of_find?_eq_some hA)
  have hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn := fun C hC hc => by
    rw [hwf.noWaitsOn C hC] at hc; cases hc
  refine reorgWF_of_stateRel hwf
    (.clearAbs (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hempty hwaits hnoWaiter huniq)
    (.clearAbs hA hempty hwaits hnoWaiter huniq)
    (fun σ τ hc => ?_) (hwf.noNestedRef.removeAbs A.absId)
    (StateProjWF.preserves_clearAbs hwf.wf.allUniqueAbs hwf.projWF hA hempty)
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨B, hB, w, hw, hws⟩
  · exact hwf.symWT σ τ (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hwf.symWT σ τ (.inr ⟨B, hB.1, w, hw, hws⟩)

private theorem ReorgWF.preserves_absClearValue {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    rcases List.mem_append.mp hw with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine reorgWF_of_stateRel hwf
    (.absClearValue (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hno hvals huniq)
    (.absClearValue hA hno hvals huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef A.absId (pre ++ suf)
      fun w hw => hwf.noNestedRef.2 A hmemA w (hsub w hw))
    (StateProjWF.preserves_absClearValue hwf.wf.allUniqueAbs hwf.projWF hA hno hvals)
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

private theorem ReorgWF.preserves_absEndDupSharedBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    {ρ : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ [.borrowShr ℓ τ₁] ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    simp only [List.mem_append, List.mem_singleton] at hw ⊢
    rcases hw with (hp | rfl) | hs
    · exact .inl (.inl hp)
    · exact .inl (.inr (.head _))
    · exact .inr hs
  refine reorgWF_of_stateRel hwf
    (.absEndDupSharedBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals hloan huniq)
    (.absEndDupSharedBorrow hA hvals hloan huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _
      fun w hw => hwf.noNestedRef.2 A hmemA w (hsub w hw))
    (StateProjWF.preserves_absEndDupSharedBorrow hwf.wf.allUniqueAbs hwf.projWF hA hvals)
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

private theorem ReorgWF.preserves_absDeconstructPair {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hpair_mem : Val.pair v₀ v₁ ∈ A.vals := by rw [hvals]; simp
  have hnn_pair := hwf.noNestedRef.2 A hmemA (.pair v₀ v₁) hpair_mem
  simp only [absValNoNestedRef, Bool.and_eq_true] at hnn_pair
  refine reorgWF_of_stateRel hwf
    (.absDeconstructPair (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals hno₀ hno₁ huniq)
    (.absDeconstructPair hA hvals hno₀ hno₁ huniq)
    (fun σ τ hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _ fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (hp | rfl | rfl) | hs
      · exact hwf.noNestedRef.2 A hmemA w (by rw [hvals]; simp [hp])
      · exact hnn_pair.1
      · exact hnn_pair.2
      · exact hwf.noNestedRef.2 A hmemA w (by rw [hvals]; simp [hs]))
    (StateProjWF.preserves_absDeconstructPair hwf.wf.allUniqueAbs hwf.projWF hA hvals)
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hp | h0 | h1) | hs
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hp], hws⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair v₀ v₁, hpair_mem,
        by subst h0; simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair v₀ v₁, hpair_mem,
        by subst h1; simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hs], hws⟩)

private theorem ReorgWF.preserves_absDeconstructSum {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hw_mem : w ∈ A.vals := by rw [hvals]; simp
  have hnn_w := hwf.noNestedRef.2 A hmemA w hw_mem
  have hnn_v : absValNoNestedRef v = Bool.true := by
    rcases hw_eq with rfl | rfl <;> simpa [absValNoNestedRef] using hnn_w
  refine reorgWF_of_stateRel hwf
    (.absDeconstructSum (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hw_eq hvals hno huniq)
    (.absDeconstructSum hA hw_eq hvals hno huniq)
    (fun σ τ' hc => ?_) (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _ fun u hu => by
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hs
      · exact hwf.noNestedRef.2 A hmemA u (by rw [hvals]; simp [hp])
      · exact hnn_v
      · exact hwf.noNestedRef.2 A hmemA u (by rw [hvals]; simp [hs]))
    (StateProjWF.preserves_absDeconstructSum hwf.wf.allUniqueAbs hwf.projWF hA hw_eq hvals)
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨u, hu, hus⟩
  · exact hwf.symWT σ τ' hold
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hp | rfl) | hs
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hp], hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, w, hw_mem, by
        rcases hw_eq with rfl | rfl <;> simpa [valContainsSymWithTy] using hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hs], hus⟩)

private theorem ReorgWF.preserves_absPerm {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {vals' : List Val} {ρ ρ' : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ' := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine reorgWF_of_stateRel hwf
    (.absPerm (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hperm huniq)
    (.absPerm hA hperm huniq)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    (stateNoNestedRef_updateAbsVals hwf.noNestedRef _ _
      fun w hw => hwf.noNestedRef.2 A hmemA w (hperm.mem_iff.mpr hw))
    (StateProjWF.preserves_absPerm hwf.wf.allUniqueAbs hwf.projWF hA hperm)
  rcases stateContainsSymWithTy_of_updateAbsVals hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hperm.mem_iff.mpr hw, hws⟩)

private theorem val_props_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    valSymHasNoBorrows v = Bool.true ∧ ∀ σ τ, valContainsSymWithTy v σ τ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ => simp [valSymHasNoBorrows, valContainsSymWithTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    obtain ⟨_, b₀⟩ := ih₀ h.1; obtain ⟨_, b₁⟩ := ih₁ h.2
    exact ⟨by simp [valSymHasNoBorrows], fun σ τ => by simp [valContainsSymWithTy, b₀, b₁]⟩
  | left v' _ ih | right v' _ ih =>
    obtain ⟨a, b⟩ := ih h
    exact ⟨a, fun σ τ => by simpa [valContainsSymWithTy] using b σ τ⟩
  | bot _ => exact ⟨rfl, fun _ _ => rfl⟩
  | sym _ _ | symB _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

private theorem ReorgWF.preserves_anonValue {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {u : Unnamed} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValITree (E := Eff) Ω_l v f_v)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω_l.set (.unnamed u) v) ρ' := by
  obtain ⟨hnn_v, hsym_v⟩ := val_props_of_isAnonClearable hclear
  refine reorgWF_of_stateRel hwf
    (.anonValue (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hfresh hclear htr)
    (.anonValue hfresh hclear htr)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ) ⟨fun id w hid => ?_, fun A hA => hwf.noNestedRef.2 A hA⟩
    (StateProjWF.preserves_anonValue hwf.projWF hfresh hclear)
  · rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
    · simp only [State.set_apply] at hid
      split at hid
      · cases hid; simp [hsym_v σ τ] at hw
      · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hA, w, hw, hws⟩)
  · simp only [State.set_apply] at hid
    split at hid
    · cases hid; exact hnn_v
    · exact hwf.noNestedRef.1 id w hid

private theorem val_props_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (∀ σ τ, valContainsSymWithTy (v.substLoan ℓ_new ℓ_old) σ τ = valContainsSymWithTy v σ τ) ∧
    valSymHasNoBorrows (v.substLoan ℓ_new ℓ_old) = valSymHasNoBorrows v ∧
    absValNoNestedRef (v.substLoan ℓ_new ℓ_old) = absValNoNestedRef v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef, ih₀, ih₁]
  | borrowMut _ w ih =>
    simp [Val.substLoan, valContainsSymWithTy, valSymHasNoBorrows, absValNoNestedRef,
      absBorrowMutPayloadOK_substLoan, ih.1]

private theorem ReorgWF.preserves_substLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {ℓ_new ℓ_old : Loan} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
    ReorgWF (Ω_l.substLoan ℓ_new ℓ_old) ρ := by
  refine reorgWF_of_stateRel hwf
    (.substLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hfresh hvalid)
    (.substLoan hfresh hvalid)
    (fun σ τ hc => ?_) ⟨fun id w hid => ?_, fun A hA w hw => ?_⟩
    (StateProjWF.preserves_substLoan hwf.projWF hfresh)
  · rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
    · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
      rcases hid with ⟨u, hu, rfl⟩
      rw [(val_props_substLoan u ℓ_new ℓ_old).1] at hw
      exact hwf.symWT σ τ (.inl ⟨id, u, hu, hw⟩)
    · simp only [State.substLoan, List.mem_map] at hA
      rcases hA with ⟨B, hB, rfl⟩
      simp only [RegionAbs.substLoan, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rw [(val_props_substLoan u ℓ_new ℓ_old).1] at hws
      exact hwf.symWT σ τ (.inr ⟨B, hB, u, hu, hws⟩)
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    rcases hid with ⟨u, hu, rfl⟩
    rw [(val_props_substLoan u ℓ_new ℓ_old).2.1]
    exact hwf.noNestedRef.1 id u hu
  · simp only [State.substLoan, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    simp only [RegionAbs.substLoan, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩
    rw [(val_props_substLoan u ℓ_new ℓ_old).2.2]
    exact hwf.noNestedRef.2 B hB u hu

private theorem ReorgWF.preserves_botCongr {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
    ReorgWF Ω_r ρ := by
  refine reorgWF_of_stateRel hwf
    (.botCongr (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hupd heq huniq hnotInBor)
    (.botCongr hlook hupd heq huniq hnotInBor) (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs (fun _ => rfl) (fun _ => ⟨rfl, fun u hu hpi => by
      rw [hlook] at hu; cases hu; cases hpi⟩) hupd)
    (StateProjWF.preserves_botCongr hwf.wf.allUniqueAbs hwf.projWF hlook hupd heq)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbot
  · exact hwf.symWT σ τ hold
  · simp [valContainsSymWithTy] at hbot

private theorem ReorgWF.preserves_borrowCongr {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
    ReorgWF Ω_r ρ := by
  refine reorgWF_of_stateRel hwf
    (.borrowCongr (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hv hlook hupd heq huniq hnotInBor)
    (.borrowCongr hv hlook hupd heq huniq hnotInBor) (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (fun _ => ⟨by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl, fun u hu hpi => by
        rw [hlook] at hu; cases hu; rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hpi⟩) hupd)
    (StateProjWF.preserves_borrowCongr hwf.wf.allUniqueAbs hwf.projWF hv hlook hupd heq)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbor
  · exact hwf.symWT σ τ hold
  · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [valContainsSymWithTy] at hbor

private theorem ReorgWF.preserves_moveValue {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω₁.set (.unnamed u) v) ρ' := by
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (fun _ => rfl) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.moveValue (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hnoOuterLoan hnotInBor hnotInAbs
      hupd hfresh he hsize hnotBot hty)
    (.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; exact hnn_v
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
    (StateProjWF.preserves_moveValue hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfresh)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hbot
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hbot
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbot
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hbot

private theorem ReorgWF.preserves_toSymbolic {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ₀ : SymId} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ : SemEnv Eff} {hv : DataVal} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ₀) (hupd : Ω_l.update h (.sym σ₀ τ) = some Ω_r)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l)
    (hval_ty : DataValHasTy hv (eraseTyData τ)) :
    ReorgWF Ω_r (ρ.setVar (.sym σ₀) hv) := by
  refine reorgWF_of_stateRel hwf
    (.toSymbolic (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hplain hfresh hupd he hsize hty huniq)
    (.toSymbolic hlook hplain hfresh hupd he hsize hty huniq)
    (fun σ' τ' hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs
      (fun _ => by simp [valSymHasNoBorrows])
      (fun _ => ⟨by simp [absValNoNestedRef], fun _ _ _ => rfl⟩) hupd)
    (StateProjWF.preserves_toSymbolic hwf.wf.allUniqueAbs hwf.projWF hlook hplain hfresh hupd hty)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hsym
  · have hcs : Ω_l.containsSym σ' := by
      rcases hold with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
      · exact .inl ⟨id, w, hid, containsSym_of_valContainsSymWithTy hw⟩
      · exact .inr ⟨A, hA, (Bool.or_eq_true _ _).mpr
          (.inl (List.any_eq_true.mpr ⟨w, hw, containsSym_of_valContainsSymWithTy hws⟩))⟩
    have hne : σ' ≠ σ₀ := fun heq => by subst heq; exact hfresh hcs
    have hkne : VarKey.sym σ' ≠ VarKey.sym σ₀ := fun heq => hne (VarKey.sym.inj heq)
    simp only [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hkne, ↓reduceIte]
    exact hwf.symWT σ' τ' hold
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨hv, by simp [SemEnv.getVar, SemEnv.setVar], hval_ty⟩

private theorem ReorgWF.preserves_freshMutLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (hhasAddr : h.hasLLBCAddr = Bool.true)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' := by
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (fun _ => rfl) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.freshMutLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hfreshAnon he hsize
      hnotInShr hnotInAbs hty hhasAddr)
    (.freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; exact hnn_v
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
    (StateProjWF.preserves_freshMutLoan hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfreshAnon)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hlm
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hlm
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hlm
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hlm

private theorem ReorgWF.preserves_freshSharedLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {ρ : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr) (hcan : v.canTakeImmBor = Bool.true)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    ReorgWF Ω_r ρ := by
  have hnn_v : valSymHasNoBorrows v = Bool.true := hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  refine reorgWF_of_stateRel hwf
    (.freshSharedLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
    (.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
    (fun σ τ hc => ?_)
    (hwf.noNestedRef.update hwf.wf.allUniqueAbs (w := .loanShr ℓ v) (fun _ => hnn_v)
      (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd)
    (StateProjWF.preserves_freshSharedLoan hwf.wf.allUniqueAbs hwf.projWF hlook hupd)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hls
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook hls)

private theorem ReorgWF.preserves_reborrowMutBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' := by
  have hnn_bm : valSymHasNoBorrows (.borrowMut ℓ₀ v) = Bool.true :=
    hwf.noNestedRef.lookup_valSym hnotInAbs hlook
  have hnn₁ : StateNoNestedRef Ω₁ := hwf.noNestedRef.update hwf.wf.allUniqueAbs
    (w := .borrowMut ℓ₁ v) (fun _ => hnn_bm) (fun hia => absurd hnotInAbs (by rw [hia]; decide)) hupd
  refine reorgWF_of_stateRel hwf
    (.reborrowMutBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hfreshAnon he
      hsize huniq hty hnotInShr hnotInAbs)
    (.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; rfl
      · exact hnn₁.1 id w hid,
     fun A hA => hnn₁.2 A hA⟩
    (StateProjWF.preserves_reborrowMutBorrow hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfreshAnon)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inl ⟨id, w, hid, hw⟩) with hold | hbm
      · exact hwf.symWT σ τ' hold
      · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbm
    · exact hwf.symWT σ τ' hold
    · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)

private theorem ReorgWF.preserves_freshSharedBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfresh : Ω_l (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hty : EqUpToRegions v.ty τ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' := by
  refine reorgWF_of_stateRel hwf
    (.freshSharedBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfresh he hty)
    (.freshSharedBorrow hlook hfresh he hty)
    (StateSymWT.congr_env_nonSym (fun σ τ' hc => ?_) hρ)
    ⟨fun id w hid => by
      simp only [State.set_apply] at hid; split at hid
      · cases hid; rfl
      · exact hwf.noNestedRef.1 id w hid,
     fun A hA => hwf.noNestedRef.2 A hA⟩
    (StateProjWF.preserves_freshSharedBorrow hwf.projWF hfresh)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · exact hwf.symWT σ τ' (.inl ⟨id, w, hid, hw⟩)
  · exact hwf.symWT σ τ' (.inr ⟨A, hA, w, hw, hws⟩)

private theorem ToAbs.containsSymWithTy_imp {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {w : Val} {σ : SymId} {τ : Ty}
    (hA : A ∈ As) (hw : w ∈ A.vals) (hws : valContainsSymWithTy w σ τ = Bool.true) :
    valContainsSymWithTy v σ τ = Bool.true := by
  induction hto generalizing A w with
  | empty => cases hA
  | plain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; exact hws
  | sumLeft _ ih => exact ih hA hw hws
  | sumRight _ ih => exact ih hA hw hws
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [valContainsSymWithTy, ihl hl hw hws]
    · simp [valContainsSymWithTy, ihr hr hw hws]
  | sharedBorrow | mutLoan =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; simp [valContainsSymWithTy] at hws
  | sharedLoan =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hw; subst hw; exact hws
  | symB =>
    simp only [List.mem_singleton] at hA; subst hA
    cases hw
  | @mutBorrow ℓ₀ v₀ As₀ absId regions τ₀ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp [valContainsSymWithTy] at hws
    · rcases List.mem_flatMap.mp hmem with ⟨B, hB, hwB⟩
      exact ih hB hwB hws

private theorem ReorgWF.preserves_toAbs {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l (.unnamed u) = some v)
    (hto : ToAbsITree (fun ρ => match ρ.getVar (.anon u) with
      | some dv => LeanDev.ITree.ITree.ret dv | none => LeanDev.ITree.ITree.panic) v As k_r k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true)
    (hnn_as : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' := by
  refine reorgWF_of_stateRel hwf
    (.toAbs (k_r := k_r) (k_l := k_l) hlook hto hnodup hfresh hnonNested)
    (.toAbs hlook hto hnodup hfresh hnonNested)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    ⟨fun id w hid => by
      dsimp only [State.pushAbsList, State.erase] at hid
      change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w at hid
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hid
      split at hid
      · cases hid
      · exact hwf.noNestedRef.1 id w hid,
     fun A hA w hw => by
      rcases List.mem_append.mp hA with hold | hnew
      · exact hwf.noNestedRef.2 A hold w hw
      · exact hnn_as A hnew w hw⟩
    (StateProjWF.preserves_toAbs hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut hwf.wf.uniqueSym
      hwf.projWF hlook hto.toToAbs hfresh)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w at hid
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hid
    split at hid
    · cases hid
    · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
  · rcases List.mem_append.mp hA with hold | hnew
    · exact hwf.symWT σ τ (.inr ⟨A, hold, w, hw, hws⟩)
    · exact hwf.symWT σ τ (.inl ⟨.unnamed u, v, hlook, ToAbs.containsSymWithTy_imp hto.toToAbs hnew hw hws⟩)

private theorem MergeAbs.vals_mem {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union => intro w hw; exact List.mem_append.mp hw
  | @mutCancel B₀ B₁ B _ _ p₀ s₀ p₁ s₁ hv₀ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · left; rw [hv₀]
      rcases List.mem_append.mp h0 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | @sharedCancel B₀ B₁ B _ _ _ p₁ s₁ _ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · exact .inl h0
    · right; rw [hv₁]
      rcases List.mem_append.mp h1 with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | projCancel _ _ _ _ _ ih => exact ih

private theorem ReorgWF.preserves_mergeAbs {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncancMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
        AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hchild₀ : A₀.childOutTys = []) (hchild₁ : A₁.childOutTys = [])
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' := by
  have hm₀ := List.mem_of_find?_eq_some hA₀
  have hm₁ := List.mem_of_find?_eq_some hA₁
  have hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn := fun C hC _ _ => by
    rw [hwf.noWaitsOn C hC]; simp
  have hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
        Val.borrowMut ℓ (.ignored τ) ∈ A.vals := fun _ _ _ ⟨C, hC, hp⟩ _ =>
    False.elim (by simpa [AbsProj.isPending, AbsProj.isPendingProjLoans] using hwf.noPendingProjs C hC _ hp)
  have hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
        A.containsLoanMut ℓ = Bool.true := fun _ _ _ ⟨C, hC, hp⟩ _ =>
    False.elim (by simpa [AbsProj.isPending, AbsProj.isPendingProjBorrows] using hwf.noPendingProjs C hC _ hp)
  have hwaits₀ : A₀.waitsOn = [] := hwf.noWaitsOn A₀ hm₀
  have hwaits₁ : A₁.waitsOn = [] := hwf.noWaitsOn A₁ hm₁
  have hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false := hwf.noPendingProjs A₀ hm₀
  have hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false := hwf.noPendingProjs A₁ hm₁
  refine reorgWF_of_stateRel hwf
    (.mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut
      hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hnoWaiter
      hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁)
    (.mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut
      hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hnoWaiter
      hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁)
    (StateSymWT.congr_env_nonSym (fun σ τ hc => ?_) hρ)
    ⟨fun id w hid => hwf.noNestedRef.1 id w hid, fun B hB w hw => by
      simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
      rcases hB with hB | rfl
      · exact hwf.noNestedRef.2 B hB.1.1 w hw
      · rcases MergeAbs.vals_mem hm.toMergeAbs w hw with hw₀ | hw₁
        · exact hwf.noNestedRef.2 A₀ hm₀ w hw₀
        · exact hwf.noNestedRef.2 A₁ hm₁ w hw₁⟩
    (StateProjWF.preserves_mergeAbs hwf.wf.allUniqueAbs hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut
      hwf.projWF hA₀ hA₁ hne hm.toMergeAbs hdisjProjBorrows)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨B, hB, w, hw, hws⟩
  · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
  · simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
    rcases hB with hB | rfl
    · exact hwf.symWT σ τ (.inr ⟨B, hB.1.1, w, hw, hws⟩)
    · rcases MergeAbs.vals_mem hm.toMergeAbs w hw with hw₀ | hw₁
      · exact hwf.symWT σ τ (.inr ⟨A₀, hm₀, w, hw₀, hws⟩)
      · exact hwf.symWT σ τ (.inr ⟨A₁, hm₁, w, hw₁, hws⟩)

end StateRelWFPreservation

/-! ## Section 2: Hole Evaluation & Ownership Helpers for `StateRelITree` -/

section StateRelHelpers

private theorem not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · exact hfresh (.inl ⟨id, v, hg, valContainsLoan_of_containsBorrowShrRes ((valContainsBorrowShrRes_eq ℓ v).trans hc)⟩)
  · exact hfresh (.inr ⟨A, hA, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩)

private theorem evalHolePrevData?_of_dataValLookup? {ρ : DataEnv} {h : Hole} {id : Ident}
    {hv_root hu : DataVal} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hρ : ρ.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    evalHolePrevData? ρ h = some hu := by
  induction h generalizing hu with
  | id x =>
    dsimp only [Hole.root] at hr; cases hr
    dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk
    exact hρ
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;>
      simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
    all_goals first
      | exact ih hna hr hlk
      | (cases hprev : dataValLookup? hv_root (holeToValHole h) with
         | none => rw [hprev] at hlk; cases hlk
         | some w =>
           rw [ih hna hr hprev]; rw [hprev] at hlk
           cases w <;> simp_all [fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt])

private theorem valMatchesLLBCShr_sym_lookup_of_stripLoans {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v ih => exact ih hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w _ =>
    rcases hm with ⟨v_in, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem valMatchesLLBC_sym_lookup_of_stripLoans {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v _ => simpa [Val.stripLoans] using valMatchesLLBCShr_sym_lookup_of_stripLoans hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w _ =>
    rcases hm with ⟨v_in, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem OwnValFrac.sym_lookup_of_stripLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f : FracMap} {v : Val} {v_llbc : LLBC.Val} {hu : DataVal} {S_sym : SymCtx} :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc hu S_sym ⊢
      ⌜(∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
       (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
       (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
       (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu)⌝ := by
  iintro H
  icases OwnValFrac.valMatchesLLBC $$ H with %hm
  ipureintro
  exact valMatchesLLBC_sym_lookup_of_stripLoans hm

private theorem OwnValFrac.wp_holeToITreeState_eq_ret {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {f : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {S_sym : SymCtx}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToITreeState Ω h = some k)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) γt L S ρ.vars f v v_llbc hu S_sym ⊢
      ⌜k ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  iintro H
  icases (OwnValFrac.sym_lookup_of_stripLoans (hlc := hlc) (GF := GF)) $$ H with ⟨%hs, %hsb, %hb, %hbb⟩
  ipureintro
  refine holeToITreeState_eq_ret htr ?_
  dsimp only [readHoleStateData?]
  rw [hlook, Option.map_some]
  cases hst : v.stripLoans with
  | sym σ τ => exact hs σ τ hst
  | symB σ τ => exact hsb σ τ hst
  | borrowMut ℓ w =>
    cases w with
    | sym σ τ => exact hb ℓ σ τ hst
    | symB σ τ => exact hbb ℓ σ τ hst
    | _ => exact evalHolePrevData?_of_dataValLookup? hna hr hρ hlk
  | bot τ =>
    dsimp only [holeToITreeState] at htr
    rw [hlook, Option.map_some, hst] at htr; cases htr
  | loanMut ℓ τ =>
    dsimp only [holeToITreeState] at htr
    rw [hlook, Option.map_some, hst] at htr; cases htr
  | _ => exact evalHolePrevData?_of_dataValLookup? hna hr hρ hlk

private theorem translateValITree_of_strip_bot_or_loanMut {Eff : LeanDev.ITree.Effect}
    {Ω : State} {v : Val} {τ : Ty}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hst : v.stripLoans = .bot τ ∨ ∃ ℓ, v.stripLoans = .loanMut ℓ τ)
    (htr : TranslateValITree Ω v k) :
    ∀ ρ, k ρ = LeanDev.ITree.ITree.ret (defaultDataVal τ) := by
  induction htr with
  | loanShr _ _ ih => exact ih hst
  | bot _ => rcases hst with h | ⟨_, h⟩ <;> cases h; intro _; rfl
  | loanMut _ _ => rcases hst with h | ⟨_, h⟩ <;> cases h; intro _; rfl
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _
  | borrowShr _ _ _ | borrowRes _ _ _ | ignored _ =>
    rcases hst with h | ⟨_, h⟩ <;> cases h

theorem evalValData_of_isPlainVal {Ω : State} {ρ : DataEnv} {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsym : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
      ∃ hv, ρ.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) :
    ∃ hv, EvalValData Ω ρ v (some hv) ∧ DataValHasTy hv (eraseTyData v.ty) := by
  induction v with
  | lit l =>
    refine ⟨.lit (evalLitData l), .lit l, ?_⟩
    cases l <;> constructor
  | rawPtr bi off τ =>
    exact ⟨.rawPtr bi off, .rawPtr bi off τ, .rawPtr bi off⟩
  | sym σ τ =>
    obtain ⟨hv, hρ, hty⟩ := hsym σ τ (by simp [valContainsSymWithTy])
    exact ⟨hv, by rw [← hρ]; exact .sym σ τ, hty⟩
  | left v' τ₁ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inl hv, .left τ₁ hev, .inl hty⟩
  | right v' τ₀ ih =>
    obtain ⟨hv, hev, hty⟩ := ih hplain fun σ τ hc => hsym σ τ (by simpa [valContainsSymWithTy] using hc)
    exact ⟨.inr hv, .right τ₀ hev, .inr hty⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨hv₀, hev₀, hty₀⟩ := ih₀ hplain.1 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    obtain ⟨hv₁, hev₁, hty₁⟩ := ih₁ hplain.2 fun σ τ hc => hsym σ τ (by simp [valContainsSymWithTy, hc])
    exact ⟨.pair hv₀ hv₁, .pair hev₀ hev₁, .pair hty₀ hty₁⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

end StateRelHelpers

/-! ## Section 4: Constructor-by-Constructor Soundness for `StateRelITree` -/

section StateRelConstructors

private theorem findSome?_updateAbsVals_eq {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hmem : A ∈ Ω.abs)
    (heq : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ)) :
    ∀ ℓ, (Ω.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  intro ℓ
  unfold State.findSharedLoanVal? State.updateAbsVals
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w => rfl
  | none =>
    have hc : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        (∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ)) →
        (abs.map fun B => if B.absId == A.absId then { B with vals := vals' } else B).findSome?
          (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) =
        abs.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) := by
      intro abs hnd_a hm_a hsame
      induction abs with
      | nil => cases hm_a
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd_a
        simp only [List.map_cons, List.findSome?]
        by_cases hBid : B.absId = A.absId
        · have hBA : B = A := by
            rcases List.mem_cons.mp hm_a with rfl | hBs
            · rfl
            · exact False.elim (hnd_a.1 (hBid ▸ List.mem_map_of_mem hBs))
          subst hBA
          simp only [beq_self_eq_true, ↓reduceIte, hsame ℓ]
          cases h1 : B.vals.findSome? (Val.findSharedLoan? ℓ) with
          | some w => rfl
          | none =>
            dsimp only
            have hnot_in : B.absId ∉ Bs.map RegionAbs.absId := hnd_a.1
            clear ih hm_a hnd_a hsame h1
            induction Bs with
            | nil => rfl
            | cons C Cs ihC =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot_in
              simp only [List.map_cons, List.findSome?, beq_false_of_ne (Ne.symm hnot_in.1),
                Bool.false_eq_true, ↓reduceIte]
              cases C.vals.findSome? (Val.findSharedLoan? ℓ) with
              | some _ => rfl
              | none => exact ihC hnot_in.2
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
          cases B.vals.findSome? (Val.findSharedLoan? ℓ) with
          | some _ => rfl
          | none => exact ih hnd_a.2 ((List.mem_cons.mp hm_a).elim (fun h => absurd (congrArg RegionAbs.absId h.symm) hBid) id)
    exact hc hnd hmem heq

def srQv (x : Option ShrFrac) (p : List LLBC.ValStep) : Rat :=
  ((optToNFrac x).fn p).val

theorem srQv_nonneg (x : Option ShrFrac) (p : List LLBC.ValStep) : 0 ≤ srQv x p :=
  ((optToNFrac x).fn p).property

theorem srQv_none (p : List LLBC.ValStep) : srQv none p = 0 := by
  dsimp only [srQv, optToNFrac]; rfl

theorem srQv_add (x y : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpAdd x y) p = srQv x p + srQv y p := by
  cases x with
  | none => simp only [srQv_none, optQpAdd]; grind
  | some qx =>
    cases y with
    | none => simp only [srQv_none, optQpAdd]; grind
    | some qy => rfl

theorem srQv_sub_le (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv a p - srQv b p ≤ srQv (optQpSub a b) p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · exact Rat.le_refl
  · grind

theorem srQv_sub_cases (a b : Option ShrFrac) (p : List LLBC.ValStep) :
    srQv (optQpSub a b) p = 0 ∨ srQv (optQpSub a b) p = srQv a p - srQv b p := by
  dsimp only [srQv, optQpSub]
  rw [optToNFrac_nfracToOpt]
  dsimp only [NFrac.sub, Qnn.sub]
  split
  · right; rfl
  · left; rfl

theorem optQpLe_of_srQv_le {x y : Option ShrFrac} (h : ∀ p, srQv x p ≤ srQv y p) :
    optQpLe x y := by
  cases x with
  | none => trivial
  | some qx =>
    cases y with
    | none =>
      obtain ⟨p, hp⟩ := qx.property
      have h0 := h p
      rw [srQv_none] at h0
      dsimp only [srQv, optToNFrac] at h0
      grind
    | some qy => intro p; exact h p

theorem srQv_inj {x y : Option ShrFrac} (h : ∀ p, srQv x p = srQv y p) : x = y := by
  apply optToNFrac_inj
  cases hx : optToNFrac x
  cases hy : optToNFrac y
  congr
  funext p
  exact Subtype.ext (by have := h p; dsimp only [srQv] at this; rw [hx, hy] at this; exact this)

private theorem optQpLe_add_sub_self (a b : Option ShrFrac) :
    optQpLe a (optQpAdd (optQpSub a b) b) := by
  apply optQpLe_of_srQv_le; intro p
  have h := srQv_sub_le a b p
  rw [srQv_add]
  grind

private theorem extSymCtxPin_removeAbs_empty {S_sym_ext S_sym : SymCtx} {Ω : State} {A : RegionAbs}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hA : Ω.findAbs? A.absId = some A)
    (hempty : A.vals = [] ∧ A.projs = []) (huniq : Ω.UniqueAbsAt A.absId) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.removeAbs A.absId) := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  refine ⟨⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, τ, R, hp⟩, ?_, ?_, hS⟩
  · have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
    subst hBA; rw [hempty.2] at hp; cases hp
  · intro C hC p hpc hpl; exact hnopl C (List.mem_filter.mp hC).1 p hpc hpl
  · intro hc; apply hnv
    rcases hc with ⟨id, v, hid, hcv⟩ | ⟨C, hC, hcv⟩
    · exact .inl ⟨id, v, hid, hcv⟩
    · exact .inr ⟨C, (List.mem_filter.mp hC).1, hcv⟩

private theorem abs_map_projs_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem extSymCtxPin_updateAbsVals {S_sym_ext S_sym : SymCtx} {Ω : State}
    {absId : AbsId} {vals' : List Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hnv' : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → ¬ (Ω.updateAbsVals absId vals').containsValsSym σ) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.updateAbsVals absId vals') := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  refine ⟨⟨_, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, hnv' σ ⟨B, hB, τ, R, hp⟩ hnv, hS⟩
  · simp only [State.updateAbsVals] at *; split <;> exact hp
  · intro C hC p hpc hpl
    simp only [State.updateAbsVals, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩
    split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl

private theorem extSymCtxPin_of_update {S_sym_ext S_sym : SymCtx} {Ω Ω' : State} {h : Hole} {w : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  have hprojs := abs_map_projs_of_update hupd
  have hex : ∃ B' ∈ Ω'.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
    have hmem_p : B.projs ∈ Ω.abs.map RegionAbs.projs := List.mem_map_of_mem hB
    rw [← hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨B', hB', hB'eq⟩
    exact ⟨B', hB', τ, R, hB'eq ▸ hp⟩
  refine ⟨hex, ?_, fun hc => ?_, hS⟩
  · intro C hC p hpc hpl
    have hmem_p : C.projs ∈ Ω'.abs.map RegionAbs.projs := List.mem_map_of_mem hC
    rw [hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨C₀, hC₀, hC₀eq⟩
    exact hnopl C₀ hC₀ p (hC₀eq ▸ hpc) hpl
  · rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · exact absurd hwc (by simp [hw σ ⟨B, hB, τ, R, hp⟩ hnv])
    · exact hnv hΩc

private theorem state_containsSym_of_projBorrows {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ : Ty} {R : List RegionVar} (hA : A ∈ Ω.abs) (hp : AbsProj.projBorrows σ τ R ∈ A.projs) :
    Ω.containsSym σ :=
  .inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩

private theorem extSymCtxPin_set {S_sym_ext S_sym : SymCtx} {Ω : State} {id : Ident} {w : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hw : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.set id w) := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  refine ⟨⟨B, hB, τ, R, hp⟩, hnopl, fun hc => ?_, hS⟩
  rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
  · exact absurd hwc (by simp [hw σ ⟨B, hB, τ, R, hp⟩ hnv])
  · exact hnv hΩc

private theorem extSymCtxPin_update_set {S_sym_ext S_sym : SymCtx} {Ω Ω₁ : State}
    {h : Hole} {w₀ w₁ : Val} {id : Ident}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w₀ = some Ω₁)
    (hw₀ : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w₀.containsSym σ = Bool.false)
    (hw₁ : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w₁.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω₁.set id w₁) := by
  have hpin1 := extSymCtxPin_of_update hpin hupd hw₀
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv1, hS⟩ := hpin1 σ sr hs
  obtain ⟨hpb0, _, hnv0, _⟩ := hpin σ sr hs
  refine ⟨⟨B, hB, τ, R, hp⟩, hnopl, fun hc => ?_, hS⟩
  rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
  · exact absurd hwc (by simp [hw₁ σ hpb0 hnv0])
  · exact hnv1 hΩc

private theorem val_containsSym_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (σ : SymId) : v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih => exact ih h
  | sym _ _ | symB _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

private theorem val_containsSym_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, Val.containsSym, ih₀, ih₁]

private theorem val_containsSym_of_valContainsSymB {σ : SymId} {v : Val}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB _ _ => simpa [valContainsSymB, Val.containsSym] using h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymB] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · simp [Val.containsSym, ih₀ h0]
    · simp [Val.containsSym, ih₁ h1]

theorem stateRel_clearAbs_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [] ∧ A.projs = []) (huniq : Ω_l.UniqueAbsAt A.absId)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      ⌜ReorgWF (Ω_l.removeAbs A.absId) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.removeAbs A.absId) ρ S_sym_ext := by
  have hmem := List.mem_of_find?_eq_some hA
  have hwf' := hwf.preserves_clearAbs hA hempty huniq
  have hA_no_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsBorrowShrRes, hempty.1]
  have hA_no_ls : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoanShr, hempty.1]
  have hA_no_loan : ∀ ℓ, A.containsLoan ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan, hempty]
  have hfind_rem : ∀ ℓ, (Ω_l.removeAbs A.absId).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_clearAbs hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA hempty ℓ
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.removeAbs hmem (by simp [hempty.1])) $$ Hst with ⟨HA, Hpool, Hclose⟩
  have hfout_A : OwnAbsEntry (GF := GF) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
      OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      ⌜(∀ ℓ, fracsReq A.absId ℓ = none) ∧ (∀ ℓ, fracsOut A.absId ℓ = none)⌝ := by
    refine OwnAbsEntry.extract_dom.trans ?_
    iintro ⟨HA, ⟨%hq, %hf⟩⟩
    isplitl [HA]; · iexact HA
    ipureintro
    refine ⟨fun ℓ => ?_, fun ℓ => ?_⟩
    · cases h : fracsReq A.absId ℓ with | none => rfl | some _ => have := hq ℓ (by simp [h]); rw [hA_no_ls ℓ] at this; cases this
    · cases h : fracsOut A.absId ℓ with | none => rfl | some _ => have := hf ℓ; rw [h, hA_no_br ℓ] at this; cases this
  icases hfout_A $$ HA with ⟨_, ⟨%hqreq_none, %hfout_none⟩⟩
  imodintro
  have hfold_out : foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsOut = foldAbsFrac Ω_l.abs fracsOut := by
    rw [foldAbsFrac_removeAbs fracsOut hmem hnd]; funext ℓ; dsimp only [FracMap.add]; rw [hfout_none ℓ]; rfl
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω_l.removeAbs A.absId).env fracsEnv)
        (foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsOut)) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) ℓ := fun ℓ => by
    rw [hfold_out]; try rfl
  have hclshr_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_ls ℓ] at hc; cases hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ⟨B, (List.mem_filter.mp hB).1, hc⟩, fun h => h.imp id fun ⟨B, hB, hc⟩ => by
      refine ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq); subst hBA; rw [hA_no_br ℓ] at hc; cases hc⟩
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact extSymCtxPin_removeAbs_empty hpin hA hempty huniq
  iapply Hclose $$ %f_pool %ls_pool [] Hpool
  ipureintro
  refine ⟨hls, hcov,
    fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
    fun ℓ h => by rw [hft_eq]; exact hshr_e ℓ h,
    fun ℓ B hB hc => by rw [hft_eq]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hc,
    fun ℓ q hq => by
      obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbor_eq ℓ).mpr hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), by rw [hft_eq]; exact hft⟩,
    fun ℓ hs => by rw [hft_eq] at hs; exact hS ℓ hs,
    fun ℓ v_shr hf => hval ℓ v_shr ((hfind_rem ℓ).symm.trans hf),
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ),
    fun ℓ ℓ_pl hLe => by
      rcases (hL_ext ℓ ℓ_pl hLe).1 with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
        subst hBA; rw [hA_no_loan ℓ] at hc; cases hc⟩

private def FindSharedLoanCompat (ρ : DataEnv) (Ω_l Ω_r : State) : Prop :=
  (∀ ℓ_out v_out ℓ_in, Ω_l.findSharedLoanVal? ℓ_out = some v_out →
    v_out.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out', Ω_r.findSharedLoanVal? ℓ_out = some v_out' ∧ v_out'.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ_out v_out' ℓ_in, Ω_r.findSharedLoanVal? ℓ_out = some v_out' →
    v_out'.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out, Ω_l.findSharedLoanVal? ℓ_out = some v_out ∧ v_out.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ v_shr', Ω_r.findSharedLoanVal? ℓ = some v_shr' →
    ∃ v_shr, Ω_l.findSharedLoanVal? ℓ = some v_shr ∧
      ∀ {L S S_sym u_pl hv_s}, ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym → ValMatchesLLBCShr L S ρ v_shr' u_pl hv_s S_sym)

private theorem FindSharedLoanCompat.of_eq {ρ : DataEnv} {Ω_l Ω_r : State}
    (h : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ) :
    FindSharedLoanCompat ρ Ω_l Ω_r :=
  ⟨fun ℓ_out v_out _ hf hcs => ⟨v_out, (h ℓ_out).trans hf, hcs⟩,
   fun ℓ_out v_out' _ hf hcs => ⟨v_out', (h ℓ_out).symm.trans hf, hcs⟩,
   fun ℓ v_shr' hf => ⟨v_shr', (h ℓ).symm.trans hf, id⟩⟩

private theorem regionAbs_containsLoan_iff_parts (A : RegionAbs) (ℓ : Loan) :
    A.containsLoan ℓ = Bool.true ↔
      A.containsLoanShr ℓ = Bool.true ∨ A.containsBorrowShrRes ℓ = Bool.true ∨
      A.containsLoanMut ℓ = Bool.true ∨ A.containsBorrowMut ℓ = Bool.true ∨
      A.containsKeyPresLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsLoanShr,
    RegionAbs.containsBorrowShrRes, RegionAbs.containsLoanMut, RegionAbs.containsBorrowMut,
    Bool.or_eq_true, List.any_eq_true]
  have hv : ∀ v : Val, v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨ v.containsBorrowMut ℓ = Bool.true := by
    intro v; induction v <;> simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] <;> grind
  constructor
  · rintro (⟨w, hw, hc⟩ | hk)
    · rcases (hv w).mp hc with h1 | h2 | h3 | h4
      · exact .inl ⟨w, hw, h1⟩
      · exact .inr (.inl ⟨w, hw, h2⟩)
      · exact .inr (.inr (.inl ⟨w, hw, h3⟩))
      · exact .inr (.inr (.inr (.inl ⟨w, hw, h4⟩)))
    · exact .inr (.inr (.inr (.inr hk)))
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | hk)
    · exact .inl ⟨w, hw, (hv w).mpr (.inl h)⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inl h))⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inr (.inl h)))⟩
    · exact .inl ⟨w, hw, (hv w).mpr (.inr (.inr (.inr h)))⟩
    · exact .inr hk

private theorem absBorrowMutPayloadOK_containsBorrowMut_false {z : Val}
    (hz : absBorrowMutPayloadOK z = Bool.true) (ℓ : Loan) : z.containsBorrowMut ℓ = Bool.false := by
  induction z with
  | pair a b iha ihb =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hz
    simp [Val.containsBorrowMut, iha hz.1, ihb hz.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hz
  | _ => simp_all [absBorrowMutPayloadOK, Val.containsBorrowMut]

private theorem val_containsBorrowMut_iff_activeBorrowMutTys {v : Val}
    (hnn : absValNoNestedRef v = Bool.true) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ activeBorrowMutTys v := by
  induction v with
  | borrowMut ℓ' z _ =>
    have hz := absBorrowMutPayloadOK_containsBorrowMut_false (z := z) hnn ℓ
    simp only [Val.containsBorrowMut, activeBorrowMutTys, hz, Bool.or_false, beq_iff_eq,
      List.mem_singleton, Prod.mk.injEq]
    exact ⟨fun h => ⟨z.ty, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | pair a b iha ihb =>
    simp only [absValNoNestedRef, Bool.and_eq_true] at hnn
    simp only [Val.containsBorrowMut, activeBorrowMutTys, Bool.or_eq_true, List.mem_append,
      iha hnn.1, ihb hnn.2]
    exact ⟨fun h => h.elim (fun ⟨τ, ht⟩ => ⟨τ, .inl ht⟩) (fun ⟨τ, ht⟩ => ⟨τ, .inr ht⟩),
           fun ⟨τ, ht⟩ => ht.elim (fun h => .inl ⟨τ, h⟩) (fun h => .inr ⟨τ, h⟩)⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hnn
  | _ => simp [Val.containsBorrowMut, activeBorrowMutTys]

private theorem stateRel_updateAbsVals_agree_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hnnA : ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hwf' : ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hcompat : FindSharedLoanCompat ρ.vars Ω_l (Ω_l.updateAbsVals A.absId vals'))
    (hagree_step : ∀ {S}, ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S →
      ShrCtxLocalEvalAgree qTargets (Ω_l.updateAbsVals A.absId vals') ρ.vars S)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ)
    (hperm : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs))
    (hvals_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → ¬ (Ω_l.updateAbsVals A.absId vals').containsValsSym σ)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ S_sym_ext := by
  have hmem := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with vals := vals' }
  have hlmut_eq : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ := by
    have hiff : ∀ B : RegionAbs, ∀ ℓ, B.containsLoanMut ℓ = Bool.true ↔
        ∃ τ, (ℓ, τ) ∈ regionAbsLoanMutTys B := by
      intro B ℓ; simp only [RegionAbs.containsLoanMut, regionAbsLoanMutTys, List.any_eq_true, List.mem_flatMap]
      have hv : ∀ v : Val, v.containsLoanMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ activeLoanMutTys v := by
        intro v; induction v with
        | loanMut ℓ' τ' =>
          simp only [Val.containsLoanMut, activeLoanMutTys, beq_iff_eq, List.mem_singleton,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨τ', h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        | pair a b iha ihb =>
          simp only [Val.containsLoanMut, activeLoanMutTys, Bool.or_eq_true, List.mem_append, iha, ihb]
          exact ⟨fun h => h.elim (fun ⟨τ, ht⟩ => ⟨τ, .inl ht⟩) (fun ⟨τ, ht⟩ => ⟨τ, .inr ht⟩),
                 fun ⟨τ, ht⟩ => ht.elim (fun h => .inl ⟨τ, h⟩) (fun h => .inr ⟨τ, h⟩)⟩
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
        | _ => simp [Val.containsLoanMut, activeLoanMutTys]
      exact ⟨fun ⟨w, hw, hc⟩ => let ⟨τ, ht⟩ := (hv w).mp hc; ⟨τ, w, hw, ht⟩,
             fun ⟨τ, w, hw, ht⟩ => ⟨w, hw, (hv w).mpr ⟨τ, ht⟩⟩⟩
    intro ℓ; apply Bool.eq_iff_iff.mpr; rw [hiff A' ℓ, hiff A ℓ, hmut]
  have hnnA' : ∀ w ∈ A'.vals, absValNoNestedRef w = Bool.true :=
    hwf'.noNestedRef.2 A' (List.mem_map.mpr ⟨A, hmem, by simp [A']⟩)
  have hbmut_eq : ∀ ℓ, A'.containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
    have hiff : ∀ B : RegionAbs, (∀ w ∈ B.vals, absValNoNestedRef w = Bool.true) → ∀ ℓ,
        B.containsBorrowMut ℓ = Bool.true ↔ ∃ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys B := by
      intro B hB ℓ
      simp only [RegionAbs.containsBorrowMut, regionAbsBorrowMutTys, List.any_eq_true, List.mem_flatMap]
      exact ⟨fun ⟨w, hw, hc⟩ =>
               let ⟨τ, ht⟩ := (val_containsBorrowMut_iff_activeBorrowMutTys (hB w hw) ℓ).mp hc
               ⟨τ, w, hw, ht⟩,
             fun ⟨τ, w, hw, ht⟩ =>
               ⟨w, hw, (val_containsBorrowMut_iff_activeBorrowMutTys (hB w hw) ℓ).mpr ⟨τ, ht⟩⟩⟩
    intro ℓ; apply Bool.eq_iff_iff.mpr; rw [hiff A' hnnA' ℓ, hiff A hnnA ℓ, hbor]
  have hloan_eq : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    apply Bool.eq_iff_iff.mpr
    have hkpl : A'.containsKeyPresLoan ℓ = A.containsKeyPresLoan ℓ := rfl
    rw [regionAbs_containsLoan_iff_parts, regionAbs_containsLoan_iff_parts,
      hlshr ℓ, hbshr ℓ, hlmut_eq ℓ, hbmut_eq ℓ, hkpl]
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.updateAbsVals hmem) $$ Hst with ⟨HA, Hpool, Hclose⟩
  irevert HA; dsimp only [OwnAbsEntry]
  iintro ⟨#HagA, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hvb, %hq_req⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  have hout_id : (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases h : a = A.absId <;> simp [h]
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  have hall_abs : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := by
    clear hpool_res hshr_e hshr_a hqt hS hval hagree hq_req hL_ext
    suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
        ∀ B₀ ∈ abs, B₀.absId = A.absId → B₀ = A from h hnd hmem
    intro abs hnd' hm' B₀ hB₀ hBid
    induction abs with
    | nil => cases hm'
    | cons X xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd' hm' hB₀
      rcases hB₀ with rfl | hB₀ <;> rcases hm' with rfl | hm'
      · rfl
      · exact False.elim (hnd'.1 (hBid ▸ List.mem_map_of_mem hm'))
      · exact False.elim (hnd'.1 (hBid.symm ▸ List.mem_map_of_mem hB₀))
      · exact ih hnd'.2 hm' hB₀
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; rw [hBA] at hc; simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hlshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hlshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; rw [hBA] at hc; simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hbshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hbshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv,
    (fun a => if a == A.absId then fracsReq A.absId else fracsReq a),
    (fun a => if a == A.absId then fracsOut A.absId else fracsOut a),
    f_pool, ls_pool
  isplitl []; · ipureintro; exact extSymCtxPin_updateAbsVals hpin hvals_nosym
  iapply Hclose $$ %vals' %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool [] [Hraw Hpsh Hpmh Hinterp] Hpool
  · ipureintro
    simp only [hout_id, hfold_out]
    refine ⟨hperm, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      hshr_e,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => ⟨(hcbor_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
      hS,
      fun ℓ v_shr' hf' => ?_,
      hagree_step hagree,
      fun ℓ ℓ_pl hLe => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ A hmem ((hlshr ℓ) ▸ hc)
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hB₀ hc
    · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
    · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_⟩
      · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
        · exact .inl hE
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_abs B₀ hB₀ hBid; subst B₀
            exact .inr ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hloan_eq ℓ).symm ▸ hc⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
      · rw [hlshr ℓ]; exact Bool.eq_false_iff.mpr fun h => hnshr (.inr ⟨A, hmem, h⟩)
      · rw [hlmut_eq ℓ]; exact Bool.eq_false_iff.mpr fun h => hnmut (.inr ⟨A, hmem, h⟩)
  · ihave HA' : OwnAbsEntry (GF := GF) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A' $$ [Hraw Hpsh Hpmh Hinterp]
    · iapply (OwnAbsEntry.congr_abs (A := A) (A' := A') rfl hmut hbor hbshr
        (fun ℓ hs => by rw [hlshr ℓ]; exact hq_req ℓ hs) rfl htrip)
      dsimp only [OwnAbsEntry]; isplitl []; · iexact HagA
      iexists v_back, rawHeld, projShrHeld, projMutHeld
      isplitl []; · ipureintro; exact ⟨hvb, hq_req⟩
      · iframe Hraw Hpsh Hpmh Hinterp
    irevert HA'; dsimp only [OwnAbsEntry]; iintro HA'; iexact HA'

private theorem stateRel_updateAbsVals_congr_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hnnA : ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hwf' : ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hfind : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ))
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ)
    (hperm : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs))
    (hvals_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → ¬ (Ω_l.updateAbsVals A.absId vals').containsValsSym σ)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ S_sym_ext := by
  have hnd : (Ω_l.abs.map RegionAbs.absId).Nodup := by
    have hmap : List.map RegionAbs.absId (Ω_l.updateAbsVals A.absId vals').abs =
        List.map RegionAbs.absId Ω_l.abs := by
      simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun B _ => ?_
      dsimp only [Function.comp_def]
      cases h : B.absId == A.absId
      · simp
      · simp [beq_iff_eq.mp h]
    exact hmap ▸ hwf'.wf.allUniqueAbs
  have hfind_st := findSome?_updateAbsVals_eq hnd (List.mem_of_find?_eq_some hA) hfind
  exact stateRel_updateAbsVals_agree_sound hA hnnA hwf' hmut hbor hbshr hlshr
    (FindSharedLoanCompat.of_eq hfind_st)
    (fun hagree => hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)) htrip hperm hvals_nosym

private theorem findSome?_append_middle_none {α β : Type} (f : α → Option β) (xs ys : List α) {z : α}
    (hz : f z = none) : (xs ++ [z] ++ ys).findSome? f = (xs ++ ys).findSome? f := by
  induction xs with
  | nil => simp [hz]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem findSome?_append_middle_two {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hb : f b = none) : (xs ++ [a, b] ++ ys).findSome? f = (xs ++ [a] ++ ys).findSome? f := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.findSome?]
    cases f a with
    | none => simp [hb]
    | some _ => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem findSome?_append_middle_congr {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hab : f a = f b) : (xs ++ [a] ++ ys).findSome? f = (xs ++ [b] ++ ys).findSome? f := by
  induction xs with
  | nil => simp only [List.nil_append, List.singleton_append, List.findSome?, hab]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem val_props_of_hasNoBorrows {v : Val} (h : v.hasNoBorrows = Bool.true) :
    activeBorrowMutTys v = [] ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ valAllSymBs v = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [activeBorrowMutTys, Val.containsBorrowShrRes, valAllSymBs]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀, c₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁, c₁⟩ := ih₁ h.2
    exact ⟨by simp [activeBorrowMutTys, a₀, a₁], fun ℓ => by simp [Val.containsBorrowShrRes, b₀, b₁],
      by simp [valAllSymBs, c₀, c₁]⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    obtain ⟨a, b, c⟩ := ih h
    exact ⟨a, fun ℓ => by simpa [Val.containsBorrowShrRes] using b ℓ, c⟩
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ => simp [Val.hasNoBorrows] at h

private theorem val_props_of_hasNoLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧ valAllSymBs v = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
    simp [activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes, Val.containsLoanShr, Val.findSharedLoan?, valAllSymBs]
  | left _ _ ih | right _ _ ih =>
    obtain ⟨a, b, c, d, e, f⟩ := ih h; exact ⟨a, b, c, d, e, f⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀, c₀, d₀, e₀, f₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ := ih₁ h.2
    exact ⟨by simp [activeLoanMutTys, a₀, a₁], by simp [activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, c₀, c₁],
      fun ℓ => by simp [Val.containsLoanShr, d₀, d₁],
      fun ℓ => by simp [Val.findSharedLoan?, e₀, e₁],
      by simp [valAllSymBs, f₀, f₁]⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

theorem stateRel_absClearValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true) (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  obtain ⟨hlm, hbm, hbr, hls, hfl, hsb⟩ := val_props_of_hasNoLoansOrBorrows hno
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absClearValue hA hno hvals huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, hlm]
  · simp [regionAbsBorrowMutTys, hvals, hbm]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, hbr ℓ]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, hls ℓ]
  · intro ℓ; rw [hvals]; exact (findSome?_append_middle_none _ pre suf (hfl ℓ)).symm
  · rw [hvals]
    exact NestedShrTriple.of_mem fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
  · rw [hvals]; simp [hsb]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      refine ⟨x, ?_, hcx⟩
      rw [hvals]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · exact hnv hΩ

theorem stateRel_absEndDupSharedBorrow_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ S_sym_ext := by
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absEndDupSharedBorrow hA hvals hloan huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys]
  · intro ℓ'; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes]
  · intro ℓ'; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ'; rw [hvals]; exact (findSome?_append_middle_two _ pre suf rfl).symm
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂]) (mid' := [.borrowShr ℓ τ₁])
      fun z hz => ⟨z, by simp only [List.mem_singleton] at hz; subst hz; simp, fun _ _ _ h => h⟩
  · rw [hvals]; simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      refine ⟨x, ?_, hcx⟩
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | rfl) | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl rfl))
      · exact .inr h
    · exact hnv hΩ

theorem stateRel_absDeconstructPair_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ S_sym_ext := by
  obtain ⟨hbm₀, hbr₀, _⟩ := val_props_of_hasNoBorrows hno₀
  obtain ⟨hbm₁, hbr₁, _⟩ := val_props_of_hasNoBorrows hno₁
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absDeconstructPair hA hvals hno₀ hno₁ huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm₀, hbm₁]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr₀ ℓ, hbr₁ ℓ]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr, Bool.or_assoc]
  · intro ℓ; rw [hvals]; clear hvals
    induction pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.findSome?, Val.findSharedLoan?]
      cases v₀.findSharedLoan? ℓ with
      | some _ => rfl
      | none => cases v₁.findSharedLoan? ℓ <;> rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.findSome?] at ih ⊢
      cases x.findSharedLoan? ℓ with
      | none => exact ih
      | some _ => rfl
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [.pair v₀ v₁]) (mid' := [v₀, v₁]) fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨.pair z v₁, List.mem_singleton.mpr rfl, fun _ _ _ h => .inl h⟩
      · rw [List.mem_singleton] at hz; subst hz
        exact ⟨.pair v₀ z, List.mem_singleton.mpr rfl, fun _ _ _ h => .inr h⟩
  · rw [hvals]; simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (h | rfl | rfl) | h
      · exact ⟨x, .inl (.inl h), hcx⟩
      · exact ⟨x.pair v₁, .inl (.inr rfl), by simp [Val.containsSym, hcx]⟩
      · exact ⟨v₀.pair x, .inl (.inr rfl), by simp [Val.containsSym, hcx]⟩
      · exact ⟨x, .inr h, hcx⟩
    · exact hnv hΩ

theorem stateRel_absDeconstructSum_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ S_sym_ext := by
  obtain ⟨hbm, hbr, _⟩ := val_props_of_hasNoBorrows hno
  refine stateRel_updateAbsVals_congr_sound hA (hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hA)) (hwf.preserves_absDeconstructSum hA hw_eq hvals hno huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr ℓ]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ; rw [hvals]
    exact findSome?_append_middle_congr _ pre suf (by rcases hw_eq with rfl | rfl <;> rfl)
  · rw [hvals]
    exact NestedShrTriple.middle (mid := [w]) (mid' := [v]) fun z hz => by
      rw [List.mem_singleton] at hz; subst hz
      exact ⟨w, List.mem_singleton.mpr rfl, fun _ _ _ h => by rcases hw_eq with rfl | rfl <;> exact h⟩
  · rw [hvals]; rcases hw_eq with rfl | rfl <;> simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      rw [hvals]
      simp only [List.mem_append, List.mem_singleton] at hx ⊢
      rcases hx with (h | rfl) | h
      · exact ⟨x, .inl (.inl h), hcx⟩
      · exact ⟨w, .inl (.inr rfl), by rcases hw_eq with rfl | rfl <;> exact hcx⟩
      · exact ⟨x, .inr h, hcx⟩
    · exact hnv hΩ

theorem llbcVal_update_self_of_lookup {v u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v.lookup vh = some u) : v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [LLBC.Val.lookup] at hlook; simp [LLBC.Val.update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.lookup] at hlook <;> simp only [LLBC.Val.update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

private theorem val_containsLoanShr_false_of_no {u : Val} (h : valHasNoLoanShr u = Bool.true) :
    ∀ ℓ', u.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
  induction u <;> simp_all [Val.containsLoanShr, valHasNoLoanShr]

theorem val_isBot_eq_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hb : w.isBot = u.isBot) :
    v_r'.isBot = v_r.isBot := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · cases hvl; cases hvu; exact hb
  · rw [Val.update_prepend] at hvu
    cases v_r <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hvu <;>
      try contradiction
    all_goals rcases hvu with ⟨_, _, rfl⟩; rfl

private theorem val_prop_eq_of_update_self {p : Val → Bool} {v_r v_r' u w : Val} {vh : ValHole}
    (hp : ∀ {x x' b : Val} {vh₀ : ValHole}, x.update vh₀ b = some x' → p x' = Bool.true →
      p x = Bool.true ∨ p b = Bool.true)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : p w = p u) (huf : p u = Bool.false) :
    p v_r' = p v_r := by
  have hwf_f : p w = Bool.false := heq.trans huf
  have hvu_rev : v_r'.update vh u = some v_r := by
    rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  cases h₁ : p v_r' <;> cases h₂ : p v_r
  · rfl
  · rcases hp hvu_rev h₂ with h | h <;> simp_all
  · rcases hp hvu h₁ with h | h <;> simp_all
  · rfl

theorem val_containsBorrowShrRes_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ) :
    v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsBorrowShrRes] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsBorrowShrRes, ih₁ hvl hup]

private theorem ownShrPayload_congr_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {v_r v_r' u w : Val} {vh : ValHole}
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl w u_llbc hu S_sym)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {q a fb fl v_llbc hv},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl v_r v_llbc hv S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl v_r' v_llbc hv S_sym := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Htag, Hz, Hpad⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iframe Htag Hpad; iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%a', %vi, %hp, Haddr, Hc, Hz⟩
      iexists a', vi; isplitl []; · ipureintro; exact hp
      iframe Haddr Hc; iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z ih =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnShrPayload]
      iintro ⟨%qk, %qo, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ih hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro q a fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hshr
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnShrPayload]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

private theorem ownValLoanFrac_congr_at_hole {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {v_r v_r' u w : Val} {vh : ValHole}
    (hvlf : ∀ {fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl u u_llbc hu S_sym ⊢
        OwnValLoanFrac γt L S ρ fb fl w u_llbc hu S_sym)
    (hshr : ∀ {q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ q a fb fl w u_llbc hu S_sym)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') :
    ∀ {fb fl v_llbc hv},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v_r v_llbc hv S_sym ⊢
        OwnValLoanFrac γt L S ρ fb fl v_r' v_llbc hv S_sym := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₁', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₁', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | right z τ₀ ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vl₀, %τ₀', %hv₀, %hp, Hz⟩
      iexists vl₀, τ₀', hv₀; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | borrowMut ℓ₀ z ih =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%vi, %hp, Hz⟩
      iexists vi; isplitl []; · ipureintro; exact hp
      iapply (ih hvl hup) $$ Hz
  | loanShr ℓ₀ z _ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%qk, %qo, %a, %vi, %fli, %hp, Haddr, Hz⟩
      iexists qk, qo, a, vi, fli; isplitl []; · ipureintro; exact hp
      iframe Haddr; iapply (ownShrPayload_congr_at_hole hshr hvl hup) $$ Hz
  | pair z₀ z₁ ih₀ ih₁ =>
    intro fb fl v_llbc hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hvlf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₁; iapply (ih₀ hvl hup) $$ H₀
      · rcases hvu with ⟨z₁', hup, rfl⟩
        dsimp only [OwnValLoanFrac]
        iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
        iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
        iframe H₀; iapply (ih₁ hvl hup) $$ H₁

private theorem val_containsLoan_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoan ℓ = u.containsLoan ℓ) :
    v_r'.containsLoan ℓ = v_r.containsLoan ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoan] using ih hvl hup
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoan, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoan, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoan, ih₁ hvl hup]

private theorem val_containsLoanMut_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoanMut ℓ = u.containsLoanMut ℓ) :
    v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanMut] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanMut, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanMut, ih₁ hvl hup]

private theorem valAllSymBs_perm_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hp : (valAllSymBs w).Perm (valAllSymBs u)) :
    (valAllSymBs v_r').Perm (valAllSymBs v_r) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [valAllSymBs] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact (ih₀ hvl hup).append_right _
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact (ih₁ hvl hup).append_left _

theorem list_set_flatMap_perm {α β : Type} (f : α → List β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (hp : (f b).Perm (f a)) :
    ((xs.set i b).flatMap f).Perm (xs.flatMap f) := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih =>
    cases i with
    | zero => cases hget; simpa using hp.append_right _
    | succ i' => simpa using (ih hget).append_left _

private theorem stateRel_nonAbs_val_congr_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (hwf' : ReorgWF Ω_r ρ)
    (hu_nl : valHasNoLoanShr u = Bool.true)
    (hw_nl : valHasNoLoanShr w = Bool.true)
    (hw_bot : w.isBot = u.isBot)
    (hw_br : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = u.containsLoan ℓ)
    (hw_lm : ∀ ℓ, w.containsLoanMut ℓ = u.containsLoanMut ℓ)
    (hw_nobm : valHasNoBorrowMutAndLoans u = Bool.true → valHasNoBorrowMutAndLoans w = Bool.true)
    (hw_sb : (valAllSymBs w).Perm (valAllSymBs u))
    (hcompat : FindSharedLoanCompat ρ.vars Ω_l Ω_r)
    (hagree_upd : ∀ {S}, ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S → ShrCtxLocalEvalAgree qTargets Ω_r ρ.vars S)
    (hvlf : ∀ {L S S_sym fb fl u_llbc hu},
      OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl u u_llbc hu S_sym ⊢
        OwnValLoanFrac γt L S ρ.vars fb fl w u_llbc hu S_sym)
    (hshr : ∀ {L S S_sym q a fb fl u_llbc hu},
      OwnShrPayload (GF := GF) γt L S ρ.vars q a fb fl u u_llbc hu S_sym ⊢
        OwnShrPayload γt L S ρ.vars q a fb fl w u_llbc hu S_sym)
    (hw_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → w.containsSym σ = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hbot_eq : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hvl hvu hw_bot
  have hsb_perm : (valAllSymBs v_r').Perm (valAllSymBs v_r) := valAllSymBs_perm_of_update hvl hvu hw_sb
  have hcs_eq : ∀ ℓ', v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ' := fun ℓ' =>
    val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc) hvl hvu
      ((val_containsLoanShr_false_of_no hw_nl ℓ').trans (val_containsLoanShr_false_of_no hu_nl ℓ').symm)
      (val_containsLoanShr_false_of_no hu_nl ℓ')
  have hbr_eq : ∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ' :=
    fun ℓ' => val_containsBorrowShrRes_of_update hvl hvu (hw_br ℓ')
  have hloan_eq : ∀ ℓ', v_r'.containsLoan ℓ' = v_r.containsLoan ℓ' :=
    fun ℓ' => val_containsLoan_of_update hvl hvu (hw_loan ℓ')
  have hlm_eq : ∀ ℓ', v_r'.containsLoanMut ℓ' = v_r.containsLoanMut ℓ' :=
    fun ℓ' => val_containsLoanMut_of_update hvl hvu (hw_lm ℓ')
  have hclshr_st : ∀ ℓ, (Ω_l.set id v_r').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ =>
    ⟨fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hs⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact ⟨id', z', hg', hs⟩) (fun h => h),
     fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [hget] at hg'; cases hg'; exact ⟨id', v_r', State.set_self .., (hcs_eq ℓ).symm ▸ hs⟩
      · exact ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hs⟩) (fun h => h)⟩
  have hcbor_st : ∀ ℓ, (Ω_l.set id v_r').containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ =>
    ⟨fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, (hbr_eq ℓ) ▸ hs⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact ⟨id', z', hg', hs⟩) (fun h => h),
     fun hc => hc.imp (fun ⟨id', z', hg', hs⟩ => by
      by_cases hid' : id' = id
      · subst hid'; rw [hget] at hg'; cases hg'; exact ⟨id', v_r', State.set_self .., (hbr_eq ℓ).symm ▸ hs⟩
      · exact ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hs⟩) (fun h => h)⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, _, _, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, _⟩, Hst⟩
  icases (OwnStateWith.focus_id_update_acc hget) $$ Hst with ⟨Hid, Hclose_st⟩
  icases OwnIdEntry.open_raw $$ Hid with
    ⟨%v_llbc, %hv_r, %loc?, ⟨_, _, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
  ihave Hvf' : OwnValLoanFrac γt L S ρ.vars (fracsEnv id) (loanFracsEnv id) v_r' v_llbc hv_r S_sym $$ [Hvf]
  · iapply (ownValLoanFrac_congr_at_hole hvlf hshr hvl hvu) $$ Hvf
  ihave Hid' : OwnIdEntry γt L S S_sym ρ.vars uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') id v_r' $$ [Hclose_id Hpt Hvf']
  · iapply Hclose_id $$ %v_r' %v_llbc %hv_r %(fracsEnv id) %(loanFracsEnv id) [] Hpt Hvf'
    ipureintro
    exact ⟨fun hn => hρ_r (hbot_eq ▸ hn),
      fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn)
        (hw_nobm (valHasNoBorrowMutAndLoans_of_lookup (hno_r hn) hvl)) hvu⟩
  have hfold_eq : foldEnvFrac (Ω_l.set id v_r').env
      (fun id' => if (id' == id) = true then fracsEnv id else fracsEnv id') =
      foldEnvFrac Ω_l.env fracsEnv := by
    dsimp only [State.set]
    rw [foldEnvFrac_set_of_some fracsEnv (fracsEnv id) hget, ← foldEnvFrac_delete fracsEnv hget]
  have hfold_loan_eq : foldEnvFrac (Ω_l.set id v_r').env
      (fun id' => if (id' == id) = true then loanFracsEnv id else loanFracsEnv id') =
      foldEnvFrac Ω_l.env loanFracsEnv := by
    dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget, ← foldEnvFrac_delete loanFracsEnv hget]
  ihave Hout : (|={E}=> OwnStateWith γt E L S S_sym uMap bMap
      (fun id' => if id' == id then fracsEnv id else fracsEnv id')
      (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id')
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext (Ω_l.set id v_r') ρ) $$ [Hclose_st Hid']
  · iapply Hclose_st $$ %v_r' %(fracsEnv id) %(loanFracsEnv id) %uMap %bMap %f_pool %ls_pool [] [] Hid'
    · ipureintro
      simp only [hfold_eq, hfold_loan_eq]
      refine ⟨hsb_perm, fun _ _ _ => trivial, fun _ _ _ => trivial, hls, hcov,
        fun ℓ hc => hpool_res ℓ ((hclshr_st ℓ).mp hc),
        fun ℓ ⟨id', z', hg', hcs⟩ => ?_,
        hshr_a,
        fun ℓ q hq => ⟨(hcbor_st ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_st ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
        hS,
        fun ℓ v_shr' hf' => ?_,
        hagree_upd hagree,
        fun ℓ ℓ_pl hLe => ?_⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; exact hshr_e ℓ ⟨id', v_r, hget, (hcs_eq ℓ) ▸ hcs⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact hshr_e ℓ ⟨id', z', hg', hcs⟩
      · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
      · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, ?_, ?_⟩
        · rcases hcl with ⟨id', z', hg', hc⟩ | hA
          · by_cases hid' : id' = id
            · subst hid'; rw [hget] at hg'; cases hg'
              exact .inl ⟨id', v_r', State.set_self .., (hloan_eq ℓ).symm ▸ hc⟩
            · exact .inl ⟨id', z', by rw [State.set_ne _ _ hid']; exact hg', hc⟩
          · exact .inr hA
        · rw [hcs_eq ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnshr (.inl ⟨id, v_r, hget, hc⟩)
        · rw [hlm_eq ℓ]; exact Bool.eq_false_iff.mpr fun hc => hnmut (.inl ⟨id, v_r, hget, hc⟩)
    · iintro Hp; imodintro; iexact Hp
  imod Hout with Hout; imodintro
  isplitl []; · ipureintro; exact hwf'
  · iexists L, S, S_sym, uMap, _, _, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact extSymCtxPin_of_update hpin hupd hw_nosym
    iexact Hout

private theorem findSharedLoan?_eq_none_of_contains_false {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.false) : v.findSharedLoan? ℓ = none :=
  Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false h)

private theorem containsLoanShr_false_of_findSharedLoan?_eq_none {v : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = none) : v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | loanShr ℓ₀ v₀ ih =>
    simp only [Val.findSharedLoan?] at h; split at h
    · cases h
    · rename_i hne
      simp only [Val.containsLoanShr, ih h, Bool.or_false, beq_eq_false_iff_ne]
      exact fun heq => hne (by simp [heq])
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at h; cases h
    | none => rw [h₀] at h; simp [Val.containsLoanShr, ih₀ h₀, ih₁ h]

private theorem val_findSharedLoan?_of_update_no_loanShr {v_r v_r' u w w_s : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : u.containsLoanShr ℓ' = Bool.false) (hcw : w.containsLoanShr ℓ' = Bool.false)
    (hf : v_r.findSharedLoan? ℓ' = some w_s) :
    v_r'.findSharedLoan? ℓ' = some w_s ∨
      ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
        v_r'.findSharedLoan? ℓ' = some w_s' := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hvl hup hf
  | loanShr ℓ₀ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      simp only [Val.findSharedLoan?] at hf ⊢
      split at hf
      · rename_i hbeq; cases hf
        exact .inr ⟨vh', z', hvl, hup, by simp [hbeq]⟩
      · rename_i hbeq
        rcases ih hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
        · exact .inl (by simp [hbeq, heq])
        · exact .inr ⟨vh'', w_s', hl', hu', by simp [hbeq, hf']⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; rw [findSharedLoan?_eq_none_of_contains_false hcu] at hf; cases hf
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ =>
          rw [hz₀] at hf; cases hf
          rcases ih₀ hvl hup hz₀ with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩
        | none =>
          rw [hz₀] at hf
          have hz₀' : z₀'.findSharedLoan? ℓ' = none := by
            refine findSharedLoan?_eq_none_of_contains_false ?_
            cases hc : z₀'.containsLoanShr ℓ' with
            | false => rfl
            | true =>
              rcases containsLoanShr_of_val_update hup hc with hc₀ | hcw'
              · rw [containsLoanShr_false_of_findSharedLoan?_eq_none hz₀] at hc₀; cases hc₀
              · rw [hcw] at hcw'; cases hcw'
          exact .inl (by simp [hz₀', hf])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        simp only [Val.findSharedLoan?] at hf ⊢
        cases hz₀ : z₀.findSharedLoan? ℓ' with
        | some w₀ => rw [hz₀] at hf; cases hf; exact .inl rfl
        | none =>
          rw [hz₀] at hf
          rcases ih₁ hvl hup hf with heq | ⟨vh'', w_s', hl', hu', hf'⟩
          · exact .inl (by simp [heq])
          · exact .inr ⟨vh'', w_s', hl', hu', by simp [hf']⟩

private theorem state_findSharedLoanVal?_of_update_no_loanShr
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (_hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      Ω'.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω'.findSharedLoanVal? ℓ' = some w_s' := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  intro ℓ' w_s hfw
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [hg₀] at hget; cases hget
      rcases val_findSharedLoan?_of_update_no_loanShr hvl hvu (hcu ℓ') (hcw ℓ') hfz with
        heq | ⟨vh', w_s', hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', heq⟩))
      · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', State.set_self Ω id₀ v_r', hf''⟩)⟩
    · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inl ⟨id₀, z₀, by rw [State.set_ne Ω v_r' hid]; exact hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem evalVal_not_lookup_bot {Ω : State} {ρ : DataEnv} {w_s : Val} {vh : ValHole} {τ : Ty}
    {hv : DataVal} (hlk : w_s.lookup vh = some (.bot τ)) (hev : EvalValData Ω ρ w_s (some hv)) :
    False := by
  suffices h : ∀ hv?, EvalValData Ω ρ w_s hv? → ∀ {hv}, hv? = some hv → w_s.lookup vh = some (.bot τ) → False from
    h (some hv) hev rfl hlk
  clear hev hlk hv
  intro hv? hev
  induction hev generalizing vh with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | borrowShr _ _ _ | borrowRes _ _ _ =>
    intro _ _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | bot _ | loanMut _ _ | ignored _ => intro _ heq; cases heq
  | @left z _ hv₀? _ ih | @right z _ hv₀? _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      cases hv₀? <;> cases heq; exact ih rfl hlk
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih heq hlk
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ heq hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at heq; exact ih₀ rfl hlk
      · cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at heq; exact ih₁ rfl hlk

private theorem val_update_abs_props_eq {v_r v_r' u w : Val} {vh : ValHole}
    (hnn : absValNoNestedRef v_r = Bool.true) (hnotpi : absBorrowMutPayloadOK u = Bool.false)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hlm : activeLoanMutTys w = activeLoanMutTys u)
    (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hls : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
    (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hnn hvl hup
  | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hnn hvl hup
  | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      simp only [absValNoNestedRef] at hnn
      rw [absBorrowMutPayloadOK_of_lookup hnn hvl] at hnotpi; cases hnotpi
  | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨a, b, c, d⟩ := ih hnn hvl hup
      exact ⟨a, b, c, fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      simp only [absValNoNestedRef, Bool.and_eq_true] at hnn
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        obtain ⟨a, b, c, d⟩ := ih₀ hnn.1 hvl hup
        exact ⟨by simp [activeLoanMutTys, a], by simp [activeBorrowMutTys, b],
          fun ℓ => by simp [Val.containsBorrowShrRes, c ℓ], fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩
        obtain ⟨a, b, c, d⟩ := ih₁ hnn.2 hvl hup
        exact ⟨by simp [activeLoanMutTys, a], by simp [activeBorrowMutTys, b],
          fun ℓ => by simp [Val.containsBorrowShrRes, c ℓ], fun ℓ => by simp [Val.containsLoanShr, d ℓ]⟩

private theorem state_abs_findSharedLoanVal?_of_update_no_loanShr
    {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s, Ω.findSharedLoanVal? ℓ' = some w_s →
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' := by
  intro ℓ' w_s hfw
  have hmemA := List.mem_of_find?_eq_some hA
  rw [State.findSharedLoanVal?_eq_some_iff (hu ℓ')] at hfw
  rcases hfw with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := by
        suffices h : ∀ {abs : List RegionAbs}, (abs.map RegionAbs.absId).Nodup → A ∈ abs →
            A₀ ∈ abs → A₀ = A from h hall hmemA hA₀
        intro abs hnd hm hB; induction abs with
        | nil => cases hm
        | cons X xs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hm hB
          rcases hB with rfl | hB <;> rcases hm with rfl | hm
          · rfl
          · exact False.elim (hnd.1 (hBid ▸ List.mem_map_of_mem hm))
          · exact False.elim (hnd.1 (hBid.symm ▸ List.mem_map_of_mem hB))
          · exact ih hnd.2 hm hB
      subst A₀
      let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
      have hmemA' : A' ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      by_cases hji : j = idx
      · subst hji
        have hv_eq : A.vals[j] = v_r := by simpa [List.getElem?_eq_getElem hj_lt] using hidx
        rw [hv_eq] at hfz
        have hmem_v' : v_r' ∈ A'.vals := by
          refine List.mem_of_getElem? (i := j) ?_
          simp [A', hj_lt]
        rcases val_findSharedLoan?_of_update_no_loanShr hvl hvu (hcu ℓ') (hcw ℓ') hfz with
          heq | ⟨vh', w_s', hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', v_r', hmem_v', heq⟩))
        · exact .inr ⟨vh', w_s', hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
            (.inr ⟨A', hmemA', v_r', hmem_v', hf''⟩)⟩
      · have hmem_z : A.vals[j] ∈ A'.vals := by
          refine List.mem_of_getElem? (i := j) ?_
          simp [A', List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj_lt]
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A', hmemA', A.vals[j], hmem_z, hfz⟩))
    · have hmemA₀ : A₀ ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs :=
        List.mem_map.mpr ⟨A₀, hA₀, by simp [hBid]⟩
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨A₀, hmemA₀, z₀, hz₀, hfz⟩))

theorem list_set_flatMap_eq {α β : Type} (f : α → List β) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

theorem list_set_any_eq {α : Type} (f : α → Bool) {xs : List α} {i : Nat} {a b : α}
    (hget : xs[i]? = some a) (heq : f b = f a) : (xs.set i b).any f = xs.any f := by
  induction xs generalizing i with
  | nil => cases hget
  | cons x xs ih => cases i <;> simp_all

private theorem evalVal_imp_of_step_not_bot {Ω_l Ω_r : State} {ρ : DataEnv} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv_z : DataVal} (hev : EvalValData Ω_l ρ z (some hv_z)) :
    EvalValData Ω_r ρ z (some hv_z) := by
  suffices h : ∀ hv?, EvalValData Ω_l ρ z hv? → ∀ {hv_z}, hv? = some hv_z → EvalValData Ω_r ρ z hv? from
    h (some hv_z) hev rfl
  clear hev hv_z
  intro hv? hev
  induction hev with
  | lit l => intro _ _; exact .lit l
  | rawPtr bi off τ => intro _ _; exact .rawPtr bi off τ
  | sym σ τ => intro _ _; exact .sym σ τ
  | symB σ τ => intro _ _; exact .symB σ τ
  | bot | loanMut | ignored => intro _ h; cases h
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    intro _ hp; cases hv₀? <;> cases hv₁? <;> simp [pairDataOpt] at hp
    exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ _ hv₀? _ ih => intro _ hl; cases hv₀? <;> simp at hl; exact .left _ (ih rfl)
  | @right _ _ hv₀? _ ih => intro _ hr; cases hv₀? <;> simp at hr; exact .right _ (ih rfl)
  | borrowMut _ _ ih => intro _ h; exact .borrowMut _ (ih h)
  | loanShr _ _ ih => intro _ h; exact .loanShr _ (ih h)
  | @borrowShr ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowShr τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot hl' (hs ▸ hew))
  | @borrowRes ℓ' τ' w' hv'? hfw hew ih =>
    intro _ hs
    rcases hstep ℓ' w' hfw with hfw' | ⟨vh', _, hl', _, _⟩
    · exact .borrowRes τ' hfw' (ih hs)
    · exact False.elim (evalVal_not_lookup_bot hl' (hs ▸ hew))

private theorem agree_of_step_not_bot {qTargets : FracMap} {Ω_l Ω_r : State} {ρ : DataEnv} {S : ShrCtx} {τ₁ τ₂ : Ty}
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some (.bot τ₁) ∧ w_s.update vh' (.bot τ₂) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', _, hl', _, _⟩
  · exact ⟨w_s, hfw', evalVal_imp_of_step_not_bot hstep hew⟩
  · exact False.elim (evalVal_not_lookup_bot hl' hew)

private theorem valMatchesLLBCShr_of_update_same {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {v v' u w : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : DataVal}
    (huw : ∀ {u_llbc hu}, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym → ValMatchesLLBCShr L S ρ w u_llbc hu S_sym)
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ValMatchesLLBCShr L S ρ v' v_llbc hv S_sym := by
  induction v generalizing vh v' v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | right z τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, ih hvl hup hm₀⟩
  | borrowMut ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨u₀, rfl, hm₀⟩
      exact ⟨u₀, rfl, ih hvl hup hm₀⟩
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; rcases hm with ⟨hS, hm₀⟩
      exact ⟨hS, ih hvl hup hm₀⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact huw hm
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, ih₀ hvl hup hm₀, hm₁⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, ih₁ hvl hup hm₁⟩

private theorem FindSharedLoanCompat.of_bi_steps {ρ : DataEnv} {Ω_l Ω_r : State} {u w : Val}
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false)
    (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
    (huw : ∀ {L S S_sym u_llbc hu}, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym → ValMatchesLLBCShr L S ρ w u_llbc hu S_sym)
    (hfwd : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hbwd : ∀ ℓ' w_s', Ω_r.findSharedLoanVal? ℓ' = some w_s' →
      Ω_l.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω_l.findSharedLoanVal? ℓ' = some w_s) :
    FindSharedLoanCompat ρ Ω_l Ω_r := by
  refine ⟨fun ℓ_out v_out ℓ_in hf hcs => ?_, fun ℓ_out v_out' ℓ_in hf' hcs' => ?_, fun ℓ v_shr' hf' => ?_⟩
  · rcases hfwd ℓ_out v_out hf with heq | ⟨vh', w_s', hl', hu', heq⟩
    · exact ⟨v_out, heq, hcs⟩
    · have hceq := val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc)
        hl' hu' ((hcw ℓ_in).trans (hcu ℓ_in).symm) (hcu ℓ_in)
      exact ⟨w_s', heq, hceq.trans hcs⟩
  · rcases hbwd ℓ_out v_out' hf' with heq | ⟨vh', w_s, hl', hu', heq⟩
    · exact ⟨v_out', heq, hcs'⟩
    · have hceq := val_prop_eq_of_update_self (fun hup hc => containsLoanShr_of_val_update hup hc)
        hl' hu' ((hcu ℓ_in).trans (hcw ℓ_in).symm) (hcw ℓ_in)
      exact ⟨w_s, heq, hceq.trans hcs'⟩
  · rcases hbwd ℓ v_shr' hf' with heq | ⟨vh', w_s, hl', hu', heq⟩
    · exact ⟨v_shr', heq, id⟩
    · have hl_rev : w_s.lookup vh' = some u := Val.lookup_of_update hu'
      have hu_rev : w_s.update vh' w = some v_shr' := by
        rw [Val.update_idem hu', Val.update_self_of_lookup hl']
      exact ⟨w_s, heq, valMatchesLLBCShr_of_update_same huw hl_rev hu_rev⟩

private theorem state_nonAbs_rev_step {Ω Ω' : State} {h : Hole} {u w : Val}
    (hu : Ω.UniqueLoanShr) (hu' : Ω'.UniqueLoanShr)
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', Ω'.findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hvl' : v_r'.lookup (holeToValHole h) = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update (holeToValHole h) u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨A₀, hA₀, z₀, hz₀, hfz⟩
  · by_cases hid : id₀ = id
    · subst hid; rw [State.set_self] at hg₀; cases hg₀
      rcases val_findSharedLoan?_of_update_no_loanShr hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
        heq | ⟨vh', w_s, hl'', hu'', hf''⟩
      · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, heq⟩))
      · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, v_r, hget, hf''⟩)⟩
    · rw [State.set_ne Ω v_r' hid] at hg₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

private theorem state_abs_rev_step {Ω : State} {A : RegionAbs} {idx : Nat} {v_r v_r' u w : Val} {vh : ValHole}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hcu : ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) (hcw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ' w_s', (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = some w_s' →
      Ω.findSharedLoanVal? ℓ' = some w_s' ∨
        ∃ vh' w_s, w_s'.lookup vh' = some w ∧ w_s'.update vh' u = some w_s ∧
          Ω.findSharedLoanVal? ℓ' = some w_s := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hvl' : v_r'.lookup vh = some w := Val.lookup_of_update hvu
  have hvu' : v_r'.update vh u = some v_r := by rw [Val.update_idem hvu, Val.update_self_of_lookup hvl]
  intro ℓ' w_s' hfw'
  rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfw' with ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B', hB', z₀, hz₀, hfz⟩
  · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩))
  · rcases List.mem_map.mp hB' with ⟨A₀, hA₀, rfl⟩
    by_cases hBid : A₀.absId = A.absId
    · have hBA : A₀ = A := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hA₀ (beq_iff_eq.mpr hBid)
      subst A₀; simp only [beq_self_eq_true, ↓reduceIte] at hz₀
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hz₀
      have hj_lt₀ : j < A.vals.length := by simpa using hj_lt
      by_cases hji : j = idx
      · subst hji; simp only [List.getElem_set_self] at hfz
        rcases val_findSharedLoan?_of_update_no_loanShr hvl' hvu' (hcw ℓ') (hcu ℓ') hfz with
          heq | ⟨vh', w_s, hl'', hu'', hf''⟩
        · exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, heq⟩))
        · exact .inr ⟨vh', w_s, hl'', hu'', (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
            (.inr ⟨A, hmemA, v_r, List.mem_of_getElem? hidx, hf''⟩)⟩
      · simp only [List.getElem_set_ne (Ne.symm hji)] at hfz
        exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hmemA, A.vals[j], List.getElem_mem hj_lt₀, hfz⟩))
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz₀
      exact .inl ((State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A₀, hA₀, z₀, hz₀, hfz⟩))

theorem stateRel_botCongr_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {τ₁ τ₂ : Ty}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext := by
  have hwf' := hwf.preserves_botCongr hlook hupd heq huniq hnotInBor
  have hsz : τ₁.sizeof = τ₂.sizeof := sizeof_eq_of_eqUpToRegions heq
  have huw_m : ∀ {L S S_sym u_llbc hu}, ValMatchesLLBCShr L S ρ.vars (.bot τ₁) u_llbc hu S_sym →
      ValMatchesLLBCShr L S ρ.vars (.bot τ₂) u_llbc hu S_sym :=
    fun ⟨τ', heq_u, hsz'⟩ => ⟨τ', heq_u, hsz'.trans hsz⟩
  cases hia : h.insideAbs with
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' hupd ⊢
    have hnn_r := hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_abs_props_eq hnn_r rfl hvl hvu rfl rfl (fun _ => rfl) (fun _ => rfl)
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    iintro Hst; imodintro
    iapply (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf'
      (list_set_flatMap_eq _ hidx hlm) (list_set_flatMap_eq _ hidx hbm)
      (fun ℓ => list_set_any_eq _ hidx (hbr ℓ)) (fun ℓ => list_set_any_eq _ hidx (hls ℓ))
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) huw_m hstep hrstep)
      (fun hagree => agree_of_step_not_bot hstep hagree)
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))
      (list_set_flatMap_perm valAllSymBs hidx (valAllSymBs_perm_of_update hvl hvu .rfl))
      (fun σ _ hnv hc => by
        rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
        · cases hwc
        · exact hnv hΩc))
    iexact Hst
  | false =>
    have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    refine stateRel_nonAbs_val_congr_sound hia hlook hupd hwf' rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) .rfl
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) huw_m hstep hrstep)
      (agree_of_step_not_bot hstep) ?_ ?_ (fun _ _ _ => rfl)
    · intro L S S_sym fb fl u_llbc hu
      dsimp only [OwnValLoanFrac]; iintro ⟨%τ', %⟨heq_u, hsz', hfb, hfl⟩⟩
      iexists τ'; ipureintro; exact ⟨heq_u, hsz'.trans hsz, hfb, hfl⟩
    · intro L S S_sym q a fb fl u_llbc hu
      dsimp only [OwnShrPayload]; iintro ⟨%τ', %⟨heq_u, hsz', hfb, hfl⟩, Hshr⟩
      iexists τ'; iframe Hshr; ipureintro; exact ⟨heq_u, hsz'.trans hsz, hfb, hfl⟩

private theorem evalVal_congr_update_borrow {Ω_l Ω_r : State} {ρ : DataEnv} {ℓ : Loan} {τ₁ τ₂ : Ty}
    {u w : Val} (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧ Ω_r.findSharedLoanVal? ℓ' = some w_s')
    {z : Val} {hv? : Option DataVal} (hev : EvalValData Ω_l ρ z hv?) :
    EvalValData Ω_r ρ z hv? ∧ (∀ vh' z', z.lookup vh' = some u → z.update vh' w = some z' → EvalValData Ω_r ρ z' hv?) := by
  have hnot_eq : ∀ {x : Val}, (∃ l, x = .lit l) ∨ (∃ σ τ, x = .sym σ τ) ∨ (∃ σ τ, x = .symB σ τ) ∨ (∃ τ, x = .bot τ) ∨
      (∃ ℓ τ, x = .loanMut ℓ τ) ∨ (∃ τ, x = .ignored τ) → x ≠ u := by
    intro x hx rfl
    rcases huw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inl ⟨l, rfl⟩) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ τ =>
    refine ⟨.sym σ τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inl ⟨σ, τ, rfl⟩)) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | symB σ τ =>
    refine ⟨.symB σ τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inl ⟨σ, τ, rfl⟩))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ =>
    refine ⟨.bot τ, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inl ⟨τ, rfl⟩)))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | loanMut ℓ' τ' =>
    refine ⟨.loanMut ℓ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inr (.inl ⟨ℓ', τ', rfl⟩))))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | ignored τ' =>
    refine ⟨.ignored τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; exact False.elim (hnot_eq (.inr (.inr (.inr (.inr (.inr ⟨τ', rfl⟩))))) rfl)
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    refine ⟨.pair ih₀.1 ih₁.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀.2 vh'' z₀' hl hup) ih₁.1
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih₀.1 (ih₁.2 vh'' z₁' hl hup)
  | left τ' _ ih =>
    refine ⟨.left τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ih.2 vh'' z₀' hl hup)
  | right τ' _ ih =>
    refine ⟨.right τ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ih.2 vh'' z₀' hl hup)
  | borrowMut ℓ' _ ih =>
    refine ⟨.borrowMut ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ih.2 vh'' z₀' hl hup)
  | loanShr ℓ' _ ih =>
    refine ⟨.loanShr ℓ' ih.1, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ih.2 vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowShr ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' ih.1
      · exact .borrowShr τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨⟨_, rfl⟩, rfl⟩ | ⟨h, _⟩
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowShr τ₂ hfw' ih.1
        · exact .borrowShr τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
      · cases h
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv'? hfw hew ih =>
    have hev' : EvalVal Ω_r ρ (.borrowRes ℓ' τ') hv'? := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' ih.1
      · exact .borrowRes τ' hfw' (ih.2 vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      rcases huw with ⟨h, _⟩ | ⟨⟨_, rfl⟩, rfl⟩
      · cases h
      · rcases hstep ℓ w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
        · exact .borrowRes τ₂ hfw' ih.1
        · exact .borrowRes τ₂ hfw' (ih.2 vh'' w_s' hl' hu')
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem agree_of_step_update_borrow {qTargets : FracMap} {Ω_l Ω_r : State} {ρ : DataEnv} {S : ShrCtx}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {u w : Val}
    (huw : (u = .borrowShr ℓ τ₁ ∧ w = .borrowShr ℓ τ₂) ∨ (u = .borrowRes ℓ τ₁ ∧ w = .borrowRes ℓ τ₂))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some u ∧ w_s.update vh' w = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) : ShrCtxLocalEvalAgree qTargets Ω_r ρ S := by
  intro ℓ' u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hS
  have hc := evalVal_congr_update_borrow huw hstep hew
  rcases hstep ℓ' w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', hc.1⟩
  · exact ⟨w_s', hfw', hc.2 vh' w_s' hl' hu'⟩

theorem stateRel_borrowCongr_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
    (hwf : ReorgWF Ω_l ρ)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext := by
  have hwf' := hwf.preserves_borrowCongr hv hlook hupd heq huniq hnotInBor
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hia : h.insideAbs
  case inl.true | inr.true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' hupd ⊢
    have hnn_r := hwf.noNestedRef.2 A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_abs_props_eq hnn_r rfl hvl hvu rfl rfl (fun _ => rfl) (fun _ => rfl)
    iintro Hst; imodintro
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (fun _ => rfl) (fun _ => rfl)
    iapply (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf' (list_set_flatMap_eq _ hidx hlm)
      (list_set_flatMap_eq _ hidx hbm) (fun ℓ' => list_set_any_eq _ hidx (hbr ℓ'))
      (fun ℓ' => list_set_any_eq _ hidx (hls ℓ'))
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) (fun h => by simp only [ValMatchesLLBCShr] at h ⊢; exact h) hstep hrstep)
      (agree_of_step_update_borrow (by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) hstep)
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))
      (list_set_flatMap_perm valAllSymBs hidx (valAllSymBs_perm_of_update hvl hvu .rfl))
      (fun σ _ hnv hc => by
        rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
        · cases hwc
        · exact hnv hΩc))
    iexact Hst
  case inl.false | inr.false =>
    have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hia hlook hupd (fun _ => rfl) (fun _ => rfl)
    refine stateRel_nonAbs_val_congr_sound hia hlook hupd hwf' rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) id .rfl
      (FindSharedLoanCompat.of_bi_steps (fun _ => rfl) (fun _ => rfl) (fun h => by simp only [ValMatchesLLBCShr] at h ⊢; exact h) hstep hrstep)
      (agree_of_step_update_borrow (by first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) hstep) ?_ ?_ (fun _ _ _ => rfl)
    · intro L S S_sym fb fl u_llbc hu; dsimp only [OwnValLoanFrac]; exact .rfl
    · intro L S S_sym q a fb fl u_llbc hu; dsimp only [OwnShrPayload]; exact .rfl

private theorem evalVal_congr_sym_find {Ω Ω' : State} {ρ ρ' : DataEnv}
    (hρ : ∀ σ, ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    {v : Val} {hv? : Option DataVal} (hev : EvalValData Ω ρ v hv?) :
    EvalValData Ω' ρ' v hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => simpa [← hρ σ] using EvalValData.sym (Ω := Ω') (ρ := ρ') σ τ
  | symB σ τ => simpa [← hρ σ] using EvalValData.symB (Ω := Ω') (ρ := ρ') σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ (by rw [hfind]; exact hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ (by rw [hfind]; exact hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem defaultVal_of_isAnonClearable {Ω : State} {ρ : DataEnv} {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    ∃ v_llbc : LLBC.Val, ∃ hv : DataVal,
      EvalValDefaultData Ω ρ v (some hv) ∧
      valHasNoBorrowMutAndLoans v = Bool.true ∧
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      valAllSymBs v = [] ∧
      ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) L S S_sym,
        ⊢@{IProp GF} OwnValLoanFrac γt L S ρ FracMap.empty FracMap.empty v v_llbc hv S_sym := by
  induction v with
  | lit l =>
    refine ⟨.lit (toLLBCLit l), .lit (evalLitData l), .lit l, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun γt L S _ => ?_⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | rawPtr bi off τ =>
    refine ⟨.rawPtr bi off, .rawPtr bi off, .rawPtr bi off τ, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun γt L S _ => ?_⟩
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | bot τ =>
    refine ⟨.bot (toLLBCTy τ), defaultDataVal τ, .bot τ, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, rfl, fun γt L S _ => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ); ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ, rfl, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    obtain ⟨vl₀, hv₀, hev₀, hb₀, hls₀, hlm₀, hbr₀, hfs₀, hsb₀, Hov₀⟩ := ih₀ hclear.1
    obtain ⟨vl₁, hv₁, hev₁, hb₁, hls₁, hlm₁, hbr₁, hfs₁, hsb₁, Hov₁⟩ := ih₁ hclear.2
    refine ⟨.pair vl₀ vl₁, .pair hv₀ hv₁, by simpa [pairDataOpt] using EvalValDefaultData.pair hev₀ hev₁,
      by simp [valHasNoBorrowMutAndLoans, hb₀, hb₁],
      fun ℓ => by simp [Val.containsLoanShr, hls₀, hls₁],
      fun ℓ => by simp [Val.containsLoanMut, hlm₀, hlm₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, hbr₀, hbr₁],
      fun ℓ => by simp [Val.findSharedLoan?, hfs₀, hfs₁],
      by simp [valAllSymBs, hsb₀, hsb₁],
      fun γt L S S_sym => ?_⟩
    dsimp only [OwnValLoanFrac]
    iexists vl₀, vl₁, hv₀, hv₁, FracMap.empty, FracMap.empty, FracMap.empty, FracMap.empty
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, (FracMap.empty_add FracMap.empty).symm, (FracMap.empty_add FracMap.empty).symm⟩
    · isplitl []; · iapply (Hov₀ γt L S S_sym)
      · iapply (Hov₁ γt L S S_sym)
  | left v' τ₁ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, hsb, Hov⟩ := ih hclear
    refine ⟨.left vl (toLLBCTy τ₁), .inl hv, by simpa using EvalValDefaultData.left τ₁ hev,
      hb, hls, hlm, hbr, hfs, hsb, fun γt L S S_sym => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₁), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₁, rfl⟩
    · iapply (Hov γt L S S_sym)
  | right v' τ₀ ih =>
    obtain ⟨vl, hv, hev, hb, hls, hlm, hbr, hfs, hsb, Hov⟩ := ih hclear
    refine ⟨.right vl (toLLBCTy τ₀), .inr hv, by simpa using EvalValDefaultData.right τ₀ hev,
      hb, hls, hlm, hbr, hfs, hsb, fun γt L S S_sym => ?_⟩
    dsimp only [OwnValLoanFrac]; iexists vl, (toLLBCTy τ₀), hv
    isplitl []; · ipureintro; exact ⟨rfl, sizeof_toLLBCTy τ₀, rfl⟩
    · iapply (Hov γt L S S_sym)
  | sym _ _ | symB _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

theorem stateRel_anonValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {u : Unnamed} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValITree Ω_l v f_v)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.anon u) hv)) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.set (.unnamed u) v) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.set (.unnamed u) v) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  obtain ⟨v_llbc, hv, hev, hnobm, hls_v, hlm_v, _, hfs_v, hsb_v, Hov⟩ :=
    defaultVal_of_isAnonClearable hclear (Ω := Ω_l) (ρ := ρ.vars)
  let ρ' := ρ.setVar (.anon u) hv
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_anonValue hfresh hclear htr hρ_sym
  have hfind_st : ∀ ℓ, (Ω_l.set (.unnamed u) v).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w; simp only [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (⟨id, z, hg, hfz⟩ | h)
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; rw [hfs_v ℓ] at hfz; cases hfz
        · exact .inl ⟨id, z, hg, hfz⟩
      · exact .inr h
    · rintro (⟨id, z, hg, hfz⟩ | h)
      · exact .inl ⟨id, z, by rw [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg; cases hg)]; exact hg, hfz⟩
      · exact .inr h
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  have hfv : f_v ρ = LeanDev.ITree.ITree.ret hv :=
    TranslateValITree_eq_ret htr hev
  irevert Hwp
  rw [hfv, LeanDev.ITree.bind_ret]
  iintro Hwp
  icases OwnStateWith.extract_pure $$ Hst with
    ⟨⟨_, _, _, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, _, _⟩, Hst⟩
  ihave Hst1 : OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ' $$ [Hst]
  · iapply (OwnStateWith.congr_env (fun σ _ => hρ_sym σ) (fun id w hget _ => by
      have hne : id ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget; cases hget
      have hnv : identKey id ≠ .anon u := by
        cases id with
        | var x => simp
        | unnamed u' => intro h; exact hne (congrArg Ident.unnamed (VarKey.anon.inj h))
      simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hnv]) (fun _ _ => rfl))
    iexact Hst
  icases OwnStateWith.extract_pure $$ Hst1 with
    ⟨⟨_, _, _, _, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, _, _⟩, Hst1⟩
  let uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  let fracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else fracsEnv id'
  let loanFracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hfold_eq : foldEnvFrac (Ω_l.set (.unnamed u) v).env fracs' = foldEnvFrac Ω_l.env fracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω_l.env (.unnamed u) v) fracs' = _
    rw [foldEnvFrac_insert fracs' hfresh]; simp only [fracs', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    refine foldEnvFrac_congr fun id' _ hget => ?_
    have hget' : Ω_l id' = some _ := hget
    have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget'; cases hget'
    simp [hne]
  have hfold_loan_eq : foldEnvFrac (Ω_l.set (.unnamed u) v).env loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω_l.env (.unnamed u) v) loanFracs' = _
    rw [foldEnvFrac_insert loanFracs' hfresh]; simp only [loanFracs', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    refine foldEnvFrac_congr fun id' _ hget => ?_
    have hget' : Ω_l id' = some _ := hget
    have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget'; cases hget'
    simp [hne]
  have hclshr_eq : ∀ ℓ, (Ω_l.set (.unnamed u) v).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hc =>
    hc.imp (fun ⟨id', w', hg', hc'⟩ => ⟨id', w', by
      simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; rw [hls_v ℓ] at hc'; cases hc'
      · exact hg', hc'⟩) id
  have hcbor_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.set (.unnamed u) v).containsBorrowShrRes ℓ := fun ℓ hc =>
    hc.imp (fun ⟨id', w', hg', hc'⟩ => ⟨id', w', by
      rw [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg'; cases hg')]; exact hg', hc'⟩) id
  ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) v $$ []
  · dsimp only [OwnIdEntry, OwnAnonEntry, uMap', fracs', loanFracs']; simp only [beq_self_eq_true, ↓reduceIte]
    iexists v_llbc, hv; isplitl []; · ipureintro; exact ⟨hnobm, fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
    · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm); iapply (Hov γt L S S_sym)
  ihave Hst2 : (|={E}=> OwnStateWith (GF := GF) γt E L S S_sym uMap' bMap fracs' loanFracs' fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext (Ω_l.set (.unnamed u) v) ρ') $$ [Hst1 Hw]
  · iapply (OwnStateWith.insert_id (uMap := uMap) (uMap' := uMap') (bMap' := bMap)
      (f_pool' := f_pool) (ls_pool' := ls_pool)
      (f_w := FracMap.empty) (fl_w := FracMap.empty) hfresh hsb_v (fun u' hne _ => by
        have hne' : u' ≠ u := fun h => hne (congrArg Ident.unnamed h.symm)
        simp [uMap', hne'])
      (fun _ _ _ => rfl) hls hcov
      (fun ℓ hc => hpool_res ℓ (hclshr_eq ℓ hc))
      (fun ℓ ⟨id', w', hg', hc'⟩ => by
        rw [hfold_eq, hfold_loan_eq]; exact hshr_e ℓ ⟨id', w', by
          simp only [State.set_apply] at hg'; split at hg'
          · cases hg'; rw [hls_v ℓ] at hc'; cases hc'
          · exact hg', hc'⟩)
      (fun ℓ A hA hc => by rw [hfold_eq]; exact hshr_a ℓ A hA hc)
      (fun ℓ q hq => by
        obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq; rw [hfold_eq]
        exact ⟨hcbor_imp ℓ hbor, fun hc => hnoc (hclshr_eq ℓ hc), hft⟩)
      (fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs)
      (fun ℓ v_shr hf => hval ℓ v_shr ((hfind_st ℓ).symm.trans hf))
      (hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ))
      (fun ℓ _ _ => ⟨hls_v ℓ, hlm_v ℓ⟩)) $$ Hst1
    · iintro Hp; imodintro; iexact Hp
    · iexact Hw
  imod Hst2; imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  · isplitr [Hwp]
    · iexists L, S, S_sym, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool, ls_pool
      isplitl []
      · ipureintro
        intro σ sr hs
        obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
        refine ⟨⟨B, hB, τ, R, hp⟩, hnopl, fun hc => ?_, hS⟩
        rcases EnvStateITree.containsValsSym_set hc with hvc | hΩc
        · exact absurd hvc (by simp [val_containsSym_false_of_isAnonClearable hclear σ])
        · exact hnv hΩc
      iexact Hst2
    · iexact Hwp

private def swapLoan (ℓ_new ℓ_old ℓ : Loan) : Loan :=
  if ℓ == ℓ_old then ℓ_new else if ℓ == ℓ_new then ℓ_old else ℓ

private theorem swapLoan_involutive (ℓ_new ℓ_old ℓ : Loan) :
    swapLoan ℓ_new ℓ_old (swapLoan ℓ_new ℓ_old ℓ) = ℓ := by
  dsimp only [swapLoan]
  by_cases h1 : ℓ = ℓ_old
  · rw [h1]; by_cases h2 : ℓ_new = ℓ_old <;> simp [h2]
  · by_cases h2 : ℓ = ℓ_new
    · rw [h2]; simp
    · simp [h1, h2]

private theorem swapLoan_inj (ℓ_new ℓ_old : Loan) : Function.Injective (swapLoan ℓ_new ℓ_old) :=
  fun _ _ h => by simpa [swapLoan_involutive] using congrArg (swapLoan ℓ_new ℓ_old) h

private theorem swapLoan_eq_iff (ℓ_new ℓ_old a b : Loan) :
    swapLoan ℓ_new ℓ_old a = b ↔ a = swapLoan ℓ_new ℓ_old b :=
  ⟨fun h => by subst h; exact (swapLoan_involutive ℓ_new ℓ_old _).symm,
   fun h => by rw [h, swapLoan_involutive]⟩

private theorem swapLoan_subst_self {ℓ_new ℓ_old ℓ : Loan} (hne : ℓ ≠ ℓ_new) :
    (if ℓ == ℓ_old then ℓ_new else ℓ) = swapLoan ℓ_new ℓ_old ℓ := by
  simp [swapLoan, hne]

private theorem val_containsLoan_false_of_fresh {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {id : Ident} {v : Val} (hg : Ω id = some v) : v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => hf (.inl ⟨id, v, hg, hc⟩)

private theorem absVal_containsLoan_false_of_fresh {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) {A : RegionAbs} (hA : A ∈ Ω.abs) {v : Val} (hv : v ∈ A.vals) :
    v.containsLoan ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => hf (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨v, hv, hc⟩⟩)

private theorem val_substLoan_props (ℓ_new ℓ_old : Loan) {v : Val} (hno : v.containsLoan ℓ_new = Bool.false) :
    activeLoanMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeLoanMutTys v).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    activeBorrowMutTys (v.substLoan ℓ_new ℓ_old) =
      (activeBorrowMutTys v).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = v.containsLoanShr (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (v.substLoan ℓ_new ℓ_old).findSharedLoan? ℓ =
      (v.findSharedLoan? (swapLoan ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old)) ∧
    valHasNoBorrowMutAndLoans (v.substLoan ℓ_new ℓ_old) = valHasNoBorrowMutAndLoans v ∧
    (v.substLoan ℓ_new ℓ_old).isBot = v.isBot := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes,
      Val.containsLoanShr, Val.findSharedLoan?, valHasNoBorrowMutAndLoans, Val.isBot]
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    simp only [Val.substLoan, swapLoan_subst_self hne]
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, _, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨by simp [Val.substLoan, activeLoanMutTys, iha],
      by dsimp only [Val.substLoan, activeBorrowMutTys]; rw [Val.ty_substLoan, swapLoan_subst_self hno.1.symm]; rfl,
      ihbr, ihls, ihfl, rfl, rfl⟩
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, _, _⟩ := ih hno.2
    refine ⟨iha, ihb, ihbr, fun ℓ' => ?_, fun ℓ' => ?_, rfl, rfl⟩
    · simp only [Val.substLoan, Val.containsLoanShr, ihls ℓ', swapLoan_subst_self hno.1.symm]
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff ℓ_new ℓ_old _ _).symm)
    · simp only [Val.substLoan, Val.findSharedLoan?, swapLoan_subst_self hno.1.symm]
      have heq : ((swapLoan ℓ_new ℓ_old ℓ == ℓ') = (ℓ == swapLoan ℓ_new ℓ_old ℓ')) :=
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact swapLoan_eq_iff ℓ_new ℓ_old _ _)
      rw [heq]; cases ℓ == swapLoan ℓ_new ℓ_old ℓ' <;> simp [ihfl ℓ']
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    refine ⟨rfl, rfl, fun ℓ' => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    all_goals
      simp only [Val.substLoan, Val.containsBorrowShrRes, swapLoan_subst_self hne]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (swapLoan_eq_iff ℓ_new ℓ_old _ _).symm)
  | left v _ ih | right v _ ih =>
    obtain ⟨iha, ihb, ihbr, ihls, ihfl, ihn, _⟩ := ih hno
    exact ⟨iha, ihb, ihbr, ihls, ihfl, ihn, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    obtain ⟨a₀, b₀, br₀, ls₀, fl₀, n₀, _⟩ := ih₀ hno.1
    obtain ⟨a₁, b₁, br₁, ls₁, fl₁, n₁, _⟩ := ih₁ hno.2
    exact ⟨by simp [Val.substLoan, activeLoanMutTys, a₀, a₁],
      by simp [Val.substLoan, activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.substLoan, Val.containsBorrowShrRes, br₀, br₁],
      fun ℓ => by simp [Val.substLoan, Val.containsLoanShr, ls₀, ls₁],
      fun ℓ => by simp only [Val.substLoan, Val.findSharedLoan?, fl₀ ℓ, fl₁ ℓ]; cases v₀.findSharedLoan? _ <;> simp,
      by simp [Val.substLoan, valHasNoBorrowMutAndLoans, n₀, n₁], rfl⟩

private theorem shrTokBag_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} (σ : Loan → Loan) (L : Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) (ls : List Loan) :
    shrTokBag (GF := GF) γt (fun ℓ => L (σ ℓ)) (fun ℓ => S (σ ℓ)) (fun ℓ => f (σ ℓ)) ls =
      shrTokBag γt L S f (ls.map σ) := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih => dsimp only [shrTokBag, List.map_cons]; rw [ih]; rfl

private theorem swapLoan_single (ℓ_new ℓ_old ℓ : Loan) (q : ShrFrac) :
    (fun ℓ' => FracMap.single ℓ q (swapLoan ℓ_new ℓ_old ℓ')) =
      FracMap.single (swapLoan ℓ_new ℓ_old ℓ) q := by
  funext ℓ'; dsimp only [FracMap.single]
  by_cases h : swapLoan ℓ_new ℓ_old ℓ' = ℓ
  · have h' : ℓ' = swapLoan ℓ_new ℓ_old ℓ := (swapLoan_eq_iff ℓ_new ℓ_old _ _).mp h
    simp [h', swapLoan_involutive]
  · have h' : ℓ' ≠ swapLoan ℓ_new ℓ_old ℓ := fun he => h ((swapLoan_eq_iff ℓ_new ℓ_old _ _).mpr he)
    simp [h, h']

private theorem ownShrPayload_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {q : PosFrac} {a : PL.Addr} {fb fl : FracMap}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnShrPayload (GF := GF) γt L S ρ q a fb fl v v_llbc hv S_sym ⊢
      OwnShrPayload γt (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ q a
        (fun ℓ => fb (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing q a fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5, h6⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%⟨h1, h2, h3, h4, h5⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | symB _ _ =>
    dsimp only [Val.substLoan, OwnShrPayload]
    iintro ⟨%shrOrig, %⟨h1, h2, h3, h4, h5, h6, h7⟩, Hc⟩
    iexists shrOrig; iframe Hc; ipureintro
    exact ⟨h1, h2, h3, h4, h5, by rw [h6]; rfl, by rw [h7]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Hc⟩
    iexists τ'; iframe Hc; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩, Haddr⟩; iexists τ'; rw [swapLoan_involutive]
    iframe Haddr; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnShrPayload]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnShrPayload]; iintro ⟨%vl, %τ', %hv', %h1, Htag, Hv, Hpad⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    iframe Htag Hpad; iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%a', %vi, %h1, Haddr, Hc, Hv⟩; iexists a', vi; rw [swapLoan_involutive]
    isplitl []; · ipureintro; exact h1
    iframe Haddr Hc; iapply (ih hno.2); iexact Hv
  | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%qk, %qo, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, vi, (fun ℓ' => fli (swapLoan ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ih hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnShrPayload]; rw [swapLoan_subst_self hne]
    iintro ⟨%q', %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr, Hc⟩
    iexists q', a_pl, u_pl, hv_s; rw [swapLoan_involutive]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single], by rw [h5]; rfl⟩
    · iframe Hshr Haddr Hc

private theorem ownValLoanFrac_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {fb fl : FracMap}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ
        (fun ℓ => fb (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => fl (swapLoan ℓ_new ℓ_old ℓ))
        (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4⟩
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | ignored _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5, h6⟩
    ipureintro; exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, by rw [h6]; rfl⟩
  | sym _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro %⟨h1, h2, h3, h4, h5⟩
    ipureintro; exact ⟨h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  | symB _ _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]
    iintro ⟨%shrOrig, %⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    iexists shrOrig; ipureintro
    exact ⟨h1, h2, h3, h4, h5, by rw [h6]; rfl, by rw [h7]; rfl⟩
  | bot _ =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩
    iexists τ'; ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | loanMut ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hne]
    iintro ⟨%τ', %⟨h1, h2, h3, h4⟩⟩; iexists τ'; rw [swapLoan_involutive]
    ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨h1, h2, h3, h4⟩, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁,
      (fun ℓ => fb₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fb₁ (swapLoan ℓ_new ℓ_old ℓ)),
      (fun ℓ => fl₀ (swapLoan ℓ_new ℓ_old ℓ)), (fun ℓ => fl₁ (swapLoan ℓ_new ℓ_old ℓ))
    isplitl []; · ipureintro; exact ⟨h1, h2, by rw [h3]; rfl, by rw [h4]; rfl⟩
    · isplitl [H₀]; · iapply (ih₀ hno.1); iexact H₀
      · iapply (ih₁ hno.2); iexact H₁
  | left v _ ih | right v _ ih =>
    dsimp only [Val.substLoan, OwnValLoanFrac]; iintro ⟨%vl, %τ', %hv', %h1, Hv⟩
    iexists vl, τ', hv'; isplitl []; · ipureintro; exact h1
    · iapply (ih hno); iexact Hv
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%vi, %h1, Hv⟩; iexists vi; rw [swapLoan_involutive]
    isplitl []; · ipureintro; exact h1
    · iapply (ih hno.2); iexact Hv
  | loanShr ℓ v _ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hno.1.symm]
    iintro ⟨%qk, %qo, %a, %vi, %fli, %⟨h1, h2, h3, h4⟩, Haddr, Hv⟩
    iexists qk, qo, a, vi, (fun ℓ' => fli (swapLoan ℓ_new ℓ_old ℓ')); rw [swapLoan_involutive]
    isplitl []
    · ipureintro; refine ⟨h1, h2, h3, ?_⟩
      rw [h4, ← swapLoan_single ℓ_new ℓ_old ℓ qo.toShrFrac]; rfl
    · iframe Haddr; iapply (ownShrPayload_substLoan hno.2); iexact Hv
  | borrowShr ℓ τ | borrowRes ℓ τ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    dsimp only [Val.substLoan, OwnValLoanFrac]; rw [swapLoan_subst_self hne]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %⟨h1, h2, h3, h4, h5⟩, Hshr, Haddr⟩
    iexists q, a_pl, u_pl, hv_s; rw [swapLoan_involutive]
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3, by rw [h4, swapLoan_single], by rw [h5]; rfl⟩
    · iframe Hshr Haddr

private theorem absMutLoanInputs_swap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} (σ : Loan → Loan)
    (hinv : ∀ ℓ, σ (σ ℓ) = ℓ) (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt (fun ℓ => L (σ ℓ)) (slots.map (fun p => (σ p.1, p.2))) hvs =
      absMutLoanInputs γt L slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih => cases hvs with
    | nil => rfl
    | cons hv hs =>
      simp only [List.map_cons, absMutLoanInputs, hinv p.1]
      rw [ih hs]

private theorem absMutBorrowOutputs_swap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} (σ : Loan → Loan)
    (hinv : ∀ ℓ, σ (σ ℓ) = ℓ) (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutBorrowOutputs (GF := GF) γt (fun ℓ => L (σ ℓ)) (slots.map (fun p => (σ p.1, p.2))) hvs =
      absMutBorrowOutputs γt L slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih => cases hvs with
    | nil => rfl
    | cons hv hs =>
      simp only [List.map_cons, absMutBorrowOutputs, hinv p.1]
      rw [ih hs]

private theorem val_substLoan_allSymBs (ℓ_new ℓ_old : Loan) (v : Val) :
    valAllSymBs (v.substLoan ℓ_new ℓ_old) = valAllSymBs v := by
  induction v <;> simp [Val.substLoan, valAllSymBs, *]

private theorem absProj_substLoan_projLoansData (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projLoansSlotData? =
      ps.filterMap AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, List.filterMap_cons, AbsProj.substLoan,
      AbsProj.projLoansSlotData?, ih]

private theorem absProj_substLoan_projBorrowsData (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, List.filterMap_cons, AbsProj.substLoan,
      AbsProj.projBorrowsSlotData?, ih]

private theorem absProjShrInputs_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (S_sym : SymCtx) (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    absProjShrInputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absProjShrInputs γt S_sym ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [AbsProj.substLoan, absProjShrInputs, ih]

private theorem absProjShrOutputs_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (S_sym : SymCtx) (ℓ_new ℓ_old : Loan) (ps : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absProjShrOutputs γt S_sym ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [AbsProj.substLoan, absProjShrOutputs, ih]

private theorem absProjMutInputs_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (S_sym : SymCtx) (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absProjMutInputs γt S_sym ps hvs
  | [], _ => rfl
  | .projLoans σ τ R :: ps, hvs => by
    change (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutInputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs') | [] => iprop(False)
      | none => absProjMutInputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs) =
      (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutInputs γt S_sym ps hvs') | [] => iprop(False)
      | none => absProjMutInputs γt S_sym ps hvs)
    cases giveBackDataTy? R τ
    · exact absProjMutInputs_substLoan γt S_sym ℓ_new ℓ_old ps hvs
    · cases hvs with
      | nil => rfl
      | cons _ hs =>
        dsimp only
        rw [absProjMutInputs_substLoan γt S_sym ℓ_new ℓ_old ps hs]
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutInputs_substLoan γt S_sym ℓ_new ℓ_old ps hvs

private theorem absProjMutOutputs_substLoan {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (S_sym : SymCtx) (ℓ_new ℓ_old : Loan) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs =
        absProjMutOutputs γt S_sym ps hvs
  | [], _ => rfl
  | .projBorrows σ τ R :: ps, hvs => by
    change (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutOutputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs') | [] => iprop(False)
      | none => absProjMutOutputs γt S_sym (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) hvs) =
      (match giveBackDataTy? R τ with
      | some _ => match hvs with | hv :: hvs' => iprop(projMutAtom γt S_sym σ τ R hv ∗ absProjMutOutputs γt S_sym ps hvs') | [] => iprop(False)
      | none => absProjMutOutputs γt S_sym ps hvs)
    cases giveBackDataTy? R τ
    · exact absProjMutOutputs_substLoan γt S_sym ℓ_new ℓ_old ps hvs
    · cases hvs with
      | nil => rfl
      | cons _ hs =>
        dsimp only
        rw [absProjMutOutputs_substLoan γt S_sym ℓ_new ℓ_old ps hs]
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutOutputs_substLoan γt S_sym ℓ_new ℓ_old ps hvs

private theorem absProjKeyPresFor?_substLoan {ℓ_new ℓ_old : Loan}
    (ps : List AbsProj) (hno : ∀ ℓ' σ' τ', .keyPres ℓ' σ' τ' ∈ ps → ℓ' ≠ ℓ_new) :
    ∀ ℓ, absProjKeyPresFor? (swapLoan ℓ_new ℓ_old ℓ) (ps.map (AbsProj.substLoan ℓ_new ℓ_old)) =
      absProjKeyPresFor? ℓ ps := by
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro ℓ
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih (fun a b c hm => hno a b c (List.mem_cons_of_mem _ hm)) ℓ
    | keyPres ℓ' σ' τ' =>
      have hne : ℓ' ≠ ℓ_new := hno ℓ' σ' τ' List.mem_cons_self
      rw [List.map_cons]
      dsimp only [AbsProj.substLoan]
      rw [swapLoan_subst_self hne]
      dsimp only [absProjKeyPresFor?]
      have hbeq : (swapLoan ℓ_new ℓ_old ℓ' == swapLoan ℓ_new ℓ_old ℓ) = (ℓ' == ℓ) :=
        Bool.eq_iff_iff.mpr (by
          simp only [beq_iff_eq]
          exact ⟨fun h => swapLoan_inj ℓ_new ℓ_old h, fun h => by rw [h]⟩)
      rw [hbeq]
      cases ℓ' == ℓ
      · exact ih (fun a b c hm => hno a b c (List.mem_cons_of_mem _ hm)) ℓ
      · rfl

private theorem absMutBorrowOutputsWithKP_swap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {projs : List AbsProj}
    {ℓ_new ℓ_old : Loan} (hno : ∀ ℓ' σ' τ', .keyPres ℓ' σ' τ' ∈ projs → ℓ' ≠ ℓ_new)
    (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutBorrowOutputsWithKP (GF := GF) γt (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ)) S_sym
      (projs.map (AbsProj.substLoan ℓ_new ℓ_old))
      (slots.map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2))) hvs =
      absMutBorrowOutputsWithKP γt L S_sym projs slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih => cases hvs with
    | nil => rfl
    | cons hv hs =>
      simp only [List.map_cons, absMutBorrowOutputsWithKP, absProjKeyPresFor?_substLoan projs hno p.1,
        swapLoan_involutive]
      rw [ih hs]

private theorem regionAbs_substLoan_props (ℓ_new ℓ_old : Loan) {A : RegionAbs}
    (hno : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false) :
    regionAbsLoanMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsLoanMutTys A).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    regionAbsBorrowMutTys (A.substLoan ℓ_new ℓ_old) =
      (regionAbsBorrowMutTys A).map (fun p => (swapLoan ℓ_new ℓ_old p.1, p.2)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ =
      A.containsBorrowShrRes (swapLoan ℓ_new ℓ_old ℓ)) ∧
    (∀ ℓ, (A.substLoan ℓ_new ℓ_old).containsLoanShr ℓ =
      A.containsLoanShr (swapLoan ℓ_new ℓ_old ℓ)) := by
  rcases A with ⟨absId, regions, vals, projs⟩
  dsimp only [regionAbsLoanMutTys, regionAbsBorrowMutTys, RegionAbs.substLoan,
    RegionAbs.containsBorrowShrRes, RegionAbs.containsLoanShr] at hno ⊢
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hno
    obtain ⟨h1, h2, h3, h4⟩ := val_substLoan_props ℓ_new ℓ_old hno.1
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hno.2
    exact ⟨by simp [h1, ih1], by simp [h2, ih2], fun ℓ => by simp [h3 ℓ, ih3 ℓ],
      fun ℓ => by simp [h4.1 ℓ, ih4 ℓ]⟩

private theorem ownAbsEntry_substLoan {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    (hno : A.containsLoan ℓ_new = Bool.false) :
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt E (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) S_sym ρ (fun ℓ => q_req (swapLoan ℓ_new ℓ_old ℓ))
        (fun ℓ => f_out (swapLoan ℓ_new ℓ_old ℓ))
        (A.substLoan ℓ_new ℓ_old) := by
  let σ := swapLoan ℓ_new ℓ_old
  have hno_vals : ∀ v ∈ A.vals, v.containsLoan ℓ_new = Bool.false := fun v hv =>
    Bool.eq_false_iff.mpr fun hc => by
      have ht : A.containsLoan ℓ_new = Bool.true := by
        simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨v, hv, hc⟩
      rw [ht] at hno; cases hno
  have hno_kp : ∀ ℓ' σ' τ', .keyPres ℓ' σ' τ' ∈ A.projs → ℓ' ≠ ℓ_new := fun ℓ' σ' τ' hp he => by
    subst he
    have ht : A.containsLoan ℓ' = Bool.true := by
      simp [RegionAbs.containsLoan, RegionAbs.containsKeyPresLoan]; exact .inr ⟨.keyPres ℓ' σ' τ', hp, by simp [AbsProj.containsLoan]⟩
    rw [ht] at hno; cases hno
  obtain ⟨hmut, hbor, hbr, hls⟩ := regionAbs_substLoan_props ℓ_new ℓ_old hno_vals
  have hmut_len : (A.substLoan ℓ_new ℓ_old).numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length, hmut, List.length_map, regionAbsLoanMutTys_length]
  have hbor_len : (A.substLoan ℓ_new ℓ_old).numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, hbor, List.length_map, regionAbsBorrowMutTys_length]
  have hin_len : (A.substLoan ℓ_new ℓ_old).numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, hmut_len]
    simp only [RegionAbs.substLoan, absProj_substLoan_projLoansData]
  have hout_len : (A.substLoan ℓ_new ℓ_old).numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, hbor_len]
    simp only [RegionAbs.substLoan, absProj_substLoan_projBorrowsData]
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hvb, %hq⟩, Hraw, Hpsh, Hpmh, %hf, Hboth⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓs p ℓ hT => by
      obtain ⟨z', hz', hT'⟩ := hT
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      obtain ⟨ℓs₀, ℓ₀, h₀, rfl, rfl⟩ := valShrTriples_substLoan z hT'
      have hns : ∀ ℓ', z.containsLoanShr ℓ' = Bool.true → ℓ' ≠ ℓ_new := fun ℓ' hc he => by
        subst he; have := hno_vals z hz; rw [Val.containsLoan_of_containsLoanShr hc] at this; cases this
      have hsw : ∀ ℓ', ℓ' ≠ ℓ_new → σ (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ' := fun ℓ' hne => by
        by_cases ho : ℓ' = ℓ_old
        · subst ho; simp [σ, swapLoan]
        · simp [σ, swapLoan, ho, hne]
      refine ⟨ℓs₀, ℓ₀, ⟨z, hz, h₀⟩, ?_, ?_, ?_⟩
      · show L (σ _) = L ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]
      · show L (σ _) = L ℓ₀; rw [hsw ℓ₀ (hns ℓ₀ (valShrTriples_containsLoanShr h₀).2)]
      · show S (σ _) = S ℓs₀; rw [hsw ℓs₀ (hns ℓs₀ (valShrTriples_containsLoanShr h₀).1)]) $$ HagA
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨hvb, fun ℓ hs => by rw [hls]; exact hq _ hs⟩
  · iframe Hraw Hpsh Hpmh
    isplitl []
    · ipureintro; exact fun ℓ => by rw [hbr]; exact hf _
    · isplit
      · icases BI.and_elim_l $$ Hboth with Hrel
        iintro Hpm %ls_in' ⟨%hnd', %hcov'⟩
        dsimp only [RegionAbs.substLoan]
        rw [shrTokBag_map σ L S q_req ls_in', absProjShrInputs_substLoan, absProjShrOutputs_substLoan]
        iintro Hshr' Hraw' Hpsh' Hpsi'
        have hnd : (ls_in'.map σ).Nodup :=
          List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd'
        have hcov : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in'.map σ := fun ℓ hs =>
          List.mem_map.mpr ⟨σ ℓ, hcov' (σ ℓ) (by dsimp only [σ]; rw [swapLoan_involutive]; exact hs),
            swapLoan_involutive _ _ _⟩
        imod Hrel $$ Hpm %(ls_in'.map σ) %⟨hnd, hcov⟩ Hshr' Hraw' Hpsh' Hpsi' with
          ⟨%ls_out, ⟨%hnd_o, %hcov_o⟩, Hshr_out, Hpso⟩
        imodintro; iexists (ls_out.map σ)
        isplitl []
        · ipureintro
          exact ⟨List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd_o,
            fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov_o (σ ℓ) hs, swapLoan_involutive _ _ _⟩⟩
        · rw [shrTokBag_map σ L S f_out (ls_out.map σ)]
          have hmap2 : (ls_out.map σ).map σ = ls_out := by
            rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive]
          rw [hmap2]; iframe Hshr_out Hpso
      · icases BI.and_elim_r $$ Hboth with Hfun
        iintro %loanHVs %Φ_panic %Ψ %ls_in' ⟨%hlen, %hnd', %hcov'⟩ Hwp
        rw [hin_len] at hlen
        rw [hmut_len, hmut]
        dsimp only [RegionAbs.substLoan]
        rw [absMutLoanInputs_swap σ (swapLoan_involutive ℓ_new ℓ_old),
          absProjMutInputs_substLoan, shrTokBag_map σ L S q_req ls_in',
          absProjShrInputs_substLoan, absProjShrOutputs_substLoan]
        iintro Hmut Hpmi Hpmh' Hshr' Hraw' Hpsh' Hpsi'
        have hnd : (ls_in'.map σ).Nodup :=
          List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd'
        have hcov : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in'.map σ := fun ℓ hs =>
          List.mem_map.mpr ⟨σ ℓ, hcov' (σ ℓ) (by dsimp only [σ]; rw [swapLoan_involutive]; exact hs),
            swapLoan_involutive _ _ _⟩
        imod Hfun $$ %loanHVs %Φ_panic %Ψ %(ls_in'.map σ) %⟨hlen, hnd, hcov⟩
            Hwp Hmut Hpmi Hpmh' Hshr' Hraw' Hpsh' Hpsi' with
          ⟨%retHVs, %ls_out, ⟨%hret, %hnd_o, %hcov_o⟩, HΨ, Hout, Hpmo, Hshr_out, Hpso⟩
        dsimp only [RegionAbs.substLoan] at hbor hbor_len hout_len
        imodintro; iexists retHVs, (ls_out.map σ)
        isplitl []
        · ipureintro
          rw [hout_len]
          exact ⟨hret, List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj ℓ_new ℓ_old he)) hnd_o,
            fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov_o (σ ℓ) hs, swapLoan_involutive _ _ _⟩⟩
        · iframe HΨ Hpso
          rw [hbor_len, hbor, absMutBorrowOutputsWithKP_swap hno_kp,
            absProjMutOutputs_substLoan, shrTokBag_map σ L S f_out (ls_out.map σ)]
          have hmap2 : (ls_out.map σ).map σ = ls_out := by
            rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive]
          rw [hmap2]; iframe Hout Hpmo Hshr_out

private theorem foldEnvFrac_map_subst {env : Env} (g : Val → Val) (fracs : Ident → FracMap) (σ : Loan → Loan) :
    foldEnvFrac (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) g env) (fun id ℓ => fracs id (σ ℓ)) =
      fun ℓ => foldEnvFrac env fracs (σ ℓ) := by
  dsimp only [foldEnvFrac]
  have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF) (f := g) (m := env)
  refine (foldr_fracMap_perm (fun p => fun ℓ => fracs p.1 (σ ℓ)) hperm).trans ?_
  change List.foldr (fun p acc => FracMap.add (fun ℓ => fracs p.1 (σ ℓ)) acc) FracMap.empty
      (List.map (fun kv => (kv.1, g kv.2)) (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env)) =
    fun ℓ => List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty
      (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) (σ ℓ)
  induction (Iris.Std.LawfulFiniteMap.toList (M := LLBCSharp.StateF) env) with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]; rfl

private theorem foldAbsFrac_substLoan (abs : List RegionAbs) (ℓ_new ℓ_old : Loan)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substLoan ℓ_new ℓ_old)) (fun a ℓ => fracs a (swapLoan ℓ_new ℓ_old ℓ)) =
      fun ℓ => foldAbsFrac abs fracs (swapLoan ℓ_new ℓ_old ℓ) := by
  induction abs with
  | nil => rfl
  | cons A abs ih => simp only [List.map_cons, foldAbsFrac_cons, RegionAbs.substLoan]; rw [ih]; rfl

private theorem valMatchesLLBCShr_substLoan {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ_new ℓ_old : Loan} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hno : v.containsLoan ℓ_new = Bool.false) (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ValMatchesLLBCShr (fun ℓ => L (swapLoan ℓ_new ℓ_old ℓ)) (fun ℓ => S (swapLoan ℓ_new ℓ_old ℓ)) ρ
      (v.substLoan ℓ_new ℓ_old) v_llbc hv S_sym := by
  induction v generalizing v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => exact hm
  | loanMut ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨τ', rfl, hsz⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨τ', rfl, hsz⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl, ih₀ hno.1 hm₀, ih₁ hno.2 hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hno hm₀⟩
  | borrowMut ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨u₀, rfl, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self hno.1.symm, swapLoan_involutive]
    exact ⟨u₀, rfl, ih hno.2 hm₀⟩
  | loanShr ℓ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases hm with ⟨hS, hm₀⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self hno.1.symm, swapLoan_involutive]
    exact ⟨hS, ih hno.2 hm₀⟩
  | borrowShr ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨u_pl, rfl, hS⟩
  | borrowRes ℓ _ =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    rcases hm with ⟨u_pl, rfl, hS⟩
    dsimp only [Val.substLoan, ValMatchesLLBCShr]; rw [swapLoan_subst_self hne, swapLoan_involutive]
    exact ⟨u_pl, rfl, hS⟩

private theorem state_findSharedLoanVal?_substLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr) :
    ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? ℓ =
      (Ω.findSharedLoanVal? (swapLoan ℓ_new ℓ_old ℓ)).map (Val.substLoan ℓ_new ℓ_old) := by
  intro ℓ; apply Option.ext; intro w; rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  simp only [Option.map_eq_some_iff, State.findSharedLoanVal?_eq_some_iff (hu (swapLoan ℓ_new ℓ_old ℓ))]
  constructor
  · rintro (⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩)
    · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z₀, hg₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inl ⟨id, z₀, hg₀, hfw₀⟩, rfl⟩
    · simp only [State.substLoan, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩; simp only [RegionAbs.substLoan, List.mem_map] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh hfresh hA₀ hz₀)).2.2.2.2.1,
        Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inr ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩, rfl⟩
  · rintro ⟨w₀, (⟨id, z₀, hg₀, hfw₀⟩ | ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩), rfl⟩
    · refine .inl ⟨id, z₀.substLoan ℓ_new ℓ_old, by rw [State.substLoan_apply, hg₀]; rfl, ?_⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.2.1, hfw₀]; rfl
    · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩, z₀.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (absVal_containsLoan_false_of_fresh hfresh hA₀ hz₀)).2.2.2.2.1, hfw₀]; rfl

private theorem containsLoan_of_findSharedLoan? {u w : Val} {ℓ ℓ' : Loan}
    (hf : u.findSharedLoan? ℓ = some w) (hc : w.containsLoan ℓ' = Bool.true) :
    u.containsLoan ℓ' = Bool.true := by
  induction u with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => cases hf
  | left _ _ ih | right _ _ ih => exact ih hf
  | borrowMut ℓ₀ _ ih => simp [Val.containsLoan, ih hf]
  | loanShr ℓ₀ z ih =>
    simp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; simp [Val.containsLoan, hc]
    · simp [Val.containsLoan, ih hf]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h₀ : z₀.findSharedLoan? ℓ with
    | some _ => rw [h₀] at hf; cases hf; simp [Val.containsLoan, ih₀ h₀]
    | none => rw [h₀] at hf; simp [Val.containsLoan, ih₁ hf]

private theorem evalVal_substLoan {Ω : State} {ρ : DataEnv} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_new) (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr)
    {z : Val} (hno : z.containsLoan ℓ_new = Bool.false) {hv? : Option DataVal}
    (hev : EvalValData Ω ρ z hv?) :
    EvalValData (Ω.substLoan ℓ_new ℓ_old) ρ (z.substLoan ℓ_new ℓ_old) hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut _ τ
  | ignored τ => exact .ignored τ
  | left _ _ ih => exact .left _ (ih hno)
  | right _ _ ih => exact .right _ (ih hno)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | borrowMut _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .borrowMut _ (ih hno.2)
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact .loanShr _ (ih hno.2)
  | @borrowShr ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self hne, state_findSharedLoanVal?_substLoan hfresh hu hu',
        swapLoan_involutive, hfw]; rfl
    exact .borrowShr τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan? hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨u, hu_m, containsLoan_of_findSharedLoan? hfu hc⟩⟩)))
  | @borrowRes ℓ τ w _ hfw hew ih =>
    have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [Val.containsLoan] at hno
    have hfw' : (Ω.substLoan ℓ_new ℓ_old).findSharedLoanVal? (if ℓ == ℓ_old then ℓ_new else ℓ) =
        some (w.substLoan ℓ_new ℓ_old) := by
      rw [swapLoan_subst_self hne, state_findSharedLoanVal?_substLoan hfresh hu hu',
        swapLoan_involutive, hfw]; rfl
    exact .borrowRes τ hfw' (ih (Bool.eq_false_iff.mpr fun hc => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hfw with ⟨id, u, hg, hfu⟩ | ⟨A, hA, u, hu_m, hfu⟩
      · exact hfresh (.inl ⟨id, u, hg, containsLoan_of_findSharedLoan? hfu hc⟩)
      · exact hfresh (.inr ⟨A, hA, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan]; exact .inl ⟨u, hu_m, containsLoan_of_findSharedLoan? hfu hc⟩⟩)))

private theorem val_substLoan_loan_ne {ℓ_new ℓ_old ℓ : Loan} (hne₁ : ℓ ≠ ℓ_new) (hne₂ : ℓ ≠ ℓ_old)
    (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ ∧
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  have hb₁ : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne₁
  have hb₂ : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne₂
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut]
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h]
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    by_cases h : ℓ' = ℓ_old
    · subst h; simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, hb₁, hb₂, ih.1, ih.2]
    · simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, h, ih.1, ih.2]
  | left z _ ih | right z _ ih =>
    exact ih
  | pair z₀ z₁ ih₀ ih₁ =>
    simp [Val.substLoan, Val.containsLoan, Val.containsLoanMut, ih₀.1, ih₀.2, ih₁.1, ih₁.2]

theorem stateRel_substLoan_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {ℓ_new ℓ_old : Loan}
    (hwf : ReorgWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.substLoan ℓ_new ℓ_old) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.substLoan ℓ_new ℓ_old) ρ S_sym_ext := by
  have hwf' := hwf.preserves_substLoan hfresh hvalid
  let σ := swapLoan ℓ_new ℓ_old
  let Ω_r := Ω_l.substLoan ℓ_new ℓ_old
  have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
    dsimp only [Ω_r, State.substLoan, stateValSymBs, stateEnvSymBs]
    have hperm_env : (Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env)).Perm
        ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l.env).map
          (fun kv => (kv.1, kv.2.substLoan ℓ_new ℓ_old))) :=
      Iris.Std.LawfulFiniteMap.toList_map (M := StateF) (f := Val.substLoan ℓ_new ℓ_old) (m := Ω_l.env)
    have hperm_esym : ((Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env)).flatMap
          (fun p => valAllSymBs p.2)).Perm
        ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l.env).flatMap (fun p => valAllSymBs p.2)) := by
      have hpf : ∀ {α β : Type} (f : α → List β) {xs ys : List α},
          xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f) := fun f xs ys hp => by
        induction hp with
        | nil => exact .rfl
        | cons _ _ ih => exact .append_left _ ih
        | swap x y l => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right _ List.perm_append_comm
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      refine (hpf (fun p => valAllSymBs p.2) hperm_env).trans ?_
      rw [List.flatMap_map]
      simp only [val_substLoan_allSymBs]
      exact .refl _
    have heq_asym : (Ω_l.abs.map (RegionAbs.substLoan ℓ_new ℓ_old)).flatMap
        (fun A => A.vals.flatMap valAllSymBs) =
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
      rw [List.flatMap_map]; congr 1; funext A
      simp only [RegionAbs.substLoan, List.flatMap_map, val_substLoan_allSymBs]
    rw [heq_asym]
    exact hperm_esym.append_right _
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hne_no : ℓ_new ≠ ℓ_old := fun he => hfresh (he ▸ State.containsLoan_of_validSubstLoan hvalid)
  have hqt_new_eq : qTargets ℓ_new = none := by
    cases h : qTargets ℓ_new with | none => rfl | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfresh (hqt ℓ_new q h).1)
  have hqt_old_eq : qTargets ℓ_old = none := by
    cases h : qTargets ℓ_old with
    | none => rfl
    | some q =>
      rcases hvalid with ⟨_, _, _, hnobr⟩ | ⟨hcs, _, _⟩
      · exact False.elim (hnobr (hqt ℓ_old q h).1)
      · exact False.elim ((hqt ℓ_old q h).2.1 hcs)
  have hqt_eq : ∀ ℓ, qTargets (σ ℓ) = qTargets ℓ := by
    intro ℓ; dsimp only [σ, swapLoan]
    by_cases h1 : ℓ = ℓ_old
    · subst h1; simp [hqt_new_eq, hqt_old_eq]
    · by_cases h2 : ℓ = ℓ_new
      · subst h2; simp [hne_no, hqt_new_eq, hqt_old_eq]
      · simp [h1, h2]
  have hfold_eq : ∀ ℓ,
      FracMap.add (fun ℓ' => f_pool (σ ℓ'))
        (FracMap.add (foldEnvFrac Ω_r.env (fun id ℓ' => fracsEnv id (σ ℓ')))
          (foldAbsFrac Ω_r.abs (fun a ℓ' => fracsOut a (σ ℓ')))) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
        (foldAbsFrac Ω_l.abs fracsOut)) (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst (Val.substLoan ℓ_new ℓ_old) fracsEnv σ, foldAbsFrac_substLoan]
    rfl
  have hfold_loan_eq : ∀ ℓ,
      foldEnvFrac Ω_r.env (fun id ℓ' => loanFracsEnv id (σ ℓ')) ℓ =
      foldEnvFrac Ω_l.env loanFracsEnv (σ ℓ) := fun ℓ => by
    dsimp only [Ω_r, State.substLoan]
    rw [foldEnvFrac_map_subst (Val.substLoan ℓ_new ℓ_old) loanFracsEnv σ]
  have hclshr_r : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr (σ ℓ) := fun ℓ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1 ℓ ▸ hcw⟩
      · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
        exact .inr ⟨A₀, hA₀, (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2 ℓ ▸ hca⟩
    · rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
      · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
          (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1 ℓ |>.trans hcz⟩
      · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
          (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2 ℓ |>.trans hca⟩
  have hcbor_r : ∀ ℓ, Ω_l.containsBorrowShrRes (σ ℓ) → Ω_r.containsBorrowShrRes ℓ := fun ℓ h => by
    rcases h with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
    · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [Ω_r, State.substLoan_apply, hg₀],
        (val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.1 ℓ |>.trans hcz⟩
    · exact .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀,
        (regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.1 ℓ |>.trans hca⟩
  have hfind_no_new : ∀ ℓ₀ w₀, Ω_l.findSharedLoanVal? ℓ₀ = some w₀ → w₀.containsLoan ℓ_new = Bool.false :=
    fun _ _ hf => Bool.eq_false_iff.mpr fun hc => hfresh (containsLoan_of_findSharedLoanVal? hf (.inr hc))
  isplitl []; · ipureintro; exact hwf'
  iexists (fun ℓ => L (σ ℓ)), (fun ℓ => S (σ ℓ)), S_sym, uMap,
    (fun id ℓ => fracsEnv id (σ ℓ)), (fun id ℓ => loanFracsEnv id (σ ℓ)),
    (fun a ℓ => fracsReq a (σ ℓ)), (fun a ℓ => fracsOut a (σ ℓ)),
    (fun ℓ => f_pool (σ ℓ)), (ls_pool.map σ)
  isplitl []
  · ipureintro
    intro σ' sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ' sr hs
    refine ⟨⟨B.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, fun hc => ?_, hS⟩
    · exact List.mem_map.mpr ⟨.projBorrows σ' τ R, hp, rfl⟩
    · intro C hC p hpc hpl
      rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
      rcases List.mem_map.mp hpc with ⟨p₀, hp₀, rfl⟩
      have hpl₀ : p₀.isProjLoans = Bool.true := by cases p₀ <;> exact hpl
      have hsym₀ : (p₀.substLoan ℓ_new ℓ_old).symId = p₀.symId := by cases p₀ <;> rfl
      rw [hsym₀]; exact hnopl C₀ hC₀ p₀ hp₀ hpl₀
    · apply hnv
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsSym_substLoan ℓ_new ℓ_old z σ').symm.trans hcw⟩
      · rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simp only [RegionAbs.containsValsSym, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcw
        rcases hcw with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
        exact .inr ⟨C₀, hC₀, List.any_eq_true.mpr ⟨z, hz, (val_containsSym_substLoan ℓ_new ℓ_old z σ').symm.trans hcz⟩⟩
  isplitl []
  · ipureintro
    refine ⟨by simpa [Ω_r, State.substLoan, List.map_map, Function.comp_def, RegionAbs.substLoan] using hnd,
      hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ' hm => hsb_some σ' (hsb_perm.subset hm),
      fun B hB p hp => by
        rcases List.mem_map.mp hB with ⟨A₀, hA₀, rfl⟩
        rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
        have hsym_id : (p₀.substLoan ℓ_new ℓ_old).symId = p₀.symId := by cases p₀ <;> rfl
        rw [hsym_id]; exact hproj_some A₀ hA₀ p₀ hp₀,
      List.Pairwise.map σ (fun _ _ h he => h (swapLoan_inj _ _ he)) hls,
      fun ℓ hs => List.mem_map.mpr ⟨σ ℓ, hcov (σ ℓ) hs, swapLoan_involutive _ _ _⟩,
      fun ℓ hc => hpool_res (σ ℓ) ((hclshr_r ℓ).mp hc),
      ?_, ?_, ?_,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS (σ ℓ) hs,
      ?_, ?_, ?_, ?_⟩
    · intro ℓ ⟨id, w, hg, hcw⟩; rw [hfold_eq, hfold_loan_eq]
      rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
      rw [(val_substLoan_props ℓ_new ℓ_old (val_containsLoan_false_of_fresh hfresh hg₀)).2.2.2.1] at hcw
      exact hshr_e (σ ℓ) ⟨id, z, hg₀, hcw⟩
    · intro ℓ A hA hca; rw [hfold_eq]
      rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      rw [(regionAbs_substLoan_props ℓ_new ℓ_old (fun v hv => absVal_containsLoan_false_of_fresh hfresh hA₀ hv)).2.2.2] at hca
      exact hshr_a (σ ℓ) A₀ hA₀ hca
    · intro ℓ q hq; rw [hfold_eq]
      obtain ⟨hbor, hnoc, hft⟩ := hqt (σ ℓ) q (by rw [hqt_eq]; exact hq)
      exact ⟨hcbor_r ℓ hbor, fun hc => hnoc ((hclshr_r ℓ).mp hc), hft⟩
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr,
        Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval (σ ℓ) v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hns_u, valMatchesLLBCShr_substLoan (hfind_no_new (σ ℓ) v_shr hf) hm⟩
    · intro ℓ u_pl hv_s hq hs
      obtain ⟨w_s, hfw, hew⟩ := hagree (σ ℓ) u_pl hv_s (by rw [hqt_eq]; exact hq) hs
      refine ⟨w_s.substLoan ℓ_new ℓ_old, ?_,
        evalVal_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr (hfind_no_new (σ ℓ) w_s hfw) hew⟩
      rw [state_findSharedLoanVal?_substLoan hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr, hfw]; rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      have hne₁ : ℓ ≠ ℓ_new := fun he => hfresh (he ▸ hcl)
      have hne₂ : ℓ ≠ ℓ_old := fun he => by
        subst he
        rcases hvalid with ⟨hlm, _, _, _⟩ | ⟨hls', _, _⟩
        · exact hnmut hlm
        · exact hnshr hls'
      have hσ_id : σ ℓ = ℓ := by simp [σ, swapLoan, hne₁, hne₂]
      refine ⟨?_, fun hc => hnshr (hσ_id ▸ (hclshr_r ℓ).mp hc), ?_, by dsimp only; rw [hσ_id, heqL]⟩
      · rcases hcl with ⟨id, z, hg₀, hcz⟩ | ⟨A₀, hA₀, hca⟩
        · exact .inl ⟨id, z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg₀],
            (val_substLoan_loan_ne hne₁ hne₂ z).1.trans hcz⟩
        · refine .inr ⟨A₀.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA₀, ?_⟩
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
            RegionAbs.substLoan, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hca ⊢
          rcases hca with ⟨z, hz, hcz⟩ | ⟨p, hp, hcp⟩
          · exact .inl ⟨z.substLoan ℓ_new ℓ_old, ⟨z, hz, rfl⟩, (val_substLoan_loan_ne hne₁ hne₂ z).1.trans hcz⟩
          · refine .inr ⟨p.substLoan ℓ_new ℓ_old, ⟨p, hp, rfl⟩, ?_⟩
            cases p with
            | projLoans _ _ _ | projBorrows _ _ _ => cases hcp
            | pendingProjLoans ℓ' τ' R' | pendingProjBorrows ℓ' τ' R' =>
              dsimp only [AbsProj.substLoan, AbsProj.containsLoan] at hcp ⊢
              simp only [beq_iff_eq] at hcp; subst hcp
              simp [beq_false_of_ne hne₂]
            | keyPres ℓ' σ' τ' =>
              dsimp only [AbsProj.substLoan, AbsProj.containsLoan] at hcp ⊢
              simp only [beq_iff_eq] at hcp; subst hcp
              simp [beq_false_of_ne hne₂]
      · rintro (⟨id, w, hg, hcw⟩ | ⟨A, hA, hca⟩)
        · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg; rcases hg with ⟨z, hg₀, rfl⟩
          exact hnmut (.inl ⟨id, z, hg₀, (val_substLoan_loan_ne hne₁ hne₂ z).2 ▸ hcw⟩)
        · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
          simp only [RegionAbs.containsLoanMut, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hca
          rcases hca with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
          exact hnmut (.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨z, hz, (val_substLoan_loan_ne hne₁ hne₂ z).2 ▸ hcz⟩⟩)
    · intro ℓ us hs
      obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ us hs
      have hne₁ : ℓ ≠ ℓ_new := fun he => by subst he; simp [hqt_new_eq] at hq_some
      have hne₂ : ℓ ≠ ℓ_old := fun he => by subst he; simp [hqt_old_eq] at hq_some
      exact ⟨hq_some, by simp [σ, swapLoan, hne₁, hne₂, hSℓ]⟩
  · isplitl [Henv]
    · rw [show Ω_r.env = Iris.Std.PartialMap.map (Val.substLoan ℓ_new ℓ_old) Ω_l.env from rfl,
        BI.BigSepM.bigSepM_map]
      iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
      have hno_v : v.containsLoan ℓ_new = Bool.false :=
        val_containsLoan_false_of_fresh hfresh (show Ω_l id = some v from hget)
      obtain ⟨_, _, _, _, _, hnobm_eq, hisbot_eq⟩ := val_substLoan_props ℓ_new ℓ_old hno_v
      iintro Hid
      icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno_r, hbot⟩, Hpt, Hov⟩
      iapply (OwnIdEntry_equiv id (v.substLoan ℓ_new ℓ_old)).mpr
      iexists v_llbc, hv; isplitl []
      · ipureintro
        exact ⟨hvar, fun hn => hnobm_eq.trans (hno_r hn), fun hnb => hbot (by simpa [hisbot_eq] using hnb)⟩
      · iframe Hpt; iapply (ownValLoanFrac_substLoan hno_v); iexact Hov
    · isplitl [Habs]
      · dsimp only [OwnAbsList, Ω_r, State.substLoan]; rw [BI.BigSepL.bigSepL_map]
        iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ A => OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A)
          (fun {_ A} hmem => ?_)) $$ Habs
        have hmemA : A ∈ Ω_l.abs := List.mem_of_getElem? hmem
        dsimp only [Function.comp_def, RegionAbs.substLoan]
        exact ownAbsEntry_substLoan (Bool.eq_false_iff.mpr fun hc => hfresh (.inr ⟨A, hmemA, hc⟩))
      · isplitl [Hpool]
        · rw [shrTokBag_map σ L S f_pool (ls_pool.map σ)]
          have hmap2 : (ls_pool.map σ).map σ = ls_pool := by
            rw [List.map_map]; simp [Function.comp_def, σ, swapLoan_involutive]
          rw [hmap2]; iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem nodup_of_count_le_one {α : Type} [DecidableEq α] {xs : List α}
    (hc : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun x => ?_⟩
    · have h1 : xs.count a ≥ 1 := List.count_pos_iff.mpr hm
      have h2 := hc a; simp at h2; omega
    · have h2 := hc x; simp only [List.count_cons] at h2; split at h2 <;> omega

private theorem list_le_sum {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · have := ih hy; simp; omega

private theorem nodup_loansMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsLoanMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := by
    intro v ℓ; induction v with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [activeLoanMutTys, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ => simp only [activeLoanMutTys, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeLoanMutTys, Val.countLoanMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  have hcnt : ((regionAbsLoanMutTys A).map Prod.fst).count ℓ ≤ A.countLoanMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
        (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
    exact Nat.le_of_eq (hmem_c A.vals)
  have hsum : A.countLoanMut ℓ ≤ Ω.absCountLoanMut ℓ :=
    list_le_sum (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueLoanMut ℓ).2.2.1)

private theorem nodup_borrowsMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsBorrowMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v ℓ; induction v with
    | borrowMut ℓ' z _ =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ =>
      simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  have hcnt : ((regionAbsBorrowMutTys A).map Prod.fst).count ℓ ≤ A.countBorrowMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
        (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih => simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]; have := hcv v ℓ; omega
    exact hmem_c A.vals
  have hsum : A.countBorrowMut ℓ ≤ Ω.absCountBorrowMut ℓ :=
    list_le_sum (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueBorrowMut ℓ).2.2.1)

private def slotListSep {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → DataVal → IProp GF) :
    List (Loan × Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | p :: rest, hv :: hvs => iprop(slotSep p hv ∗ slotListSep slotSep rest hvs)
  | _, _ => iprop(False)

private theorem slotListSep_append_cons {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    (pre suf : List (Loan × Ty)) (p : Loan × Ty) (hvs₁ hvs₂ : List DataVal) (hv : DataVal)
    (hlen : hvs₁.length = pre.length) :
    slotListSep slotSep (pre ++ p :: suf) (hvs₁ ++ hv :: hvs₂) ⊢
      slotSep p hv ∗ slotListSep slotSep (pre ++ suf) (hvs₁ ++ hvs₂) := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => exact .rfl | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with
    | nil => cases hlen
    | cons w hvs₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [List.cons_append, slotListSep]
      iintro ⟨Hq, Hrest⟩
      icases (ih hvs₁ hlen) $$ Hrest with ⟨Hp, Hs⟩
      isplitl [Hp]; · iexact Hp
      · isplitl [Hq]; · iexact Hq
        · iexact Hs

private def toTypedSlot (p : Loan × Ty) : Loan × DataTy := (p.1, eraseTyData p.2)

private theorem lookupLoanDataVal_append_self {pre suf : List (Loan × Ty)} {p : Loan × Ty}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hnot : p.1 ∉ pre.map Prod.fst) :
    lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot p) = hv := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => simp [lookupLoanDataVal, toTypedSlot] | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot q ≠ toTypedSlot p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private theorem lookupLoanDataVal_append_ne {pre suf : List (Loan × Ty)} {p q : Loan × Ty}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hne : q.1 ≠ p.1) :
    lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot q) =
      lookupLoanDataVal (((pre ++ suf).map toTypedSlot).zip (hvs₁ ++ hvs₂)) (toTypedSlot q) := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => _ | cons _ _ => cases hlen
    have hne' : toTypedSlot p ≠ toTypedSlot q := fun h => hne (congrArg Prod.fst h).symm
    simp [lookupLoanDataVal, hne']
  | cons r pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hqr : toTypedSlot r = toTypedSlot q
    · simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
        beq_iff_eq, hqr, ↓reduceIte]
    · have ih' := ih hlen
      simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
        beq_false_of_ne hqr, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      exact ih'

private theorem slotListSep_perm {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    {slots₁ slots₂ : List (Loan × Ty)} {hvs : List DataVal}
    (hperm : slots₁.Perm slots₂) (hnd : (slots₂.map Prod.fst).Nodup)
    (hlen : hvs.length = slots₂.length) :
    slotListSep slotSep slots₂ hvs ⊢
      slotListSep slotSep slots₁
        (slots₁.map (fun p => lookupLoanDataVal ((slots₂.map toTypedSlot).zip hvs) (toTypedSlot p))) := by
  have hsplit_mem : ∀ {α : Type} {x : α} {xs : List α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
    intro α x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, suf, rfl⟩ := ih hy; exact ⟨y :: pre, suf, rfl⟩
  have hsplit_idx : ∀ {α : Type} (k : Nat) (xs : List α), k < xs.length →
      ∃ (pre : List α) (x : α) (suf : List α), xs = pre ++ x :: suf ∧ pre.length = k := by
    intro α k; induction k with
    | zero => intro xs hk; cases xs with | nil => cases hk | cons x xs => exact ⟨[], x, xs, rfl, rfl⟩
    | succ k ih =>
      intro xs hk; cases xs with | nil => cases hk | cons y ys =>
      obtain ⟨pre, x, suf, rfl, hlen⟩ := ih ys (Nat.lt_of_succ_lt_succ hk)
      exact ⟨y :: pre, x, suf, rfl, congrArg Nat.succ hlen⟩
  induction slots₁ generalizing slots₂ hvs with
  | nil =>
    have hnil := hperm.nil_eq; subst hnil
    cases hvs with | nil => exact .rfl | cons _ _ => cases hlen
  | cons p rest ih =>
    obtain ⟨pre, suf, rfl⟩ := hsplit_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hvs₁, hv, hvs₂, rfl, hlen₁⟩ := hsplit_idx pre.length hvs (by rw [hlen]; simp)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hnot_pre : p.1 ∉ pre.map Prod.fst := fun hm => hnd.2.2 p.1 hm p.1 List.mem_cons_self rfl
    have hperm_rest : rest.Perm (pre ++ suf) :=
      (hperm.trans List.perm_middle).cons_inv
    have hnd_rest : ((pre ++ suf).map Prod.fst).Nodup := by
      simp only [List.map_append, List.nodup_append]
      exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hlen_rest : (hvs₁ ++ hvs₂).length = (pre ++ suf).length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hnd_1 : ((p :: rest).map Prod.fst).Nodup :=
      (hperm.map Prod.fst).nodup_iff.mpr (by
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
        exact hnd)
    simp only [List.map_cons, List.nodup_cons] at hnd_1
    have hmap_rest : rest.map (fun q => lookupLoanDataVal (((pre ++ p :: suf).map toTypedSlot).zip (hvs₁ ++ hv :: hvs₂)) (toTypedSlot q)) =
        rest.map (fun q => lookupLoanDataVal (((pre ++ suf).map toTypedSlot).zip (hvs₁ ++ hvs₂)) (toTypedSlot q)) := by
      refine List.map_congr_left fun q hq => ?_
      have hne : q.1 ≠ p.1 := fun he => hnd_1.1 (he ▸ List.mem_map_of_mem hq)
      exact lookupLoanDataVal_append_ne hlen₁ hne
    rw [List.map_cons, lookupLoanDataVal_append_self hlen₁ hnot_pre, hmap_rest]
    dsimp only [slotListSep]
    refine (slotListSep_append_cons slotSep pre suf p hvs₁ hvs₂ hv hlen₁).trans ?_
    exact BI.sep_mono .rfl (ih hperm_rest hnd_rest hlen_rest)

private theorem loansMutData_eq_map (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map toTypedSlot := by
  have hv : ∀ v : Val, v.activeLoansMutData = (activeLoanMutTys v).map toTypedSlot := fun v => by
    induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot, *]
  rcases A with ⟨a, r, vs, ps⟩; dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [hv, ih]

private theorem borrowsMutData_eq_map (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map toTypedSlot := by
  have hv : ∀ v : Val, v.activeBorrowsMutData = (activeBorrowMutTys v).map toTypedSlot := fun v => by
    induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, toTypedSlot, *]
  rcases A with ⟨a, r, vs, ps⟩; dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [hv, ih]

private theorem absMutLoanInputs_eq_slotListSep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt L slots hvs =
      slotListSep (fun p hv => iprop(∃ (v_in_llbc : LLBC.Val),
        ((L p.1) ↦mut[γt] v_in_llbc) ∗ ⌜OwnPlainValTy p.2 v_in_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ => dsimp only [absMutLoanInputs, slotListSep]; rw [ih]

private theorem absMutBorrowOutputsWithKP_eq_slotListSep {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (projs : List AbsProj)
    (slots : List (Loan × Ty)) (hvs : List DataVal) :
    absMutBorrowOutputsWithKP (GF := GF) γt L S_sym projs slots hvs =
      slotListSep (fun p hv =>
        match absProjKeyPresFor? p.1 projs with
        | some (σ_old, τ_kp) =>
            iprop(∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
              (L p.1 ↦mut[γt] v_out_llbc) ∗
              symRawShrTokBag γt shr_new ∗
              ⌜SymTyMatchesOwn τ_kp v_out_llbc hv ∧
               SymShrTokMatch shr_new (symShrLeaves τ_kp v_out_llbc hv) ∧
               (match S_sym σ_old with
                | some r_old =>
                    KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                      τ_kp r_old.lv r_old.shrOrig v_out_llbc shr_new
                | none => False)⌝)
        | none =>
            iprop(∃ (v_out_llbc : LLBC.Val),
              ((L p.1) ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)) slots hvs := by
  induction slots generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases p with ⟨ℓ, τ⟩; cases hvs with
    | nil => rfl
    | cons _ _ => dsimp only [absMutBorrowOutputsWithKP, slotListSep]; cases absProjKeyPresFor? ℓ projs <;> dsimp only <;> rw [ih] <;> rfl

private theorem list_perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih => exact .append_left _ ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_abs_eq_of_nodup {abs : List RegionAbs} (hnd : (abs.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs) (hEq : B.absId = A.absId) : B = A := by
  induction abs with
  | nil => cases hA
  | cons X xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hA hB
    rcases hB with rfl | hB <;> rcases hA with rfl | hA
    · rfl
    · exact False.elim (hnd.1 (hEq ▸ List.mem_map_of_mem hA))
    · exact False.elim (hnd.1 (hEq.symm ▸ List.mem_map_of_mem hB))
    · exact ih hnd.2 hA hB

private theorem lookupSlotDataVal_loans_proj_eq
    {l₁ l₂ : List (Loan × Ty)} {p : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hnd_p : p.Nodup) (hp_sp : ∀ x ∈ p, ∃ σ t, x.1 = .symProj σ t)
    (hlen : hvs.length = l₂.length + p.length) :
    (l₁.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).map
        (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) =
      l₁.map (fun q => lookupLoanDataVal ((l₂.map toTypedSlot).zip (hvs.take l₂.length)) (toTypedSlot q)) ++
        hvs.drop l₂.length := by
  have hzip_split :
      (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs =
        (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) ++
        p.zip (hvs.drop l₂.length) := by
    have hlen_l : (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).length = (hvs.take l₂.length).length := by
      simp [hlen]
    have hz := List.zip_append (r₁ := p) (r₂ := hvs.drop l₂.length) hlen_l
    rw [List.take_append_drop] at hz
    exact hz
  have hzip_loan :
      (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) =
        ((l₂.map toTypedSlot).zip (hvs.take l₂.length)).map
          (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) := by
    clear hlen hzip_split
    generalize hvs.take l₂.length = vs
    induction l₂ generalizing vs with
    | nil => simp
    | cons _ _ ih => cases vs with | nil => simp | cons _ _ => simp only [List.map_cons, List.zip_cons_cons, toTypedSlot]; rw [ih]
  have hlookup_loan : ∀ (tbl_l : List ((Loan × DataTy) × DataVal))
      (tbl_p : List ((SlotKey × DataTy) × DataVal)),
      (∀ q ∈ tbl_p, ∃ σ t, q.1.1 = .symProj σ t) →
      ∀ (q : Loan × Ty),
        lookupSlotDataVal (tbl_l.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++ tbl_p)
          (SlotKey.loan q.1, eraseTyData q.2) = lookupLoanDataVal tbl_l (toTypedSlot q) := by
    intro tbl_l tbl_p hsp q
    induction tbl_l with
    | nil =>
      simp only [List.map_nil, List.nil_append, lookupSlotDataVal, lookupLoanDataVal]
      have hnone : tbl_p.findSome? (fun (x : (SlotKey × DataTy) × DataVal) =>
          if (x.1 == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.true then some x.2 else none) = none := by
        induction tbl_p with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.findSome?_cons]
          obtain ⟨_, _, hxsp⟩ := hsp x List.mem_cons_self
          have hne : (x.1 == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.false :=
            beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hxsp] at this; cases this)
          rw [hne]; exact ihx fun y hy => hsp y (List.mem_cons_of_mem _ hy)
      rw [hnone]; rfl
    | cons e es ihe =>
      simp only [List.map_cons, List.cons_append, lookupSlotDataVal, lookupLoanDataVal, List.findSome?_cons]
      by_cases heq : e.1 = toTypedSlot q
      · simp [heq, toTypedSlot]
      · have hf1 : (((SlotKey.loan e.1.1, e.1.2) == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.false) :=
          beq_false_of_ne (fun h => by
            rcases e with ⟨⟨e1, e2⟩, edv⟩
            injection h with h1 h2; cases SlotKey.loan.inj h1; exact heq (Prod.ext rfl h2))
        have hf2 : (e.1 == toTypedSlot q) = Bool.false := beq_false_of_ne heq
        simpa [hf1, hf2, lookupSlotDataVal, lookupLoanDataVal] using ihe
  have hp_sp_tbl : ∀ q ∈ p.zip (hvs.drop l₂.length), ∃ σ t, q.1.1 = .symProj σ t :=
    fun q hq => hp_sp q.1 (List.of_mem_zip hq).1
  have hmap_loans :
      (l₁.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).map
        (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) =
        l₁.map (fun q => lookupLoanDataVal ((l₂.map toTypedSlot).zip (hvs.take l₂.length)) (toTypedSlot q)) := by
    rw [hzip_split, hzip_loan, List.map_map]
    exact List.map_congr_left fun q _ => hlookup_loan _ _ hp_sp_tbl q
  have hlookup_proj : ∀ (tbl_l : List ((SlotKey × DataTy) × DataVal))
      (tbl_p : List ((SlotKey × DataTy) × DataVal)),
      (∀ q ∈ tbl_l, ∃ ℓ, q.1.1 = .loan ℓ) →
      ∀ x : SlotKey × DataTy, (∃ σ t, x.1 = .symProj σ t) →
        lookupSlotDataVal (tbl_l ++ tbl_p) x = lookupSlotDataVal tbl_p x := by
    intro tbl_l tbl_p hl x ⟨σ, t, hxsp⟩
    induction tbl_l with
    | nil => rfl
    | cons e es ihe =>
      simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
      obtain ⟨ℓ, hel⟩ := hl e List.mem_cons_self
      have hne : (e.1 == x) = Bool.false :=
        beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hel, hxsp] at this; cases this)
      rw [hne]; exact ihe fun y hy => hl y (List.mem_cons_of_mem _ hy)
  have hl_tbl : ∀ q ∈ (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length),
      ∃ ℓ, q.1.1 = .loan ℓ := by
    intro q hq
    obtain ⟨q₀, _, hq0⟩ := List.mem_map.mp (List.of_mem_zip hq).1
    exact ⟨q₀.1, by simp [← hq0]⟩
  have hdrop_len : (hvs.drop l₂.length).length = p.length := by simp [hlen]
  have hmap_proj_id : ∀ (ps : List (SlotKey × DataTy)) (vs : List DataVal),
      ps.Nodup → vs.length = ps.length →
      ps.map (lookupSlotDataVal (ps.zip vs)) = vs := by
    intro ps vs hnd hvl
    induction ps generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => cases hvl
    | cons x xs ih =>
      cases vs with
      | nil => cases hvl
      | cons v vs' =>
        rw [List.nodup_cons] at hnd
        have hhd : lookupSlotDataVal ((x :: xs).zip (v :: vs')) x = v := by simp [lookupSlotDataVal]
        have htl : xs.map (lookupSlotDataVal ((x :: xs).zip (v :: vs'))) = xs.map (lookupSlotDataVal (xs.zip vs')) :=
          List.map_congr_left fun y hy => by
            have hne : x ≠ y := fun he => hnd.1 (he ▸ hy)
            simp [lookupSlotDataVal, hne]
        rw [List.map_cons, hhd, htl, ih vs' hnd.2 (Nat.succ.inj hvl)]
  have hmap_proj : p.map (lookupSlotDataVal
      ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) = hvs.drop l₂.length := by
    rw [hzip_split]
    calc p.map (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) ++
          p.zip (hvs.drop l₂.length)))
        = p.map (lookupSlotDataVal (p.zip (hvs.drop l₂.length))) :=
          List.map_congr_left fun x hx => hlookup_proj _ _ hl_tbl x (hp_sp x hx)
      _ = hvs.drop l₂.length := hmap_proj_id p (hvs.drop l₂.length) hnd_p hdrop_len
  rw [List.map_append, hmap_loans, hmap_proj]

private theorem ownAbsEntry_absPerm {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    (hperm : A.vals.Perm vals')
    (hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup)
    (hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup)
    (hnd_pl_A : A.projLoansData.Nodup)
    (hnd_pb_A : A.projBorrowsData.Nodup)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with vals := vals' }
    let v_back' : BackClosure Eff := fun inVals' =>
      let inTable' := A'.inSlotData.zip inVals'
      let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
      LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
        let outTable := A.outSlotData.zip outVals
        LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt E L S S_sym ρ' q_req f_out A' := by
  intro A' v_back' ρ'
  have hperm_lm : (regionAbsLoanMutTys A).Perm (regionAbsLoanMutTys A') := list_perm_flatMap _ hperm
  have hperm_bm : (regionAbsBorrowMutTys A').Perm (regionAbsBorrowMutTys A) := list_perm_flatMap _ hperm.symm
  have hnd_lm_A' : ((regionAbsLoanMutTys A').map Prod.fst).Nodup :=
    (hperm_lm.map Prod.fst).nodup_iff.mp hnd_lm_A
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', ← regionAbsLoanMutTys_length A]; exact hperm_lm.symm.length_eq
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', ← regionAbsBorrowMutTys_length A]; exact hperm_bm.length_eq
  have hin_len : A'.numInSlots = A.numInSlots := by
    simp [RegionAbs.numInSlots_eq, hmut_len, A']
  have hout_len : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hbor_len, A']
  have hpl_sp : ∀ x ∈ A.projLoansData, ∃ σ t, x.1 = .symProj σ t := by
    intro x hx; simp only [RegionAbs.projLoansData, List.mem_filterMap] at hx
    obtain ⟨p, _, hp⟩ := hx; cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_sp : ∀ x ∈ A.projBorrowsData, ∃ σ t, x.1 = .symProj σ t := by
    intro x hx; simp only [RegionAbs.projBorrowsData, List.mem_filterMap] at hx
    obtain ⟨p, _, hp⟩ := hx; cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hmap_in_loan : ∀ B : RegionAbs,
      B.inSlotData = (regionAbsLoanMutTys B).map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ B.projLoansData := by
    intro B
    rw [RegionAbs.inSlotData, loansMutData_eq_map B, List.map_map]
    rfl
  have hmap_out_bor : ∀ B : RegionAbs,
      B.outSlotData = (regionAbsBorrowMutTys B).map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ B.projBorrowsData := by
    intro B
    rw [RegionAbs.outSlotData, borrowsMutData_eq_map B, List.map_map]
    rfl
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back₀, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hvb, %hq_req⟩, Hraw, Hpsh, Hpmh, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iapply (TriplesAddrAgree.mono (NestedShrTriple.perm hperm)) $$ HagA
  iexists v_back', rawHeld, projShrHeld, projMutHeld; isplitl []
  · ipureintro; refine ⟨by simp [A', ρ'], fun ℓ hs => ?_⟩
    simpa [A', RegionAbs.containsLoanShr, hperm.mem_iff] using hq_req ℓ hs
  · iframe Hraw Hpsh Hpmh
    isplitl []
    · ipureintro; intro ℓ
      have hany : vals'.any (Val.containsBorrowShrRes ℓ) = A.vals.any (Val.containsBorrowShrRes ℓ) :=
        Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, hperm.mem_iff])
      simpa [A', RegionAbs.containsBorrowShrRes, hany] using hf_out ℓ
    · isplit
      · iapply BI.and_elim_l $$ Hboth
      icases BI.and_elim_r $$ Hboth with Hfun
      iintro %inHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hcov_in⟩ Hwp Hmut Hpmi Hpmh' Hshr Hraw' Hpsh' Hpsi
      have hlen_l : (inHVs.take A'.numLoansMut).length = (regionAbsLoanMutTys A').length := by
        have hle : A'.numLoansMut ≤ inHVs.length := by
          rw [hlen, RegionAbs.numInSlots_eq]; exact Nat.le_add_right _ _
        rw [List.length_take_of_le hle, regionAbsLoanMutTys_length]
      have hlen_in : inHVs.length = (regionAbsLoanMutTys A').length + A.projLoansData.length := by
        have h1 := RegionAbs.numInSlots_eq A'
        rw [hlen, h1, regionAbsLoanMutTys_length, RegionAbs.projLoansData]
      let inHVs_old := (regionAbsLoanMutTys A).map
        (fun p => lookupLoanDataVal (((regionAbsLoanMutTys A').map toTypedSlot).zip (inHVs.take A'.numLoansMut)) (toTypedSlot p))
      have hargs_eq : A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs)) ++
          inHVs.drop A'.inSlotData.length = inHVs_old ++ inHVs.drop A'.numLoansMut := by
        rw [List.drop_of_length_le (by rw [RegionAbs.inSlotData_length]; rw [hlen, RegionAbs.numInSlots_eq]; exact Nat.le_refl _),
          List.append_nil, hmap_in_loan A, hmap_in_loan A']
        simpa [RegionAbs.projLoansData, A', regionAbsLoanMutTys_length, inHVs_old] using
          lookupSlotDataVal_loans_proj_eq (l₁ := regionAbsLoanMutTys A) (l₂ := regionAbsLoanMutTys A')
            (p := A.projLoansData) (hvs := inHVs) hnd_pl_A hpl_sp hlen_in
      have hlen_old_mut : inHVs_old.length = A.numLoansMut := by
        simp [inHVs_old, regionAbsLoanMutTys_length]
      have hlen_old_drop : (inHVs.drop A'.numLoansMut).length = A.projLoansData.length := by
        rw [regionAbsLoanMutTys_length] at hlen_in
        simp only [List.length_drop, hlen_in]; dsimp only [RegionAbs.numLoansMut]; omega
      have hlen_old : (inHVs_old ++ inHVs.drop A'.numLoansMut).length = A.numInSlots := by
        rw [List.length_append, hlen_old_mut, hlen_old_drop, RegionAbs.numInSlots_eq, RegionAbs.projLoansData]
      let Ψ_mid : List DataVal → IProp GF := fun outVals =>
        LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic
          (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
            (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++ outVals.drop A.outSlotData.length)) Ψ
      irevert Hwp
      dsimp only [v_back', LeanDev.ITree.Iris.wpMWith]
      rw [hargs_eq, LeanDev.ITree.Iris.wpWith_bind_eq]
      iintro Hwp_old
      have hmut_perm : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A') (inHVs.take A'.numLoansMut) ⊢
          absMutLoanInputs γt L (regionAbsLoanMutTys A) inHVs_old := by
        rw [absMutLoanInputs_eq_slotListSep, absMutLoanInputs_eq_slotListSep]
        exact slotListSep_perm _ hperm_lm hnd_lm_A' hlen_l
      ihave Hmut' := hmut_perm $$ Hmut
      have htake_eq : (inHVs_old ++ inHVs.drop A'.numLoansMut).take A.numLoansMut = inHVs_old := by
        rw [← hlen_old_mut]; exact List.take_left
      have hdrop_eq : (inHVs_old ++ inHVs.drop A'.numLoansMut).drop A.numLoansMut = inHVs.drop A'.numLoansMut := by
        rw [← hlen_old_mut]; exact List.drop_left
      ihave Hpmi' : absProjMutInputs γt S_sym A.projs ((inHVs_old ++ inHVs.drop A'.numLoansMut).drop A.numLoansMut) $$ [Hpmi]
      · rw [hdrop_eq, hmut_len]; iexact Hpmi
      ihave Hmut'' : absMutLoanInputs γt L (regionAbsLoanMutTys A)
          ((inHVs_old ++ inHVs.drop A'.numLoansMut).take A.numLoansMut) $$ [Hmut']
      · rw [htake_eq]; iexact Hmut'
      imod Hfun $$ %(inHVs_old ++ inHVs.drop A'.numLoansMut) %Φ_panic %Ψ_mid %ls_in
          %⟨hlen_old, hcov_in⟩ Hwp_old Hmut'' Hpmi' Hpmh' Hshr Hraw' Hpsh' Hpsi with
        ⟨%outVals, %ls_out, ⟨%hlen_out, %hcov_out⟩, HΨ_mid, Hout, Hpmo, Hshr_out, Hpso⟩
      have hlen_b : (outVals.take A.numBorrowsMut).length = (regionAbsBorrowMutTys A).length := by
        have hle : A.numBorrowsMut ≤ outVals.length := by
          rw [hlen_out, RegionAbs.numOutSlots_eq]; exact Nat.le_add_right _ _
        rw [List.length_take_of_le hle, regionAbsBorrowMutTys_length]
      have hlen_out_b : outVals.length = (regionAbsBorrowMutTys A).length + A.projBorrowsData.length := by
        have h1 := RegionAbs.numOutSlots_eq A
        rw [hlen_out, h1, regionAbsBorrowMutTys_length, RegionAbs.projBorrowsData]
      irevert HΨ_mid
      dsimp only [Ψ_mid, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro HΨ_mid
      imod HΨ_mid with HΨ
      let outVals_bor' := (regionAbsBorrowMutTys A').map
        (fun p => lookupLoanDataVal (((regionAbsBorrowMutTys A).map toTypedSlot).zip (outVals.take A.numBorrowsMut)) (toTypedSlot p))
      have hret_eq : A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++
          outVals.drop A.outSlotData.length = outVals_bor' ++ outVals.drop A.numBorrowsMut := by
        rw [List.drop_of_length_le (by rw [RegionAbs.outSlotData_length]; rw [hlen_out, RegionAbs.numOutSlots_eq]; exact Nat.le_refl _),
          List.append_nil, hmap_out_bor A', hmap_out_bor A]
        simpa [RegionAbs.projBorrowsData, A', regionAbsBorrowMutTys_length, outVals_bor'] using
          lookupSlotDataVal_loans_proj_eq (l₁ := regionAbsBorrowMutTys A') (l₂ := regionAbsBorrowMutTys A)
            (p := A.projBorrowsData) (hvs := outVals) hnd_pb_A hpb_sp hlen_out_b
      have hlen_bor' : outVals_bor'.length = A'.numBorrowsMut := by
        simp [outVals_bor', regionAbsBorrowMutTys_length]
      have hlen_drop_b : (outVals.drop A.numBorrowsMut).length = A.projBorrowsData.length := by
        rw [regionAbsBorrowMutTys_length] at hlen_out_b
        simp only [List.length_drop, hlen_out_b]; dsimp only [RegionAbs.numBorrowsMut]; omega
      have hret_len' : (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++
          outVals.drop A.outSlotData.length).length = A'.numOutSlots := by
        rw [hret_eq, List.length_append, hlen_bor', hlen_drop_b, RegionAbs.numOutSlots_eq, RegionAbs.projBorrowsData]
      imodintro; iexists (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++
        outVals.drop A.outSlotData.length), ls_out
      isplitl []; · ipureintro; exact ⟨hret_len', hcov_out⟩
      · iframe HΨ Hshr_out Hpso
        rw [hret_eq]
        have htake_b : (outVals_bor' ++ outVals.drop A.numBorrowsMut).take A'.numBorrowsMut = outVals_bor' := by
          rw [← hlen_bor']; exact List.take_left
        have hdrop_b : (outVals_bor' ++ outVals.drop A.numBorrowsMut).drop A'.numBorrowsMut = outVals.drop A.numBorrowsMut := by
          rw [← hlen_bor']; exact List.drop_left
        isplitr [Hpmo]
        · rw [htake_b]
          rw [absMutBorrowOutputsWithKP_eq_slotListSep, absMutBorrowOutputsWithKP_eq_slotListSep]
          iapply (slotListSep_perm _ hperm_bm hnd_bm_A hlen_b)
          iexact Hout
        · rw [hdrop_b]; iexact Hpmo

theorem stateRel_absPerm_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (synthesizeAbsPermITree A vals' k_r ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.updateAbsVals A.absId vals') ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId vals') ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  let A' : RegionAbs := { A with vals := vals' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := nodup_loansMut_of_mem hwf.wf hmemA
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := nodup_borrowsMut_of_mem hwf.wf hmemA
  have hnd_pl_A : A.projLoansData.Nodup := by
    have hin := hwf.projWF.inSlotNodup A hmemA
    rw [RegionAbs.inSlotData] at hin
    exact (List.nodup_append.mp hin).2.1
  have hnd_pb_A : A.projBorrowsData.Nodup := by
    have hout := hwf.projWF.outSlotNodup A hmemA
    rw [RegionAbs.outSlotData] at hout
    exact (List.nodup_append.mp hout).2.1
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    simp only [State.findSharedLoanVal?_eq_some_iff ((hwf.preserves_absPerm hA hperm huniq (fun _ => rfl)).uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    have hall_A : ∀ B ∈ Ω_l.abs, B.absId = A.absId → B = A := fun B hB hBid =>
      mem_abs_eq_of_nodup hwf.wf.allUniqueAbs hmemA hB hBid
    constructor
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · simp only [State.updateAbsVals, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hperm.mem_iff.mpr hz, hfz⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hz, hfz⟩
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · by_cases hBid : B.absId = A.absId
        · have rfl_B := hall_A B hB hBid; subst rfl_B
          refine .inr ⟨A', List.mem_map.mpr ⟨B, hB, by simp [A']⟩, z, hperm.mem_iff.mp hz, hfz⟩
        · refine .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, z, hz, hfz⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
  have hvb_ex : OwnAbsEntry (GF := GF) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
      OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      ⌜∃ v_back, ρ.getBack A.absId = some v_back⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntry]; iintro ⟨_, %vb, %rh, %psh, %pmh, ⟨%hvb, _⟩, _⟩; ipureintro; exact ⟨vb, hvb⟩
  icases hvb_ex $$ HA with ⟨HA, %⟨v_back, hvb_look⟩⟩
  let v_back' : BackClosure Eff := fun inVals' =>
    let inTable' := A'.inSlotData.zip inVals'
    let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
    LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
      let outTable := A.outSlotData.zip outVals
      LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
  let ρ' := ρ.setBack A.absId v_back'
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun _ => rfl
  have hwf' := hwf.preserves_absPerm hA hperm huniq hρ_sym
  have hsb_perm : (stateValSymBs (Ω_l.updateAbsVals A.absId vals')).Perm (stateValSymBs Ω_l) := by
    dsimp only [State.updateAbsVals, stateValSymBs]
    have h1 := absValSymBs_updateAbsVals vals' hmemA hnd
    have h2 := absValSymBs_removeAbs hmemA hnd
    have hp_v : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) :=
      list_perm_flatMap valAllSymBs hperm.symm
    exact List.Perm.append_left _ ((h1.trans (List.Perm.append_right _ hp_v)).trans h2.symm)
  irevert Hwp
  rw [synthesizeAbsPermITree_eq A vals' k_r ρ hvb_look]
  iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
      foldAbsFrac_updateAbsVals fracsOut A.absId vals'
    have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hc =>
      hc.imp id fun ⟨B, hB, hs⟩ => by
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
          exact ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hs⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hs; exact ⟨B₀, hB₀, hs⟩
    have hcbor_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ := fun ℓ hc =>
      hc.imp id fun ⟨B₀, hB₀, hs⟩ => by
        by_cases hBid : B₀.absId = A.absId
        · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
          exact ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by simpa [A', RegionAbs.containsBorrowShrRes, hperm.mem_iff] using hs⟩
        · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hs⟩
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact extSymCtxPin_updateAbsVals hpin fun σ _ hnv hc => by
        rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨v, hv, hcv⟩ | hΩ
        · exact hnv (.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hperm.mem_iff.mpr hv, hcv⟩⟩)
        · exact hnv hΩ
    isplitl []
    · ipureintro
      have henv_eq : (Ω_l.updateAbsVals A.absId vals').env = Ω_l.env := rfl
      simp only [hfold_out, henv_eq]
      refine ⟨?_, hsb_perm.nodup_iff.mpr hsb_nd,
        fun σ' hm => hsb_some σ' (hsb_perm.subset hm),
        fun B hB p hp => by
          rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
          by_cases hBid : B₀.absId = A.absId
          · simp only [beq_iff_eq.mpr hBid, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp,
        hls, hcov,
        fun ℓ hc => hpool_res ℓ (hclshr_eq ℓ hc),
        hshr_e, ?_, ?_, hS, ?_,
        (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
        ?_, hS_ext⟩
      · have hmeq : ((Ω_l.updateAbsVals A.absId vals').abs.map RegionAbs.absId) = Ω_l.abs.map RegionAbs.absId := by
          dsimp only [State.updateAbsVals]; rw [List.map_map]; refine List.map_congr_left fun B _ => ?_
          dsimp only [Function.comp_def]; cases h : B.absId == A.absId <;> simp
        rw [hmeq]; exact hnd
      · intro ℓ B hB hc
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have hmeq := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst hmeq
          simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
          exact hshr_a ℓ B₀ hB₀ (by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hc)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        exact ⟨hcbor_imp ℓ hbor, fun hc => hnoc (hclshr_eq ℓ hc), hft⟩
      · intro ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, fun hc => hnshr (hclshr_eq ℓ hc), ?_, heqL⟩
        · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
          · exact .inl hE
          · by_cases hBid : B₀.absId = A.absId
            · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
              exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by
                simpa [A', RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
                  hperm.mem_iff] using hc⟩
            · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact hnmut (.inl hE)
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
            · have rfl_B := mem_abs_eq_of_nodup hnd hmemA hB₀ hBid; subst rfl_B
              exact hnmut (.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hperm.mem_iff] using hc⟩)
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
              exact hnmut (.inr ⟨B₀, hB₀, hc⟩)
    · isplitl [Henv]
      · dsimp only [State.updateAbsVals]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
      · isplitl [HA Hrest]
        · dsimp only [State.updateAbsVals]
          iapply (OwnAbsList.updateAbsVals (vals' := vals') hnd hmemA).mpr
          isplitl [HA]
          · iapply (ownAbsEntry_absPerm hperm hnd_lm_A hnd_bm_A hnd_pl_A hnd_pb_A hvb_look); iexact HA
          · iapply (OwnAbsList.congr_env fun B hB => ?_) $$ Hrest
            simp only [List.mem_filter, bne_iff_ne] at hB
            simp [ρ', SemEnv.getBack, SemEnv.setBack, hB.2]
        · isplitl [Hpool]; · iexact Hpool
          · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp

theorem hasPlainTy_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasPlainTy v.ty = Bool.true := by
  induction v with
  | lit l => cases l <;> rfl
  | rawPtr _ _ _ => simp [Val.hasPlainTy, Val.ty]
  | sym σ τ => simp [Val.hasPlainTy, Val.ty]
  | left v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | right v _ ih => simp [Val.hasPlainTy, Val.ty, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasPlainTy, Val.ty, ih₀ h.1, ih₁ h.2]
  | _ => simp [Val.isPlainVal] at h

private theorem valMatchesLLBCShr_of_isPlainVal {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : DataEnv}
    {S_sym : SymCtx} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal} (hp : v.isPlainVal = Bool.true)
    (hm : ValMatchesLLBCShr L S ρ v u_llbc hu S_sym) :
    EvalValData Ω ρ v (some hu) ∧ ShrPlainValTy v.ty u_llbc hu := by
  induction v generalizing u_llbc hu with
  | lit l =>
    rcases hm with ⟨rfl, rfl⟩; refine ⟨.lit l, ?_⟩
    cases l <;> constructor
  | rawPtr bi off τ =>
    rcases hm with ⟨rfl, rfl⟩; exact ⟨.rawPtr bi off τ, .rawPtr bi off τ⟩
  | sym σ τ =>
    rcases hm with ⟨hρ, hp_ty, _⟩
    exact ⟨by rw [← hρ]; exact .sym σ τ, hp_ty⟩
  | left z τ₁ ih =>
    rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.left τ₁ hev₀, .left hp₀ hsz⟩
  | right z τ₀ ih =>
    rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.right τ₀ hev₀, .right hp₀ hsz⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨hev₀, hp₀⟩ := ih₀ hp.1 hm₀
    obtain ⟨hev₁, hp₁⟩ := ih₁ hp.2 hm₁
    exact ⟨.pair hev₀ hev₁, .pair hp₀ hp₁⟩
  | _ => simp [Val.isPlainVal] at hp

private theorem valMatchesLLBC_of_isPlainVal {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : DataEnv}
    {S_sym : SymCtx} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal} (hp : v.isPlainVal = Bool.true)
    (hm : ValMatchesLLBCOwn L S ρ v u_llbc hu S_sym) :
    EvalValData Ω ρ v (some hu) ∧ OwnPlainValTy v.ty u_llbc hu := by
  induction v generalizing u_llbc hu with
  | lit l =>
    rcases hm with ⟨rfl, rfl⟩; refine ⟨.lit l, ?_⟩
    cases l <;> constructor
  | rawPtr bi off τ =>
    rcases hm with ⟨rfl, rfl⟩; exact ⟨.rawPtr bi off τ, .rawPtr bi off τ⟩
  | sym σ τ =>
    rcases hm with ⟨hρ, hp_ty, _⟩
    exact ⟨by rw [← hρ]; exact .sym σ τ, hp_ty⟩
  | left z τ₁ ih =>
    rcases hm with ⟨u₀, τ₁', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.left τ₁ hev₀, .left hp₀ hsz⟩
  | right z τ₀ ih =>
    rcases hm with ⟨u₀, τ₀', hv₀, rfl, hsz, rfl, hm₀⟩
    obtain ⟨hev₀, hp₀⟩ := ih hp hm₀
    exact ⟨.right τ₀ hev₀, .right hp₀ hsz⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨hev₀, hp₀⟩ := ih₀ hp.1 hm₀
    obtain ⟨hev₁, hp₁⟩ := ih₁ hp.2 hm₁
    exact ⟨.pair hev₀ hev₁, .pair hp₀ hp₁⟩
  | _ => simp [Val.isPlainVal] at hp

private theorem evalVal_eq_of_ownValLoanFrac_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : DataEnv}
    {S_sym : SymCtx} {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hu : DataVal}
    (hp : v.isPlainVal = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hu S_sym ⊢ ⌜EvalValData Ω ρ v (some hu)⌝ := by
  iintro Hv
  icases OwnValLoanFrac.valMatchesLLBC $$ Hv with %hm
  ipureintro
  exact (valMatchesLLBC_of_isPlainVal (Ω := Ω) hp hm).1

theorem ownShrPayload_plain_cells {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {v : Val} {τ : Ty}
    {v_llbc : LLBC.Val} {hu : DataVal} (hp : v.hasPlainTy τ = Bool.true) :
    OwnShrPayload (GF := GF) γt L S ρ q a fb fl v v_llbc hu S_sym ⊢
      ⌜ShrPlainValTy τ v_llbc hu ∧ fb = FracMap.empty ∧ fl = FracMap.empty⌝ ∗
        shrValCellsN γt q.val a v_llbc := by
  induction v generalizing q τ a fb fl v_llbc hu with
  | lit l =>
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨rfl, rfl, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; refine ⟨?_, hfb, hfl⟩
    cases l <;> cases τ <;> simp [Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | rawPtr bi off τ₀ =>
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨rfl, rfl, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; refine ⟨?_, hfb, hfl⟩
    cases τ <;> simp [Val.hasPlainTy] at hp
    exact .rawPtr bi off _
  | sym _ τ₀ =>
    simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp
    dsimp only [OwnShrPayload]
    iintro ⟨%⟨_, hpt, _, hfb, hfl⟩, Hc⟩
    iframe Hc; ipureintro; exact ⟨hpt, hfb, hfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true] at hp <;> try contradiction
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, H₀, H₁⟩
    icases ih₀ hp.1 $$ H₀ with ⟨%⟨p₀, rfl, rfl⟩, Hc₀⟩
    icases ih₁ hp.2 $$ H₁ with ⟨%⟨p₁, rfl, rfl⟩, Hc₁⟩
    dsimp only [shrValCellsN]
    rw [show NFrac.step .fst q.val = (q.step .fst).val from rfl,
        show NFrac.step .snd q.val = (q.step .snd).val from rfl]
    iframe Hc₀ Hc₁
    ipureintro; exact ⟨.pair p₀ p₁, by simp, by simp⟩
  | left _ τ₁' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₀⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₀ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .left q.val = (q.step .left).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.left p₀ hsz, hfb, hfl⟩
  | right _ τ₀' ih =>
    cases τ <;> simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp <;> try contradiction
    rcases hp with ⟨rfl, hp₁⟩
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀_llbc, %h₀, %⟨rfl, hsz, rfl⟩, Htag, H, Hpad⟩
    icases ih hp₁ $$ H with ⟨%⟨p₀, hfb, hfl⟩, Hc⟩
    dsimp only [shrValCellsN]
    rw [show q.val.here = Qnn.ofQp q.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
        show NFrac.step .right q.val = (q.step .right).val from rfl]
    iframe Htag Hc Hpad
    ipureintro; exact ⟨.right p₀ hsz, hfb, hfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    cases τ <;> simp [Val.hasPlainTy] at hp

private theorem evalHoleITree_insideAbs_false {Eff : LeanDev.ITree.Effect} {h : Hole}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (he : evalHoleITree h = some k) : h.insideAbs = Bool.false := by
  induction h generalizing k with
  | id _ => rfl
  | abs _ _ => cases he
  | step h δ ih =>
    cases δ <;> dsimp [evalHoleITree, Option.map] at he <;>
      cases h1 : evalHoleITree h <;> rw [h1] at he
    all_goals first | exact ih h1 | cases he

private theorem list_mem_of_findSome? {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some _ => rw [hx] at h; injection h with hEq; subst hEq; exact ⟨x, .head _, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem val_containsSym_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hc : w.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    cases hf
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    simpa [Val.containsSym] using ih hf hc
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases hℓ : (ℓ' == ℓ) = Bool.true
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact hc
    · have hℓf : (ℓ' == ℓ) = Bool.false := Bool.eq_false_iff.mpr hℓ
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte] at hf
      simpa [Val.containsSym] using ih hf hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h0 : v₀.findSharedLoan? ℓ with
    | some w₀ =>
      rw [h0] at hf; change some w₀ = some w at hf; injection hf with hEq; subst hEq
      simp only [Val.containsSym, Bool.or_eq_true]; exact Or.inl (ih₀ h0 hc)
    | none =>
      rw [h0] at hf; change v₁.findSharedLoan? ℓ = some w at hf
      simp only [Val.containsSym, Bool.or_eq_true]; exact Or.inr (ih₁ hf hc)

private theorem state_containsSym_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val} {σ : SymId}
    (hf : Ω.findSharedLoanVal? ℓ = some w) (hc : w.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  unfold State.findSharedLoanVal? at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w' =>
    rw [henv] at hf; change some w' = some w at hf; injection hf with hEq; subst hEq
    obtain ⟨⟨id, z⟩, hmem, hz⟩ := list_mem_of_findSome? henv
    have hid : Ω id = some z :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem
    exact Or.inl ⟨id, z, hid, val_containsSym_of_findSharedLoan? hz hc⟩
  | none =>
    rw [henv] at hf
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at hf
    obtain ⟨A, hA, hvals⟩ := list_mem_of_findSome? hf
    obtain ⟨z, hz_mem, hz⟩ := list_mem_of_findSome? hvals
    exact Or.inr ⟨A, hA, by simp [RegionAbs.containsSym, RegionAbs.containsValsSym]; exact .inl ⟨z, hz_mem, val_containsSym_of_findSharedLoan? hz hc⟩⟩

private theorem state_containsSym_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id id => exact Or.inl ⟨id, u, hlook, hc⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        by simp [RegionAbs.containsSym, RegionAbs.containsValsSym]; exact .inl ⟨u, List.mem_of_getElem? hlook, hc⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ heq; injection hlook with hu; subst hu
      exact ih heq (by simp [Val.containsSym, hc])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ heq; injection hlook with hu; subst hu
      exact ih heq (by simp [Val.containsSym, hc])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ heq; injection hlook with hu; subst hu
      exact ih heq (by simpa [Val.containsSym] using hc)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ heq; injection hlook with hu; subst hu
      exact ih heq (by simpa [Val.containsSym] using hc)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ heq; injection hlook with hu; subst hu
      exact ih heq (by simpa [Val.containsSym] using hc)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ heq; injection hlook with hu; subst hu
      exact ih heq (by simpa [Val.containsSym] using hc)

private theorem evalVal_congr_toSymbolic {Ω_l Ω_r : State} {ρ ρ' : DataEnv}
    {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    (hp : v.isPlainVal = Bool.true)
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ'))
    (hρ_new : ρ'.lookup? (.sym σ) = some hv)
    (hev_v : EvalValData Ω_l ρ v (some hv))
    (hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false) :
    ∀ {z : Val} {hv? : Option DataVal}, z.containsSym σ = Bool.false → EvalValData Ω_l ρ z hv? →
      EvalValData Ω_r ρ' z hv? ∧
        (∀ vh' z', z.lookup vh' = some v → z.update vh' (.sym σ τ) = some z' → EvalValData Ω_r ρ' z' hv?) := by
  have hev_sym : EvalValData Ω_r ρ' (.sym σ τ) (some hv) := by rw [← hρ_new]; exact .sym σ τ
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨.lit l, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      have hdet := EvalValData.det (EvalValData.lit l (Ω := Ω_l) (ρ := ρ)) hev_v
      cases hdet; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | rawPtr bi off τ₀ =>
    refine ⟨.rawPtr bi off τ₀, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      have hdet := EvalValData.det (EvalValData.rawPtr bi off τ₀ (Ω := Ω_l) (ρ := ρ)) hev_v
      cases hdet; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | sym σ' τ' =>
    have hne : σ' ≠ σ := fun he => by subst he; simp [Val.containsSym] at hns
    refine ⟨by rw [← hρ_old σ' hne]; exact .sym σ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu
      have hdet := EvalValData.det (EvalValData.sym σ' τ' (Ω := Ω_l) (ρ := ρ)) hev_v
      rw [hdet]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | symB σ' τ' =>
    have hne : σ' ≠ σ := fun he => by subst he; simp [Val.containsSym] at hns
    refine ⟨by rw [← hρ_old σ' hne]; exact .symB σ' τ', fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | bot τ' | loanMut _ τ' | ignored τ' =>
    refine ⟨by constructor, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @pair z₀ z₁ _ _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    obtain ⟨ih0a, ih0b⟩ := ih₀ hns.1; obtain ⟨ih1a, ih1b⟩ := ih₁ hns.2
    refine ⟨.pair ih0a ih1a, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu
      have hdet := EvalValData.det (.pair ‹_› ‹_›) hev_v
      rw [hdet]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩; exact .pair (ih0b vh'' z₀' hl hup) ih1a
      · rcases hu with ⟨z₁', hup, rfl⟩; exact .pair ih0a (ih1b vh'' z₁' hl hup)
  | left τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.left τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.left τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .left τ' (ihb vh'' z₀' hl hup)
  | right τ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.right τ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; cases hu; rw [EvalValData.det (.right τ' h) hev_v]; exact hev_sym
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .right τ' (ihb vh'' z₀' hl hup)
  | borrowMut ℓ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.borrowMut ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .borrowMut ℓ' (ihb vh'' z₀' hl hup)
  | loanShr ℓ' h ih =>
    obtain ⟨iha, ihb⟩ := ih hns
    refine ⟨.loanShr ℓ' iha, fun vh' z' hl hu => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, vh'', rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      rcases hu with ⟨z₀', hup, rfl⟩; exact .loanShr ℓ' (ihb vh'' z₀' hl hup)
  | @borrowShr ℓ' τ' w_s hv_w hfw hew ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalValData Ω_r ρ' (.borrowShr ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowShr τ' hfw' iha
      · exact .borrowShr τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | @borrowRes ℓ' τ' w_s hv_w hfw hew ih =>
    obtain ⟨iha, ihb⟩ := ih (hno_sym_find ℓ' w_s hfw)
    have hev' : EvalValData Ω_r ρ' (.borrowRes ℓ' τ') hv_w := by
      rcases hstep ℓ' w_s hfw with hfw' | ⟨vh'', w_s', hl', hu', hfw'⟩
      · exact .borrowRes τ' hfw' iha
      · exact .borrowRes τ' hfw' (ihb vh'' w_s' hl' hu')
    refine ⟨hev', fun vh' _ hl _ => ?_⟩
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; simp [Val.isPlainVal] at hp
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem stripLoans_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.stripLoans = v := by
  cases v <;> simp [Val.isPlainVal] at h <;> rfl

private theorem agree_of_step_toSymbolic {qTargets : FracMap} {Ω_l Ω_r : State}
    {ρ : DataEnv} {S : ShrCtx} {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    (hfresh : Ω_l.FreshSym σ) (hp : v.isPlainVal = Bool.true) (hev_v : EvalValData Ω_l ρ v (some hv))
    (hstep : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s →
      Ω_r.findSharedLoanVal? ℓ' = some w_s ∨
        ∃ vh' w_s', w_s.lookup vh' = some v ∧ w_s.update vh' (.sym σ τ) = some w_s' ∧
          Ω_r.findSharedLoanVal? ℓ' = some w_s')
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ShrCtxLocalEvalAgree qTargets Ω_r (ρ.set (.sym σ) hv) S := by
  let ρ' := ρ.set (.sym σ) hv
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.lookup? (.sym σ') = ρ.lookup? (.sym σ') := fun σ' hne => by
    simp [ρ', DataEnv.lookup?_set, hne]
  have hρ_new : ρ'.lookup? (.sym σ) = some hv := by simp [ρ', DataEnv.lookup?_set]
  have hno_sym_find : ∀ ℓ' w_s, Ω_l.findSharedLoanVal? ℓ' = some w_s → w_s.containsSym σ = Bool.false :=
    fun ℓ' w_s hfw => Bool.eq_false_iff.mpr fun hc =>
      hfresh (state_containsSym_of_findSharedLoanVal? hfw hc)
  intro ℓ u_pl hv_s hq hS
  obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hS
  obtain ⟨heva, hevb⟩ := evalVal_congr_toSymbolic hp hstep hρ_old hρ_new hev_v hno_sym_find
    (hno_sym_find ℓ w_s hfw) hew
  rcases hstep ℓ w_s hfw with hfw' | ⟨vh', w_s', hl', hu', hfw'⟩
  · exact ⟨w_s, hfw', heva⟩
  · exact ⟨w_s', hfw', hevb vh' w_s' hl' hu'⟩

private theorem holeOrValITree_eq_ret_of_isPlain {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ : SemEnv Eff} {h : Hole} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal} {hv : DataVal}
    (hlook : Ω.lookup h = some v) (hp : v.isPlainVal = Bool.true)
    (he : HoleOrValITree Ω h v f_v) (hev : EvalValData Ω ρ.vars v (some hv))
    (hprev : (∀ σ₀ τ₀, v ≠ .sym σ₀ τ₀) → h.insideAbs = Bool.false → evalHolePrevData? ρ.vars h = some hv) :
    f_v ρ = LeanDev.ITree.ITree.ret hv := by
  cases he with
  | noneHole _ htr_v =>
    exact TranslateValITree_eq_ret_of_evalValData htr_v hev
  | someHole hsome =>
    refine holeToITreeState_eq_ret hsome ?_
    dsimp only [readHoleStateData?]
    rw [hlook, Option.map_some, stripLoans_of_isPlainVal hp]
    cases v with
    | sym σ₀ τ₀ => exact (EvalValData.det hev (.sym σ₀ τ₀)).symm
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
      simp [Val.isPlainVal] at hp
    | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ =>
      have hna : h.insideAbs = Bool.false := by
        dsimp only [holeToITreeState] at hsome
        rw [hlook, Option.map_some, stripLoans_of_isPlainVal hp] at hsome
        exact evalHoleITree_insideAbs_false hsome
      exact hprev (fun _ _ hc => by cases hc) hna

private theorem containsLoanShr_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanShr]

private theorem containsBorrowShrRes_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]

private theorem valMatchesLLBCShr_to_sym {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ' : DataEnv}
    {S_sym : SymCtx} {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal} {u_llbc : LLBC.Val} {hu : DataVal}
    (hp : v.isPlainVal = Bool.true) (hty : v.ty = τ)
    (hρ_new : ρ'.lookup? (.sym σ) = some hv) (hev : EvalValData Ω ρ' v (some hv))
    (hm : ValMatchesLLBCShr L S ρ' v u_llbc hu S_sym) :
    ValMatchesLLBCShr L S ρ' (.sym σ τ) u_llbc hu S_sym := by
  obtain ⟨hev_u, hp_ty⟩ := valMatchesLLBCShr_of_isPlainVal (Ω := Ω) hp hm
  have hdet : hu = hv := Option.some.inj (EvalValData.det hev_u hev)
  subst hdet; subst hty
  exact ⟨hρ_new, hp_ty, hp_ty.sizeof_eq⟩

private theorem containsLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoan]

private theorem containsLoanMut_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

private theorem valHasNoLoanShr_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, valHasNoLoanShr]

private theorem ownStateFrame_toSymbolic_nonAbs {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {hv : DataVal}
    (hwf : ReorgWF Ω_l ρ) (hwf' : ReorgWF Ω_r (ρ.setVar (.sym σ) hv))
    (hna : h.insideAbs = Bool.false) (hlook : Ω_l.lookup h = some v) (hp : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hty : v.ty = τ) (hev_hu : EvalValData Ω_l ρ.vars v (some hv)) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r (ρ.setVar (.sym σ) hv) S_sym_ext ∗
      ⌜∃ id hv_root, h.root = .id id ∧ ρ.vars.lookup? (identKey id) = some hv_root ∧
        dataValLookup? hv_root (holeToValHole h) = some hv⌝ := by
  let ρ' := ρ.setVar (.sym σ) hv
  obtain ⟨id, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_nbot : v.isBot = Bool.false := by cases v <;> simp [Val.isPlainVal] at hp <;> rfl
  have hnbot_r : v_r.isBot = Bool.false := by
    cases v_r with
    | bot _ =>
      rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
      · rw [h0] at hvl; cases hvl; exact hv_nbot
      · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  have hstep := state_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr hwf'.uniqueLoanShr hna hlook hupd
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
  have hrstep := state_nonAbs_rev_step hwf.uniqueLoanShr hwf'.uniqueLoanShr hna hlook hupd
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
  have hρ_old : ∀ σ', σ' ≠ σ → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hne => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hev_ρ' : EvalValData Ω_l ρ'.vars v (some hv) := hev_hu.congr_sym
    (fun σ' hcs hf => hf (state_containsSym_of_lookup hlook hcs))
    (fun σ' hnf => (hρ_old σ' (fun he => hnf (he ▸ hfresh))).symm)
  have hcompat := FindSharedLoanCompat.of_bi_steps (ρ := ρ'.vars)
    (containsLoanShr_false_of_isPlainVal hp) (fun _ => rfl)
    (valMatchesLLBCShr_to_sym hp hty (by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]) hev_ρ') hstep hrstep
  iintro Hfr
  ihave Hfr' : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ' S_sym_ext $$ [Hfr]
  · unfold OwnStateFrameAt
    icases Hfr with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
    icases OwnStateWith.extract_pure $$ Hst with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hst⟩
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    iapply (OwnStateWith.congr_env
      (fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh)))
      (fun id' _ _ _ => by simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set])
      (fun _ _ => rfl))
    iexact Hst
  have hex_pure : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ' S_sym_ext ⊢
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_l ρ' S_sym_ext ∗
      ⌜∃ id hv_root, h.root = .id id ∧ ρ.vars.lookup? (identKey id) = some hv_root ∧
        dataValLookup? hv_root (holeToValHole h) = some hv⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, _, Hst⟩
    icases (OwnStateWith.focus_id hget) $$ Hst with ⟨Hid, _⟩
    icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, %⟨_, _, hρ_r⟩, _, Hvf⟩
    icases OwnValLoanFrac.valMatchesLLBC $$ Hvf with %hm_r
    ipureintro
    have hhu_hl : ∃ hu', dataValLookup? hv_r (holeToValHole h) = some hu' ∧ hu' = hv := by
      cases hins : (holeToValHole h).insideSharedValue with
      | false =>
        obtain ⟨u_sub, hu, _, hhl, hm_u⟩ := hm_r.lookup hvl hins
        obtain ⟨hev_u, _⟩ := valMatchesLLBC_of_isPlainVal (Ω := Ω_l) hp hm_u
        exact ⟨hu, hhl, Option.some.inj (EvalValData.det hev_u hev_ρ')⟩
      | true =>
        obtain ⟨u_sub, hu, _, hhl, hm_u⟩ := hm_r.lookup_shr hvl hins
        obtain ⟨hev_u, _⟩ := valMatchesLLBCShr_of_isPlainVal (Ω := Ω_l) hp hm_u
        exact ⟨hu, hhl, Option.some.inj (EvalValData.det hev_u hev_ρ')⟩
    rcases hhu_hl with ⟨hu, hhl, rfl⟩
    have hρid := hρ_r hnbot_r
    simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym, ↓reduceIte] at hρid
    exact ⟨id, hv_r, hroot, hρid, hhl⟩
  icases hex_pure $$ Hfr' with ⟨Hfr', %hex⟩
  have hsb_v_nil : valAllSymBs v = [] :=
    valAllSymBs_eq_nil_of_hasNoBorrows (by
      have hnb : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoBorrows = Bool.true := fun w hw => by
        induction w <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]
      exact hnb v hp)
  imod (stateRel_nonAbs_val_congr_sound (ρ := ρ') hna hlook hupd hwf'
    (valHasNoLoanShr_of_isPlainVal hp) rfl hv_nbot.symm
    (fun ℓ => (containsBorrowShrRes_false_of_isPlainVal hp ℓ).symm)
    (fun ℓ => (containsLoan_false_of_isPlainVal hp ℓ).symm)
    (fun ℓ => (containsLoanMut_false_of_isPlainVal hp ℓ).symm)
    (fun _ => rfl) (by rw [hsb_v_nil]; rfl) hcompat
    (fun hagree' => agree_of_step_toSymbolic hfresh hp hev_hu hstep
      (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh))))
    (fun {L S S_sym fb fl u_llbc hu} => by
      iintro Hv
      icases (evalVal_eq_of_ownValLoanFrac_plain (Ω := Ω_l) hp) $$ Hv with %hev_u
      have hhu : hu = hv := Option.some.inj (EvalValData.det hev_u hev_ρ')
      subst hhu
      icases (OwnValLoanFrac.ownPlainValTy_of_hasPlainTy (hty ▸ hasPlainTy_of_isPlainVal hp)) $$ Hv with
        %⟨hp_ty, rfl, rfl⟩
      iapply (OwnValLoanFrac.of_sym (by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]) hp_ty))
    (fun {L S S_sym q a fb fl u_llbc hu} => by
      iintro Hs
      icases OwnShrPayload.valMatchesLLBC $$ Hs with %hm_u
      have hev_u := (valMatchesLLBCShr_of_isPlainVal (Ω := Ω_l) hp hm_u).1
      have hhu : hu = hv := Option.some.inj (EvalValData.det hev_u hev_ρ')
      subst hhu
      icases (ownShrPayload_plain_cells (hty ▸ hasPlainTy_of_isPlainVal hp)) $$ Hs with
        ⟨%⟨hp_ty, rfl, rfl⟩, Hc⟩
      dsimp only [OwnShrPayload]; iframe Hc
      ipureintro; exact ⟨by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set], hp_ty, hp_ty.sizeof_eq, rfl, rfl⟩)
    (fun σ₀ ⟨B, hB, τ₀, R, hp₀⟩ _ => by
      have hne : σ₀ ≠ σ := fun he => by subst he; exact hfresh (state_containsSym_of_projBorrows hB hp₀)
      simp [Val.containsSym, hne])) $$ Hfr'
    with ⟨_, Hfr_out⟩
  imodintro; iframe Hfr_out; ipureintro; exact hex

theorem val_ty_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hty : w.ty = u.ty) :
    v_r'.ty = v_r.ty := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.ty, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hty
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.ty, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.ty, ih₁ hvl hup]

private theorem val_update_props_same_ty {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r') (hty : w.ty = u.ty)
    (hlm : activeLoanMutTys w = activeLoanMutTys u)
    (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ)
    (hls : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
    (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; exact ih (v_r' := z') hvl hup
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih hvl hup
      have htz := val_ty_update hvl hup hty
      refine ⟨h1, by simp [activeBorrowMutTys, htz], h3, h4⟩
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih hvl hup
      refine ⟨h1, h2, h3, fun ℓ' => by simp [Val.containsLoanShr, h4 ℓ']⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact ⟨hlm, hbm, hbr, hls⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih₀ hvl hup
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          fun ℓ => by simp [Val.containsBorrowShrRes, h3 ℓ], fun ℓ => by simp [Val.containsLoanShr, h4 ℓ]⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih₁ hvl hup
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          fun ℓ => by simp [Val.containsBorrowShrRes, h3 ℓ], fun ℓ => by simp [Val.containsLoanShr, h4 ℓ]⟩

private theorem plainVal_no_refs {v : Val} (h : v.isPlainVal = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes]

theorem stateRel_toSymbolic_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.sym σ) hv)) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  obtain ⟨hv, hev_hu, hty_hv⟩ := evalValData_of_isPlainVal hplain fun σ₀ τ₀ hc =>
    hwf.symWT σ₀ τ₀ (stateContainsSymWithTy_of_lookup hlook hc)
  rw [hty] at hty_hv
  let ρ' := ρ.setVar (.sym σ) hv
  have hwf' := hwf.preserves_toSymbolic hlook hplain hfresh hupd he hsize hty huniq hty_hv
  iintro Hst Hwp
  cases hia : h.insideAbs with
  | false =>
    ihave Hout := (ownStateFrame_toSymbolic_nonAbs hwf hwf' hia hlook hplain hfresh hupd hty hev_hu) $$ Hst
    imod Hout with ⟨Hst', %hex⟩
    rcases hex with ⟨id, hv_root, hroot, hρ_id, hhl⟩
    have hfv : f_v ρ = LeanDev.ITree.ITree.ret hv :=
      holeOrValITree_eq_ret_of_isPlain hlook hplain he hev_hu
        (fun _ _ => evalHolePrevData?_of_dataValLookup? hia hroot hρ_id hhl)
    irevert Hwp
    rw [hfv, LeanDev.ITree.bind_ret]
    iintro Hwp
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rw [← hAid] at hfind hwf' hupd ⊢
    obtain ⟨hpl_lm, hpl_bm, hpl_br⟩ := plainVal_no_refs hplain
    obtain ⟨hlm, hbm, hbr, hls⟩ := val_update_props_same_ty hvl hvu hty.symm
      (by simp [activeLoanMutTys, hpl_lm]) (by simp [activeBorrowMutTys, hpl_bm])
      (fun ℓ => by simp [Val.containsBorrowShrRes, hpl_br ℓ])
      (fun ℓ => by simp [Val.containsLoanShr, containsLoanShr_false_of_isPlainVal hplain ℓ])
    have hstep := state_abs_findSharedLoanVal?_of_update_no_loanShr hwf.wf.allUniqueAbs
      hwf.uniqueLoanShr hwf'.uniqueLoanShr hfind hidx hvl hvu
      (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
    have hrstep := state_abs_rev_step hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hfind hidx hvl hvu (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
    have hfv : f_v ρ = LeanDev.ITree.ITree.ret hv :=
      holeOrValITree_eq_ret_of_isPlain hlook hplain he hev_hu
        (fun _ hna => False.elim (by rw [hia] at hna; cases hna))
    irevert Hwp
    rw [hfv, LeanDev.ITree.bind_ret]
    iintro Hwp
    have hρ_old : ∀ σ', σ' ≠ σ → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hne => by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne]
    have hev_ρ' : EvalValData Ω_l ρ'.vars v (some hv) := hev_hu.congr_sym
      (fun σ' hcs hf => hf (state_containsSym_of_lookup hlook hcs))
      (fun σ' hnf => (hρ_old σ' (fun he => hnf (he ▸ hfresh))).symm)
    ihave Hst_ρ' : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ' S_sym_ext $$ [Hst]
    · unfold OwnStateFrameAt
      icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
      icases OwnStateWith.extract_pure $$ Hst with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hst⟩
      iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hpin
      iapply (OwnStateWith.congr_env
        (fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh)))
        (fun id' _ _ _ => by simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set])
        (fun _ _ => rfl))
      iexact Hst
    have hsb_v_nil : valAllSymBs v = [] :=
      valAllSymBs_eq_nil_of_hasNoBorrows (by
        have hnb : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoBorrows = Bool.true := fun w hw => by
          induction w <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]
        exact hnb v hplain)
    icases (stateRel_updateAbsVals_agree_sound hfind (hwf.noNestedRef.2 _ (List.mem_of_find?_eq_some hfind)) hwf'
      (list_set_flatMap_eq _ hidx hlm) (list_set_flatMap_eq _ hidx hbm)
      (fun ℓ => list_set_any_eq _ hidx (hbr ℓ)) (fun ℓ => list_set_any_eq _ hidx (hls ℓ))
      (FindSharedLoanCompat.of_bi_steps (containsLoanShr_false_of_isPlainVal hplain) (fun _ => rfl)
        (valMatchesLLBCShr_to_sym hplain hty (by simp [SemEnv.setVar, DataEnv.lookup?_set]) hev_ρ') hstep hrstep)
      (fun hagree' => agree_of_step_toSymbolic hfresh hplain hev_hu hstep
        (hagree'.congr_env fun σ' hnf => hρ_old σ' (fun he => hnf (he ▸ hfresh))))
      (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
        (ShrSkelLe.of_noLoanShr (by simp [valHasNoLoanShr]))))
      (list_set_flatMap_perm valAllSymBs hidx (valAllSymBs_perm_of_update hvl hvu (by rw [hsb_v_nil]; rfl)))
      (fun σ₀ ⟨B, hB, τ₀, R, hp₀⟩ hnv hc => by
        rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
        · have hne : σ₀ ≠ σ := fun he => by subst he; exact hfresh (state_containsSym_of_projBorrows hB hp₀)
          simp [Val.containsSym, hne] at hwc
        · exact hnv hΩc)) $$ Hst_ρ' with ⟨_, Hst'⟩
    imodintro; iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    · iframe Hst' Hwp

private theorem evalHoleITree_isSome_of_insideAbs_false {Eff : LeanDev.ITree.Effect}
    {h : Hole} (hna : h.insideAbs = Bool.false) :
    ∃ (k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal),
      evalHoleITree h = some k := by
  induction h with
  | id x => exact ⟨_, rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    obtain ⟨k, hk⟩ := ih hna
    cases δ <;> simp [evalHoleITree, hk]

private theorem holeToITreeState_isSome_move {Eff : LeanDev.ITree.Effect}
    {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hno : v.hasOuterLoan = Bool.false) (hnb : v.isBot = Bool.false) :
    ∃ (k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal),
      holeToITreeState Ω h = some k := by
  have hst : v.stripLoans = v := by
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨k0, hk0⟩ := evalHoleITree_isSome_of_insideAbs_false (Eff := Eff) hna
  dsimp only [holeToITreeState]; rw [hlook, Option.map_some, hst]
  cases v <;> simp [Val.hasOuterLoan, Val.isBot] at hno hnb <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, hk0⟩ | (cases ‹Val› <;> first | exact ⟨_, rfl⟩ | exact ⟨_, hk0⟩)

private theorem toLLBCValHole_insideSharedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  suffices hh : ∀ h' : Hole, h'.insideBorrowedValue = Bool.false →
      (toLLBCValHole (holeToValHole h')).insideSharedValue = Bool.false from hh h hnb
  intro h' hnb'
  induction h' with
  | id _ | abs _ _ => rfl
  | step h'' δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb'
    have ih' := ih hnb'.2
    cases δ <;> simp [ValStep.isBorrowed] at hnb' <;>
      simpa [holeToValHole, toLLBCValHole, LLBC.ValHole.insideSharedValue, toLLBCValStep, LLBC.ValStep.isShared] using ih'

private theorem llbcThread_move_to_anon_bupd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBC.Iris.LLBCThread γt ∗ ∃ u_anon, (loc ↦llbc[γt] v_loc') ∗ (u_anon ↦anon[γt] u) := by
  unfold LLBC.Iris.LLBCThread LLBC.Iris.pointsToAnon
  unfold LLBC.Iris.pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hloc_pt
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_u : u.isLLBC = Bool.true := LLBC.Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := LLBC.Val.update_isLLBC hisLLBC_loc rfl hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    LLBC.Val.update_sizeof_eq hlook hupd (by simp [LLBC.Val.sizeof, hsz])
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv with ⟨%a?, _, Hu, Hclose_v⟩
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (LLBC.Iris.RtLoc.anon u_anon) ≠ loc := fun heq => by
    change Ω.get? loc = some v_loc at hget
    rw [← heq] at hget
    change Ω (.anon u_anon) = some v_loc at hget
    rw [hfresh] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [LLBC.Iris.RtStateLLBC.set_ne _ _ hne, hfresh]
  imod (ghost_map_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (ghost_map_insert (.anon u_anon) u hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  cases a? with
  | none =>
    dsimp only [LLBC.Iris.ownValCellsOpt]
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u)
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_u
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
        isplitl [Hu]
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
          isplit; · ipureintro; trivial
          · iexact Hu
        · iapply Hclose_s $$ %v_loc'
          rw [hsz_loc']; iframe Hsz
          iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
          · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; ipureintro; trivial
    · iexists u_anon; iframe Hloc_pt' Hanon_pt
  | some a =>
    dsimp only [LLBC.Iris.ownValCellsOpt]
    icases LLBC.Iris.valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, #Hvc, Hsl⟩, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hvc with %hlen_u
    have hlen_sz : vs.length = τ_llbc.sizeof := hlen_u.trans hsz
    isplitr [Hloc_pt' Hanon_pt]
    · iexists ((Ω.set loc v_loc').set (.anon u_anon) u)
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_u
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh').mpr
        isplitl [Hno]
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
          isplit; · ipureintro; trivial
          · iexact Hno
        · iapply Hclose_s $$ %v_loc'
          rw [hsz_loc']; iframe Hsz
          iapply Hclose_v $$ %(.bot τ_llbc) %v_loc' []
          · ipureintro; exact ⟨by simp [LLBC.Val.sizeof, hsz], hupd⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexists vs; iframe Hsl; ipureintro; exact hlen_sz
    · iexists u_anon; iframe Hloc_pt' Hanon_pt

private theorem llbcThread_move_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ u_anon, (loc ↦llbc[γt] v_loc') ∗ (u_anon ↦anon[γt] u)) :=
  LLBC.Iris.LUpd_bupd (llbcThread_move_to_anon_bupd hlook hloan hupd hsz hnotShr)

private theorem insideBorrowedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideBorrowedValue = (δ.isBorrowed || vh.insideBorrowedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideBorrowedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideBorrowedValue, ih]
    cases δ.isBorrowed <;> cases δ'.isBorrowed <;> simp

private theorem holeToValHole_insideBorrowedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideBorrowedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    simp [holeToValHole, ValHole.insideBorrowedValue, hnb.1, ih hnb.2]

private theorem containsLoanShr_of_val_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | loanShr ℓ₀ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      simp [Val.containsLoanShr, ih hlook]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hlook]
      · simp [Val.containsLoanShr, ih₁ hlook]

private theorem val_move_findSharedLoan? {v_r v_r' u : Val} {vh : ValHole} {τ : Ty} {ℓ' : Loan} {w : Val}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh (.bot τ) = some v_r')
    (hnb : vh.insideBorrowedValue = Bool.false) (hc : v_r.countLoanShr ℓ' ≤ 1) :
    v_r.findSharedLoan? ℓ' = some w ↔ v_r'.findSharedLoan? ℓ' = some w ∨ u.findSharedLoan? ℓ' = some w := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | borrowMut _ z _ | loanShr _ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [insideBorrowedValue_prepend] at hnb
      cases δ₀ <;> simp [ValStep.isBorrowed, Val.lookup] at hnb hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideBorrowedValue_prepend] at hnb
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      exact ih (v_r' := z') hvl hup (by simpa [ValStep.isBorrowed] using hnb) hc
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideBorrowedValue_prepend] at hnb
      simp only [Val.countLoanShr] at hc
      have hnb' : vh'.insideBorrowedValue = Bool.false := by
        cases δ₀ <;> simp_all [ValStep.isBorrowed]
      have hz₀_none : z₀.countLoanShr ℓ' = 0 → z₀.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      have hz₁_none : z₁.countLoanShr ℓ' = 0 → z₁.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · have hf0 := hz₀_none h0
          have hc0 := containsLoanShr_false_of_findSharedLoan?_eq_none hf0
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc0; cases hc0
          have hc0' : z₀'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc0; cases hc0
            · simp [Val.containsLoanShr] at h'
          simp [Val.findSharedLoan?, hf0, findSharedLoan?_eq_none_of_contains_false hc0',
            findSharedLoan?_eq_none_of_contains_false hcu]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          simp [Val.findSharedLoan?, hz₁_none h1, ih₀ hvl hup hnb' (by omega)]
      · rcases hvu with ⟨z₁', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · simp [Val.findSharedLoan?, hz₀_none h0, ih₁ hvl hup hnb' (by omega)]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          have hf1 := hz₁_none h1
          have hc1 := containsLoanShr_false_of_findSharedLoan?_eq_none hf1
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc1; cases hc1
          have hc1' : z₁'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc1; cases hc1
            · simp [Val.containsLoanShr] at h'
          have hf0 : ∃ w₀, z₀.findSharedLoan? ℓ' = some w₀ := by
            cases hf0' : z₀.findSharedLoan? ℓ' with
            | none => rw [Val.findSharedLoan?_eq_none_iff] at hf0'; exact False.elim (h0 hf0')
            | some w₀ => exact ⟨w₀, rfl⟩
          rcases hf0 with ⟨w₀, hw₀⟩
          simp [Val.findSharedLoan?, hw₀, findSharedLoan?_eq_none_of_contains_false hc1',
            findSharedLoan?_eq_none_of_contains_false hcu]

private theorem state_move_findSharedLoanVal? {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val}
    {vh : ValHole} {τ : Ty} {u : Unnamed}
    (hu : Ω_l.UniqueLoanShr) (hu' : ((Ω_l.set id_r v_r').set (.unnamed u) v).UniqueLoanShr)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh (.bot τ) = some v_r')
    (hnb : vh.insideBorrowedValue = Bool.false) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hne_u : id_r ≠ .unnamed u) :
    ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) v).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  intro ℓ'; apply Option.ext; intro w
  simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ'), State.findSharedLoanVal?_eq_some_iff (hu ℓ')]
  have hcnt : v_r.countLoanShr ℓ' ≤ 1 := (hu ℓ').1 id_r v_r hget
  have hv_iff := val_move_findSharedLoan? hvl hvu hnb hcnt (w := w)
  constructor
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · simp only [State.set_apply] at hg₀; split at hg₀
      · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inr hfz)⟩
      · split at hg₀
        · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inl hfz)⟩
        · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · by_cases hid₀ : id₀ = id_r
      · subst hid₀; rw [hget] at hg₀; cases hg₀
        rcases hv_iff.mp hfz with h1 | h2
        · refine .inl ⟨id₀, v_r', ?_, h1⟩
          rw [State.set_ne _ _ hne_u, State.set_self]
        · exact .inl ⟨.unnamed u, v, State.set_self _ _ _, h2⟩
      · refine .inl ⟨id₀, z₀, ?_, hfz⟩
        have hnu : id₀ ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
            rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfresh] at hg1; cases hg1
        rw [State.set_ne _ _ hnu, State.set_ne _ _ hid₀]; exact hg₀
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩

private theorem holeToValHole_insideSharedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    have hs : δ.isShared = Bool.false := by cases δ <;> simp [ValStep.isBorrowed, ValStep.isShared] at hnb ⊢
    simp [holeToValHole, ValHole.insideSharedValue, hs, ih hnb.2]

private theorem foldEnvFrac_move {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {u : Unnamed}
    (fracsEnv : Ident → FracMap) (f_u f_ctx : FracMap)
    (hget : Ω_l id_r = some v_r) (hf_id : fracsEnv id_r = FracMap.add f_u f_ctx)
    (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none) :
    foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) v).env
        (fun id' => if id' == .unnamed u then f_u else if id' == id_r then f_ctx else fracsEnv id') =
      foldEnvFrac Ω_l.env fracsEnv := by
  let fracs₁ : Ident → FracMap := fun id' => if id' == id_r then f_ctx else fracsEnv id'
  let fracs' : Ident → FracMap := fun id' => if id' == .unnamed u then f_u else fracs₁ id'
  change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) v)
    fracs' = _
  rw [foldEnvFrac_insert fracs' hfresh]
  simp only [fracs', beq_self_eq_true, ↓reduceIte]
  have hcon1 : foldEnvFrac (Ω_l.set id_r v_r').env fracs' = foldEnvFrac (Ω_l.set id_r v_r').env fracs₁ := by
    refine foldEnvFrac_congr fun id' _ hg' => ?_
    have hne : id' ≠ .unnamed u := by rintro rfl; have h' : (Ω_l.set id_r v_r') (.unnamed u) = some _ := hg'; rw [hfresh] at h'; cases h'
    simp [fracs', hne]
  rw [hcon1]; dsimp only [State.set]
  rw [foldEnvFrac_set_of_some fracsEnv f_ctx hget, ← FracMap.add_assoc, ← hf_id,
    ← foldEnvFrac_delete fracsEnv hget]

private theorem optPointsToLoc_move_to_anon {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    (loc? : Option LLBC.Iris.RtLoc) {v_loc v_loc' u : LLBC.Val}
    {vh : LLBC.ValHole} {τ_llbc : LLBC.Ty}
    (hlook : v_loc.lookup vh = some u) (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ_llbc) = some v_loc') (hsz : u.sizeof = τ_llbc.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} optPointsToLoc γt loc? v_loc -∗
      LLBC.Iris.LUpd γt E iprop(∃ u_anon? : Option LLBC.Unnamed,
        ⌜(loc? = none → u_anon? = none) ∧ (loc?.isSome = Bool.true → u_anon?.isSome = Bool.true)⌝ ∗
        optPointsToLoc γt loc? v_loc' ∗
        optPointsToLoc γt (u_anon?.map LLBC.Iris.RtLoc.anon) u) := by
  cases loc? with
  | none =>
    iintro _; iapply LLBC.Iris.LUpd_intro; iexists none
    isplitl []; · ipureintro; exact ⟨fun _ => rfl, fun h => by cases h⟩
    isplitl []; · simp only [optPointsToLoc]; iempintro
    · simp only [Option.map_none, optPointsToLoc]; iempintro
  | some loc =>
    iintro Hpt
    dsimp only [optPointsToLoc]
    ihave Hmv := (llbcThread_move_to_anon hlook hloan hupd hsz hnotShr) $$ Hpt
    imod Hmv with ⟨%u_anon, Hpt', Hanon⟩
    iapply LLBC.Iris.LUpd_intro
    iexists (some u_anon)
    isplitl []; · ipureintro; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]
    iframe Hpt' Hanon

private theorem val_containsBorrowShrRes_of_lookup_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true ∨ u.containsBorrowShrRes ℓ = Bool.true := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      have hc' : z.containsBorrowShrRes ℓ = Bool.true := by simpa [Val.containsBorrowShrRes] using hc
      exact (ih hvl hup hc').imp (fun h => by simpa [Val.containsBorrowShrRes] using h) (fun h => h)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact (ih₀ hvl hup hc0).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id
        · exact .inl (by simp [Val.containsBorrowShrRes, hc1])
      · rcases hvu with ⟨z₁', hup, rfl⟩
        rcases hc with hc0 | hc1
        · exact .inl (by simp [Val.containsBorrowShrRes, hc0])
        · exact (ih₁ hvl hup hc1).imp (fun h => by simp [Val.containsBorrowShrRes, h]) id

private theorem containsBorrowShrRes_of_val_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hlook]
      · simp [Val.containsBorrowShrRes, ih₁ hlook]

theorem val_containsBorrowShrRes_of_update_imp {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (huw : u.containsBorrowShrRes ℓ = Bool.true → w.containsBorrowShrRes ℓ = Bool.true)
    (hc : v_r.containsBorrowShrRes ℓ = Bool.true) :
    v_r'.containsBorrowShrRes ℓ = Bool.true :=
  (val_containsBorrowShrRes_of_lookup_update hvl hvu hc).elim id fun hu =>
    containsBorrowShrRes_of_val_lookup (Val.lookup_of_update hvu) (huw hu)

private theorem state_move_containsBorrowShrRes {Ω_l : State} {id_r : Ident} {v_r v_r' v w_u : Val}
    {vh : ValHole} {w_id : Val} {u : Unnamed} {ℓ : Loan}
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh w_id = some v_r')
    (hne_u : id_r ≠ .unnamed u) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hw_u : v.containsBorrowShrRes ℓ = Bool.true → w_u.containsBorrowShrRes ℓ = Bool.true)
    (hc : Ω_l.containsBorrowShrRes ℓ) :
    ((Ω_l.set id_r v_r').set (.unnamed u) w_u).containsBorrowShrRes ℓ := by
  rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
  · by_cases hid : id₀ = id_r
    · subst hid; rw [hget] at hg₀; cases hg₀
      rcases val_containsBorrowShrRes_of_lookup_update hvl hvu hcz with h1 | h2
      · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], h1⟩
      · exact .inl ⟨.unnamed u, w_u, State.set_self _ _ _, hw_u h2⟩
    · have hnu : id₀ ≠ .unnamed u := by
        rintro rfl
        have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
        rw [hfresh] at hg1; cases hg1
      exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
  · exact .inr ⟨B, hB, hcB⟩

abbrev holeHasLLBCAddr : Hole → Bool := Hole.hasLLBCAddr

private theorem holeHasLLBCAddr_insideAbs_false {h : Hole} (ha : holeHasLLBCAddr h = Bool.true) :
    h.insideAbs = Bool.false :=
  Hole.insideAbs_false_of_hasLLBCAddr ha

private theorem holeHasLLBCAddr_spec {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {h : Hole} {id : Ident} {v_r u : Val}
    (ha : holeHasLLBCAddr h = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc ∧
      llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h)) = Bool.true := by
  have hna := holeHasLLBCAddr_insideAbs_false ha
  suffices hh : ∀ h' : Hole, holeHasLLBCAddr h' = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc ∧
        llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h')) = Bool.true from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc =>
        refine ⟨loc, rfl, ?_⟩
        dsimp only [idRtLoc?] at hl
        cases hb : bMap x with
        | none => simp [hb] at hl
        | some bi => simp [hb] at hl; subst hl; rfl
    | unnamed _ => simp [Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl, rfl⟩
        | none =>
          have hno_p := valHasNoBorrowMutAndLoans_of_lookup (hno hl) hm
          simp only [holeToValHole, Val.lookup, hm] at hlw
          cases p <;> simp [valHasNoBorrowMutAndLoans] at hlw hno_p
      | _ =>
        obtain ⟨loc, hloc, hha⟩ := ih ha' hna' hr' p hm
        exact ⟨loc, hloc, hha⟩

private theorem OwnIdEntry.mk_some_loc {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {loc : LLBC.Iris.RtLoc}
    (hloc : idRtLoc? uMap bMap id = some loc)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  iintro Hpt Hvf
  iapply (OwnIdEntry_equiv id v).mpr
  iexists v_llbc, hv
  isplitl []
  · ipureintro
    refine ⟨?_, fun h => (by rw [hloc] at h; cases h), hρ⟩
    cases id with
    | var _ => rw [hloc]; rfl
    | unnamed _ => trivial
  isplitl [Hpt]
  · rw [hloc]
    iapply (show (loc ↦llbc[γt] v_llbc) ⊢ optPointsToLoc (GF := GF) γt (some loc) v_llbc by
      dsimp only [optPointsToLoc]; exact .rfl)
    iexact Hpt
  · iexact Hvf

private theorem holeToValHole_insideSharedValue_of_insideShared {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hns
    simp [holeToValHole, ValHole.insideSharedValue, hns.1, ih hns.2]

private theorem toLLBCValHole_insideSharedValue_of_insideShared {h : Hole}
    (hns : h.insideSharedValue = Bool.false) :
    (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  suffices hh : ∀ vh : ValHole, vh.insideSharedValue = Bool.false →
      (toLLBCValHole vh).insideSharedValue = Bool.false from
    hh (holeToValHole h) (holeToValHole_insideSharedValue_of_insideShared hns)
  intro vh h1
  induction vh with
  | here => rfl
  | step vh δ ih =>
    simp only [ValHole.insideSharedValue, Bool.or_eq_false_iff] at h1
    have hs : (toLLBCValStep δ).isShared = Bool.false := by
      cases δ <;> simp [ValStep.isShared, toLLBCValStep, LLBC.ValStep.isShared] at h1 ⊢
    simp [toLLBCValHole, LLBC.ValHole.insideSharedValue, hs, ih h1.2]

private theorem state_containsLoan_of_findSharedLoanVal?_sub {Ω : State} {ℓ_o : Loan} {v_o : Val} {ℓ : Loan}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ_o = some v_o)
    (hc : v_o.containsLoan ℓ = Bool.true) : Ω.containsLoan ℓ := by
  have hcl : ∀ {z : Val}, z.findSharedLoan? ℓ_o = some v_o → z.containsLoan ℓ = Bool.true := by
    intro z hz; induction z with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
      simp [Val.findSharedLoan?] at hz
    | left _ _ ih | right _ _ ih => simp only [Val.findSharedLoan?] at hz; exact ih hz
    | borrowMut _ _ ih => simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoan, ih hz]
    | pair z₀ z₁ ih₀ ih₁ =>
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
      cases h0 : z₀.findSharedLoan? ℓ_o with
      | some _ => rw [h0] at hz; cases hz; simp [Val.containsLoan, ih₀ h0]
      | none => rw [h0] at hz; simp [Val.containsLoan, ih₁ hz]
    | loanShr ℓ' z ih =>
      simp only [Val.findSharedLoan?] at hz
      by_cases h' : ℓ' = ℓ_o
      · subst h'; simp at hz; subst hz; simp [Val.containsLoan, hc]
      · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoan, ih hz]
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ_o)).mp hf with ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hzm, hz'⟩
  · exact .inl ⟨id', z', hg', hcl hz'⟩
  · exact .inr ⟨B, hB, by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨z', hzm, hcl hz'⟩⟩

private theorem valHasNoBorrowMutAndLoans_lookup_false :
    ∀ {vh : ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → valHasNoBorrowMutAndLoans u = Bool.false →
      valHasNoBorrowMutAndLoans v = Bool.false
  | .here, _, _, hl, hno => by cases hl; exact hno
  | .step vh δ, v, u, hl, hno => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        refine valHasNoBorrowMutAndLoans_lookup_false hm ?_
        all_goals try exact hno
        all_goals try rfl
        all_goals simp [valHasNoBorrowMutAndLoans, hno]

private theorem val_countLoanShr_eq_of_update_eq {ℓ' : Loan} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      w.countLoanShr ℓ' = u.countLoanShr ℓ' →
      v'.countLoanShr ℓ' = v.countLoanShr ℓ'
  | .here, _, _, _, _, hl, hu, h => by cases hl; cases hu; exact h
  | .step vh δ, v, u, w, v', hl, hu, h => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hu; cases p <;> try cases hl
        all_goals exact val_countLoanShr_eq_of_update_eq hm hu (by simp [Val.countLoanShr, h])

theorem shrTokBag_clear_single_congr_loanMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ') :
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      shrTokBag γt L' S (fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ') ls_pool := by
  let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
  have hL_congr : ∀ ℓ' ∈ ls_pool, (f_pool' ℓ').isSome = Bool.true → L ℓ' = L' ℓ' := fun ℓ' _ his => by
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [f_pool'] at his
    exact (hL ℓ' hne).symm
  cases hfp : f_pool ℓ with
  | none =>
    have hf_eq : f_pool' = f_pool := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool', hfp]
      · simp [f_pool', he]
    change shrTokBag γt L S f_pool ls_pool ⊢ shrTokBag γt L' S f_pool' ls_pool
    rw [hf_eq]
    exact shrTokBag_congr_loanMap fun ℓ' hmem his => hL_congr ℓ' hmem (by rw [hf_eq]; exact his)
  | some q =>
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    iintro Hpool
    icases (shrTokBag_extract_single γt L S hfp hmem hls).mp $$ Hpool with ⟨_, Hpool'⟩
    iapply (shrTokBag_congr_loanMap hL_congr) $$ Hpool'

private theorem OwnIdEntry.elim_borrowMut_or_loan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val}
    (hno : valHasNoBorrowMutAndLoans v = Bool.false) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ loc v_llbc hv,
        ⌜idRtLoc? uMap bMap id = some loc ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv)⌝ ∗
        (loc ↦llbc[γt] v_llbc) ∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨_, %hnone, %hρ⟩, Hpt, Hvf⟩
  cases hloc : idRtLoc? uMap bMap id with
  | none => exfalso; rw [hnone hloc] at hno; cases hno
  | some loc =>
    iexists loc, v_llbc, hv
    isplitl []; · ipureintro; exact ⟨rfl, hρ⟩
    isplitl [Hpt]
    · iapply (show optPointsToLoc (GF := GF) γt (some loc) v_llbc ⊢ (loc ↦llbc[γt] v_llbc) by
        dsimp only [optPointsToLoc]; exact .rfl)
      iexact Hpt
    · iexact Hvf

private theorem slotListSep_append {GF : BundledGFunctors}
    (slotSep : (Loan × Ty) → DataVal → IProp GF)
    {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal} (hlen : h₁.length = s₁.length) :
    slotListSep slotSep (s₁ ++ s₂) (h₁ ++ h₂) ⊣⊢
      slotListSep slotSep s₁ h₁ ∗ slotListSep slotSep s₂ h₂ := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => exact BI.emp_sep.symm | cons _ _ => cases hlen
  | cons p s₁ ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, slotListSep]
    exact (BI.sep_congr_right (ih hlen)).trans BI.sep_assoc.symm

private theorem lookupLoanDataVal_append_of_not_mem {t₁ t₂ : List ((Loan × DataTy) × DataVal)}
    {p : Loan × DataTy} (hnot : p.1 ∉ t₁.map (fun e => e.1.1)) :
    lookupLoanDataVal (t₁ ++ t₂) p = lookupLoanDataVal t₂ p := by
  induction t₁ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : hd.1 ≠ p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, lookupLoanDataVal, List.findSome?_cons, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hnot.2

private theorem lookupLoanDataVal_append_of_mem {t₁ t₂ : List ((Loan × DataTy) × DataVal)}
    {p : Loan × DataTy} (hmem : p ∈ t₁.map Prod.fst) :
    lookupLoanDataVal (t₁ ++ t₂) p = lookupLoanDataVal t₁ p := by
  induction t₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp [lookupLoanDataVal]
    · by_cases heq : hd.1 = p
      · simp [lookupLoanDataVal, heq]
      · simp only [List.cons_append, lookupLoanDataVal, List.findSome?_cons, beq_false_of_ne heq,
          Bool.false_eq_true, ↓reduceIte]; exact ih hmem

-- @@REGION sr-mut BEGIN
private theorem mv_containsLoanMut_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsLoanMut, ih₀ hlook]
      · simp [Val.containsLoanMut, ih₁ hlook]

private theorem OwnValLoanFrac.wp_holeToITreeState_eq_ret {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToITreeState Ω h = some k)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl v v_llbc hu S_sym ⊢
      ⌜k ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  iintro H
  iapply (OwnValFrac.wp_holeToITreeState_eq_ret hna hr hlook htr hρ hlk)
  unfold OwnValFrac; iexists fl; iexact H

private theorem valAllSymBs_split_of_update {v_r u w v_r' : Val} {vh : ValHole}
    (hl : v_r.lookup vh = some u) (hu : v_r.update vh w = some v_r')
    (hw : valAllSymBs w = []) :
    (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      all_goals rcases hu with ⟨z', hup, rfl⟩; simpa [valAllSymBs] using ih hl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hl; cases hu; simp [hw]
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try contradiction
      · rcases hu with ⟨z₀', hup, rfl⟩
        simp only [valAllSymBs, List.append_assoc]
        exact ((List.perm_append_comm).append_left _).trans (by
          rw [← List.append_assoc]; exact (ih₀ hl hup).append_right _)
      · rcases hu with ⟨z₁', hup, rfl⟩
        simpa [valAllSymBs, List.append_assoc] using (ih₁ hl hup).append_left _

private theorem stateValSymBs_move_perm {Ω_l : State} {id_r : Ident} {v_r v_r' w : Val} {u : Unnamed}
    (hget : Ω_l id_r = some v_r) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hp : (valAllSymBs v_r' ++ valAllSymBs w).Perm (valAllSymBs v_r)) :
    (stateValSymBs ((Ω_l.set id_r v_r').set (.unnamed u) w)).Perm (stateValSymBs Ω_l) := by
  have h1 : (stateEnvSymBs ((Ω_l.set id_r v_r').set (.unnamed u) w).env).Perm
      (valAllSymBs w ++ stateEnvSymBs (Ω_l.set id_r v_r').env) :=
    stateEnvSymBs_insert hfresh
  have h2 : (stateEnvSymBs (Ω_l.set id_r v_r').env).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_insert_delete
  have h3 : (stateEnvSymBs Ω_l.env).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_delete hget
  have henv : (stateEnvSymBs ((Ω_l.set id_r v_r').set (.unnamed u) w).env).Perm (stateEnvSymBs Ω_l.env) := by
    refine h1.trans ((h2.append_left _).trans ?_)
    rw [← List.append_assoc]
    exact (((List.perm_append_comm).append_right _).trans (hp.append_right _)).trans h3.symm
  exact henv.append_right _

theorem stateRel_moveValue_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) fun hv => k_r (ρ.setVar (.anon u) hv)) Φ -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) v) ρ'⌝ ∗
          OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) v) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfresh; cases hfresh
  have hv_nbot : v.isBot = Bool.false := hnotBot
  have hnbot_r : v_r.isBot = Bool.false := by
    cases v_r with
    | bot _ =>
      rcases Hole.ValHole.cases_head (holeToValHole h) with h0 | ⟨δ₀, _, h0⟩
      · rw [h0] at hvl; cases hvl; exact hv_nbot
      · rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  obtain ⟨k_s, hk_s⟩ := holeToITreeState_isSome_move (Eff := Eff) hnotInAbs hlook hnoOuterLoan hnotBot
  cases he with
  | noneHole hnone _ => rw [hk_s] at hnone; cases hnone
  | someHole hsome =>
    have hvh_ns := holeToValHole_insideSharedValue_false hnotInBor
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
    unfold OwnStateWith
    icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
      %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
    icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    icases OwnIdEntry.lookup_acc hvl hvh_ns $$ Hid with
      ⟨%v_llbc, %hv_r, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
        ⟨%hloc_eq, _, %hρ_r, %hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, %hno_r⟩, Hpt, Hvf_u, Hclose_id⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.wp_holeToITreeState_eq_ret
      hnotInAbs hroot hlook hsome (hρ_r hnbot_r) hvl_hv)).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %hk_ret⟩
    irevert Hwp
    rw [hk_ret, LeanDev.ITree.bind_ret]
    iintro Hwp
    icases ((BI.and_intro .rfl (OwnValLoanFrac.hasOuterLoan_false hnoOuterLoan)).trans
      BI.persistent_and_sep_mp) $$ Hvf_u with ⟨Hvf_u, %hno_llbc⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
      ⟨Hvf_u, %hsz_llbc⟩
    have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
    let ρ' := ρ.setVar (.anon u) hu
    have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
    have hwf' := hwf.preserves_moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh
      (.someHole hsome) hsize hnotBot hty hρ_sym
    have hfind_st := state_move_findSharedLoanVal? hwf.uniqueLoanShr hwf'.uniqueLoanShr
      hget hvl hvu (holeToValHole_insideBorrowedValue_false hnotInBor) hfresh hne_u
    ihave Hvf_bot : OwnValLoanFrac (GF := GF) γt L S ρ.vars FracMap.empty FracMap.empty (.bot τ) (.bot (toLLBCTy τ)) hu S_sym
      $$ []
    · iapply (OwnValLoanFrac.of_bot τ hu)
    ihave Hupd_llbc := Hclose_id $$ %(.bot τ) %(.bot (toLLBCTy τ)) %hu %FracMap.empty %FracMap.empty %v_r' []
      Hvf_bot
    · ipureintro; exact ⟨hvu, fun hn => valHasNoBorrowMutAndLoans_of_update (hno_r hn) rfl hvu⟩
    icases Hupd_llbc with ⟨%v_llbc', %hv_r', ⟨%hvu_llbc, %hvu_hv⟩, Hclose_id'⟩
    have hhv_r_eq : hv_r' = hv_r := by
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hvu_hv; cases hvu_hv; rfl
    subst hv_r'
    ihave Hmv := (optPointsToLoc_move_to_anon loc? hvl_llbc hno_llbc hvu_llbc hsz_bot
      (toLLBCValHole_insideSharedValue_false hnotInBor)) $$ Hpt
    imod Hmv with ⟨%u_anon?, ⟨%hnone_eq, %hsome_eq⟩, Hpt', Hanon⟩
    ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
        (fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id') id_r v_r' $$
        [Hclose_id' Hpt']
    · iapply Hclose_id' $$ Hpt'
      ipureintro; exact fun _ => hρ_r hnbot_r
    let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then u_anon? else uMap u'
    let fracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fb_u else if id' == id_r then fb_ctx else fracsEnv id'
    let loanFracs' : Ident → FracMap := fun id' =>
      if id' == .unnamed u then fl_u else if id' == id_r then fl_ctx else loanFracsEnv id'
    have hid_ρ : ∀ id' w, Ω_l id' = some w → id' ≠ .unnamed u →
        w.isBot = Bool.false → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
      intro id' w _ hnu _
      have hnv : identKey id' ≠ .anon u := by
        cases id' with
        | var x => simp
        | unnamed u' => intro hc; exact hnu (congrArg Ident.unnamed (VarKey.anon.inj hc))
      simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hnv]
    ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) v $$ [Hvf_u Hanon]
    · dsimp only [OwnIdEntry, OwnAnonEntry, uMap', fracs', loanFracs']; simp only [beq_self_eq_true, ↓reduceIte]
      cases hu_a : u_anon? with
      | none =>
        have hloc_none : loc? = none := by
          cases hl : loc? with
          | none => rfl
          | some _ => have hs := hsome_eq (by rw [hl]; rfl); rw [hu_a] at hs; cases hs
        iexists u_llbc, hu
        isplitl []
        · ipureintro
          exact ⟨valHasNoBorrowMutAndLoans_of_lookup (hno_r hloc_none) hvl,
            fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
        · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
      | some u_anon =>
        iexists u_llbc, hu
        isplitl []
        · ipureintro; exact fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
        · isplitl [Hanon]
          · iapply (show optPointsToLoc (GF := GF) γt (Option.map LLBC.Iris.RtLoc.anon (some u_anon)) u_llbc ⊢
              (u_anon ↦anon[γt] u_llbc) by
                dsimp only [Option.map_some, optPointsToLoc, LLBC.Iris.pointsToAnon]; exact .rfl) $$ Hanon
          · iapply (OwnValLoanFrac.congr_env fun σ _ => (hρ_sym σ).symm) $$ Hvf_u
    ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hid']
    · iapply (OwnIdEntry.congr_env (fun _ => hid_ρ id_r v_r hget hne_u hnbot_r) fun σ _ => (hρ_sym σ).symm)
      iapply (OwnIdEntry.congr_uMap (uMap := uMap) (uMap' := uMap') fun u' heq => by
        have hnu' : u' ≠ u := fun h' => hne_u (heq ▸ congrArg Ident.unnamed h')
        simp [uMap', hnu'])
      iapply (OwnIdEntry.congr_frac (by simp [fracs', hne_u, FracMap.empty_add])
        (by simp [loanFracs', hne_u, FracMap.empty_add])) $$ Hid'
    have hfold_eq := foldEnvFrac_move (v := v) fracsEnv fb_u fb_ctx hget hfb_id hfresh
    have hfold_loan_eq := foldEnvFrac_move (v := v) loanFracsEnv fl_u fl_ctx hget hfl_id hfresh
    have hcs_env : ∀ ℓ', (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) v) id' = some w' ∧
        w'.containsLoanShr ℓ' = Bool.true) → ∃ id' w', Ω_l id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
      rintro ℓ' ⟨id', w', hg', hc'⟩
      simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; exact ⟨id_r, v_r, hget, containsLoanShr_of_val_lookup hvl hc'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanShr_of_val_update hvu hc' with hc_old | hc_bot
          · exact ⟨id_r, v_r, hget, hc_old⟩
          · simp [Val.containsLoanShr] at hc_bot
        · exact ⟨id', w', hg', hc'⟩
    have hclm_imp : ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) v).containsLoanMut ℓ' →
        Ω_l.containsLoanMut ℓ' := by
      rintro ℓ' (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
      · simp only [State.set_apply] at hg'; split at hg'
        · cases hg'; exact .inl ⟨id_r, v_r, hget, mv_containsLoanMut_of_lookup hvl hc'⟩
        · split at hg'
          · cases hg'
            rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_bot
            · exact .inl ⟨id_r, v_r, hget, hc_old⟩
            · simp [Val.containsLoanMut] at hc_bot
          · exact .inl ⟨id', w', hg', hc'⟩
      · exact .inr ⟨B, hB, hcB⟩
    have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' → ((Ω_l.set id_r v_r').set (.unnamed u) v).containsLoan ℓ' := by
      rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
      · by_cases hid : id₀ = id_r
        · subst hid; rw [hget] at hg₀; cases hg₀
          cases hcv : v.containsLoan ℓ'
          · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
              containsLoan_of_val_lookup_update_false hvl hvu hcv hcz⟩
          · exact .inl ⟨.unnamed u, v, State.set_self _ _ _, hcv⟩
        · have hnu : id₀ ≠ .unnamed u := by
            rintro rfl
            have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
              rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
            rw [hfresh] at hg1; cases hg1
          exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
      · exact .inr ⟨B, hB, hcB⟩
    have hsb_perm : (stateValSymBs ((Ω_l.set id_r v_r').set (.unnamed u) v)).Perm (stateValSymBs Ω_l) :=
      stateValSymBs_move_perm hget hfresh (valAllSymBs_split_of_update hvl hvu rfl)
    iapply LLBC.Iris.LUpd_intro
    iexists ρ'
    isplitl []; · ipureintro; exact hwf'
    isplitr [Hwp]
    · iexists L, S, S_sym, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool, ls_pool
      isplitl []
      · ipureintro
        exact extSymCtxPin_update_set hpin hupd (fun _ _ _ => rfl) fun σ _ hnv =>
          Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hlook hc)
      isplitl []
      · ipureintro
        have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) v).abs = Ω_l.abs := rfl
        refine ⟨hnd, (hsb_perm.nodup_iff.mpr hsb_nd), (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)),
          hproj_some, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ' hc'; exact hpool_res ℓ' (hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr)
        · intro ℓ' hex; rw [h_abs_eq, hfold_eq, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
        · intro ℓ' B hB hc'; rw [h_abs_eq, hfold_eq]; exact hshr_a ℓ' B hB hc'
        · intro ℓ' q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq; rw [h_abs_eq, hfold_eq]
          exact ⟨state_move_containsBorrowShrRes hget hvl hvu hne_u hfresh id hbor,
            fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
        · intro ℓ' hs; rw [h_abs_eq, hfold_eq] at hs; exact hS ℓ' hs
        · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
          obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
          exact ⟨u_pl, hv_s, hs, hns, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
        · intro ℓ' u_pl hv_s hq hs
          obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
          exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find hρ_sym hfind_st hew⟩
        · intro ℓ' ℓ_pl hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
            fun hc => hnmut (hclm_imp ℓ' hc), hLeq⟩
        · exact hS_ext
      isplitl [Hw Hid'' Hrest]
      · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) v).env =
            Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) v from rfl]
        iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hfresh).2
        isplitl [Hw]; · iexact Hw
        dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
        isplitl [Hid'']; · iexact Hid''
        iapply (BI.BigSepM.bigSepM_mono (m := Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)
          fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne_id
          have hne_id' : id' ≠ id_r := Ne.symm hne_id
          have hnu' : id' ≠ .unnamed u := by
            rintro rfl
            have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
            rw [hfresh] at hg1; cases hg1
          have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_uMap fun u' heq => by
              subst heq; have hu_ne : u' ≠ u := fun h => hnu' (congrArg Ident.unnamed h)
              simp [uMap', hu_ne]
          have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L S S_sym ρ'.vars uMap' bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_env (hid_ρ id' w' hdel hnu') fun σ _ => (hρ_sym σ).symm
          exact (h1.trans h2).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu', hne_id'])
            (by simp [loanFracs', hnu', hne_id']))
      isplitl [Habs]
      · have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) v).abs = Ω_l.abs := rfl
        rw [h_abs_eq]
        iapply (OwnAbsList.congr_env (ρ := ρ) (ρ' := ρ') fun B _ => rfl) $$ Habs
      · isplitl [Hpool]
        · iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
    · iexact Hwp

private theorem insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    cases δ.isShared <;> cases δ'.isShared <;> simp

private theorem val_move_noShr_findSharedLoan? {v_r v_r' u w_zero : Val} {vh : ValHole}
    {ℓ' : Loan} {w : Val}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w_zero = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hc : v_r.countLoanShr ℓ' ≤ 1)
    (hwz : ∀ ℓ₀, w_zero.containsLoanShr ℓ₀ = Bool.false) :
    v_r.findSharedLoan? ℓ' = some w ↔ v_r'.findSharedLoan? ℓ' = some w ∨ u.findSharedLoan? ℓ' = some w := by
  have hwz_none : w_zero.findSharedLoan? ℓ' = none := findSharedLoan?_eq_none_of_contains_false (hwz ℓ')
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩
      exact ih (v_r' := z') hvl hup (by simpa [ValStep.isShared] using hns) hc
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; simp [Val.findSharedLoan?, hwz_none]
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu; rw [insideSharedValue_prepend] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      have hz₀_none : z₀.countLoanShr ℓ' = 0 → z₀.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      have hz₁_none : z₁.countLoanShr ℓ' = 0 → z₁.findSharedLoan? ℓ' = none := Val.findSharedLoan?_eq_none_iff.mpr
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · have hf0 := hz₀_none h0; have hc0 := containsLoanShr_false_of_findSharedLoan?_eq_none hf0
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc0; cases hc0
          have hc0' : z₀'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc0; cases hc0
            · rw [hwz ℓ'] at h'; cases h'
          simp [Val.findSharedLoan?, hf0, findSharedLoan?_eq_none_of_contains_false hc0',
            findSharedLoan?_eq_none_of_contains_false hcu]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          simp [Val.findSharedLoan?, hz₁_none h1, ih₀ hvl hup hns' (by omega)]
      · rcases hvu with ⟨z₁', hup, rfl⟩
        by_cases h0 : z₀.countLoanShr ℓ' = 0
        · simp [Val.findSharedLoan?, hz₀_none h0, ih₁ hvl hup hns' (by omega)]
        · have h1 : z₁.countLoanShr ℓ' = 0 := by omega
          have hf1 := hz₁_none h1; have hc1 := containsLoanShr_false_of_findSharedLoan?_eq_none hf1
          have hcu : u.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rw [containsLoanShr_of_val_lookup hvl h] at hc1; cases hc1
          have hc1' : z₁'.containsLoanShr ℓ' = Bool.false := Bool.eq_false_iff.mpr fun h => by
            rcases containsLoanShr_of_val_update hup h with h' | h'
            · rw [h'] at hc1; cases hc1
            · rw [hwz ℓ'] at h'; cases h'
          have hf0 : ∃ w₀, z₀.findSharedLoan? ℓ' = some w₀ := by
            cases hf0' : z₀.findSharedLoan? ℓ' with
            | none => rw [Val.findSharedLoan?_eq_none_iff] at hf0'; exact False.elim (h0 hf0')
            | some w₀ => exact ⟨w₀, rfl⟩
          rcases hf0 with ⟨w₀, hw₀⟩
          simp [Val.findSharedLoan?, hw₀, findSharedLoan?_eq_none_of_contains_false hc1',
            findSharedLoan?_eq_none_of_contains_false hcu]

private theorem state_freshMutLoan_findSharedLoanVal? {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val}
    {vh : ValHole} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hu : Ω_l.UniqueLoanShr) (hu' : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).UniqueLoanShr)
    (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v) (hvu : v_r.update vh (.loanMut ℓ τ) = some v_r')
    (hns : vh.insideSharedValue = Bool.false) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hne_u : id_r ≠ .unnamed u) :
    ∀ ℓ', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  intro ℓ'; apply Option.ext; intro w
  simp only [State.findSharedLoanVal?_eq_some_iff (hu' ℓ'), State.findSharedLoanVal?_eq_some_iff (hu ℓ')]
  have hv_iff := val_move_noShr_findSharedLoan? hvl hvu hns ((hu ℓ').1 id_r v_r hget) (fun _ => rfl) (w := w)
  constructor
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · simp only [State.set_apply] at hg₀; split at hg₀
      · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inr hfz)⟩
      · split at hg₀
        · cases hg₀; exact .inl ⟨id_r, v_r, hget, hv_iff.mpr (.inl hfz)⟩
        · exact .inl ⟨id₀, z₀, hg₀, hfz⟩
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩
  · rintro (⟨id₀, z₀, hg₀, hfz⟩ | ⟨A, hA, z₀, hz₀, hfz⟩)
    · by_cases hid₀ : id₀ = id_r
      · subst hid₀; rw [hget] at hg₀; cases hg₀
        rcases hv_iff.mp hfz with h1 | h2
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], h1⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, h2⟩
      · refine .inl ⟨id₀, z₀, ?_, hfz⟩
        have hnu : id₀ ≠ .unnamed u := by
          rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfresh] at hg1; cases hg1
        rw [State.set_ne _ _ hnu, State.set_ne _ _ hid₀]; exact hg₀
    · exact .inr ⟨A, hA, z₀, hz₀, hfz⟩

private theorem val_findSharedLoan?_of_lookup_notShr {v_r : Val} {vh : ValHole} {ℓ₀ : Loan} {z : Val}
    (hvl : v_r.lookup vh = some (.loanShr ℓ₀ z)) (hns : vh.insideSharedValue = Bool.false)
    (hc : v_r.countLoanShr ℓ₀ ≤ 1) :
    v_r.findSharedLoan? ℓ₀ = some z := by
  induction v_r generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z₀ _ ih | right z₀ _ ih | borrowMut _ z₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      exact ih hvl (by simpa [ValStep.isShared] using hns) hc
  | loanShr ℓ₁ z₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; simp [Val.findSharedLoan?]
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      cases δ₀ <;> simp [ValStep.isShared, Val.lookup] at hns hvl
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl
    · rw [Val.lookup_prepend] at hvl; rw [insideSharedValue_prepend] at hns
      simp only [Val.countLoanShr] at hc
      have hns' : vh'.insideSharedValue = Bool.false := by cases δ₀ <;> simp_all [ValStep.isShared]
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.findSharedLoan?, ih₀ hvl hns' (by omega)]
      · have hc1 : 1 ≤ z₁.countLoanShr ℓ₀ :=
          Val.containsLoanShr_iff_countLoanShr_pos.mp (containsLoanShr_of_val_lookup hvl (by simp [Val.containsLoanShr]))
        have hz₀ : z₀.countLoanShr ℓ₀ = 0 := by omega
        simp [Val.findSharedLoan?, Val.findSharedLoan?_eq_none_iff.mpr hz₀, ih₁ hvl hns' (by omega)]

private theorem evalVal_stripLoans_bot_or_loanMut_false {Ω : State} {ρ : DataEnv} {v : Val}
    {τ : Ty} {hv : DataVal} (hst : v.stripLoans = .bot τ ∨ ∃ ℓ, v.stripLoans = .loanMut ℓ τ)
    (hev : EvalValData Ω ρ v (some hv)) : False := by
  induction v generalizing τ with
  | loanShr ℓ v ih => cases hev with | loanShr _ h => exact ih hst h
  | bot _ | loanMut _ _ => cases hev
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem holeToITreeState_none_strip {Eff : LeanDev.ITree.Effect} {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hnone : holeToITreeState (E := Eff) Ω h = none) :
    ∃ τ₀, v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀ := by
  obtain ⟨e₀, he₀⟩ := evalHoleITree_ne_none (E := Eff) (h := h) hna
  dsimp only [holeToITreeState] at hnone
  rw [hlook, Option.map_some] at hnone
  cases hs : v.stripLoans with
  | bot τ₀ => exact ⟨τ₀, .inl rfl⟩
  | loanMut ℓ₀ τ₀ => exact ⟨τ₀, .inr ⟨ℓ₀, rfl⟩⟩
  | sym _ _ => simp [hs] at hnone
  | borrowMut _ w =>
    cases w <;> simp [hs, he₀] at hnone
  | _ => simp [hs, he₀] at hnone

private theorem not_loanShr_of_strip_bot_or_loanMut_agree {Ω_l : State} {ρ : DataEnv}
    {S : ShrCtx} {qTargets f_total : FracMap} {id_r : Ident} {v_r v : Val} {vh : ValHole} {τ₀ : Ty}
    (hu : Ω_l.UniqueLoanShr) (hget : Ω_l id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hns : vh.insideSharedValue = Bool.false)
    (hshr : ∀ ℓ, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) → (f_total ℓ).isSome = Bool.true)
    (hqt : ∀ ℓ q, qTargets ℓ = some q → ¬ Ω_l.containsLoanShr ℓ)
    (hS : ∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S)
    (hst : v.stripLoans = .bot τ₀ ∨ ∃ ℓ₀, v.stripLoans = .loanMut ℓ₀ τ₀) :
    v = .bot τ₀ ∨ ∃ ℓ₀, v = .loanMut ℓ₀ τ₀ := by
  cases v with
  | bot τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inl rfl
  | loanMut ℓ₀ τ' => rcases hst with h | ⟨_, h⟩ <;> cases h; exact .inr ⟨ℓ₀, rfl⟩
  | loanShr ℓ₁ z =>
    exfalso
    have hcs_r : v_r.containsLoanShr ℓ₁ = Bool.true := containsLoanShr_of_val_lookup hvl (by simp [Val.containsLoanShr])
    have hs1 := hS ℓ₁ (hshr ℓ₁ ⟨id_r, v_r, hget, hcs_r⟩)
    cases hs_val : S ℓ₁ with
    | none => rw [hs_val] at hs1; cases hs1
    | some p =>
      have hq_none : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (hqt ℓ₁ q hq (.inl ⟨id_r, v_r, hget, hcs_r⟩))
      obtain ⟨w, hfw, hew⟩ := hagree ℓ₁ p.1 p.2 hq_none hs_val
      have hf_vr := val_findSharedLoan?_of_lookup_notShr hvl hns ((hu ℓ₁).1 id_r v_r hget)
      have hf_st : Ω_l.findSharedLoanVal? ℓ₁ = some z :=
        (State.findSharedLoanVal?_eq_some_iff (hu ℓ₁)).mpr (.inl ⟨id_r, v_r, hget, hf_vr⟩)
      rw [hf_st] at hfw; cases hfw
      exact evalVal_stripLoans_bot_or_loanMut_false hst (.loanShr ℓ₁ hew)
  | _ => rcases hst with h | ⟨_, h⟩ <;> cases h

private theorem OwnValLoanFrac.fml_of_bot_or_loanMut_hv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hbl : (∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀)) (hw : DataVal) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v u_llbc hu S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl v u_llbc hw S_sym := by
  rcases hbl with ⟨τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ <;> dsimp only [OwnValLoanFrac] <;> exact .rfl

private theorem fml_ownValLoanFrac_to_ownValFrac {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢ OwnValFrac γt L S ρ fb v v_llbc hv S_sym := by
  unfold OwnValFrac; iintro H; iexists fl; iexact H

private theorem fml_isSome_add_left {a b : Option ShrFrac} (h : a.isSome = Bool.true) :
    (optQpAdd a b).isSome = Bool.true := by
  cases a <;> cases b <;> simp_all [optQpAdd]

private def freshMutLoanCont {Eff : LeanDev.ITree.Effect} {R : Type}
    (h : Hole) (v : Val) (τ : Ty) (k_r : ContITree Eff R) (ρ : SemEnv Eff) :
    LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R :=
  match h with
  | .id id_root =>
    if v.isBot then k_r (ρ.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ
  | _ => k_r ρ

private def freshMutLoanIsBotId (h : Hole) (v : Val) : Bool :=
  match h with
  | .id _ => v.isBot
  | _ => Bool.false

private theorem freshMutLoan_wp_prep {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {R : Type}
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {qTargets f_total : FracMap}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {id_r : Ident} {v_r v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal} {k_r : ContITree Eff R}
    {f_u : FracMap} {u_llbc : LLBC.Val} {hv_r hu : DataVal}
    (hu_shr : Ω_l.UniqueLoanShr) (hnotInAbs : h.insideAbs = Bool.false)
    (hnotInShr : h.insideSharedValue = Bool.false) (hroot : h.root = .id id_r)
    (hne_u : id_r ≠ .unnamed u)
    (hlook : Ω_l.lookup h = some v) (hget : Ω_l id_r = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some v)
    (he : HoleOrValITree Ω_l h v f_v)
    (hshr : ∀ ℓ, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) → (f_total ℓ).isSome = Bool.true)
    (hqt : ∀ ℓ q, qTargets ℓ = some q → ¬ Ω_l.containsLoanShr ℓ)
    (hS : ∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S)
    (hρ_r : v_r.isBot = Bool.false → ρ.vars.lookup? (identKey id_r) = some hv_r)
    (hvl_hv : dataValLookup? hv_r (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) γt L S ρ.vars f_u v u_llbc hu S_sym ⊢
      ⌜∃ (hv_u hw_id hv_r' : DataVal) (ρ' : SemEnv Eff),
        LeanDev.ITree.ITree.bind (f_v ρ)
          (fun dv => freshMutLoanCont h v τ k_r (ρ.setVar (.anon u) dv)) = k_r ρ' ∧
        (∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) ∧
        ρ'.backs = ρ.backs ∧
        (∀ id', id' ≠ .unnamed u → id' ≠ id_r →
          ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id')) ∧
        ρ'.vars.lookup? (.anon u) = some hv_u ∧
        (v_r.isBot = Bool.false → ρ'.vars.lookup? (identKey id_r) = some hv_r') ∧
        (dataValUpdate? hv_r (holeToValHole h) hw_id = some hv_r') ∧
        (freshMutLoanIsBotId h v = Bool.true →
          holeToValHole h = .here ∧ ρ'.vars.lookup? (identKey id_r) = some hv_r') ∧
        (freshMutLoanIsBotId h v = Bool.false →
          hv_r' = hv_r ∧ v_r.isBot = Bool.false) ∧
        (hv_u = hu ∨ ((∃ τ₀, v = .bot τ₀) ∨ (∃ ℓ₀ τ₀, v = .loanMut ℓ₀ τ₀)))⌝ := by
  have hnbot_of_step : ∀ {h' : Hole} {δ' : ValStep}, h = .step h' δ' → v_r.isBot = Bool.false := by
    intro h' δ' heq; subst heq
    rcases Hole.ValHole.cases_head (holeToValHole (.step h' δ')) with h0 | ⟨δ₀, _, h0⟩
    · cases v_r <;> first | rfl | (rw [h0] at hvl; cases hvl; cases h' <;> cases h0)
    · cases v_r <;> first | rfl | (rw [h0, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl)
  have hne_var_u : ∀ id', id' ≠ .unnamed u → identKey id' ≠ .anon u := fun id' hnu => by
    cases id' with
    | var _ => intro hc; cases hc
    | unnamed _ => intro hc; cases hc; exact hnu rfl
  cases he with
  | someHole hsome =>
    have hnb_v : freshMutLoanIsBotId h v = Bool.false := by
      cases h with
      | id id₀ =>
        cases hb : v.isBot with
        | false => simp [freshMutLoanIsBotId, hb]
        | true =>
          cases v <;> simp [Val.isBot] at hb
          dsimp only [holeToITreeState] at hsome
          rw [hlook, Option.map_some] at hsome; simp [Val.stripLoans] at hsome
      | abs _ _ | step _ _ => rfl
    have hnb_r : v_r.isBot = Bool.false := by
      cases h with
      | id id₀ =>
        dsimp only [Hole.root] at hroot; cases hroot
        change Ω_l id_r = some v at hlook; rw [hget] at hlook; cases hlook
        simpa [freshMutLoanIsBotId] using hnb_v
      | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
      | step h' δ' => exact hnbot_of_step rfl
    iintro Hvf_u
    icases (OwnValFrac.wp_holeToITreeState_eq_ret (ρ := ρ) hnotInAbs hroot hlook hsome (hρ_r hnb_r) hvl_hv) $$ Hvf_u with %hf_ret
    ipureintro
    let ρ' := ρ.setVar (.anon u) hu
    refine ⟨hu, hu, hv_r, ρ', ?_,
      (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
      rfl,
      (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
      by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
      (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
      dataValUpdate?_self hv_r (holeToValHole h) hvl_hv,
      (fun hm => by rw [hnb_v] at hm; cases hm),
      (fun _ => ⟨rfl, hnb_r⟩), .inl rfl⟩
    have hk_eq : ∀ dv, freshMutLoanCont h v τ k_r (ρ.setVar (.anon u) dv) = k_r (ρ.setVar (.anon u) dv) := by
      intro dv; cases h <;> simp only [freshMutLoanCont, freshMutLoanIsBotId] at hnb_v ⊢ <;> simp [hnb_v]
    simp only [hf_ret, LeanDev.ITree.bind_ret, hk_eq]; rfl
  | noneHole hnone htr_v =>
    obtain ⟨τ₀, hst⟩ := holeToITreeState_none_strip hnotInAbs hlook hnone
    have hbl := not_loanShr_of_strip_bot_or_loanMut_agree hu_shr hget hvl
      (holeToValHole_insideSharedValue_of_insideShared hnotInShr) hshr hqt hS hagree hst
    have hf_ret := translateValITree_of_strip_bot_or_loanMut hst htr_v ρ
    iintro _
    ipureintro
    rcases h with id₀ | ⟨_, _⟩ | ⟨h', δ'⟩
    · dsimp only [Hole.root] at hroot; cases hroot
      have hvr_eq : v_r = v := by
        simp only [holeToValHole, Val.lookup, Option.some.injEq] at hvl; exact hvl
      subst hvr_eq
      rcases hbl with rfl | ⟨ℓ₀, rfl⟩
      · let hv_u := defaultDataVal τ₀
        let hv_r' := defaultDataVal τ
        let ρ' := (ρ.setVar (.anon u) hv_u).setVar (identKey id_r) hv_r'
        have hnu_id : identKey id_r ≠ .anon u := hne_var_u id_r hne_u
        refine ⟨hv_u, hv_r', hv_r', ρ', ?_,
          (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
          rfl,
          (fun id' hnu hnr => by
            have hid_ne : identKey id' ≠ identKey id_r := fun hc => hnr (identKey_inj.mp hc)
            simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hid_ne, hne_var_u id' hnu]),
          by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hnu_id.symm],
          (fun hb => by simp [Val.isBot] at hb),
          rfl, (fun _ => ⟨rfl, by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩),
          (fun hm => by simp [freshMutLoanIsBotId, Val.isBot] at hm), .inr (.inl ⟨τ₀, rfl⟩)⟩
        simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanCont, Val.isBot, ↓reduceIte]; rfl
      · let hv_u := defaultDataVal τ₀
        let ρ' := ρ.setVar (.anon u) hv_u
        refine ⟨hv_u, hu, hv_r, ρ', ?_,
          (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
          rfl,
          (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
          by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
          (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r rfl]),
          dataValUpdate?_self hv_r (holeToValHole (.id id_r)) hvl_hv,
          (fun hm => by simp [freshMutLoanIsBotId, Val.isBot] at hm),
          (fun _ => ⟨rfl, rfl⟩), .inr (.inr ⟨ℓ₀, τ₀, rfl⟩)⟩
        simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanCont, Val.isBot, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp [Hole.insideAbs] at hnotInAbs
    · have hnb_r : v_r.isBot = Bool.false := hnbot_of_step rfl
      let hv_u := defaultDataVal τ₀
      let ρ' := ρ.setVar (.anon u) hv_u
      refine ⟨hv_u, hu, hv_r, ρ', ?_,
        (fun σ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]),
        rfl,
        (fun id' hnu _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id' hnu]),
        by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set],
        (fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_var_u id_r hne_u, hρ_r hnb_r]),
        dataValUpdate?_self hv_r (holeToValHole (.step h' δ')) hvl_hv,
        (fun hm => by simp [freshMutLoanIsBotId] at hm),
        (fun _ => ⟨rfl, hnb_r⟩),
        .inr (hbl.elim (fun h => .inl ⟨τ₀, h⟩) (fun ⟨ℓ₀, h⟩ => .inr ⟨ℓ₀, τ₀, h⟩))⟩
      simp only [hf_ret, LeanDev.ITree.bind_ret, freshMutLoanCont]; rfl

private theorem llbcThread_pin_holeAddr_LUpd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {dq : DFrac} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt]{dq} v_loc) -∗
      LLBC.Iris.LUpd γt E
        iprop((loc ↦llbc[γt]{dq} v_loc) ∗ ∃ a : PL.Addr, LLBC.Iris.HasHoleAddr loc v_loc vh a) := by
  unfold LLBC.Iris.LUpd
  iintro Hpt Hth
  icases llbcThread_pin_holeAddr hlook haddr hnotShr $$ Hth Hpt with ⟨Hth, Hpt, %a, #Hha⟩
  imodintro; iframe Hth Hpt; iexists a; iexact Hha

theorem stateRel_freshMutLoan_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (haddr : holeHasLLBCAddr h = Bool.true)
    {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv =>
          let ρ' := ρ.setVar (.anon u) dv
          match h with
          | .id id_root =>
            if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
          | _ => k_r ρ')) Φ -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ'⌝ ∗
          OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  obtain ⟨id_r, v_r, v_r', hroot, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hne_u : id_r ≠ .unnamed u := by rintro rfl; rw [State.set_self] at hfreshAnon; cases hfreshAnon
  have hvh_ns := holeToValHole_insideSharedValue_of_insideShared hnotInShr
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes (not_containsBorrowShrRes_of_freshLoan hfreshLoan))
    $$ Hst with ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
    %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hpt, Hvf⟩
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose_vf⟩
  obtain ⟨loc, hloc_some, hha_llbc⟩ := holeHasLLBCAddr_spec haddr hroot hvl
    (by cases id_r with | var x => exact hvar_ok | unnamed _ => trivial) hno_r
  icases ((BI.and_intro .rfl OwnValLoanFrac.sizeof_eq).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, %hsz_llbc⟩
  have hsz_bot : u_llbc.sizeof = (toLLBCTy τ).sizeof := hsz_llbc.trans (hsize.trans (sizeof_toLLBCTy τ).symm)
  have hshr_some : ∀ ℓ', (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true) →
      (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ').isSome
        = Bool.true := fun ℓ' hex => by
    dsimp only [FracMap.add]; exact fml_isSome_add_left (hpool_res ℓ' (.inl hex)).isSome
  icases ((BI.and_intro .rfl (fml_ownValLoanFrac_to_ownValFrac.trans
      (freshMutLoan_wp_prep (k_r := k_r) (τ := τ) hwf.uniqueLoanShr hnotInAbs
        hnotInShr hroot hne_u hlook hget hvl he hshr_some (fun ℓ' q hq => (hqt ℓ' q hq).2.1) hS hagree hρ_r
        hvl_hv))).trans BI.persistent_and_sep_mp) $$ Hvf_u with
    ⟨Hvf_u, ⟨%hv_u, %hw_id, %hv_r', %ρ', ⟨%h_bind_eq, %h_sym, %h_back, %h_rest_ρ, %h_u_ρ, %h_idr_ρ,
      %h_hv_upd, %h_bot_id, %h_nonbot_id, %h_u_eq⟩⟩⟩
  irevert Hwp
  have h_itree_eq :
      LeanDev.ITree.ITree.bind (f_v ρ) (fun dv =>
        let ρ₁ := ρ.setVar (.anon u) dv
        match h with
        | .id id_root =>
          if v.isBot then k_r (ρ₁.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ₁
        | _ => k_r ρ₁) = k_r ρ' := h_bind_eq
  rw [h_itree_eq]
  iintro Hwp
  ihave Hvf_back := Hclose_vf $$ %L %S %ρ.vars %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
  · ipureintro; exact ⟨Val.update_self_of_lookup hvl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hvf_back with ⟨%v_llbc₀, %hv_r₀, ⟨%hvu0, %hhu0⟩, Hvf_all⟩
  rw [llbcVal_update_self_of_lookup hvl_llbc] at hvu0; cases hvu0
  rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hhu0; cases hhu0
  rw [← hfb_id, ← hfl_id]
  ihave Hpt_loc : (loc ↦llbc[γt] v_llbc) $$ [Hpt]
  · iapply (show optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id_r) v_llbc ⊢ (loc ↦llbc[γt] v_llbc) by
      rw [hloc_some]; exact .rfl) $$ Hpt
  ihave Hpin := (llbcThread_pin_holeAddr_LUpd hvl_llbc hha_llbc
    (toLLBCValHole_insideSharedValue_of_insideShared hnotInShr)) $$ Hpt_loc
  imod Hpin with ⟨Hpt_loc, %a, #Hha⟩
  ihave Hmb := (LLBC.Iris.llbcThread_mutBorrow hvl_llbc hsz_bot
    (toLLBCValHole_insideSharedValue_of_insideShared hnotInShr)) $$ Hha Hpt_loc
  imod Hmb with ⟨%ℓ_llbc, %u_anon, %v_llbc', %hvu_llbc, Hpt', Hanon, _, _⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_llbc else L ℓ'
  have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hc)
    simp [L', hne]
  have hwf' := hwf.preserves_freshMutLoan hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty haddr h_sym
  have hfind_st := state_freshMutLoan_findSharedLoanVal? hwf.uniqueLoanShr hwf'.uniqueLoanShr
    hget hvl hvu (holeToValHole_insideSharedValue_of_insideShared hnotInShr) hfreshAnon hne_u
  ihave Hvf_L' : OwnValLoanFrac (GF := GF) γt L' S ρ.vars (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r S_sym $$ [Hvf_all]
  · iapply (OwnValLoanFrac.congr_loanMap (L₀ := L) (L₁ := L') fun ℓ' hc =>
      (hL'_fresh ℓ' (.inl ⟨id_r, v_r, hget, hc⟩)).symm) $$ Hvf_all
  icases (OwnValLoanFrac.lookup_update_acc hvl hvh_ns) $$ Hvf_L' with
    ⟨%u_llbc', %hu', %fb_u', %fb_ctx', %fl_u', %fl_ctx', ⟨%hvl_llbc', %hvl_hv', %hfb_id', %hfl_id', _⟩,
      Hvf_u', Hclose_vf'⟩
  rw [hvl_llbc] at hvl_llbc'; cases hvl_llbc'
  rw [hvl_hv] at hvl_hv'; cases hvl_hv'
  ihave Hvf_lm : OwnValLoanFrac (GF := GF) γt L' S ρ'.vars FracMap.empty FracMap.empty (.loanMut ℓ τ)
      (.loanMut ℓ_llbc (toLLBCTy τ)) hw_id S_sym $$ []
  · dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
    exact ⟨by simp [L'], sizeof_toLLBCTy τ, rfl, rfl⟩
  ihave Hvf_r'_out := Hclose_vf' $$ %L' %S %ρ'.vars %(.loanMut ℓ τ) %(.loanMut ℓ_llbc (toLLBCTy τ)) %hw_id
    %FracMap.empty %FracMap.empty %v_r' [] Hvf_lm
  · ipureintro
    exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun σ _ => h_sym σ⟩
  icases Hvf_r'_out with ⟨%v_llbc₂, %hv_r₂, ⟨%hvu_llbc₂, %hvu_hv₂⟩, Hvf_r'⟩
  rw [hvu_llbc] at hvu_llbc₂; cases hvu_llbc₂
  rw [h_hv_upd] at hvu_hv₂; cases hvu_hv₂
  ihave Hvf_u_ad : OwnValLoanFrac (GF := GF) γt L' S ρ.vars fb_u' fl_u' v u_llbc hv_u S_sym $$ [Hvf_u']
  · rcases h_u_eq with rfl | hbl
    · iexact Hvf_u'
    · iapply (OwnValLoanFrac.fml_of_bot_or_loanMut_hv hbl hv_u) $$ Hvf_u'
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then some u_anon else uMap u'
  let fracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fb_u' else if id' == id_r then FracMap.add FracMap.empty fb_ctx' else fracsEnv id'
  let loanFracs' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then fl_u' else if id' == id_r then FracMap.add FracMap.empty fl_ctx' else loanFracsEnv id'
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have huMap'_id_r : idRtLoc? uMap' bMap id_r = some loc := by
    cases id_r with
    | var x => exact hloc_some
    | unnamed u₀ =>
      have hu₀ : u₀ ≠ u := fun h => hne_u (congrArg Ident.unnamed h)
      simpa [idRtLoc?, uMap', hu₀] using hloc_some
  ihave Hw : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u) (.borrowMut ℓ v) $$
      [Hanon Hvf_u_ad]
  · iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap) (fracs := fracs') (loanFracs := loanFracs')
      (id := .unnamed u) (loc := .anon u_anon) (by simp [idRtLoc?, uMap']) (fun _ => h_u_ρ)) $$ [Hanon]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hanon
    dsimp only [OwnValLoanFrac]; iexists u_llbc
    isplitl []; · ipureintro; simp [L']
    · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]
      iapply (OwnValLoanFrac.congr_env fun σ hcs => (h_sym σ).symm) $$ Hvf_u_ad
  ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r']
  · iapply (OwnIdEntry.mk_some_loc huMap'_id_r ?_) $$ Hpt'
    · intro hnb; cases hb : freshMutLoanIsBotId h v with
      | true => exact (h_bot_id hb).2
      | false => exact h_idr_ρ (h_nonbot_id hb).2
    · have hfr : fracs' id_r = FracMap.add FracMap.empty fb_ctx' := by simp [fracs', hne_u]
      have hflr : loanFracs' id_r = FracMap.add FracMap.empty fl_ctx' := by simp [loanFracs', hne_u]
      rw [hfr, hflr]; iexact Hvf_r'
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool]
  · iapply (shrTokBag_congr_loanMap (L₀ := L) (L₁ := L') (f := f_pool') fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [f_pool'] at hs
      simp [L', hne])
    cases hf_ℓ : f_pool ℓ with
    | none =>
      have hfeq : f_pool' = f_pool := funext fun ℓ' => by by_cases h' : ℓ' = ℓ <;> simp [f_pool', h', hf_ℓ]
      rw [hfeq]; iexact Hpool
    | some q₀ =>
      icases (shrTokBag_extract_single γt L S hf_ℓ (hcov ℓ (by simp [hf_ℓ])) hls).mp $$ Hpool with ⟨_, Hrp⟩
      iexact Hrp
  have hfold_eq := foldEnvFrac_move (v := .borrowMut ℓ v) fracsEnv fb_u' (FracMap.add FracMap.empty fb_ctx')
    hget (by rw [hfb_id', FracMap.empty_add]) hfreshAnon
  have hfold_loan_eq := foldEnvFrac_move (v := .borrowMut ℓ v) loanFracsEnv fl_u' (FracMap.add FracMap.empty fl_ctx')
    hget (by rw [hfl_id', FracMap.empty_add]) hfreshAnon
  have hcs_env : ∀ ℓ', (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)) id' = some w' ∧
      w'.containsLoanShr ℓ' = Bool.true) → ∃ id' w', Ω_l id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
    rintro ℓ' ⟨id', w', hg', hc'⟩
    simp only [State.set_apply] at hg'; split at hg'
    · cases hg'; exact ⟨id_r, v_r, hget, containsLoanShr_of_val_lookup hvl hc'⟩
    · split at hg'
      · cases hg'; rcases containsLoanShr_of_val_update hvu hc' with h1 | h2
        · exact ⟨id_r, v_r, hget, h1⟩
        · simp [Val.containsLoanShr] at h2
      · exact ⟨id', w', hg', hc'⟩
  have hq_ℓ : qTargets ℓ = none := by
    cases hq0 : qTargets ℓ with
    | none => rfl
    | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfreshLoan (hqt ℓ q hq0).1)
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      f_pool'.add ((foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).env fracs').add
        (foldAbsFrac Ω_l.abs fracsOut)) ℓ' =
      f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' :=
    fun ℓ' hne => by rw [hfold_eq]; dsimp only [FracMap.add]; simp [f_pool', hne]
  have hclm_imp : ∀ ℓ', ℓ' ≠ ℓ → ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).containsLoanMut ℓ' →
      Ω_l.containsLoanMut ℓ' := by
    rintro ℓ' hne (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
    · simp only [State.set_apply] at hg'; split at hg'
      · cases hg'; exact .inl ⟨id_r, v_r, hget, mv_containsLoanMut_of_lookup hvl hc'⟩
      · split at hg'
        · cases hg'
          rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_lm
          · exact .inl ⟨id_r, v_r, hget, hc_old⟩
          · simp [Val.containsLoanMut, beq_false_of_ne hne] at hc_lm
        · exact .inl ⟨id', w', hg', hc'⟩
    · exact .inr ⟨B, hB, hcB⟩
  have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' →
      ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).containsLoan ℓ' := by
    rintro ℓ' (⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩)
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hget] at hg₀; cases hg₀
        cases hcv : v.containsLoan ℓ'
        · exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            containsLoan_of_val_lookup_update_false hvl hvu hcv hcz⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self _ _ _, by simp [Val.containsLoan, hcv]⟩
      · have hnu : id₀ ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
            rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
          rw [hfreshAnon] at hg1; cases hg1
        exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
    · exact .inr ⟨B, hB, hcB⟩
  have hsb_perm : (stateValSymBs ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v))).Perm (stateValSymBs Ω_l) :=
    stateValSymBs_move_perm hget hfreshAnon (by
      simpa [valAllSymBs] using valAllSymBs_split_of_update hvl hvu rfl)
  iapply LLBC.Iris.LUpd_intro
  iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · iexists L', S, S_sym, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool
    isplitl []
    · ipureintro
      exact extSymCtxPin_update_set hpin hupd (fun _ _ _ => rfl) fun σ _ hnv =>
        Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hlook hc)
    isplitl []
    · ipureintro
      have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).abs = Ω_l.abs := rfl
      refine ⟨hnd, (hsb_perm.nodup_iff.mpr hsb_nd), (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)),
        hproj_some, hls, (fun ℓ' hs => hcov ℓ' (by
          by_cases h' : ℓ' = ℓ; subst h'; simp [f_pool'] at hs; simpa [f_pool', h'] using hs)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ' hc'
        have hcl_old : Ω_l.containsLoanShr ℓ' := hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; rcases hcl_old with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
          · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
          · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
        simpa [f_pool', hne] using hpool_res ℓ' hcl_old
      · intro ℓ' hex
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; obtain ⟨id', w', hg', hc'⟩ := hcs_env ℓ' hex
          exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
        rw [h_abs_eq, hft_ne ℓ' hne, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
      · intro ℓ' B hB hc'
        have hne : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
        rw [h_abs_eq, hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
      · intro ℓ' q hq
        have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
        rw [h_abs_eq, hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
        exact ⟨state_move_containsBorrowShrRes hget hvl hvu hne_u hfreshAnon id hbor,
          fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
      · intro ℓ' hs
        by_cases h' : ℓ' = ℓ
        · subst h'; dsimp only [FracMap.add] at hs
          rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ] at hs
          simp [f_pool', optQpAdd] at hs
        · rw [h_abs_eq, hft_ne ℓ' h'] at hs; exact hS ℓ' hs
      · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
        obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
        refine ⟨u_pl, hv_s, hs, hns, (hm.congr_loanMap fun ℓ₀ hc₀ => ?_).congr_env fun σ _ => (h_sym σ).symm⟩
        exact (hL'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hfs hc₀)).symm
      · intro ℓ' u_pl hv_s hq hs
        obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
        exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find h_sym hfind_st hew⟩
      · intro ℓ' ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
        exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
          fun hc => hnmut (hclm_imp ℓ' hne hc), by rw [hL'_fresh ℓ' hcl]; exact hLeq⟩
      · exact hS_ext
    isplitl [Hw Hid' Hrest]
    · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).env =
          Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) (.borrowMut ℓ v)
            from rfl]
      iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hfreshAnon).2
      isplitl [Hw]; · iexact Hw
      dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono (m := Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)
        fun {id' w'} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne_id' : id' ≠ id_r := Ne.symm hne_id
        have hnu' : id' ≠ .unnamed u := by
          rintro rfl
          have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
          rw [hfreshAnon] at hg1; cases hg1
        have hbw : w'.isBot = Bool.false → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') :=
          fun _ => h_rest_ρ id' hnu' hne_id'
        have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)
        have h2 : OwnIdEntry (GF := GF) γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_env hbw fun σ _ => (h_sym σ).symm
        have h3 : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
            OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracsEnv loanFracsEnv id' w' :=
          OwnIdEntry.congr_uMap fun u' heq => by
            subst heq; have hu_ne : u' ≠ u := fun h' => hnu' (congrArg Ident.unnamed h'); simp [uMap', hu_ne]
        exact ((h1.trans h2).trans h3).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu', hne_id'])
          (by simp [loanFracs', hnu', hne_id']))
    isplitl [Habs]
    · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ v)).abs = Ω_l.abs from rfl]
      iapply (OwnAbsList.congr_env (ρ := ρ) (ρ' := ρ') fun B _ => by simp [SemEnv.getBack, h_back])
      iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) $$ Habs
    · isplitl [Hpool']
      · iexact Hpool'
      · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp

/-! ### `reborrowMutBorrow` (Guarded) -/

private theorem llbcVal_exists_update_of_lookup :
    ∀ {vh : LLBC.ValHole} {v u w : LLBC.Val},
      v.lookup vh = some u → ∃ v', v.update vh w = some v'
  | .here, _, _, w, _ => ⟨w, rfl⟩
  | .step vh δ, v, u, w, hl => by
    cases δ <;> simp only [LLBC.Val.lookup] at hl <;> simp only [LLBC.Val.update]
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        dsimp only; exact llbcVal_exists_update_of_lookup hm

private theorem llbcVal_containsLoan_of_lookup_notShr {ℓ₀ : LLBC.Loan} :
    ∀ {vh : LLBC.ValHole} {v u : LLBC.Val},
      v.lookup vh = some u → vh.insideSharedValue = Bool.false →
      u.containsLoan ℓ₀ = Bool.true → v.containsLoan ℓ₀ = Bool.true
  | .here, _, _, hl, _, hc => by cases hl; exact hc
  | .step vh δ, v, u, hl, hns, hc => by
    have hns' : vh.insideSharedValue = Bool.false := by
      cases δ <;> simp only [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared,
        Bool.false_or, Bool.true_or] at hns <;> simp_all
    cases δ <;> simp only [LLBC.Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        · refine llbcVal_containsLoan_of_lookup_notShr hm hns' ?_
          all_goals first
            | exact hc
            | (simp [LLBC.ValHole.insideSharedValue, LLBC.ValStep.isShared] at hns; cases hns)
            | simp [LLBC.Val.containsLoan, hc]

private theorem llbcThread_reborrowMutBorrow_bupd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {loc : LLBC.Iris.RtLoc} {v_loc u_llbc : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ₀_pl : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ₀_pl u_llbc))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBC.Iris.LLBCThread γt ∗
      ∃ ℓ₁_pl u_anon v_loc',
        ⌜ℓ₁_pl ≠ ℓ₀_pl ∧ v_loc.update vh (.borrowMut ℓ₁_pl u_llbc) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ)))) := by
  unfold LLBC.Iris.LLBCThread LLBC.Iris.pointsToAnon
  unfold LLBC.Iris.pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_u : u_llbc.isLLBC = Bool.true := by
    simpa [LLBC.Val.isLLBC] using LLBC.Val.lookup_isLLBC hisLLBC_loc hlook
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz_c, Hval_c⟩, Hclose_c⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hval_c with ⟨%a?, _, Hbor, Hclose_vh⟩
  let u_anon := Ω.freshAnon
  have hfresh_anon : Ω.get? (.anon u_anon) = none := Ω.get?_freshAnon
  have hne_loc : .anon u_anon ≠ loc := by
    rintro he
    change Ω.get? loc = some v_loc at hget
    rw [← he, hfresh_anon] at hget; cases hget
  cases a? with
  | none =>
    ihave Hbor' : (∃ a', (ℓ₀_pl ↦addr a') ∗ LLBC.Iris.ownValCells γt a' u_llbc) $$ [Hbor]
    · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; iexact Hbor
    icases Hbor' with ⟨%a', #Htok₀, Hu⟩
    imod (LLBC.Iris.loanAddrTok_alloc_cofinite [ℓ₀_pl] a') with ⟨%ℓ₁_pl, %hnot_mem, #Htok₁⟩
    have hne_ℓ : ℓ₁_pl ≠ ℓ₀_pl := by simpa using hnot_mem
    obtain ⟨v_loc'', hupd''⟩ := llbcVal_exists_update_of_lookup (w := .borrowMut ℓ₁_pl u_llbc) hlook
    have hisLLBC_loc'' : v_loc''.isLLBC = Bool.true :=
      LLBC.Val.update_isLLBC hisLLBC_loc (by simpa [LLBC.Val.isLLBC] using hisLLBC_u) hupd''
    have hsz_eq : v_loc''.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd'' rfl
    let w_anon' : LLBC.Val := .borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))
    have hw_anon_llbc : w_anon'.isLLBC = Bool.true := rfl
    have hfresh_anon'' : (Ω.set loc v_loc'').get? (.anon u_anon) = none := by
      simpa [LLBC.Iris.RtStateLLBC.set_apply, hne_loc] using hfresh_anon
    imod (ghost_map_update v_loc'') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
    imod (ghost_map_insert (.anon u_anon) w_anon' hfresh_anon'') $$ Hloc₁ with ⟨Hloc₂, Hanon⟩
    imodintro
    isplitr [Hpt' Hanon]
    · iexists ((Ω.set loc v_loc'').set (.anon u_anon) w_anon')
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc'' hw_anon_llbc
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh_anon'').mpr
        isplitl []
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
            LLBC.Iris.ownValCellsNoAddr LLBC.Iris.ownValCells
          isplit; · ipureintro; trivial
          · iexists a'; iframe Htok₀ Htok₁
        · iapply Hclose_c $$ %v_loc''
          rw [hsz_eq]; iframe Hsz_c
          iapply Hclose_vh $$ %(.borrowMut ℓ₁_pl u_llbc) %v_loc'' []
          · ipureintro; exact ⟨rfl, hupd''⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; iexists a'; iframe Htok₁ Hu
    · iexists ℓ₁_pl, u_anon, v_loc''; iframe Hpt' Hanon; ipureintro; exact ⟨hne_ℓ, hupd''⟩
  | some a =>
    ihave Hbor' : (∃ a', (ℓ₀_pl ↦addr a') ∗ (a ↦cell .ptr a') ∗ LLBC.Iris.ownValCells γt a' u_llbc) $$ [Hbor]
    · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexact Hbor
    icases Hbor' with ⟨%a', #Htok₀, Hptr, Hu⟩
    imod (LLBC.Iris.loanAddrTok_alloc_cofinite [ℓ₀_pl] a') with ⟨%ℓ₁_pl, %hnot_mem, #Htok₁⟩
    have hne_ℓ : ℓ₁_pl ≠ ℓ₀_pl := by simpa using hnot_mem
    obtain ⟨v_loc'', hupd''⟩ := llbcVal_exists_update_of_lookup (w := .borrowMut ℓ₁_pl u_llbc) hlook
    have hisLLBC_loc'' : v_loc''.isLLBC = Bool.true :=
      LLBC.Val.update_isLLBC hisLLBC_loc (by simpa [LLBC.Val.isLLBC] using hisLLBC_u) hupd''
    have hsz_eq : v_loc''.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd'' rfl
    let w_anon' : LLBC.Val := .borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))
    have hw_anon_llbc : w_anon'.isLLBC = Bool.true := rfl
    have hfresh_anon'' : (Ω.set loc v_loc'').get? (.anon u_anon) = none := by
      simpa [LLBC.Iris.RtStateLLBC.set_apply, hne_loc] using hfresh_anon
    imod (ghost_map_update v_loc'') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
    imod (ghost_map_insert (.anon u_anon) w_anon' hfresh_anon'') $$ Hloc₁ with ⟨Hloc₂, Hanon⟩
    imodintro
    isplitr [Hpt' Hanon]
    · iexists ((Ω.set loc v_loc'').set (.anon u_anon) w_anon')
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc'' hw_anon_llbc
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh_anon'').mpr
        isplitl []
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
            LLBC.Iris.ownValCellsNoAddr LLBC.Iris.ownValCells
          isplit; · ipureintro; trivial
          · iexists a'; iframe Htok₀ Htok₁
        · iapply Hclose_c $$ %v_loc''
          rw [hsz_eq]; iframe Hsz_c
          iapply Hclose_vh $$ %(.borrowMut ℓ₁_pl u_llbc) %v_loc'' []
          · ipureintro; exact ⟨rfl, hupd''⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexists a'; iframe Htok₁ Hptr Hu
    · iexists ℓ₁_pl, u_anon, v_loc''; iframe Hpt' Hanon; ipureintro; exact ⟨hne_ℓ, hupd''⟩

private theorem llbcThread_reborrowMutBorrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {v_loc u_llbc : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ₀_pl : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ₀_pl u_llbc))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ₁_pl u_anon v_loc',
        ⌜ℓ₁_pl ≠ ℓ₀_pl ∧ v_loc.update vh (.borrowMut ℓ₁_pl u_llbc) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))))) :=
  LLBC.Iris.LUpd_bupd (llbcThread_reborrowMutBorrow_bupd hlook hnotShr)

private theorem state_reborrowMutBorrow_findSharedLoanVal?
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁.get? (.unnamed u) = none) (ℓ' : Loan) :
    (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' := by
  have h₁ : Ω₁.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr]) (by simp [Val.findSharedLoan?])
  have hamo₁ := (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd
    (hall.uniqueAbsIn h) (by simp [Val.countLoanShr])
  rw [State.findSharedLoanVal?_eq_of_set_no_loanShr hamo₁
    (fun w hw => by rw [hfreshAnon] at hw; cases hw) (by simp [Val.containsLoanShr]), h₁]

private theorem OwnValLoanFrac.rmb_destruct_borrowMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowMut ℓ v) u_llbc hv S_sym ⊢
      ∃ w_u, ⌜u_llbc = .borrowMut (L ℓ) w_u⌝ ∗ OwnValLoanFrac γt L S ρ fb fl v w_u hv S_sym := by
  dsimp only [OwnValLoanFrac]; exact .rfl

private theorem OwnValLoanFrac.rmb_of_borrowMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {ℓ : Loan} {v : Val} {w_u : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v w_u hv S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl (.borrowMut ℓ v) (.borrowMut (L ℓ) w_u) hv S_sym := by
  dsimp only [OwnValLoanFrac]; iintro H; iexists w_u; isplitl []
  · ipureintro; rfl
  · iexact H

private theorem reborrowMutBorrow_eval_eq_ret {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff}
    {h : Hole} {id_r : Ident} {ℓ₀ : Loan} {v : Val} {fb fl : FracMap}
    {u_llbc : LLBC.Val} {hv_r hu : DataVal}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hnotInAbs : h.insideAbs = Bool.false) (hroot : h.root = .id id_r)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (he : HoleOrValITree Ω_l h v f_v)
    (hρ_r : ρ.vars.lookup? (identKey id_r) = some hv_r)
    (hvl_hv : dataValLookup? hv_r (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl (.borrowMut ℓ₀ v) u_llbc hu S_sym ⊢
      ⌜f_v ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  cases he with
  | noneHole hnone _ =>
    obtain ⟨_, he_s⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hlook
    rw [he_s] at hnone; cases hnone
  | someHole hsome =>
    exact fml_ownValLoanFrac_to_ownValFrac.trans
      (OwnValFrac.wp_holeToITreeState_eq_ret (ρ := ρ) hnotInAbs hroot hlook hsome hρ_r hvl_hv)

private theorem state_reborrowMutBorrow_containsLoanShr_env
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} {u : Unnamed}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r') (ℓ' : Loan) :
    (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).get? id' = some w' ∧
        w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'; cases hc'
  · split at hg'
    · cases hg'
      have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr])
      have hcr : v_r.containsLoanShr ℓ' = Bool.true :=
        Val.containsLoanShr_iff_countLoanShr_pos.mpr
          (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')
      exact ⟨id_r, v_r, hget, hcr⟩
    · exact ⟨id', w', hg', hc'⟩

private theorem reborrowMutBorrow_update_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v_r v_r' v : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {ℓ₁_pl : LLBC.Loan}
    {v_llbc v_llbc' w_u : LLBC.Val} {hv_r hu : DataVal}
    (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r')
    (hns : vh.insideSharedValue = Bool.false)
    (hnot : v_r.containsLoan ℓ₁ = Bool.false) (hne0 : ℓ₀ ≠ ℓ₁)
    (hvl_llbc : v_llbc.lookup (toLLBCValHole vh) = some (.borrowMut (L ℓ₀) w_u))
    (hvl_hv : dataValLookup? hv_r vh = some hu)
    (hupd_llbc : v_llbc.update (toLLBCValHole vh) (.borrowMut ℓ₁_pl w_u) = some v_llbc') :
    let L' := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v_r v_llbc hv_r S_sym ⊢
      OwnValLoanFrac γt L' S ρ fb fl v_r' v_llbc' hv_r S_sym := by
  intro L'
  iintro Hvf_r
  ihave Hvf_r' := (OwnValLoanFrac.congr_loanMap_put_ne (ℓ_pl := ℓ₁_pl) hnot) $$ Hvf_r
  icases (OwnValLoanFrac.lookup_update_acc (L := L') hvl hns) $$ Hvf_r' with
    ⟨%u₁, %hu₁, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hl_u, %hh_u, %hfb_eq, %hfl_eq, _⟩, Hvf_u, Hclose⟩
  rw [hvl_llbc] at hl_u; cases hl_u
  rw [hvl_hv] at hh_u; cases hh_u
  have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne0]
  have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
  icases OwnValLoanFrac.rmb_destruct_borrowMut $$ Hvf_u with ⟨%w₁, %hw₁, Hvf_v⟩
  rw [← hL'0] at hw₁; cases hw₁
  ihave Hvf_new : OwnValLoanFrac (GF := GF) γt L' S ρ fb_u fl_u (.borrowMut ℓ₁ v) (.borrowMut ℓ₁_pl w_u) hu S_sym
    $$ [Hvf_v]
  · rw [← hL'1]; iapply (OwnValLoanFrac.rmb_of_borrowMut (L := L') (ℓ := ℓ₁)) $$ Hvf_v
  ihave Hres_ex := Hclose $$ %L' %S %ρ %(.borrowMut ℓ₁ v) %(.borrowMut ℓ₁_pl w_u) %hu %fb_u %fl_u %v_r' []
    Hvf_new
  · ipureintro; exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hres_ex with ⟨%v_llbc₁, %hv_r₁, ⟨%hu_llbc₁, %hu_hv₁⟩, Hres⟩
  rw [hupd_llbc] at hu_llbc₁; cases hu_llbc₁
  rw [dataValUpdate?_self hv_r vh hvl_hv] at hu_hv₁; cases hu_hv₁
  rw [← hfb_eq, ← hfl_eq]; iexact Hres

theorem stateRel_reborrowMutBorrow_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁.get? (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false)
    {S_sym_ext : SymCtx} :
    ⊢@{IProp GF} OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv))) Φ -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ ρ', ⌜ReorgWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ'⌝ ∗
          OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  cases hr_eq : h.root with
  | abs a i =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.borrowMut ℓ₀ v) at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some (.borrowMut ℓ₀ v) at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by
        rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd₁_eq : Ω₁ = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω₁ at hupd₁
        cases hupd₁; rfl
      subst hupd₁_eq
      have hne_u : id_r ≠ .unnamed u := by
        rintro rfl; simp [State.set_apply] at hfreshAnon
      have hno_bor : valHasNoBorrowMutAndLoans v_r = Bool.false :=
        valHasNoBorrowMutAndLoans_lookup_false hlook' rfl
      have hnb_r : v_r.isBot = Bool.false := by
        cases hvb : v_r.isBot with
        | false => rfl
        | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
      have hnot_ℓ₁_root : v_r.containsLoan ℓ₁ = Bool.false :=
        hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hne01 : ℓ₀ ≠ ℓ₁ := fun he => by
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook
        subst he; simp [Val.containsLoan] at hc
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      unfold OwnStateFrameAt
      iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
      icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes (not_containsBorrowShrRes_of_freshLoan hfreshLoan)) $$ Hst with
        ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      unfold OwnStateWith
      icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
        %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases OwnIdEntry.elim_borrowMut_or_loan hno_bor $$ Hid_r with
        ⟨%loc, %v_llbc, %hv_r, ⟨%hloc_some, %hρ_r⟩, Hpt, Hvf_r⟩
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose⟩
      icases ((BI.and_intro .rfl (reborrowMutBorrow_eval_eq_ret hnotInAbs hr_eq hlook he (hρ_r hnb_r) hvl_hv)).trans
        BI.persistent_and_sep_mp) $$ Hvf_u with ⟨Hvf_u, %hf_ret⟩
      irevert Hwp
      rw [hf_ret, LeanDev.ITree.bind_ret]
      iintro Hwp'
      icases OwnValLoanFrac.rmb_destruct_borrowMut $$ Hvf_u with ⟨%w_u, %hu_eq, Hvf_v'⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_v' with
        ⟨Hvf_v', %hm_v⟩
      subst hu_eq
      have hns_llbc := toLLBCValHole_insideSharedValue_of_insideShared hnotInShr
      ihave Hrmb := (llbcThread_reborrowMutBorrow (τ := τ) hvl_llbc hns_llbc) $$ Hpt
      imod Hrmb with ⟨%ℓ₁_pl, %u_anon, %v_llbc', ⟨%hne_ℓ, %hupd_llbc⟩, Hpt', Hanon⟩
      ihave Hvf_b := OwnValLoanFrac.rmb_of_borrowMut (L := L) (ℓ := ℓ₀) $$ Hvf_v'
      ihave Hres_b := Hclose $$ %L %S %ρ.vars %(.borrowMut ℓ₀ v) %(.borrowMut (L ℓ₀) w_u) %hu %fb_u %fl_u %v_r [] Hvf_b
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      ihave Hvf_r0' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r S_sym $$ [Hvf_r0]
      · rw [hfb_id, hfl_id]; iexact Hvf_r0
      let L' : Loan → LLBC.Loan := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
      let ρ' : SemEnv Eff := ρ.setVar (.anon u) hu
      have hne_key_u : identKey id_r ≠ .anon u := by
        cases id_r with
        | var _ => intro hc; cases hc
        | unnamed j => intro hc; cases hc; exact hne_u rfl
      ihave Hvf_r' := reborrowMutBorrow_update_ownVal (ρ := ρ.vars) hlook' hvu hvh_ns hnot_ℓ₁_root hne01
        hvl_llbc hvl_hv hupd_llbc $$ Hvf_r0'
      have hcon_ρ' : ∀ σ, Val.containsSym σ v_r' = Bool.true →
          ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) :=
        fun σ _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
      ihave Hvf_r'' := OwnValLoanFrac.congr_env hcon_ρ' $$ Hvf_r'
      let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if (u' == u) = Bool.true then some u_anon else uMap u'
      let fracs' : Ident → FracMap := fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty else fracsEnv id'
      let loanFracs' : Ident → FracMap := fun id' =>
        if (id' == .unnamed u) = Bool.true then FracMap.empty else loanFracsEnv id'
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then none else f_pool ℓ'
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hc)
        simp [L', hne]
      have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne01]
      have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
      have huMap'_id_r : idRtLoc? uMap' bMap id_r = some loc := by
        cases id_r with
        | var x => exact hloc_some
        | unnamed j =>
          have hju : j ≠ u := fun h => hne_u (congrArg Ident.unnamed h)
          simpa [idRtLoc?, uMap', hju] using hloc_some
      have hnb_r' : v_r'.isBot = Bool.false :=
        val_isBot_eq_of_update hlook' hvu rfl ▸ hnb_r
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (OwnIdEntry.mk_some_loc huMap'_id_r
          (fun _ => by
            simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_key_u, ↓reduceIte]
            exact hρ_r hnb_r)) $$ Hpt'
        · simp only [fracs', loanFracs', beq_false_of_ne hne_u, Bool.false_eq_true, ↓reduceIte]; iexact Hvf_r''
      ihave Hvf_u_new : OwnValLoanFrac (GF := GF) γt L' S ρ'.vars FracMap.empty FracMap.empty
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.borrowMut (L ℓ₀) (.loanMut ℓ₁_pl (toLLBCTy τ))) hu S_sym $$ []
      · rw [← hL'0]
        iapply (OwnValLoanFrac.rmb_of_borrowMut (L := L') (ℓ := ℓ₀))
        dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
        exact ⟨by rw [hL'1], sizeof_toLLBCTy τ, rfl, rfl⟩
      ihave Hw : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u)
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) $$ [Hanon Hvf_u_new]
      · iapply (OwnIdEntry.mk_some_loc (uMap := uMap') (bMap := bMap) (fracs := fracs') (loanFracs := loanFracs')
          (id := .unnamed u) (loc := .anon u_anon) (hv := hu) (by simp [idRtLoc?, uMap'])
          (fun _ => by simp [identKey, ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ [Hanon]
        · unfold LLBC.Iris.pointsToAnon; iexact Hanon
        · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]; iexact Hvf_u_new
      ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool]
      · iapply (shrTokBag_clear_single_congr_loanMap ℓ₁ hls hcov
          (fun ℓ' hne => by dsimp only [L']; simp [beq_false_of_ne hne])) $$ Hpool
      have hfind_st := fun ℓ' => state_reborrowMutBorrow_findSharedLoanVal? (τ := τ)
        hwf.wf.allUniqueAbs hwf.uniqueLoanShr hnotInShr hlook hupd hfreshAnon ℓ'
      have hfold_eq : foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env fracs' =
          foldEnvFrac Ω_l.env fracsEnv := by
        have hfr_eq : fracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id' :=
          funext fun id' => by
            by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [fracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move fracsEnv FracMap.empty (fracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hfold_loan_eq : foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env
          loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv := by
        have hfr_eq : loanFracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then loanFracsEnv id_r else loanFracsEnv id' :=
          funext fun id' => by
            by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [loanFracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move loanFracsEnv FracMap.empty (loanFracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hcs_env := state_reborrowMutBorrow_containsLoanShr_env (τ := τ) (u := u) hg_eq hlook' hvu
      have hclm_imp : ∀ ℓ', ℓ' ≠ ℓ₁ →
          ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).containsLoanMut ℓ' →
          Ω_l.containsLoanMut ℓ' := by
        rintro ℓ' hne (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
        · simp only [State.set_apply] at hg'; split at hg'
          · cases hg'; simp [Val.containsLoanMut, beq_false_of_ne hne] at hc'
          · split at hg'
            · cases hg'
              rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_w
              · exact .inl ⟨id_r, v_r, hg_eq, hc_old⟩
              · exact .inl ⟨id_r, v_r, hg_eq, mv_containsLoanMut_of_lookup hlook' (by simpa [Val.containsLoanMut] using hc_w)⟩
            · exact .inl ⟨id', w', hg', hc'⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_mono : ∀ ℓ', ℓ' ≠ ℓ₁ → Ω_l.containsLoan ℓ' →
          ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).containsLoan ℓ' := by
        intro ℓ' hne1 hc
        by_cases h0 : ℓ' = ℓ₀
        · subst h0; exact .inl ⟨.unnamed u, _, State.set_self _ _ _, by simp [Val.containsLoan]⟩
        · rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              refine .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], ?_⟩
              rw [val_containsLoan_of_update hlook' hvu
                (by simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne hne1])]
              exact hcz
            · have hnu : id₀ ≠ .unnamed u := by
                rintro rfl
                have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
                  rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                rw [hfreshAnon] at hg1; cases hg1
              exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
          · exact .inr ⟨B, hB, hcB⟩
      have hq_ℓ : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan hfreshLoan (hqt ℓ₁ q hq).1)
      have h_sym_ρ' : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := by
        intro σ; simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
      have hsb_perm : (stateValSymBs ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))).Perm
          (stateValSymBs Ω_l) :=
        stateValSymBs_move_perm hg_eq hfreshAnon (by
          simpa [valAllSymBs] using valAllSymBs_perm_of_update hlook' hvu (.refl _))
      iapply LLBC.Iris.LUpd_intro
      iexists ρ'
      isplitl []
      · ipureintro
        exact ReorgWF.preserves_reborrowMutBorrow hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty
          hnotInShr hnotInAbs h_sym_ρ'
      isplitr [Hwp']
      · iexists L', S, S_sym, uMap', fracs', loanFracs', fracsReq, fracsOut, f_pool', ls_pool
        isplitl []
        · ipureintro
          exact extSymCtxPin_update_set hpin hupd
            (fun σ _ hnv => Bool.eq_false_iff.mpr fun hc =>
              hnv (EnvStateITree.containsValsSym_of_lookup hlook hc))
            (fun _ _ _ => rfl)
        isplitl []
        · ipureintro
          have h_abs_eq : ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).abs = Ω_l.abs := rfl
          have hft_ne : ∀ ℓ', ℓ' ≠ ℓ₁ →
              f_pool'.add ((foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env fracs').add
                (foldAbsFrac Ω_l.abs fracsOut)) ℓ' =
              f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
            dsimp only [FracMap.add]; rw [hfold_eq]; simp [f_pool', hne]
          refine ⟨hnd, (hsb_perm.nodup_iff.mpr hsb_nd), (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)),
            hproj_some, hls, (fun ℓ' hs => hcov ℓ' (by by_cases he : ℓ' = ℓ₁; subst he; simp [f_pool'] at hs; simpa [f_pool', he] using hs)),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro ℓ' hc'
            have hcl_old : Ω_l.containsLoanShr ℓ' := hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr
            have hne : ℓ' ≠ ℓ₁ := fun he => by
              subst he; rcases hcl_old with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
              · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
              · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
            simpa [f_pool', hne] using hpool_res ℓ' hcl_old
          · intro ℓ' hex
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; obtain ⟨id', w', hg', hc'⟩ := hcs_env ℓ' hex; exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
            rw [h_abs_eq, hft_ne ℓ' hne, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex)
          · intro ℓ' B hB hc'
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
            rw [h_abs_eq, hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
          · intro ℓ' q hq
            have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
            rw [h_abs_eq, hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
            refine ⟨?_, fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
            rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
            · by_cases hid : id₀ = id_r
              · subst hid; rw [hg_eq] at hg₀; cases hg₀
                exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
                  val_containsBorrowShrRes_of_update_imp hlook' hvu id hcz⟩
              · have hnu : id₀ ≠ .unnamed u := by
                  rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                  rw [hfreshAnon] at hg1; cases hg1
                exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
            · exact .inr ⟨B, hB, hcB⟩
          · intro ℓ' hs
            by_cases h' : ℓ' = ℓ₁
            · subst h'; dsimp only [FracMap.add] at hs
              rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ] at hs
              simp [f_pool', optQpAdd] at hs
            · rw [h_abs_eq, hft_ne ℓ' h'] at hs; exact hS ℓ' hs
          · intro ℓ' v_s hfs; rw [hfind_st ℓ'] at hfs
            obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
            refine ⟨u_pl, hv_s, hs, hns, (hm.congr_loanMap fun ℓ_c hc_c => ?_).congr_env
              fun σ _ => (h_sym_ρ' σ).symm⟩
            exact (hL'_fresh ℓ_c (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hfs hc_c)).symm
          · intro ℓ' u_pl hv_s hq hs
            obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
            exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find h_sym_ρ' hfind_st hew⟩
          · intro ℓ' ℓ_pl hLe
            obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
            have hne1 : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hcl)
            exact ⟨hcl_mono ℓ' hne1 hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
              fun hc => hnmut (hclm_imp ℓ' hne1 hc), by rw [hL'_fresh ℓ' hcl]; exact hLeq⟩
          · exact hS_ext
        isplitl [Hw Hid' Hrest]
        · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).env =
              Iris.Std.PartialMap.insert (M := StateF) (Ω_l.set id_r v_r').env (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) from rfl]
          iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).2
          isplitl [Hw]; · iexact Hw
          dsimp only [State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
          isplitl [Hid']; · iexact Hid'
          iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
          · cases hdel
          · rename_i hne_id
            have hne_id' : id' ≠ id_r := Ne.symm hne_id
            have hnu' : id' ≠ .unnamed u := by
              rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by rw [State.set_ne _ _ hne_id']; exact hdel
              rw [hfreshAnon] at hg1; cases hg1
            have hbw : w'.isBot = Bool.false → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
              intro _
              have hne_k : identKey id' ≠ .anon u := by
                cases id' with
                | var _ => intro hc; cases hc
                | unnamed j => intro hc; cases hc; exact hnu' rfl
              simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_k]
            have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)
            have h2 : OwnIdEntry (GF := GF) γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_env hbw fun σ _ => (h_sym_ρ' σ).symm
            have h3 : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
                OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracsEnv loanFracsEnv id' w' :=
              OwnIdEntry.congr_uMap fun u' heq => by subst heq; have hu_ne : u' ≠ u := fun h' => hnu' (congrArg Ident.unnamed h'); simp [uMap', hu_ne]
            exact ((h1.trans h2).trans h3).trans (OwnIdEntry.congr_frac (by simp [fracs', hnu'])
              (by simp [loanFracs', hnu']))
        isplitl [Habs]
        · rw [show ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).abs = Ω_l.abs from rfl]
          iapply (OwnAbsList.congr_env (ρ := ρ) (ρ' := ρ') fun B _ => rfl)
          iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ'
            (.inr ⟨B, hB, hc⟩)) $$ Habs
        · isplitl [Hpool']
          · iexact Hpool'
          · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
      · iexact Hwp'

-- @@REGION sr-mut END

-- @@REGION sr-shr BEGIN
/-! ### `freshSharedLoan` (Guarded) -/

private theorem val_containsBorrowShrRes_of_findSharedLoan? {z w : Val} {ℓ₀ ℓ : Loan}
    (hf : z.findSharedLoan? ℓ₀ = some w) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hf; exact ih hf
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h0 : z₀.findSharedLoan? ℓ₀ with
    | some w₀ => rw [h0] at hf; cases hf; simp [Val.containsBorrowShrRes, ih₀ h0]
    | none => rw [h0] at hf; simp [Val.containsBorrowShrRes, ih₁ hf]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases h' : ℓ' = ℓ₀
    · subst h'; simp at hf; subst hf; exact hc
    · simp [beq_false_of_ne h'] at hf; exact ih hf

private theorem evalVal_congr_fresh_findSharedLoanVal?
    {Ω Ω' : State} {ρ : DataEnv} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hu : Ω.UniqueLoanShr)
    (hne_find : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    {w : Val} {hv? : Option DataVal}
    (hc : w.containsBorrowShrRes ℓ = Bool.false) (hev : EvalValData Ω ρ w hv?) :
    EvalValData Ω' ρ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ' τ => exact .loanMut ℓ' τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hc
    exact .pair (ih₀ hc.1) (ih₁ hc.2)
  | left τ _ ih => exact .left τ (ih hc)
  | right τ _ ih => exact .right τ (ih hc)
  | borrowMut ℓ' _ ih => exact .borrowMut ℓ' (ih hc)
  | loanShr ℓ' _ ih => exact .loanShr ℓ' (ih hc)
  | @borrowShr ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩⟩)
    exact .borrowShr τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)
  | @borrowRes ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz hcw)⟩⟩)
    exact .borrowRes τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)

private theorem hole_absId?_none_of_insideAbs_false :
    ∀ {h : Hole}, h.insideAbs = Bool.false → h.absId? = none
  | .id _, _ => rfl
  | .abs _ _, h => by simp [Hole.insideAbs] at h
  | .step h' _, h => hole_absId?_none_of_insideAbs_false (h := h') h

private theorem state_freshSharedLoan_findSharedLoanVal?
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hu_r : Ω_r.UniqueLoanShr)
    (hnotShr : h.insideSharedValue = Bool.false) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r) :
    Ω_r.findSharedLoanVal? ℓ = some v ∧
      ∀ ℓ', ℓ' ≠ ℓ → Ω_r.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  refine ⟨?_, fun ℓ' hne => ?_⟩
  · have hlook_r := State.lookup_of_update hupd
    have huniq_r : h.UniqueAbsIn Ω_r := by
      unfold Hole.UniqueAbsIn; rw [hole_absId?_none_of_insideAbs_false hnotAbs]; trivial
    exact State.findSharedLoanVal?_of_lookup (hu_r ℓ) hlook_r huniq_r (by simp [Val.findSharedLoan?])
  · exact update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr, hne])
      (by simp [Val.findSharedLoan?, beq_false_of_ne hne.symm])

theorem val_containsLoanShr_of_findSharedLoan? {z w : Val} {ℓ : Loan}
    (hz : z.findSharedLoan? ℓ = some w) : z.containsLoanShr ℓ = Bool.true := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hz
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hz; simp [Val.containsLoanShr, ih hz]
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hz
    cases h0 : z₀.findSharedLoan? ℓ with
    | some w₀ => rw [h0] at hz; cases hz; simp [Val.containsLoanShr, ih₀ h0]
    | none => rw [h0] at hz; simp [Val.containsLoanShr, ih₁ hz]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hz
    by_cases h' : ℓ' = ℓ
    · subst h'; simp [Val.containsLoanShr]
    · simp [beq_false_of_ne h'] at hz; simp [Val.containsLoanShr, ih hz]

private theorem state_freshSharedLoan_containsLoanShr_env
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole} {ℓ ℓ' : Loan}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hvu : v_r.update vh (.loanShr ℓ v) = some v_r') (hne : ℓ' ≠ ℓ) :
    (∃ id' w', (Ω_l.set id_r v_r').get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'
    have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr, hne])
    exact ⟨id_r, v_r, hget, Val.containsLoanShr_iff_countLoanShr_pos.mpr
      (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')⟩
  · exact ⟨id', w', hg', hc'⟩

private theorem evalVal_of_canTakeImmBor_match_shr {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {qTargets : FracMap}
    {Ω_l : State} {ρ : DataEnv} (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ∀ {v : Val} {u_pl : LLBC.Val} {hu : DataVal},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBCShr L S ρ v u_pl hu S_sym → EvalValData Ω_l ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .rawPtr bi off τ, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .symB σ τ, _, _, _, _, hm => by rcases hm with ⟨_, hm_eq, _⟩; rw [← hm_eq]; exact .symB σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match_shr (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match_shr (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match_shr hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match_shr hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match_shr (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_shr (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [Val.canTakeImmBor] at hcan

private theorem evalVal_of_canTakeImmBor_match {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {qTargets : FracMap}
    {Ω_l : State} {ρ : DataEnv} (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ∀ {v : Val} {u_pl : LLBC.Val} {hu : DataVal},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBCOwn L S ρ v u_pl hu S_sym → EvalValData Ω_l ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .rawPtr bi off τ, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .symB σ τ, _, _, _, _, hm => by rcases hm with ⟨_, hm_eq, _⟩; rw [← hm_eq]; exact .symB σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_shr (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [Val.canTakeImmBor] at hcan

private theorem shrTokBag_deposit_fresh_single {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan) {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {u_pl : LLBC.Val} {hu : DataVal} {q : Qp}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_pl, hu)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ') :
    let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
    shrTokBag (GF := GF) γt L S f_pool ls_pool -∗
      (ℓ_pl ↦shr[γt]{q} u_pl) -∗ (ℓ_pl ↦addr a) -∗
      shrTokBag γt L' S' ((FracMap.single ℓ (ShrFrac.const q)).add f_pool') (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) := by
  intro f_pool'
  iintro Hpool Hshr Haddr
  ihave Hpool₁ := (shrTokBag_clear_single_congr_loanMap ℓ hls hcov hL_ne) $$ Hpool
  ihave Hpool₂ : shrTokBag (GF := GF) γt L' S' f_pool' ls_pool $$ [Hpool₁]
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ his => by
      have hne : ℓ' ≠ ℓ := by rintro rfl; simp at his
      exact (hS_ne ℓ' hne).symm) $$ Hpool₁
  ihave Hopt : optShrTok (GF := GF) γt L' S' ℓ (some (ShrFrac.const q)) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a, u_pl, hu
    isplitl []
    · ipureintro; exact hS_ℓ
    · rw [hL_ℓ]
      isplitl [Hshr]
      · iapply (shrLoanTokFrac_const_equiv γt ℓ_pl q u_pl).mpr; iexact Hshr
      · iexact Haddr
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' his =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ; subst he; simp [f_pool'] at his; simp [f_pool', he] at his; exact his)
  iapply (shrTokBag_deposit_single γt L' S' ℓ (ShrFrac.const q) hls hcov') $$ [Hopt Hpool₂]
  iframe Hopt Hpool₂

private theorem llbcThread_update_loanShr_payload {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u_own u_shr : LLBC.Val} {vh : LLBC.ValHole} {ℓ_pl : LLBC.Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ_pl u_own))
    (hupd : v_loc.update vh (.loanShr ℓ_pl u_shr) = some v_loc')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hrel : LLBC.ShareRel u_own u_shr) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ LLBC.Iris.LUpd γt E (loc ↦llbc[γt] v_loc') := by
  have hwf_loc : v_loc.isLLBC = Bool.true → v_loc'.isLLBC = Bool.true := fun hll_loc =>
    have hll_own : u_own.isLLBC = Bool.true := by
      simpa [LLBC.Val.isLLBC] using LLBC.Val.lookup_isLLBC hll_loc hlook
    have hll_shr : u_shr.isLLBC = Bool.true := (shareRel_isLLBC_eq hrel).trans hll_own
    LLBC.Val.update_isLLBC hll_loc (by simpa [LLBC.Val.isLLBC] using hll_shr) hupd
  have Hstep :
      ⊢@{IProp GF} LLBC.Iris.locCells γt loc v_loc -∗ (emp : IProp GF) ==∗
        LLBC.Iris.locCells γt loc v_loc' ∗ emp := by
    have hsz_eq : v_loc'.sizeof = v_loc.sizeof :=
      LLBC.Val.update_sizeof_eq hlook hupd (by simpa [LLBC.Val.sizeof] using hrel.sizeof_eq)
    iintro Hc _
    ieval (unfold LLBC.Iris.locCells) at Hc
    icases Hc with ⟨Hsz, Hv_root⟩
    icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv_root with ⟨%a?, _, Hloan, Hclose_v⟩
    imodintro
    isplitl [Hsz Hloan Hclose_v]
    · unfold LLBC.Iris.locCells; rw [hsz_eq]; iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ_pl u_shr) %v_loc' []
      · ipureintro; exact ⟨by simpa [LLBC.Val.sizeof] using hrel.sizeof_eq, hupd⟩
      · cases a? <;> (dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr, LLBC.Iris.ownValCells]; iexact Hloan)
    · itrivial
  unfold LLBC.Iris.LUpd
  iintro Hpt Hth
  imod (LLBC.Iris.llbcThread_update_loc_bupd (P := iprop(emp)) (Q := iprop(emp)) hwf_loc Hstep) $$
    Hth Hpt [] with ⟨Hth, Hpt', _⟩
  · itrivial
  imodintro; iframe Hth Hpt'

private theorem stateValSymBs_set_perm {Ω_l : State} {id_r : Ident} {v_r v_r' : Val}
    (hget : Ω_l id_r = some v_r) (hp : (valAllSymBs v_r').Perm (valAllSymBs v_r)) :
    (stateValSymBs (Ω_l.set id_r v_r')).Perm (stateValSymBs Ω_l) := by
  have h1 : (stateEnvSymBs (Ω_l.set id_r v_r').env).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_insert_delete
  have h2 : (stateEnvSymBs Ω_l.env).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r)) :=
    stateEnvSymBs_delete hget
  exact ((h1.trans (hp.append_right _)).trans h2.symm).append_right _

private theorem valContainsSymB_of_valContainsOwnedSymB {σ : SymId} :
    ∀ {v : Val}, valContainsOwnedSymB σ v = Bool.true → valContainsSymB σ v = Bool.true := by
  intro v; induction v with
  | symB _ _ => intro h; simpa [valContainsOwnedSymB, valContainsSymB] using h
  | pair a b iha ihb =>
    intro h; simp only [valContainsOwnedSymB, Bool.or_eq_true] at h
    simp only [valContainsSymB, Bool.or_eq_true]
    exact h.imp iha ihb
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro h; simpa [valContainsOwnedSymB, valContainsSymB] using ih h
  | _ => intro h; cases h

private theorem shareSymRel_shrOrig_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ σ sr, S_sym σ = some sr → ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig := by
  intro σ sr hσ
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨_, u_shr, shr, h1, h2, _⟩ := hrel.1 σ hc
    rw [h1] at hσ; cases hσ; exact ⟨.shared u_shr shr, h2, rfl⟩
  · have hf : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr hc
    exact ⟨sr, (hrel.2 σ hf).trans hσ, rfl⟩

private theorem shareSymRel_none_iff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : SymId) : S_sym σ = none ↔ S_sym' σ = none := by
  constructor
  · intro hnone
    by_cases hc : valContainsOwnedSymB σ v = Bool.true
    · obtain ⟨_, _, _, h1, _⟩ := hrel.1 σ hc; rw [h1] at hnone; cases hnone
    · exact (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hnone
  · intro hnone'
    by_cases hc : valContainsOwnedSymB σ v = Bool.true
    · obtain ⟨_, _, _, _, h2, _⟩ := hrel.1 σ hc; rw [h2] at hnone'; cases hnone'
    · rw [← hrel.2 σ (Bool.eq_false_iff.mpr hc)]; exact hnone'

private theorem shareSymRel_isSome {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : SymId} (hs : (S_sym σ).isSome = Bool.true) :
    (S_sym' σ).isSome = Bool.true := by
  cases hσ : S_sym σ with
  | none => simp [hσ] at hs
  | some sr => obtain ⟨sr', hσ', _⟩ := shareSymRel_shrOrig_eq hrel σ sr hσ; simp [hσ']

private theorem shareSymRel_not_mem_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : SymId} (hnot : σ ∉ valAllSymBs v) : S_sym' σ = S_sym σ := by
  apply hrel.2 σ
  cases hc : valContainsOwnedSymB σ v
  · rfl
  · exact False.elim (hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB hc)))

private theorem symRawShrBagOf_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (xs : List SymId),
      symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt S_sym' xs
  | [] => .rfl
  | σ :: xs => by
    dsimp only [symRawShrBagOf]
    refine BI.sep_mono ?_ (symRawShrBagOf_of_shareSymRel hrel xs)
    cases hσ : S_sym σ with
    | none => exact BI.false_elim
    | some sr =>
      obtain ⟨sr', hσ', heq⟩ := shareSymRel_shrOrig_eq hrel σ sr hσ
      rw [hσ']; dsimp only; rw [heq]

private theorem projShrAtom_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : SymId) (τ : Ty) (R : List RegionVar) :
    projShrAtom (GF := GF) γt S_sym σ τ R ⊣⊢ projShrAtom γt S_sym' σ τ R := by
  dsimp only [projShrAtom]
  cases hσ : S_sym σ with
  | none =>
    have hσ' := (shareSymRel_none_iff hrel σ).mp hσ
    rw [hσ']; exact .rfl
  | some sr =>
    obtain ⟨sr', hσ', _, heq⟩ := hrel.projResShr_equiv σ τ sr hσ
    rw [hσ']; exact heq

private theorem projMutAtom_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : SymId) (τ : Ty) (R : List RegionVar) (hv : DataVal) :
    projMutAtom (GF := GF) γt S_sym σ τ R hv ⊣⊢ projMutAtom γt S_sym' σ τ R hv := by
  dsimp only [projMutAtom]
  cases hσ : S_sym σ with
  | none =>
    have hσ' := (shareSymRel_none_iff hrel σ).mp hσ
    rw [hσ']; exact .rfl
  | some sr =>
    obtain ⟨sr', hσ', _, heq⟩ := hrel.projResMut_equiv σ τ sr hv hσ
    rw [hσ']; exact heq

private theorem absProjShrInputs_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (ps : List AbsProj),
      absProjShrInputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrInputs γt S_sym' ps
  | [] => .rfl
  | .projLoans σ τ R :: ps =>
    BI.sep_congr (projShrAtom_equiv_of_shareSymRel hrel σ τ R)
      (absProjShrInputs_equiv_of_shareSymRel hrel ps)
  | .projBorrows _ _ _ :: ps | .pendingProjLoans _ _ _ :: ps
  | .pendingProjBorrows _ _ _ :: ps | .keyPres _ _ _ :: ps =>
    absProjShrInputs_equiv_of_shareSymRel hrel ps

private theorem absProjShrOutputs_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (ps : List AbsProj),
      absProjShrOutputs (GF := GF) γt S_sym ps ⊣⊢ absProjShrOutputs γt S_sym' ps
  | [] => .rfl
  | .projBorrows σ τ R :: ps =>
    BI.sep_congr (projShrAtom_equiv_of_shareSymRel hrel σ τ R)
      (absProjShrOutputs_equiv_of_shareSymRel hrel ps)
  | .projLoans _ _ _ :: ps | .pendingProjLoans _ _ _ :: ps
  | .pendingProjBorrows _ _ _ :: ps | .keyPres _ _ _ :: ps =>
    absProjShrOutputs_equiv_of_shareSymRel hrel ps

private theorem absProjMutInputs_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutInputs γt S_sym' ps hvs
  | [], [] | [], _ :: _ => .rfl
  | .projLoans σ τ R :: ps, hvs => by
    dsimp only [absProjMutInputs]
    cases giveBackDataTy? R τ with
    | none => exact absProjMutInputs_equiv_of_shareSymRel hrel ps hvs
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        exact BI.sep_congr (projMutAtom_equiv_of_shareSymRel hrel σ τ R hv)
          (absProjMutInputs_equiv_of_shareSymRel hrel ps hvs')
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutInputs_equiv_of_shareSymRel hrel ps hvs

private theorem absProjMutOutputs_equiv_of_shareSymRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym ps hvs ⊣⊢ absProjMutOutputs γt S_sym' ps hvs
  | [], [] | [], _ :: _ => .rfl
  | .projBorrows σ τ R :: ps, hvs => by
    dsimp only [absProjMutOutputs]
    cases giveBackDataTy? R τ with
    | none => exact absProjMutOutputs_equiv_of_shareSymRel hrel ps hvs
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        exact BI.sep_congr (projMutAtom_equiv_of_shareSymRel hrel σ τ R hv)
          (absProjMutOutputs_equiv_of_shareSymRel hrel ps hvs')
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutOutputs_equiv_of_shareSymRel hrel ps hvs

private theorem OwnAbsEntry.of_shareSymRel {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {q_req f_out : FracMap} {A : RegionAbs} {v : Val}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (hkp : ∀ ℓ σ_old τ_kp, AbsProj.keyPres ℓ σ_old τ_kp ∈ A.projs → σ_old ∉ valAllSymBs v) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym' ρ q_req f_out A := by
  dsimp only [OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hpure, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact hpure
  iframe Hraw Hpsh Hpmh
  dsimp only [InterpAbs]
  icases Hinterp with ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi
    ihave Hpsi0 := (absProjShrInputs_equiv_of_shareSymRel (γt := γt) hrel A.projs).2 $$ Hpsi
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply (absProjShrOutputs_equiv_of_shareSymRel (γt := γt) hrel A.projs).1 $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    ihave Hpmut0 := (absProjMutInputs_equiv_of_shareSymRel (γt := γt) hrel A.projs (loanHVs.drop A.numLoansMut)).2 $$ Hpmut
    ihave Hpsi0 := (absProjShrInputs_equiv_of_shareSymRel (γt := γt) hrel A.projs).2 $$ Hpsi
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut0 Hpm Hshr Hraw Hpsh Hpsi0 with
      ⟨%retHVs, %ls_out, %hout, HΨ, Hkp, Hpout, Hshr_out, Hpso⟩
    imodintro; iexists retHVs, ls_out; isplitl []; · ipureintro; exact hout
    iframe HΨ Hshr_out
    isplitl [Hkp]
    · iapply (absMutBorrowOutputsWithKP_congr_symCtx fun ℓ σ_old τ_kp hm =>
        shareSymRel_not_mem_eq hrel (hkp ℓ σ_old τ_kp hm)) $$ Hkp
    isplitl [Hpout]
    · iapply (absProjMutOutputs_equiv_of_shareSymRel (γt := γt) hrel A.projs (retHVs.drop A.numBorrowsMut)).1 $$ Hpout
    · iapply (absProjShrOutputs_equiv_of_shareSymRel (γt := γt) hrel A.projs).1 $$ Hpso

private theorem OwnAbsList.of_shareSymRel {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ : SemEnv Eff} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    {v : Val}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (hkp : ∀ A ∈ abs, ∀ ℓ σ_old τ_kp, AbsProj.keyPres ℓ σ_old τ_kp ∈ A.projs → σ_old ∉ valAllSymBs v) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt M L S S_sym' ρ fracsReq fracsOut abs := by
  dsimp only [OwnAbsList]
  refine BI.BigSepL.bigSepL_mono fun {_ A} hget => ?_
  exact OwnAbsEntry.of_shareSymRel hrel (hkp A (List.mem_of_getElem? hget))

private theorem valContainsSymB_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) : σ ∈ valAllSymBs v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simpa [valAllSymBs] using ih (by simpa [Val.findSharedLoan?] using hf)
  | loanShr ℓ' a ih =>
    simp only [Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [valAllSymBs] using hm
    · simpa [valAllSymBs] using ih hf
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [valAllSymBs, iha hfa]
    | none => rw [hfa] at hf; simp [valAllSymBs, ihb hf]

private theorem valContainsOwnedSymB_false_of_findSharedLoan? {v w : Val} {ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v = Bool.true) (hf : v.findSharedLoan? ℓ' = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr _ _ => rfl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    exact ih hlin (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hnd := List.nodup_append.mp (of_decide_eq_true hlin)
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true hnd.1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true hnd.2.1
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ' with
    | some _ =>
      rw [hfa] at hf; cases hf
      have hnb : valContainsOwnedSymB σ b = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        hnd.2.2 _ (valContainsSymB_of_findSharedLoan? hfa hm)
          _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB ho)) rfl
      simp [valContainsOwnedSymB, iha hlin_a hfa, hnb]
    | none =>
      rw [hfa] at hf
      have hna : valContainsOwnedSymB σ a = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        hnd.2.2 _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB ho))
          _ (valContainsSymB_of_findSharedLoan? hf hm) rfl
      simp [valContainsOwnedSymB, hna, ihb hlin_b hf]

private theorem valContainsOwnedSymB_false_of_lookup_findSharedLoan?
    {v_r v w : Val} {vh : ValHole} {ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v_r = Bool.true)
    (hlook : v_r.lookup vh = some v) (hns : vh.insideSharedValue = Bool.false)
    (hf : v_r.findSharedLoan? ℓ' = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v_r generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr ℓ₀ a =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; rfl
    · rw [insideSharedValue_prepend] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.true_or, Bool.false_or] at hlook hns
      all_goals try contradiction
      all_goals cases hlook
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact valContainsOwnedSymB_false_of_findSharedLoan? hlin hf hm
    · rw [insideSharedValue_prepend] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.false_or] at hlook hns <;> try contradiction
      all_goals exact ih hlin hlook hns (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hnd := List.nodup_append.mp (of_decide_eq_true hlin)
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true hnd.1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true hnd.2.1
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact valContainsOwnedSymB_false_of_findSharedLoan? hlin hf hm
    · rw [insideSharedValue_prepend] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.false_or] at hlook hns <;> try contradiction
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hfa : a.findSharedLoan? ℓ' with
        | some _ => rw [hfa] at hf; cases hf; exact iha hlin_a hlook hns hfa
        | none =>
          rw [hfa] at hf
          exact Bool.eq_false_iff.mpr fun ho =>
            hnd.2.2 _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
              (valContainsSymB_of_valContainsOwnedSymB ho)))
              _ (valContainsSymB_of_findSharedLoan? hf hm) rfl
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hfa : a.findSharedLoan? ℓ' with
        | some _ =>
          rw [hfa] at hf; cases hf
          exact Bool.eq_false_iff.mpr fun ho =>
            hnd.2.2 _ (valContainsSymB_of_findSharedLoan? hfa hm)
              _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                (valContainsSymB_of_valContainsOwnedSymB ho))) rfl
        | none => rw [hfa] at hf; exact ihb hlin_b hlook hns hf

theorem stateRel_freshSharedLoan_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {ℓ : Loan}
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l) (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false)
    (haddr : holeHasLLBCAddr h = Bool.true) {S_sym_ext : SymCtx} :
    ⊢@{IProp GF}
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt E
        iprop(⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext) := by
  cases hr_eq : h.root with
  | abs _ _ =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some v at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some v at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd_eq : Ω_r = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω_r at hupd₁; cases hupd₁; rfl
      have hwf' : ReorgWF Ω_r ρ :=
        ReorgWF.preserves_freshSharedLoan hwf hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
          hnotInShr hnotInAbs haddr
      have hnot_ℓ_root : v_r.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hnot_ℓ_v : v.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook
      have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
        cases hcb : v.containsBorrowShrRes ℓ with
        | false => rfl
        | true => exact False.elim (by have := valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact hcb); rw [hnot_ℓ_v] at this; cases this)
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      have hno_br_st : ¬ Ω_l.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfreshLoan
      have hno_ls_env : ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true :=
        fun ⟨id, w, hg, hc⟩ => hfreshLoan (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩)
      unfold OwnStateFrameAt
      iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
      icases (OwnStateWith.fracs_none_of_not_containsBorrowShrRes hno_br_st) $$ Hst with
        ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      icases (OwnStateWith.loanFracs_none_of_not_env_containsLoanShr hno_ls_env) $$ Hst with
        ⟨Hst, ⟨%hfl_ℓ, _⟩⟩
      unfold OwnStateWith
      icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
        %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hopt, Hvf_r⟩
      obtain ⟨loc, hloc_is, hha_llbc⟩ := holeHasLLBCAddr_spec haddr hr_eq hlook'
        (by cases id_r <;> simp [hvar_ok]) hno_r
      have hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hcb => by
        cases hq_eq : qTargets ℓ' with
        | none => rfl
        | some q =>
          exact absurd (hwf.envBorrowsHaveLoan id_r v_r ℓ' hg_eq (containsBorrowShrRes_of_val_lookup hlook' hcb))
            (hqt ℓ' q hq_eq).2.1
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb, %hfl, _⟩, Hvf_u, Hclose⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_u with
        ⟨Hvf_u, %hm_v⟩
      have hev_v : EvalValData Ω_l ρ.vars v (some hu) := evalVal_of_canTakeImmBor_match hagree hcan hq_v hm_v
      ihave Hres_b := Hclose $$ %L %S %ρ.vars %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      rw [← hfb, ← hfl]
      have Hpt_eq : optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id_r) v_llbc = (loc ↦llbc[γt] v_llbc) := by
        rw [hloc_is]; rfl
      ihave Hpt : loc ↦llbc[γt] v_llbc $$ [Hopt]
      · rw [← Hpt_eq]; iexact Hopt
      have hlin_vr : valSymBLinear v_r = Bool.true := by
        dsimp only [valSymBLinear]
        apply decide_eq_true
        dsimp only [stateValSymBs] at hsb_nd
        have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
        exact (List.nodup_append.mp (List.nodup_append.mp hdel).1).1
      have hns_llbc := toLLBCValHole_insideSharedValue_of_insideShared hnotInShr
      ihave Hpin := (llbcThread_pin_holeAddr_LUpd hvl_llbc hha_llbc hns_llbc) $$ Hpt
      imod Hpin with ⟨Hpt, %a, #Hha⟩
      ihave Hcr := (reorg_create_shr_loan_keyed hvl_llbc hns_llbc) $$ Hha Hpt
      imod Hcr with ⟨%ℓ_pl, %u_shr, %v_llbc_own, ⟨%hk, %hupd_own⟩, Hpt_own, #Haddr_tok, Hshr_tok⟩
      have hrel := hk.to_shareRel
      obtain ⟨v_llbc', hupd_llbc, _⟩ := LLBC.Val.update_lookup_self v_llbc (toLLBCValHole (holeToValHole h)) hvl_llbc (.loanShr ℓ_pl u_shr)
      have hvl_own := LLBC.Val.lookup_of_update hupd_own
      have hupd_mid : v_llbc_own.update (toLLBCValHole (holeToValHole h)) (.loanShr ℓ_pl u_shr) = some v_llbc' := by
        rw [LLBC.Val.update_idem hupd_own]; exact hupd_llbc
      ihave Hupd_pay := (llbcThread_update_loanShr_payload hvl_own hupd_mid hns_llbc hrel) $$ Hpt_own
      imod Hupd_pay with Hpt'
      icases (OwnValLoanFrac.create_top_loanShr_at_hole_sym (ℓ_new := ℓ) hlin_vr hlook' hvu hvh_ns hvl_llbc hupd_llbc
          hnot_ℓ_root hk) $$ Haddr_tok Hshr_tok Hvf_r0 with ⟨%δ, %hu', %S_sym', ⟨%hhl', %hrel_sym⟩, Hcarved, Hvf_r'⟩
      rw [hvl_hv] at hhl'; cases hhl'
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_shr.stripShrLoans, hu))
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
      let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
      let ls_pool' : List Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
      let loanFracsEnv' : Ident → FracMap := fun id' =>
        if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
      have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
      have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
      have hS_ℓ : S' ℓ = some (u_shr.stripShrLoans, hu) := ShrCtx.put_self S ℓ _
      have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
      ihave Hpool' := (shrTokBag_deposit_fresh_single (a := a) ℓ hls hcov hL_ℓ hL_ne hS_ℓ hS_ne) $$
        Hpool Hcarved Haddr_tok
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc =>
        hL_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      have hS'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc =>
        hS_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      ihave Hvf_r'' : OwnValLoanFrac (GF := GF) γt L' S' ρ.vars (fracsEnv id_r) (loanFracsEnv' id_r) v_r' v_llbc' hv_r S_sym'
        $$ [Hvf_r']
      · simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hvf_r'
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_r'' with
        ⟨Hvf_r'', %hm_r'⟩
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (OwnIdEntry.mk_some_loc hloc_is
          (fun hnb => hρ_r (val_isBot_eq_of_update hlook' hvu
            (by cases hv_e : v <;> simp_all [Val.canTakeImmBor, Val.isBot]) ▸ hnb))) $$ Hpt' Hvf_r''
      have hq_ℓ : qTargets ℓ = none := by
        cases hq : qTargets ℓ with
        | none => rfl
        | some q => exact False.elim (hno_br_st (hqt ℓ q hq).1)
      have hfind_st := state_freshSharedLoan_findSharedLoanVal? hwf.wf.allUniqueAbs hwf.uniqueLoanShr
        hwf'.uniqueLoanShr hnotInShr hnotInAbs hlook hupd
      have hfold_eq : foldEnvFrac Ω_r.env fracsEnv = foldEnvFrac Ω_l.env fracsEnv := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some fracsEnv (fracsEnv id_r) hg_eq (w := v_r')
        rw [show (fun id' => if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id') = fracsEnv from
          funext fun id' => by by_cases he : id' = id_r <;> simp [he]] at hfe
        exact hfe.trans (foldEnvFrac_delete fracsEnv hg_eq).symm
      have hfl_eq : foldEnvFrac Ω_r.env loanFracsEnv' =
          FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω_l.env loanFracsEnv) := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some loanFracsEnv (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r))
          hg_eq (w := v_r')
        simp only [loanFracsEnv']
        rw [hfe, foldEnvFrac_delete loanFracsEnv hg_eq, FracMap.add_assoc]
      have h_abs_eq : Ω_r.abs = Ω_l.abs := by rw [hupd_eq]; rfl
      have hft_ℓ : f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ =
          some (ShrFrac.const δ) := by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ]
        simp [f_pool', FracMap.single, optQpAdd]
      have hfl_ℓ' : foldEnvFrac Ω_r.env loanFracsEnv' ℓ = some (ShrFrac.const δ) := by
        rw [hfl_eq]; dsimp only [FracMap.add]; rw [hfl_ℓ]; simp [FracMap.single, optQpAdd]
      have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
          f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
          f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, h_abs_eq]
        simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, f_pool']
        cases f_pool ℓ' <;> simp [optQpAdd]
      have hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω_r.env loanFracsEnv' ℓ' = foldEnvFrac Ω_l.env loanFracsEnv ℓ' :=
        fun ℓ' hne => by
          rw [hfl_eq]; dsimp only [FracMap.add]
          simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          cases foldEnvFrac Ω_l.env loanFracsEnv ℓ' <;> simp [optQpAdd]
      have hcs_env := fun (ℓ' : Loan) (hne : ℓ' ≠ ℓ) =>
        state_freshSharedLoan_containsLoanShr_env (ℓ' := ℓ') hg_eq hlook' hvu hne
      have hcl_r_imp : ∀ ℓ', ℓ' ≠ ℓ → Ω_r.containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := fun ℓ' hne hcl' =>
        hcl'.elim (fun hex => .inl (hcs_env ℓ' hne (hupd_eq ▸ hex))) (fun hex => .inr (by rwa [← h_abs_eq]))
      have hclm_r_imp : ∀ ℓ', Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := fun ℓ' hc => by
        rw [hupd_eq] at hc
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [State.set_self] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r, hg_eq, ?_⟩
            rw [← val_containsLoanMut_of_update hlook' hvu rfl]; exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid] at hg₀, hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_r_mono : ∀ ℓ', ℓ' ≠ ℓ → Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := fun ℓ' hne hc => by
        rw [hupd_eq]
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [hg_eq] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r', State.set_self _ _ _, ?_⟩
            rw [val_containsLoan_of_update hlook' hvu (by simp [Val.containsLoan, beq_false_of_ne hne])]
            exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
        rw [hupd_eq]
        exact stateValSymBs_set_perm hg_eq (valAllSymBs_perm_of_update hlook' hvu (.refl _))
      have hno_kp_v : ∀ A ∈ Ω_l.abs, ∀ ℓ_kp σ_old τ_kp,
          AbsProj.keyPres ℓ_kp σ_old τ_kp ∈ A.projs → σ_old ∉ valAllSymBs v := by
        intro A hA ℓ_kp σ_old τ_kp hkp hmem
        apply hwf.projWF.noKeyPresInValSymBs A hA ℓ_kp σ_old τ_kp hkp
        have hc_root : valContainsSymB σ_old v_r = Bool.true :=
          valContainsSymB_of_val_lookup hlook' (mem_valAllSymBs_iff.mp hmem)
        exact mem_stateValSymBs_iff.mpr (.inl ⟨id_r, v_r, hg_eq, hc_root⟩)
      iapply LLBC.Iris.LUpd_intro
      isplitl []
      · ipureintro; exact hwf'
      iexists L', S', S_sym', uMap, fracsEnv, loanFracsEnv', fracsReq, fracsOut, f_pool'', ls_pool'
      isplitl []
      · ipureintro
        intro σ sr hs
        obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
        have hnot_v : σ ∉ valAllSymBs v := fun hm =>
          hnv (EnvStateITree.containsValsSym_of_lookup hlook
            (val_containsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hm)))
        have hnv_r : ¬ Ω_r.containsValsSym σ := fun hc => by
          rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
          · exact absurd hwc (by
              have hvc : v.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun h =>
                hnv (EnvStateITree.containsValsSym_of_lookup hlook h)
              simp [Val.containsSym, hvc])
          · exact hnv hΩc
        have hprojs := abs_map_projs_of_update hupd
        have hex : ∃ B' ∈ Ω_r.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
          have hmem_p : B.projs ∈ Ω_l.abs.map RegionAbs.projs := List.mem_map_of_mem hB
          rw [← hprojs] at hmem_p
          rcases List.mem_map.mp hmem_p with ⟨B', hB', hB'eq⟩
          exact ⟨B', hB', τ, R, hB'eq ▸ hp⟩
        refine ⟨hex, ?_, hnv_r, (shareSymRel_not_mem_eq hrel_sym hnot_v).trans hS⟩
        intro C hC p hpc hpl
        have hmem_p : C.projs ∈ Ω_r.abs.map RegionAbs.projs := List.mem_map_of_mem hC
        rw [hprojs] at hmem_p
        rcases List.mem_map.mp hmem_p with ⟨C₀, hC₀, hC₀eq⟩
        exact hnopl C₀ hC₀ p (hC₀eq ▸ hpc) hpl
      isplitl []
      · ipureintro
        refine ⟨by rw [h_abs_eq]; exact hnd, (hsb_perm.nodup_iff.mpr hsb_nd),
          (fun σ hm => shareSymRel_isSome hrel_sym (hsb_some σ (hsb_perm.mem_iff.mp hm))),
          (fun A hA p hp => shareSymRel_isSome hrel_sym (hproj_some A (by rwa [← h_abs_eq]) p hp)),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls]
        · intro ℓ' hs
          by_cases he : ℓ' = ℓ
          · subst he; dsimp only [ls_pool']; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
          · dsimp only [f_pool'', FracMap.add, FracMap.single] at hs
            simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, f_pool'] at hs
            have hm' : ℓ' ∈ ls_pool := hcov ℓ' (by cases hf : f_pool ℓ' <;> simp [hf, optQpAdd] at hs <;> simp)
            dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hm']
        · intro ℓ' hcl'
          by_cases he : ℓ' = ℓ
          · subst he
            simp only [f_pool'', f_pool', FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte,
              optQpAdd, ← PosFrac.const_toShrFrac]
            exact optFracIsPos_some_toShrFrac (PosFrac.const δ)
          · have hps := hpool_res ℓ' (hcl_r_imp ℓ' he hcl')
            simpa [f_pool'', f_pool', he, FracMap.single, optQpAdd] using hps
        · intro ℓ' hex
          by_cases he : ℓ' = ℓ
          · subst he; rw [hft_ℓ, hfl_ℓ']
          · rw [hft_ne ℓ' he, hfl_ne ℓ' he]; exact hshr_e ℓ' (hcs_env ℓ' he (hupd_eq ▸ hex))
        · intro ℓ' B hB hc'
          rw [h_abs_eq] at hB
          have hne : ℓ' ≠ ℓ := fun he => by
            subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
          rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
        · intro ℓ' q hq
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
          rw [hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
          refine ⟨?_, fun hc => hnoc (hcl_r_imp ℓ' hne hc), hft⟩
          rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · rw [hupd_eq]; by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              exact .inl ⟨id₀, v_r', State.set_self _ _ _,
                val_containsBorrowShrRes_of_update_imp hlook' hvu (fun hc => by simp [Val.containsBorrowShrRes, hc]) hcz⟩
            · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
          · exact .inr ⟨B, by rwa [h_abs_eq], hcB⟩
        · intro ℓ' hs
          by_cases he : ℓ' = ℓ
          · subst he; simp [S', ShrCtx.put_self]
          · rw [hft_ne ℓ' he] at hs; rw [hS_ne ℓ' he]; exact hS ℓ' hs
        · intro ℓ' v_shr hf
          by_cases he : ℓ' = ℓ
          · subst he; rw [hfind_st.1] at hf; cases hf
            have hv_find : v_r'.findSharedLoan? ℓ' = some v := by
              rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfind_st.1 with
                ⟨id₀, z₀, hg₀, hf₀⟩ | ⟨B, hB, z₀, hzm, hf₀⟩
              · rw [hupd_eq] at hg₀; by_cases hid : id₀ = id_r
                · subst hid; rw [State.set_self] at hg₀; cases hg₀; exact hf₀
                · rw [State.set_ne _ _ hid] at hg₀
                  exact absurd (hfreshLoan (.inl ⟨id₀, z₀, hg₀,
                    Val.containsLoan_of_containsLoanShr (val_containsLoanShr_of_findSharedLoan? hf₀)⟩)) id
              · rw [h_abs_eq] at hB
                exact absurd (hfreshLoan (.inr ⟨B, hB,
                  RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z₀, hzm, val_containsLoanShr_of_findSharedLoan? hf₀⟩)⟩)) id
            obtain ⟨u_shr', hv_shr', hS', hns', hm'⟩ := hm_r'.findSharedLoan? hv_find
            rw [hS_ℓ] at hS'; cases hS'
            exact ⟨u_shr.stripShrLoans, hu, hS_ℓ, hns', hm'⟩
          · rw [hfind_st.2 ℓ' he] at hf
            obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf
            exact ⟨u_pl, hv_s, (hS_ne ℓ' he).trans hs0, hns0,
              ((hvm0.congr_loanMap fun ℓ₀ hc =>
                (hL'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hf hc)).symm).congr_shrCtx
                fun ℓ₀ hc =>
                (hS'_fresh ℓ₀ (state_containsLoan_of_findSharedLoanVal?_sub hwf.uniqueLoanShr hf hc)).symm).congr_symCtx
                fun σ hc => by
                  refine (hrel_sym.2 σ ?_).symm
                  rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf with
                    ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
                  · by_cases hid' : id' = id_r
                    · subst hid'; rw [hg_eq] at hg'; cases hg'
                      exact valContainsOwnedSymB_false_of_lookup_findSharedLoan? hlin_vr hlook' hvh_ns hzf
                        (mem_valAllSymBs_iff.mpr hc)
                    · refine Bool.eq_false_iff.mpr fun ho => ?_
                      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook'
                        (valContainsSymB_of_valContainsOwnedSymB ho))
                      have hmz := valContainsSymB_of_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
                      dsimp only [stateValSymBs] at hsb_nd
                      have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
                      have hg_del : Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) id' = some z' := by
                        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]; split
                        · next heq => subst heq; exact absurd rfl hid'
                        · exact hg'
                      have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg_del).append_left _)).nodup_iff.mp hdel₁
                      exact (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2 _ hmv _ (List.mem_append.mpr (.inl hmz)) rfl
                  · refine Bool.eq_false_iff.mpr fun ho => ?_
                    have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook'
                      (valContainsSymB_of_valContainsOwnedSymB ho))
                    have hmz := valContainsSymB_of_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
                    dsimp only [stateValSymBs] at hsb_nd
                    have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
                    exact (List.nodup_append.mp hdel).2.2 _ (List.mem_append.mpr (.inl hmv))
                      _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨z', hzm, hmz⟩⟩) rfl⟩
        · intro ℓ' u_pl hv_s hq hs
          by_cases he : ℓ' = ℓ
          · subst he; rw [hS_ℓ] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨v, hfind_st.1, evalVal_congr_fresh_findSharedLoanVal? hfreshLoan hwf.uniqueLoanShr
              hfind_st.2 hnot_br_v hev_v⟩
          · rw [hS_ne ℓ' he] at hs
            obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
            have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
              cases hcb : w_s.containsBorrowShrRes ℓ with
              | false => rfl
              | true =>
                exfalso
                rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hfw with
                  ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
                · exact hfreshLoan (.inl ⟨id', z', hg', valContainsLoan_of_containsBorrowShrRes
                    (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz' hcb)⟩)
                · exact hfreshLoan (.inr ⟨B, hB, by
                    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                    exact .inl ⟨z', hz_mem, valContainsLoan_of_containsBorrowShrRes
                      (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan? hz' hcb)⟩⟩)
            exact ⟨w_s, (hfind_st.2 ℓ' he).trans hfw,
              evalVal_congr_fresh_findSharedLoanVal? hfreshLoan hwf.uniqueLoanShr hfind_st.2 hws_not hew⟩
        · intro ℓ' ℓ_pl' hLe
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
          have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
          exact ⟨hcl_r_mono ℓ' hne hcl, fun hc => hnshr (hcl_r_imp ℓ' hne hc),
            fun hc => hnmut (hclm_r_imp ℓ' hc), by rw [hL_ne ℓ' hne]; exact hLeq⟩
        · intro ℓ' us hs
          obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
          exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩
      isplitl [Hid' Hrest]
      · rw [hupd_eq]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
        isplitl [Hid']; · iexact Hid'
        iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
        · cases hdel
        · rename_i hne_id
          have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
          refine ((OwnIdEntry.congr_loanMap (fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩))).trans
            (OwnIdEntry.congr_shrCtx fun ℓ' hc => hS'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩))).trans ?_
          have hdisj_id : ∀ σ ∈ valAllSymBs w', σ ∉ valAllSymBs v := by
            intro σ hmw hmv
            have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook' (mem_valAllSymBs_iff.mp hmv))
            dsimp only [stateValSymBs] at hsb_nd
            have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
            have hg_del : Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) id' = some w' := by
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]; split
              · next heq => subst heq; exact absurd rfl hne'
              · exact hdel
            have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg_del).append_left _)).nodup_iff.mp hdel₁
            exact (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2 _ hmv_r
              _ (List.mem_append.mpr (.inl hmw)) rfl
          have h_sym_id : OwnIdEntry (GF := GF) γt L' S' S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' := by
            iintro Hid_w
            icases (OwnIdEntry_equiv id' w').mp $$ Hid_w with ⟨%v_llbc_w, %hv_w, %hp_w, Hpt_w, Hvf_w⟩
            iapply (OwnIdEntry_equiv id' w').mpr
            iexists v_llbc_w, hv_w
            isplitl []; · ipureintro; exact hp_w
            iframe Hpt_w
            iapply (OwnValLoanFrac.congr_symCtx_of_symB (fun σ hc =>
              (shareSymRel_not_mem_eq hrel_sym (hdisj_id σ (mem_valAllSymBs_iff.mpr hc))).symm)) $$ Hvf_w
          exact h_sym_id.trans (OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', hne']))
      isplitl [Habs]
      · rw [h_abs_eq]
        iapply (OwnAbsList.of_shareSymRel hrel_sym hno_kp_v)
        iapply (OwnAbsList.congr_shrCtx fun B hB ℓ' hc => hS'_fresh ℓ' (.inr ⟨B, hB, hc⟩))
        iapply (OwnAbsList.congr_loanMap fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) $$ Habs
      · isplitl [Hpool']
        · iexact Hpool'
        · iapply (symRawShrBagOf_perm hsb_perm).mpr
          iapply (symRawShrBagOf_of_shareSymRel hrel_sym)
          iexact Hsb

/-! ### `freshSharedBorrow` -/

private theorem evalVal_sym_of_stripLoans {Ω : State} {ρ : DataEnv} {σ : SymId} {τ : Ty}
    {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .sym σ τ → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | sym σ' τ' => cases hst; exact (EvalValData.det hev (.sym σ τ)).symm
  | loanShr ℓ' w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_borrowMut_sym_of_stripLoans {Ω : State} {ρ : DataEnv}
    {ℓ' : Loan} {σ : SymId} {τ : Ty} {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .borrowMut ℓ' (.sym σ τ) → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | borrowMut ℓ₀ w =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact (EvalValData.det hev (.borrowMut ℓ₀ (.sym σ τ))).symm
  | loanShr ℓ₀ w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | sym _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_symB_of_stripLoans {Ω : State} {ρ : DataEnv} {σ : SymId} {τ : Ty}
    {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .symB σ τ → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | symB σ' τ' => cases hst; exact (EvalValData.det hev (.symB σ τ)).symm
  | loanShr ℓ' w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | borrowMut _ _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalVal_borrowMut_symB_of_stripLoans {Ω : State} {ρ : DataEnv}
    {ℓ' : Loan} {σ : SymId} {τ : Ty} {hv : DataVal} :
    ∀ {v : Val}, v.stripLoans = .borrowMut ℓ' (.symB σ τ) → EvalValData Ω ρ v (some hv) →
      ρ.lookup? (.sym σ) = some hv := by
  intro v hst hev
  induction v with
  | borrowMut ℓ₀ w =>
    simp only [Val.stripLoans, Val.borrowMut.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact (EvalValData.det hev (.borrowMut ℓ₀ (.symB σ τ))).symm
  | loanShr ℓ₀ w ih => cases hev with | loanShr _ hw => exact ih hst hw
  | lit _ | rawPtr _ _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | sym _ _
  | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.stripLoans] at hst

private theorem evalHoleITree_eq_ret_of_evalHolePrevData? {Eff : LeanDev.ITree.Effect} :
    ∀ {h : Hole} {ρ : SemEnv Eff}
      {f : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal} {hu : DataVal},
      evalHoleITree (E := Eff) h = some f → evalHolePrevData? ρ.vars h = some hu →
      f ρ = LeanDev.ITree.ITree.ret hu
  | .id x, ρ, f, hu, he, hp => by
    simp only [evalHoleITree, Option.some.injEq] at he; subst he
    simp only [evalHolePrevData?, SemEnv.getVar] at hp ⊢
    rw [hp]
  | .abs _ _, _, _, _, he, _ => by cases he
  | .step h δ, ρ, f, hu, he, hp => by
    cases δ <;> dsimp [evalHoleITree] at he <;> dsimp [evalHolePrevData?] at hp
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [fstDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [sndDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [inlDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · cases h1 : evalHoleITree (E := Eff) h <;> rw [h1] at he <;> cases he
      rcases hp1 : evalHolePrevData? ρ.vars h with _ | d
      · rw [hp1] at hp; cases hp
      · rw [hp1] at hp
        have ih := evalHoleITree_eq_ret_of_evalHolePrevData? h1 hp1
        cases d <;> simp [inrDataOpt] at hp
        cases hp; simp [ih, LeanDev.ITree.bind_ret]
    · exact evalHoleITree_eq_ret_of_evalHolePrevData? he hp
    · exact evalHoleITree_eq_ret_of_evalHolePrevData? he hp

private theorem translateValITree_eval_ret {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {v : Val} {f : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {hv? : Option DataVal} {hv : DataVal}
    (htr : TranslateValITree Ω v f) (hev : EvalValData Ω ρ.vars v hv?) (heq : hv? = some hv) :
    f ρ = LeanDev.ITree.ITree.ret hv := by
  induction htr generalizing hv? hv with
  | lit _ => cases hev; cases heq; rfl
  | rawPtr _ _ _ => cases hev; cases heq; rfl
  | sym σ _ =>
    cases hev
    change ρ.vars.lookup? (.sym σ) = some hv at heq
    simp [SemEnv.getVar, heq]
  | symB σ _ =>
    cases hev
    change ρ.vars.lookup? (.sym σ) = some hv at heq
    simp [SemEnv.getVar, heq]
  | pair _ _ ih₀ ih₁ =>
    cases hev with
    | pair he₀ he₁ =>
      rename_i dv₀? dv₁?
      cases dv₀? <;> cases dv₁? <;> simp [pairDataOpt] at heq
      subst heq; simp [ih₀ he₀ rfl, ih₁ he₁ rfl, LeanDev.ITree.bind_ret]
  | left _ _ ih =>
    cases hev with
    | left _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq; simp [ih he' rfl, LeanDev.ITree.bind_ret]
  | right _ _ ih =>
    cases hev with
    | right _ he' =>
      rename_i dv?
      cases dv? <;> simp at heq
      subst heq; simp [ih he' rfl, LeanDev.ITree.bind_ret]
  | borrowMut _ _ ih => cases hev with | borrowMut _ he' => exact ih he' heq
  | loanShr _ _ ih => cases hev with | loanShr _ he' => exact ih he' heq
  | borrowShr _ hf _ ih => cases hev with | borrowShr _ hf' he' => rw [hf] at hf'; cases hf'; exact ih he' heq
  | borrowRes _ hf _ ih => cases hev with | borrowRes _ hf' he' => rw [hf] at hf'; cases hf'; exact ih he' heq
  | bot _ => cases hev; cases heq
  | loanMut _ _ => cases hev; cases heq
  | ignored _ => cases hev; cases heq

theorem freshSharedBorrow_eval_eq_ret {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    {u_pl : LLBC.Val} {hv_s : DataVal}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (he : HoleOrValITree Ω_l h v f_v)
    (hev_v : EvalValData Ω_l ρ.vars v (some hv_s)) (hs : S ℓ = some (u_pl, hv_s)) :
    ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id w) ⊢
      ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id w) ∗
      ⌜f_v ρ = LeanDev.ITree.ITree.ret hv_s⌝ := by
  cases he with
  | noneHole _ htr =>
    iintro Henv; isplitl [Henv]; · iexact Henv
    ipureintro; exact translateValITree_eval_ret htr hev_v rfl
  | someHole hsome =>
    by_cases hsym_or :
        (∃ σ τ, v.stripLoans = .sym σ τ) ∨ (∃ σ τ, v.stripLoans = .symB σ τ) ∨
        (∃ ℓ' σ τ, v.stripLoans = .borrowMut ℓ' (.sym σ τ)) ∨
        (∃ ℓ' σ τ, v.stripLoans = .borrowMut ℓ' (.symB σ τ))
    · iintro Henv; isplitl [Henv]; · iexact Henv
      ipureintro
      dsimp only [holeToITreeState] at hsome
      rw [hlook] at hsome; dsimp only [Option.map, Val.stripLoans] at hsome
      rcases hsym_or with ⟨σ, τ, hst⟩ | ⟨σ, τ, hst⟩ | ⟨ℓ', σ, τ, hst⟩ | ⟨ℓ', σ, τ, hst⟩
      · have hρσ := evalVal_sym_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_symB_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_borrowMut_sym_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
      · have hρσ := evalVal_borrowMut_symB_of_stripLoans hst hev_v
        rw [hst] at hsome; cases hsome; simp [SemEnv.getVar, hρσ]
    · have h_ev : evalHoleITree (E := Eff) h = some f_v := by
        dsimp only [holeToITreeState] at hsome
        rw [hlook] at hsome; dsimp only [Option.map, Val.stripLoans] at hsome
        cases hst : v.stripLoans with
        | sym σ τ => exact absurd (.inl ⟨σ, τ, hst⟩) hsym_or
        | symB σ τ => exact absurd (.inr (.inl ⟨σ, τ, hst⟩)) hsym_or
        | borrowMut ℓ' w =>
          cases w with
          | sym σ τ => exact absurd (.inr (.inr (.inl ⟨ℓ', σ, τ, hst⟩))) hsym_or
          | symB σ τ => exact absurd (.inr (.inr (.inr ⟨ℓ', σ, τ, hst⟩))) hsym_or
          | _ => rw [hst] at hsome; exact hsome
        | bot _ | loanMut _ _ => rw [hst] at hsome; cases hsome
        | lit _ | rawPtr _ _ _ | left _ _ | right _ _ | pair _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          rw [hst] at hsome; exact hsome
      have hna : h.insideAbs = Bool.false := evalHoleITree_insideAbs_false h_ev
      cases hr_eq : h.root with
      | abs _ _ =>
        have hin : h.insideAbs = Bool.true := by
          rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
        rw [hin] at hna; cases hna
      | id id_r =>
        have hlook' := hlook
        rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
        change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.loanShr ℓ v) at hlook'
        cases hg_eq : Ω_l.get? id_r with
        | none => rw [hg_eq] at hlook'; cases hlook'
        | some v_r =>
          rw [hg_eq] at hlook'
          change v_r.lookup (holeToValHole h) = some (.loanShr ℓ v) at hlook'
          have hno_shr : valHasNoBorrowMutAndLoans v_r = Bool.false :=
            valHasNoBorrowMutAndLoans_lookup_false hlook' rfl
          have hnb_r : v_r.isBot = Bool.false := by
            cases hvb : v_r.isBot with
            | false => rfl
            | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
          iintro Henv
          icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
          icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar, %hno, %hρ_r⟩, Hpt, Hvf_r⟩
          icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_r with
            ⟨Hvf_r, %hm_r⟩
          have hhu_ex : ∃ hu, dataValLookup? hv_r (holeToValHole h) = some hu ∧ hu = hv_s := by
            cases hins : (holeToValHole h).insideSharedValue with
            | false =>
              obtain ⟨u_sub, hu, _, hvl_hv, hm_u⟩ := ValMatchesLLBCOwn.lookup hlook' hm_r hins
              have hSℓ : S ℓ = some (u_sub, hu) := hm_u.1
              rw [hs] at hSℓ; cases hSℓ
              exact ⟨hv_s, hvl_hv, rfl⟩
            | true =>
              obtain ⟨u_sub, hu, _, hvl_hv, hm_u⟩ := ValMatchesLLBCOwn.lookup_shr hlook' hm_r hins
              have hSℓ : S ℓ = some (u_sub, hu) := hm_u.1
              rw [hs] at hSℓ; cases hSℓ
              exact ⟨hv_s, hvl_hv, rfl⟩
          rcases hhu_ex with ⟨hu, hvl_hv, rfl⟩
          isplitl [Hpt Hvf_r Hrest]
          · iapply (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).2
            isplitl [Hpt Hvf_r]
            · iapply (OwnIdEntry_equiv id_r v_r).mpr
              iexists v_llbc, hv_r
              isplitl []; · ipureintro; exact ⟨hvar, hno, hρ_r⟩
              iframe Hpt Hvf_r
            · iexact Hrest
          · ipureintro
            exact evalHoleITree_eq_ret_of_evalHolePrevData? h_ev
              (evalHolePrevData?_of_dataValLookup? hna hr_eq (hρ_r hnb_r) hvl_hv)

private theorem ownValLoanFrac_of_optShrTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {ℓ₀ : Loan} (τ₀ : Ty) {q₀ : PosFrac} {hv : DataVal}
    (hS : ∃ u_pl, S ℓ₀ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ₀ (some q₀.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ₀ q₀.toShrFrac) FracMap.empty (.borrowShr ℓ₀ τ₀)
        (LLBC.Val.borrowShr (L ℓ₀)) hv S_sym := by
  obtain ⟨u_pl, hS_eq⟩ := hS
  unfold optShrTok OwnValLoanFrac
  iintro ⟨%a_pl, %u', %hv', %hS', Hshr, Haddr⟩
  have heq : u' = u_pl ∧ hv' = hv := by rw [hS_eq] at hS'; cases hS'; exact ⟨rfl, rfl⟩
  rcases heq with ⟨rfl, rfl⟩
  iexists q₀, a_pl, u', hv'
  isplitl []; · ipureintro; exact ⟨rfl, hS_eq, rfl, rfl, rfl⟩
  · iframe Hshr Haddr

theorem stateRel_freshSharedBorrow_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = none) (he : HoleOrValITree Ω_l h v f_v)
    (hty : EqUpToRegions v.ty τ) {S_sym_ext : SymCtx} :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv))) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h)
  have hcs_ℓ : Ω_l.containsLoanShr ℓ := by
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfind_v with
      ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
    · exact .inl ⟨id', z', hg', val_containsLoanShr_of_findSharedLoan? hz'⟩
    · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_mem, val_containsLoanShr_of_findSharedLoan? hz'⟩⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
    %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  have hf_pool := hpool_res ℓ hcs_ℓ
  obtain ⟨q₀, hfq⟩ := optFracIsPos_iff.mp hf_pool
  have htot_ℓ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ).isSome = Bool.true := by
    dsimp only [FracMap.add]; rw [hfq]
    exact (by intro y; cases y <;> rfl : ∀ y, (optQpAdd (some q₀.toShrFrac) y).isSome = Bool.true) _
  have hS_ℓ := hS ℓ htot_ℓ
  cases hS_eq : S ℓ with
  | none => rw [hS_eq] at hS_ℓ; cases hS_ℓ
  | some p =>
  obtain ⟨u_pl, hv_s⟩ := p
  have hqt_ℓ : qTargets ℓ = none := by
    cases hqt_eq : qTargets ℓ with
    | none => rfl
    | some q₁ => exact False.elim ((hqt ℓ q₁ hqt_eq).2.1 hcs_ℓ)
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ u_pl hv_s hqt_ℓ hS_eq
  have hev_v : EvalValData Ω_l ρ.vars v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  icases (freshSharedBorrow_eval_eq_ret hlook he hev_v hS_eq) $$ Henv with
    ⟨Henv, %hf_ret⟩
  let ρ' := ρ.setVar (.anon u) hv_s
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by
    simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_freshSharedBorrow (ρ' := ρ') hlook hfreshAnon he hty hρ_sym
  irevert Hwp
  rw [hf_ret, LeanDev.ITree.bind_ret]
  iintro Hwp'
  ihave Hst0 : OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateWith
    isplitl []
    · ipureintro
      exact ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree,
        hL_ext, hS_ext⟩
    iframe Henv Habs Hpool Hsb
  ihave Hst1 : OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ' $$ [Hst0]
  · iapply (OwnStateWith.congr_env (fun σ _ => hρ_sym σ) (fun id' w' hg' _ => by
      have hne : id' ≠ .unnamed u := by rintro rfl; rw [hfreshAnon] at hg'; cases hg'
      have hnv : identKey id' ≠ .anon u := by
        cases id' with
        | var _ => intro hc; cases hc
        | unnamed j => intro hc; cases hc; exact hne rfl
      simp [ρ', SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hnv])
      (fun A _ => rfl))
    iexact Hst0
  clear hval hagree
  unfold OwnStateWith
  icases Hst1 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, %hval, %hagree, _, _⟩, Henv, Habs, Hpool, Hsb⟩
  have hmem : ℓ ∈ ls_pool := hcov ℓ hf_pool.isSome
  icases (shrTokBag_extract_single γt L S hfq hmem hls).mp $$ Hpool with ⟨Htok, Hmid⟩
  have hsplit_eq : some q₀.toShrFrac = optQpAdd (some q₀.half.toShrFrac) (some q₀.half.toShrFrac) := by
    have hhalf : ShrFrac.half q₀.toShrFrac = q₀.half.toShrFrac := Subtype.ext rfl
    rw [← hhalf]
    exact (optQpAdd_half_self (some q₀.toShrFrac)).symm
  rw [hsplit_eq]
  icases (optShrTok_split γt L S ℓ (some q₀.half.toShrFrac) (some q₀.half.toShrFrac)).mp $$ Htok with ⟨H₁, H₂⟩
  let f_mid : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  let f_pool' := FracMap.add (FracMap.single ℓ q₀.half.toShrFrac) f_mid
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u then none else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then FracMap.single ℓ q₀.half.toShrFrac else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hne_of_get : ∀ id' w', Ω_l.env.get? id' = some w' → id' ≠ .unnamed u := fun id' w' hg he => by
    subst he; change Ω_l (.unnamed u) = some _ at hg; rw [hfreshAnon] at hg; cases hg
  have hadd_half : FracMap.add f_pool' (FracMap.single ℓ q₀.half.toShrFrac) = f_pool := by
    funext ℓ'; by_cases hl : ℓ' = ℓ
    · subst hl; simp only [f_pool', f_mid, FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte, hfq]
      rw [optQpAdd_none_right]
      have hhalf : ShrFrac.half q₀.toShrFrac = q₀.half.toShrFrac := Subtype.ext rfl
      rw [← hhalf]
      exact optQpAdd_half_self (some q₀.toShrFrac)
    · simp [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single]
  have hpe_eq : FracMap.add f_pool' (foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracsEnv') =
      FracMap.add f_pool (foldEnvFrac Ω_l.env fracsEnv) := by
    change FracMap.add f_pool'
      (foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env (.unnamed u) (.borrowShr ℓ τ))
        fracsEnv') = _
    rw [foldEnvFrac_insert fracsEnv' hfreshAnon]; simp only [fracsEnv', beq_self_eq_true, ↓reduceIte]
    have hcon : foldEnvFrac Ω_l.env fracsEnv' = foldEnvFrac Ω_l.env fracsEnv :=
      foldEnvFrac_congr fun id' w' hg => by simp [fracsEnv', hne_of_get id' w' hg]
    rw [hcon, ← FracMap.add_assoc, hadd_half]
  have hft_eq : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env
      fracsEnv') (foldAbsFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) := by
    change f_pool'.add ((foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env fracsEnv').add
      (foldAbsFrac Ω_l.abs fracsOut)) = _
    rw [← FracMap.add_assoc, hpe_eq, FracMap.add_assoc]
  have hfl_eq : foldEnvFrac (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).env loanFracsEnv' =
      foldEnvFrac Ω_l.env loanFracsEnv := by
    change foldEnvFrac (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env (.unnamed u) (.borrowShr ℓ τ))
      loanFracsEnv' = _
    rw [foldEnvFrac_insert loanFracsEnv' hfreshAnon]
    simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
    exact foldEnvFrac_congr fun id' w' hg => by simp [hne_of_get id' w' hg]
  have hisSome : ∀ ℓ', (f_pool' ℓ').isSome = (f_pool ℓ').isSome := fun ℓ' => by
    by_cases hl : ℓ' = ℓ
    · subst hl; simp [f_pool', f_mid, hfq, FracMap.add_apply, FracMap.single, optQpAdd]
    · simp [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single]
  have hisPos : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := fun ℓ' h => by
    by_cases hl : ℓ' = ℓ
    · subst hl; simp only [f_pool', f_mid, FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte,
        optQpAdd]
      exact optFracIsPos_some_toShrFrac q₀.half
    · simpa [f_pool', f_mid, hl, FracMap.add_apply, FracMap.single] using h
  ihave Hbag' : shrTokBag (GF := GF) γt L S f_pool' ls_pool $$ [H₁ Hmid]
  · ihave Hdep : shrTokBag (GF := GF) γt L S ((FracMap.single ℓ q₀.half.toShrFrac).add f_mid)
        (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) $$ [H₁ Hmid]
    · iapply (shrTokBag_deposit_single (GF := GF) γt L S (f := f_mid) ℓ q₀.half.toShrFrac hls fun ℓ' hs => by
        by_cases hl : ℓ' = ℓ
        · subst hl; exact hmem
        · refine hcov ℓ' ?_; simpa [f_mid, hl] using hs)
      isplitl [H₁]; · iexact H₁
      · iexact Hmid
    · simp only [hmem, ↓reduceIte]; iexact Hdep
  have hfind_eq : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hwf.uniqueLoanShr ℓ')
      (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl
  have hcl_imp : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoanShr ℓ' →
      Ω_l.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, w, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hclm_imp : ∀ ℓ', (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoanMut ℓ' →
      Ω_l.containsLoanMut ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanMut] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, w, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hcl_mono : ∀ ℓ', Ω_l.containsLoan ℓ' → (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsLoan ℓ' := by
    rintro ℓ' (⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · have hid : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hg; cases hg
      exact .inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hsb_perm : (stateValSymBs (Ω_l.set (.unnamed u) (.borrowShr ℓ τ))).Perm (stateValSymBs Ω_l) := by
    have h1 : (stateEnvSymBs (Iris.Std.PartialMap.insert (M := StateF) Ω_l.env (.unnamed u) (.borrowShr ℓ τ))).Perm
        (valAllSymBs (.borrowShr ℓ τ) ++ stateEnvSymBs Ω_l.env) :=
      stateEnvSymBs_insert hfreshAnon
    simpa [valAllSymBs, stateValSymBs, State.set] using h1.append_right _
  imodintro
  iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L, S, S_sym, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool', ls_pool
    isplitl []
    · ipureintro; exact extSymCtxPin_set hpin (fun _ _ _ => rfl)
    isplitl []
    · ipureintro
      refine ⟨hnd, (hsb_perm.nodup_iff.mpr hsb_nd),
        (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)), hproj_some,
        hls, fun ℓ' hs => hcov ℓ' (hisSome ℓ' ▸ hs),
        fun ℓ' hc => hisPos ℓ' (hpool_res ℓ' (hcl_imp ℓ' hc)),
        fun ℓ' hex => ?_, fun ℓ' B hB hcB => ?_, fun ℓ' q hq => ?_, fun ℓ' hs => ?_,
        fun ℓ' v_shr hf => hval ℓ' v_shr ((hfind_eq ℓ').symm.trans hf),
        hagree.congr_state (fun ℓ' _ _ => hfind_eq ℓ') (fun ℓ' _ => hfind_eq ℓ'),
        fun ℓ' ℓ_pl hLe => ?_, hS_ext⟩
      · rw [hft_eq, hfl_eq]; apply hshr_e; rcases hex with ⟨id, w, hg, hcw⟩
        by_cases hid : id = .unnamed u
        · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hcw
        · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩
      · rw [hft_eq]; exact hshr_a ℓ' B hB hcB
      · obtain ⟨hbor, hnoc, hft_q⟩ := hqt ℓ' q hq
        refine ⟨?_, fun hc => hnoc (hcl_imp ℓ' hc), by rw [hft_eq]; exact hft_q⟩
        rcases hbor with ⟨id, w, hg, hcb⟩ | ⟨B, hB, hcb⟩
        · have hid : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hg; cases hg
          exact .inl ⟨id, w, by rw [State.set_ne _ _ hid]; exact hg, hcb⟩
        · exact .inr ⟨B, hB, hcb⟩
      · rw [hft_eq] at hs; exact hS ℓ' hs
      · obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
        exact ⟨hcl_mono ℓ' hcl, fun hc => hnshr (hcl_imp ℓ' hc), fun hc => hnmut (hclm_imp ℓ' hc), hLeq⟩
    isplitl [Henv H₂]
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).2
      isplitl [H₂]
      · dsimp only [OwnIdEntry, OwnAnonEntry]
        have hu'_none : uMap' u = none := by simp [uMap']
        have hfrac_eq : fracsEnv' (.unnamed u) = FracMap.single ℓ q₀.half.toShrFrac := by simp [fracsEnv']
        have hlfrac_eq : loanFracsEnv' (.unnamed u) = FracMap.empty := by simp [loanFracsEnv']
        rw [hu'_none, hfrac_eq, hlfrac_eq]
        iexists LLBC.Val.borrowShr (L ℓ), hv_s
        isplitl []; · ipureintro; exact ⟨rfl, fun _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]⟩
        · iapply (ownValLoanFrac_of_optShrTok (S_sym := S_sym) τ ⟨u_pl, hS_eq⟩) $$ H₂
      · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hget' => ?_) $$ Henv
        have hne' : id' ≠ .unnamed u := hne_of_get id' u' hget'
        exact ((OwnIdEntry.congr_uMap (uMap' := uMap') fun u0 heq => by
            subst heq; simp [uMap', mt (fun (he : u0 = u) => congrArg Ident.unnamed he) hne']).trans
          (OwnIdEntry.congr_frac (by simp [fracsEnv', hne']) (by simp [loanFracsEnv', hne'])))
    · isplitl [Habs]
      · rw [show (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).abs = Ω_l.abs from rfl]; iexact Habs
      · isplitl [Hbag']
        · iexact Hbag'
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp'

-- @@REGION sr-shr END

-- @@REGION sr-merge BEGIN
private theorem MergeAbs.slot_decomp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ canc lm₀_rem bm₁_rem : List (Loan × Ty),
      (regionAbsLoanMutTys A₀).Perm (canc ++ lm₀_rem) ∧
      (regionAbsLoanMutTys A).Perm (lm₀_rem ++ regionAbsLoanMutTys A₁) ∧
      (regionAbsBorrowMutTys A₁).Perm (canc ++ bm₁_rem) ∧
      (regionAbsBorrowMutTys A).Perm (regionAbsBorrowMutTys A₀ ++ bm₁_rem) ∧
      (∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true →
        (A₀.containsBorrowShrRes ℓ || A₁.containsBorrowShrRes ℓ) = Bool.true) ∧
      (∀ ℓ, A₀.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        A₀.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (A₀.containsLoanShr ℓ || A₁.containsLoanShr ℓ) = Bool.true → A.containsLoanShr ℓ = Bool.true) := by
  induction hm with
  | union A₀ A₁ absId =>
    refine ⟨[], regionAbsLoanMutTys A₀, regionAbsBorrowMutTys A₁, .rfl, ?_, .rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [regionAbsLoanMutTys]
    · simp [regionAbsBorrowMutTys]
    · intro ℓ h; simpa [RegionAbs.containsBorrowShrRes, List.any_append] using h
    · intro ℓ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h ⊢; exact .inl h
    · intro ℓ h₁ h; simp [RegionAbs.containsBorrowShrRes, List.any_append] at h₁ h
      obtain ⟨x, hx, hcx⟩ := h₁; exact absurd hcx (by simp [h.2 x hx])
    · intro ℓ h; simpa [RegionAbs.containsLoanShr, List.any_append] using h
  | mutCancel hvals₀ hvals₁ hmerge ih =>
    rename_i A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm0 : (regionAbsLoanMutTys A₀).Perm ((ℓ, τ) :: regionAbsLoanMutTys { A₀ with vals := pre₀ ++ suf₀ }) := by
      simp only [regionAbsLoanMutTys, hvals₀, List.flatMap_append, List.flatMap_cons,
        activeLoanMutTys, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hbm1 : (regionAbsBorrowMutTys A₁).Perm ((ℓ, τ) :: regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ }) := by
      simp only [regionAbsBorrowMutTys, hvals₁, List.flatMap_append, List.flatMap_cons,
        activeBorrowMutTys, Val.ty, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm0 : regionAbsBorrowMutTys { A₀ with vals := pre₀ ++ suf₀ } = regionAbsBorrowMutTys A₀ := by
      simp [regionAbsBorrowMutTys, hvals₀, activeBorrowMutTys]
    have hb0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₀.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, Val.containsBorrowShrRes]
    have hb1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ' =
        A₁.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, Val.containsBorrowShrRes]
    have hs0 : ∀ ℓ', ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ' =
        A₀.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₀, List.any_append, Val.containsLoanShr]
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' =
        A₁.containsLoanShr ℓ' := fun ℓ' => by
      simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    refine ⟨(ℓ, τ) :: canc, lm₀_rem, bm₁_rem,
      hlm0.trans (.cons _ hp_lm0), hlm1 ▸ hp_lmA,
      hbm1.trans (.cons _ hp_bm1), hbm0 ▸ hp_bmA, fun ℓ' h => ?_, fun ℓ' h => ?_, fun ℓ' h h' => ?_,
      fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rwa [hb0, hb1] at this
    · exact hc₂ ℓ' (by rw [hb0]; exact h)
    · rw [← hs0]; exact hc₃ ℓ' (by rw [hb1]; exact h) h'
    · exact hc₄ ℓ' (by rw [hs0, hs1]; exact h)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hc₁, hc₂, hc₃, hc₄⟩ := ih
    have hlm1 : regionAbsLoanMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsLoanMutTys A₁ := by
      simp [regionAbsLoanMutTys, hvals₁, activeLoanMutTys]
    have hbm1 : regionAbsBorrowMutTys { A₁ with vals := pre₁ ++ suf₁ } = regionAbsBorrowMutTys A₁ := by
      simp [regionAbsBorrowMutTys, hvals₁, activeBorrowMutTys]
    have hb1 : ∀ ℓ', A₁.containsBorrowShrRes ℓ' = ((ℓ' == ℓ) ||
        ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ') := fun ℓ' => by
      simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false]
      cases (pre₁.any fun v => v.containsBorrowShrRes ℓ') <;> cases (ℓ' == ℓ) <;> simp
    have hs1 : ∀ ℓ', ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoanShr ℓ' = A₁.containsLoanShr ℓ' :=
      fun ℓ' => by simp [RegionAbs.containsLoanShr, hvals₁, List.any_append, Val.containsLoanShr]
    have hA₀ℓ : A₀.containsLoanShr ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨_, hloan, by simp [Val.containsLoanShr]⟩
    refine ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hlm1 ▸ hp_lmA, hbm1 ▸ hp_bm1, hp_bmA,
      fun ℓ' h => ?_, hc₂, fun ℓ' h h' => ?_, fun ℓ' h => ?_⟩
    · have := hc₁ ℓ' h; rw [hb1]; cases h0 : A₀.containsBorrowShrRes ℓ' <;> simp_all
    · rw [hb1] at h
      by_cases he : ℓ' = ℓ
      · subst he; exact hA₀ℓ
      · simp [he] at h; exact hc₃ ℓ' h h'
    · exact hc₄ ℓ' (by rw [hs1]; exact h)
  | projCancel _ _ _ _ _ ih => exact ih

theorem mrg_optQpAdd_isSome {x y : Option ShrFrac} :
    (optQpAdd x y).isSome = (x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

private theorem mrg_le_listSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {xs : List Val} {z : Val}, z ∈ xs → cnt z ≤ listSumCnt cnt xs
  | [], _, h => nomatch h
  | x :: xs, z, h => by
    have ih : z ∈ xs → cnt z ≤ listSumCnt cnt xs := fun h' => mrg_le_listSumCnt_of_mem h'
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem mrg_le_absSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B : RegionAbs}, B ∈ As → listSumCnt cnt B.vals ≤ absSumCnt cnt As
  | [], _, h => nomatch h
  | A :: As, B, hB => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp hB with rfl | h'
    · omega
    · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h'; omega

private theorem mrg_two_le_absSumCnt {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B₁ B₂ : RegionAbs}, B₁ ∈ As → B₂ ∈ As → B₁.absId ≠ B₂.absId →
      listSumCnt cnt B₁.vals + listSumCnt cnt B₂.vals ≤ absSumCnt cnt As
  | [], _, _, h, _, _ => nomatch h
  | A :: As, B₁, B₂, h₁, h₂, hne => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h₂'; omega
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · have := mrg_le_absSumCnt_of_mem (cnt := cnt) h₁'; omega
      · have := mrg_two_le_absSumCnt (cnt := cnt) h₁' h₂' hne; omega

private theorem mrg_listSumCnt_pos {B : RegionAbs} {ℓ : Loan} (h : B.containsLoanShr ℓ = Bool.true) :
    1 ≤ listSumCnt (Val.countLoanShr ℓ) B.vals := by
  obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp h
  exact Nat.le_trans (Val.containsLoanShr_iff_countLoanShr_pos.mp hcz) (mrg_le_listSumCnt_of_mem hz)

private theorem mrg_abs_loanShr_unique {Ω : State} (hu : Ω.UniqueLoanShr) {B₁ B₂ : RegionAbs}
    (h₁ : B₁ ∈ Ω.abs) (h₂ : B₂ ∈ Ω.abs) (hne : B₁.absId ≠ B₂.absId) {ℓ : Loan}
    (hc : B₁.containsLoanShr ℓ = Bool.true) : B₂.containsLoanShr ℓ = Bool.false := by
  cases hc₂ : B₂.containsLoanShr ℓ
  · rfl
  · have := mrg_two_le_absSumCnt (cnt := Val.countLoanShr ℓ) h₁ h₂ hne
    have := mrg_listSumCnt_pos hc; have := mrg_listSumCnt_pos hc₂
    have := (hu ℓ).2.2.1; omega

private theorem mrg_abs_loanShr_not_env {Ω : State} (hu : Ω.UniqueLoanShr) {B : RegionAbs}
    (hB : B ∈ Ω.abs) {ℓ : Loan} (hc : B.containsLoanShr ℓ = Bool.true) :
    ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true := by
  rintro ⟨id, v, hg, hcv⟩
  exact (hu ℓ).2.2.2 ⟨⟨id, v, hg, Val.containsLoanShr_iff_countLoanShr_pos.mp hcv⟩,
    Nat.le_trans (mrg_listSumCnt_pos hc) (mrg_le_absSumCnt_of_mem hB)⟩

private theorem mrg_optQp_rearrange (a b c k : Option ShrFrac) :
    optQpAdd a (optQpAdd b (optQpAdd c k)) = optQpAdd (optQpAdd a (optQpAdd b k)) c := by
  apply srQv_inj; intro p; simp only [srQv_add]; grind

private theorem mrg_optQp_assoc3 (p e r c : Option ShrFrac) :
    optQpAdd p (optQpAdd e (optQpAdd r c)) = optQpAdd (optQpAdd p (optQpAdd e r)) c := by
  apply srQv_inj; intro q; simp only [srQv_add]; grind

/-! ### Section 4b: `.loanShr`-Free `mergeAbs` and `toAbs` Soundness -/

private theorem sum_two_le_map {α : Type} [DecidableEq α] (f : α → Nat) {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    f a + f b ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, List.map_cons, List.sum_cons] at hnd ha hb ⊢
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · have := list_le_sum (List.mem_map_of_mem (f := f) hb); omega
    · have := list_le_sum (List.mem_map_of_mem (f := f) ha); omega
    · have := ih hnd.2 ha hb; omega

private theorem disj_loansMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := fun v => by
    induction v <;> simp_all [activeLoanMutTys, Val.countLoanMut, List.count_append]
    · split <;> simp_all [eq_comm]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
      (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
    induction vs with | nil => simp | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
  have hc0 : 1 ≤ A₀.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [show regionAbsLoanMutTys A₀ = A₀.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hc1 : 1 ≤ A₁.countLoanMut ℓ := by
    have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)
    rw [show regionAbsLoanMutTys A₁ = A₁.vals.flatMap activeLoanMutTys from rfl, hvs] at hpos; exact hpos
  have hsum := sum_two_le_map (fun B => B.countLoanMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueLoanMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countLoanMut ℓ).sum ≤ 1 at hle; omega

private theorem disj_borrowsMut_of_mem {Ω : State} (hwf : PartialStateWF Ω) {A₀ A₁ : RegionAbs}
    (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1 := by
  rintro ⟨ℓ, τ₀⟩ hp ⟨ℓ', τ₁⟩ hq heq; simp only at heq; subst heq
  have hcv : ∀ v : Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v; induction v with
    | borrowMut ℓ' z ih =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ => simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  have hvs : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
      (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
      have := hcv v; omega
  have hc0 : 1 ≤ A₀.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hp)) (hvs A₀.vals)
  have hc1 : 1 ≤ A₁.countBorrowMut ℓ :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hq)) (hvs A₁.vals)
  have hsum := sum_two_le_map (fun B => B.countBorrowMut ℓ)
    (List.Pairwise.of_map RegionAbs.absId (fun {_ _} h he => h (congrArg RegionAbs.absId he)) hwf.allUniqueAbs)
    hA₀ hA₁ (fun h => hne (congrArg RegionAbs.absId h))
  have hle := (hwf.uniqueBorrowMut ℓ).2.2.1
  change (Ω.abs.map fun B => B.countBorrowMut ℓ).sum ≤ 1 at hle; omega

private theorem mrg_lookupLoanDataVal_append_left {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hmem : p ∈ s₁) :
    lookupLoanDataVal (((s₁ ++ s₂).map toTypedSlot).zip (h₁ ++ h₂)) (toTypedSlot p) =
      lookupLoanDataVal ((s₁.map toTypedSlot).zip h₁) (toTypedSlot p) := by
  induction s₁ generalizing h₁ with
  | nil => cases hmem
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · by_cases heq : toTypedSlot hd = toTypedSlot p
      · simp [heq]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact ih hlen hmem

private theorem mrg_lookupLoanDataVal_append_right {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    {p : Loan × Ty} (hlen : h₁.length = s₁.length) (hnot : p.1 ∉ s₁.map Prod.fst) :
    lookupLoanDataVal (((s₁ ++ s₂).map toTypedSlot).zip (h₁ ++ h₂)) (toTypedSlot p) =
      lookupLoanDataVal ((s₂.map toTypedSlot).zip h₂) (toTypedSlot p) := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with | nil => rfl | cons _ _ => cases hlen
  | cons hd tl ih =>
    cases h₁ with | nil => cases hlen | cons hv h₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : toTypedSlot hd ≠ toTypedSlot p := fun h => hnot.1 (congrArg Prod.fst h).symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private def mergeLoans (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mem_mergeLoans {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoans ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoans]
  | cons hd tl ih =>
    dsimp only [mergeLoans, List.foldr_cons]; split <;> simp only [List.mem_cons]
    · constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact ih.mpr (.inl h₁); exact ‹_›; exact ih.mpr (.inr h₂)
    · constructor
      · rintro (rfl | h); exact .inr (.inl rfl); rcases ih.mp h with h₁ | h₂; exact .inl h₁; exact .inr (.inr h₂)
      · rintro (h₁ | (rfl | h₂)); exact .inr (ih.mpr (.inl h₁)); exact .inl rfl; exact .inr (ih.mpr (.inr h₂))

private theorem mergeLoans_nodup {ls₁ ls₂ : List Loan} (h₁ : ls₁.Nodup) : (mergeLoans ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact h₁
  | cons hd tl ih =>
    dsimp only [mergeLoans, List.foldr_cons]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem shrTokBag_merge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (mergeLoans ls₁ ls₂) := by
  have hnd := mergeLoans_nodup hn₁ (ls₂ := ls₂)
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (mergeLoans ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ fun ℓ hs => mem_mergeLoans.mpr (.inl (hcov₁ ℓ hs))).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ fun ℓ hs => mem_mergeLoans.mpr (.inr (hcov₂ ℓ hs))).1 $$ H₂

private theorem mrg_lookupLoanDataVal_zip_map (xs : List (Loan × Ty)) (f : (Loan × DataTy) → DataVal)
    (hnd : (xs.map Prod.fst).Nodup) {p : Loan × Ty} (hp : p ∈ xs) :
    lookupLoanDataVal ((xs.map toTypedSlot).zip (xs.map (fun q => f (toTypedSlot q)))) (toTypedSlot p) = f (toTypedSlot p) := by
  induction xs with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hp
    simp only [List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons]
    rcases hp with rfl | hp
    · simp
    · have hne : toTypedSlot hd ≠ toTypedSlot p := fun h => hnd.1 ((congrArg Prod.fst h).symm ▸ List.mem_map_of_mem hp)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hp

private theorem mem_regionAbsLoanMutTys_containsLoanMut {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsLoanMutTys A) : A.containsLoanMut p.1 = Bool.true := by
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeLoanMutTys v → v.containsLoanMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeLoanMutTys, Val.containsLoanMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem mem_regionAbsBorrowMutTys_containsBorrowMut {A : RegionAbs} {p : Loan × Ty}
    (hp : p ∈ regionAbsBorrowMutTys A) : A.containsBorrowMut p.1 = Bool.true := by
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  rcases hp with ⟨w, hw, hpw⟩
  have hcw : ∀ v : Val, p ∈ activeBorrowMutTys v → v.containsBorrowMut p.1 = Bool.true := fun v hv => by
    induction v <;> simp_all [activeBorrowMutTys, Val.containsBorrowMut]
    · rcases hv with h | h <;> simp [*]
  exact List.any_eq_true.mpr ⟨w, hw, hcw w hpw⟩

private theorem MergeAbs.merge_ext_props {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hnlm₀ : A₀.containsLoanMut ℓ = Bool.false)
    (hnls₀ : A₀.containsLoanShr ℓ = Bool.false) :
    (∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals) ∧
    (A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true →
      A.containsBorrowMut ℓ = Bool.true) ∧
    (A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true →
      A.containsBorrowShrRes ℓ = Bool.true) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    refine ⟨fun w hw => List.mem_append.mp hw, ?_, ?_⟩
    · intro h; simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]; exact h
    · intro h; simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true]; exact h
  | @mutCancel A₀ A₁ A ℓ_c τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanMut ℓ = Bool.true := by
          simp [RegionAbs.containsLoanMut, hvals₀, Val.containsLoanMut, hEq]
        rw [hnlm₀] at hcon; cases hcon
    have hnlm₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ
      · rfl
      · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanMut ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnlm₀] at hcon; cases hcon
    have hnls₀' : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ = Bool.false := by
      cases hc : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanShr ℓ
      · rfl
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        obtain ⟨u, hu, hu_con⟩ := hc
        have hmem : u ∈ A₀.vals := by rw [hvals₀]; rcases List.mem_append.mp hu with h | h <;> simp [h]
        have hcon : A₀.containsLoanShr ℓ = Bool.true := List.any_eq_true.mpr ⟨u, hmem, hu_con⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀' hnls₀'
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · left; rw [hvals₀]; rcases List.mem_append.mp h₀ with h | h <;> simp [h]
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, hne, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · left
        simp only [RegionAbs.containsBorrowShrRes, hvals₀, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₀ ⊢
        exact h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, Bool.or_false] at h₁ ⊢
        exact h₁
  | @sharedCancel A₀ A₁ A ℓ_c _ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hne : (ℓ == ℓ_c) = Bool.false := by
      cases hEq : ℓ == ℓ_c
      · rfl
      · have hcon : A₀.containsLoanShr ℓ = Bool.true :=
          List.any_eq_true.mpr ⟨.loanShr ℓ_c v, hloan, by simp [Val.containsLoanShr, hEq]⟩
        rw [hnls₀] at hcon; cases hcon
    obtain ⟨ih_mem, ih_bm, ih_bs⟩ := ih hnlm₀ hnls₀
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases ih_mem w hw with h₀ | h₁
      · exact Or.inl h₀
      · right; rw [hvals₁]; rcases List.mem_append.mp h₁ with h | h <;> simp [h]
    · intro hbor
      apply ih_bm
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowMut, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowMut, Bool.or_false] at h₁ ⊢
        exact h₁
    · intro hbor
      apply ih_bs
      rcases hbor with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hne, Bool.or_false] at h₁ ⊢
        exact h₁
  | projCancel _ _ _ _ _ ih =>
    simpa only [RegionAbs.containsLoanMut, RegionAbs.containsLoanShr,
      RegionAbs.containsBorrowMut, RegionAbs.containsBorrowShrRes] using ih hnlm₀ hnls₀

private theorem mrg_loansMutData_eq_map (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map toTypedSlot := by
  have hval : ∀ w : Val, w.activeLoansMutData = (activeLoanMutTys w).map toTypedSlot := fun w => by
    induction w <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot, *]
  simp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [hval, ih]

private theorem mrg_loansMutData_length (A : RegionAbs) :
    A.loansMutData.length = A.numLoansMut := by
  rw [mrg_loansMutData_eq_map, List.length_map, regionAbsLoanMutTys_length]

private theorem mrg_borrowsMutData_eq_map (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map toTypedSlot := by
  have hval : ∀ w : Val, w.activeBorrowsMutData = (activeBorrowMutTys w).map toTypedSlot := fun w => by
    induction w <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, toTypedSlot, *]
  simp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons w ws ih => simp [hval, ih]

private theorem mrg_borrowsMutData_length (A : RegionAbs) :
    A.borrowsMutData.length = A.numBorrowsMut := by
  rw [mrg_borrowsMutData_eq_map, List.length_map, regionAbsBorrowMutTys_length]

private theorem OwnAbsEntry.extract_getBack {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A ∗ ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntry]
  iintro ⟨_, %vb, %raw, %psh, %pmh, ⟨%hl, _⟩, _⟩
  ipureintro; simp [hl]

private theorem slotListSep_congr {GF : BundledGFunctors}
    {P Q : (Loan × Ty) → DataVal → IProp GF} {xs : List (Loan × Ty)} {ys : List DataVal}
    (h : ∀ x ∈ xs, ∀ y, P x y ⊢ Q x y) :
    slotListSep P xs ys ⊢ slotListSep Q xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact .rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact .rfl
    | cons y ys =>
      dsimp only [slotListSep]
      exact BI.sep_mono (h x List.mem_cons_self y) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem MergeAbs.vals_symBs_perm {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    (A.vals.flatMap valAllSymBs).Perm (A₀.vals.flatMap valAllSymBs ++ A₁.vals.flatMap valAllSymBs) := by
  induction hm with
  | union _ _ _ => simp only [List.flatMap_append]; exact .refl _
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have h0 : A₀.vals.flatMap valAllSymBs = (pre₀ ++ suf₀).flatMap valAllSymBs := by
      simp [hvals₀, List.flatMap_append, valAllSymBs]
    have h1 : A₁.vals.flatMap valAllSymBs = (pre₁ ++ suf₁).flatMap valAllSymBs := by
      simp [hvals₁, List.flatMap_append, valAllSymBs]
    rw [h0, h1]; exact ih
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    have h1 : A₁.vals.flatMap valAllSymBs = (pre₁ ++ suf₁).flatMap valAllSymBs := by
      simp [hvals₁, List.flatMap_append, valAllSymBs]
    rw [h1]; exact ih
  | projCancel _ _ _ _ _ ih => exact ih

private theorem mrg_containsKeyPresLoan_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hnp₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnp₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    {ℓ : Loan} :
    A₀.containsKeyPresLoan ℓ = Bool.true ∨ A₁.containsKeyPresLoan ℓ = Bool.true →
      A.containsKeyPresLoan ℓ = Bool.true := by
  have hfil := mergeAbs_projs_filter_keyPres hm
  have hnpA : ∀ p ∈ A.projs, p.isPending = Bool.false := hm.noPendingProjs hnp₀ hnp₁
  have hiff : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.isPending = Bool.false) →
      (ps.any (AbsProj.containsLoan ℓ)) =
      ((ps.filter AbsProj.isKeyPres).any (AbsProj.containsLoan ℓ)) := by
    intro ps hnp; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hnp p List.mem_cons_self
      have ih' := ih fun q hq => hnp q (List.mem_cons_of_mem _ hq)
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.isKeyPres, AbsProj.containsLoan, ih']
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp
  intro h
  dsimp only [RegionAbs.containsKeyPresLoan] at h ⊢
  rw [hiff A.projs hnpA, hfil, List.any_append, ← hiff A₀.projs hnp₀, ← hiff A₁.projs hnp₁, Bool.or_eq_true]
  exact h

private theorem MergeAbs.projs_mem_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {p : AbsProj} (hp : p ∈ A.projs) : p ∈ A₀.projs ∨ p ∈ A₁.projs := by
  obtain ⟨_, _, _, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition hm
  rcases List.mem_append.mp (hpA.subset hp) with h₀ | h₁
  · exact .inl (hp₀.symm.subset (List.mem_append_right _ h₀))
  · exact .inr (hp₁.symm.subset (List.mem_append_right _ h₁))

private theorem MergeAbs.vals_mem_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union _ _ _ => intro w hw; exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · rw [hvals₀]; rcases List.mem_append.mp h0 with h | h
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inl (List.mem_append_right _ h)
    · rw [hvals₁]; rcases List.mem_append.mp h1 with h | h
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inr (List.mem_append_right _ h)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
    intro w hw
    rcases ih w hw with h0 | h1
    · exact .inl h0
    · rw [hvals₁]; rcases List.mem_append.mp h1 with h | h
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
      · exact .inr (List.mem_append_right _ h)
  | projCancel _ _ _ _ _ ih => exact ih

private theorem ownAbsEntry_mergeAbs {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req₀ f_out₀ q_req₁ f_out₁ : FracMap} {A₀ A₁ A : RegionAbs}
    {f₀ f₁ : BackClosure Eff}
    (hm : MergeAbs A₀ A₁ A)
    (hget₀ : ρ.getBack A₀.absId = some f₀) (hget₁ : ρ.getBack A₁.absId = some f₁)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup) (hnd_in1 : A₁.projLoansData.Nodup)
    (hnd_out0 : A₀.projBorrowsData.Nodup) (hnd_out1 : A₁.projBorrowsData.Nodup)
    (hdisj_inProj : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1)
    (hnd_lm₀ : ((regionAbsLoanMutTys A₀).map Prod.fst).Nodup)
    (hnd_lm₁ : ((regionAbsLoanMutTys A₁).map Prod.fst).Nodup)
    (hdisj_lm : ∀ p ∈ regionAbsLoanMutTys A₀, ∀ q ∈ regionAbsLoanMutTys A₁, p.1 ≠ q.1)
    (hnd_bm₀ : ((regionAbsBorrowMutTys A₀).map Prod.fst).Nodup)
    (hnd_bm₁ : ((regionAbsBorrowMutTys A₁).map Prod.fst).Nodup)
    (hdisj_bm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1) :
    let back : BackClosure Eff := fun inVals =>
      let inTable := A.inSlotData.zip inVals
      let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
      LeanDev.ITree.ITree.bind (f₁ argsFor₁) fun outVals₁ =>
        let outTable₁ := A₁.outSlotData.zip outVals₁
        let argsFor₀ := A₀.inSlotData.map
          (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
        LeanDev.ITree.ITree.bind (f₀ argsFor₀) fun outVals₀ =>
          let outTable₀ := A₀.outSlotData.zip outVals₀
          let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
          LeanDev.ITree.ITree.ret mergedOutVals
    let ρ' := ρ.setBack A.absId back
    let c : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then none else f_out₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then f_out₁ ℓ else none
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req₀ f_out₀ A₀ -∗
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req₁ f_out₁ A₁ -∗
    OwnAbsEntry γt E L S S_sym ρ' (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁)
      (FracMap.add f_out₀ keep₁) A := by
  intro back ρ' c keep₁
  obtain ⟨canc, lm₀_rem, bm₁_rem, hp_lm0, hp_lmA, hp_bm1, hp_bmA, hcb₁, hcb₂, _, hcs₄⟩ :=
    MergeAbs.slot_decomp hm
  obtain ⟨U_in₀_shr, U_out₁_shr, hshr_1, hshr_2, hshr_3⟩ :=
    absProjShr_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm
  obtain ⟨U_in0_mut, U_out1_mut, hmut_1, hmut_2, hmut_3⟩ :=
    absProjMut_merge_step (GF := GF) (γt := γt) (S_sym := S_sym) hm hnoUncancProj
      hdisjProjBorrows huniqProjCancel hnd_in0 hnd_in1 hnd_out0 hnd_out1 hdisj_inProj
  obtain ⟨hkp_nl1, hkp_bm0, hkp_bm1⟩ := mergeAbs_keyPres_helpers hm hdisjKeyPres
  have hnd_lm_c0 : ((canc ++ lm₀_rem).map Prod.fst).Nodup := (hp_lm0.map Prod.fst).nodup_iff.mp hnd_lm₀
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := by
    rw [(hp_lmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_lr : (lm₀_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
    refine ⟨hnd_lr, hnd_lm₁, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_lm p (hp_lm0.symm.subset (List.mem_append_right _ hp)) q hq)
  have hnd_bm_c1 : ((canc ++ bm₁_rem).map Prod.fst).Nodup := (hp_bm1.map Prod.fst).nodup_iff.mp hnd_bm₁
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := by
    rw [(hp_bmA.map Prod.fst).nodup_iff, List.map_append, List.nodup_append]
    have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
    refine ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    exact absurd heq (hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)))
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#Hag₀, %f₀', %raw₀, %psh₀, %pmh₀, ⟨%hf₀_eq, %hq_req₀⟩, Hraw₀, Hpsh₀, Hpmh₀, ⟨%hf_out₀, Hboth₀⟩⟩
    ⟨#Hag₁, %f₁', %raw₁, %psh₁, %pmh₁, ⟨%hf₁_eq, %hq_req₁⟩, Hraw₁, Hpsh₁, Hpmh₁, ⟨%hf_out₁, Hboth₁⟩⟩
  rw [hget₀] at hf₀_eq; cases hf₀_eq
  rw [hget₁] at hf₁_eq; cases hf₁_eq
  isplitl []
  · iapply (TriplesAddrAgree.union (R₁ := NestedShrTriple A₀.vals) (R₂ := NestedShrTriple A₁.vals)
      fun ℓs p ℓ ⟨z, hz, hT⟩ => (MergeAbs.vals_mem hm z hz).imp (fun h => ⟨z, h, hT⟩) (fun h => ⟨z, h, hT⟩))
    iframe Hag₀ Hag₁
  iexists back, [], iprop(psh₀ ∗ psh₁), iprop(pmh₀ ∗ pmh₁)
  isplitl []
  · ipureintro; refine ⟨by simp [ρ', SemEnv.getBack, SemEnv.setBack], fun ℓ hs => ?_⟩
    apply hcs₄ ℓ
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
    rcases hs with h | h
    · cases hq : q_req₀ ℓ with
      | none => rw [hq] at h; cases hc : c ℓ <;> simp [hc, optQpSub] at h
      | some _ => simp [hq_req₀ ℓ (by rw [hq]; rfl)]
    · simp [hq_req₁ ℓ h]
  · isplitl []; · dsimp only [rawShrTokBag, BI.bigSepL]; itrivial
    isplitl [Hpsh₀ Hpsh₁]; · iframe Hpsh₀ Hpsh₁
    isplitl [Hpmh₀ Hpmh₁]; · iframe Hpmh₀ Hpmh₁
    isplitl []
    · ipureintro; intro ℓ
      rw [FracMap.add_apply, mrg_optQpAdd_isSome]
      by_cases hA : A.containsBorrowShrRes ℓ = Bool.true
      · have h01 := hcb₁ ℓ hA
        simp only [keep₁, hA, ↓reduceIte, hf_out₀ ℓ, hf_out₁ ℓ]; exact h01
      · have h0 : (f_out₀ ℓ).isSome = Bool.false := by
          rw [hf_out₀ ℓ]; cases h0' : A₀.containsBorrowShrRes ℓ
          · rfl
          · exact absurd (hcb₂ ℓ h0') hA
        have hA' : A.containsBorrowShrRes ℓ = Bool.false := Bool.eq_false_iff.mpr hA
        simp only [keep₁, hA', Bool.false_eq_true, ↓reduceIte, h0, Option.isSome_none, Bool.or_false]
    · isplit
      · icases BI.and_elim_l $$ Hboth₀ with Hrel₀
        icases BI.and_elim_l $$ Hboth₁ with Hrel₁
        iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hbag _ ⟨Hpsh₀, Hpsh₁⟩ Hpsi
        icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
        icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
        have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
        imod Hrel₁ $$ %hp %ls_in %hcov₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ with ⟨%ls_o1, ⟨%hnd_o1, %hcov_o1⟩, Hsh_o1, Hpso₁⟩
        icases hshr_2 $$ [HU_in₀ Hpso₁] with ⟨Hpsi₀, HU_out₁⟩
        · iframe HU_in₀ Hpso₁
        have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
          funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
        have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
            shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
          rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
        icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
        have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [c] at hs; split at hs
          · simp at hs
          · exact hcov_o1 ℓ hs
        have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
          fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
        ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
            (mergeLoans ls_in ls_o1) $$ [Hq₀' Hc]
        · iapply (shrTokBag_merge hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
        have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
          fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self _ _
        icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
        have hcov₀ : (mergeLoans ls_in ls_o1).Nodup ∧
            ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := by
          refine ⟨mergeLoans_nodup hnd_in, fun ℓ hs => ?_⟩
          have h := optQpLe_isSome (hle0 ℓ) hs
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
          rcases h with h | h
          · exact mem_mergeLoans.mpr (.inl (hcov_q0' ℓ h))
          · exact mem_mergeLoans.mpr (.inr (hcov_c ℓ h))
        imod Hrel₀ $$ %hp %(mergeLoans ls_in ls_o1) %hcov₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ with ⟨%ls_o0, ⟨%hnd_o0, %hcov_o0⟩, Hsh_o0, Hpso₀⟩
        have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
          simp only [keep₁] at hs; split at hs
          · exact hcov_o1 ℓ hs
          · simp at hs
        imodintro
        iexists mergeLoans ls_o0 ls_o1
        isplitl []
        · ipureintro
          refine ⟨mergeLoans_nodup hnd_o0, fun ℓ hs => ?_⟩
          rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact mem_mergeLoans.mpr (.inl (hcov_o0 ℓ h))
          · exact mem_mergeLoans.mpr (.inr (hcov_keep ℓ h))
        · isplitl [Hsh_o0 Hkeep]
          · iapply (shrTokBag_merge hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
          · iapply hshr_3; iframe Hpso₀ HU_out₁
      icases BI.and_elim_r $$ Hboth₀ with Hfun₀
      icases BI.and_elim_r $$ Hboth₁ with Hfun₁
      iintro %inHVs %Φ_panic %Ψ %ls_in ⟨%hlen_in, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut ⟨Hpm₀, Hpm₁⟩ Hbag _ ⟨Hpsh₀, Hpsh₁⟩ Hpsi
      have hlen_lA : (inHVs.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
        rw [List.length_take, regionAbsLoanMutTys_length]
        rw [RegionAbs.numInSlots_eq] at hlen_in
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData] at hlen_in ⊢; omega
      let inTable := A.inSlotData.zip inHVs
      let inTable_mut := A.loansMutData.zip (inHVs.take A.numLoansMut)
      let hvs_lm0 := lm₀_rem.map (fun p => lookupLoanDataVal inTable_mut (toTypedSlot p))
      let argsFor₁_vals := A₁.inSlotData.map (lookupSlotDataVal inTable)
      let argsFor₁_mut := A₁.loansMutData.map (lookupLoanDataVal inTable_mut)
      have hlen_a1 : argsFor₁_vals.length = A₁.numInSlots := by
        dsimp only [argsFor₁_vals, RegionAbs.inSlotData]
        rw [List.length_map, List.length_append, List.length_map, A₁.loansMutData_length,
          RegionAbs.numInSlots_eq]
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
      have hargs1_take : argsFor₁_vals.take A₁.numLoansMut = argsFor₁_mut := by
        dsimp only [argsFor₁_vals, argsFor₁_mut, RegionAbs.inSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A₁.loansMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_inSlotData_loans_eq hlen_in p.1 p.2
      let Ψ₁ : List DataVal → IProp GF := fun outVals₁ =>
        LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic
          (LeanDev.ITree.ITree.bind
            (f₀ (A₀.inSlotData.map (lookupSlotDataVal
              (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outVals₁) ++ A₁.outSlotData.zip outVals₁ ++ inTable))))
            fun outVals₀ =>
              LeanDev.ITree.ITree.ret (A.outSlotData.map
                (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ A₁.outSlotData.zip outVals₁))))
          Ψ
      irevert Hwp
      dsimp only [LeanDev.ITree.Iris.wpMWith, back]
      rw [LeanDev.ITree.Iris.wpWith_bind_eq]
      iintro Hwp₁
      icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) q_req₁ ls_in).1 $$ Hbag with ⟨Hq₀', Hq₁⟩
      icases hshr_1 $$ Hpsi with ⟨HU_in₀, Hpsi₁⟩
      icases (hmut_1 inHVs hlen_in) $$ Hpmut with ⟨HU_in0_mut, Hpmut1⟩
      let slotSep : (Loan × Ty) → DataVal → IProp GF := fun p hv => iprop(∃ (v_llbc : LLBC.Val),
        ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
      let slotSepKP : List AbsProj → (Loan × Ty) → DataVal → IProp GF := fun ps p hv =>
        match absProjKeyPresFor? p.1 ps with
        | some (σ_old, τ_kp) =>
            iprop(∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
              (L p.1 ↦mut[γt] v_out_llbc) ∗
              symRawShrTokBag γt shr_new ∗
              ⌜SymTyMatchesOwn τ_kp v_out_llbc hv ∧
               SymShrTokMatch shr_new (symShrLeaves τ_kp v_out_llbc hv) ∧
               (match S_sym σ_old with
                | some r_old =>
                    KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                      τ_kp r_old.lv r_old.shrOrig v_out_llbc shr_new
                | none => False)⌝)
        | none =>
            iprop(∃ (v_llbc : LLBC.Val), ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
      have hperm_l : slotListSep slotSep (regionAbsLoanMutTys A) (inHVs.take A.numLoansMut) ⊢
          slotListSep slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_mut) := by
        have har : argsFor₁_mut = (regionAbsLoanMutTys A₁).map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot p)) := by
          simp [argsFor₁_mut, mrg_loansMutData_eq_map, inTable_mut, List.map_map, Function.comp_def]
        have hhl : hvs_lm0 = lm₀_rem.map (fun p =>
            lookupLoanDataVal ((regionAbsLoanMutTys A).map toTypedSlot |>.zip (inHVs.take A.numLoansMut)) (toTypedSlot p)) := by
          simp [hvs_lm0, mrg_loansMutData_eq_map, inTable_mut]
        rw [har, hhl, ← List.map_append]
        exact slotListSep_perm slotSep hp_lmA.symm hnd_lm_A hlen_lA
      have hlen_lm0 : hvs_lm0.length = lm₀_rem.length := List.length_map _
      ihave Hmut_sl : slotListSep slotSep (regionAbsLoanMutTys A) (inHVs.take A.numLoansMut) $$ [Hmut]
      · rw [← absMutLoanInputs_eq_slotListSep]; iexact Hmut
      ihave Hmut_sp : slotListSep slotSep (lm₀_rem ++ regionAbsLoanMutTys A₁) (hvs_lm0 ++ argsFor₁_mut) $$ [Hmut_sl]
      · iapply hperm_l; iexact Hmut_sl
      icases (slotListSep_append slotSep hlen_lm0).1 $$ Hmut_sp with ⟨Hlm0, Hlm1⟩
      ihave Hlm1' : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A₁) (argsFor₁_vals.take A₁.numLoansMut) $$ [Hlm1]
      · rw [hargs1_take, absMutLoanInputs_eq_slotListSep]; iexact Hlm1
      have hcov₁ : ls_in.Nodup ∧ ∀ ℓ, (q_req₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
        ⟨hnd_in, fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.or_true])⟩
      imod Hfun₁ $$ %argsFor₁_vals %Φ_panic %Ψ₁ %ls_in %⟨hlen_a1, hcov₁⟩ Hwp₁ Hlm1' Hpmut1 Hpm₁ Hq₁ Hraw₁ Hpsh₁ Hpsi₁ with
        ⟨%outHVs₁, %ls_o1, ⟨%hlen_o1, %hnd_o1, %hcov_o1⟩, HΨ₁, Hbm1_all, Hpout1, Hsh_o1, Hpso1⟩
      icases hshr_2 $$ [HU_in₀ Hpso1] with ⟨Hpsi₀, HU_out₁⟩
      · iframe HU_in₀ Hpso1
      icases (hmut_2 inHVs outHVs₁ hlen_in hlen_o1) $$ [HU_in0_mut Hpout1] with ⟨Hpmut0, HU_out1_mut⟩
      · iframe HU_in0_mut Hpout1
      let outTable₁ := A₁.outSlotData.zip outHVs₁
      let outTable₁_mut := A₁.borrowsMutData.zip (outHVs₁.take A₁.numBorrowsMut)
      let hvs_canc := canc.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot p))
      let hvs_bm1 := bm₁_rem.map (fun p => lookupLoanDataVal outTable₁_mut (toTypedSlot p))
      let argsFor₀_vals := A₀.inSlotData.map
        (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
      let argsFor₀_mut := A₀.loansMutData.map (lookupLoanDataVal (outTable₁_mut ++ inTable_mut))
      have hlen_a0 : argsFor₀_vals.length = A₀.numInSlots := by
        dsimp only [argsFor₀_vals, RegionAbs.inSlotData]
        rw [List.length_map, List.length_append, List.length_map, A₀.loansMutData_length,
          RegionAbs.numInSlots_eq]
        dsimp only [RegionAbs.numLoansMut, RegionAbs.projLoansData]
      have hargs0_take : argsFor₀_vals.take A₀.numLoansMut = argsFor₀_mut := by
        dsimp only [argsFor₀_vals, argsFor₀_mut, RegionAbs.inSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A₀.loansMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_cancelProj hlen_in hlen_o1 p.1 p.2
      let Ψ₀ : List DataVal → IProp GF := fun outVals₀ =>
        LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic
          (LeanDev.ITree.ITree.ret (A.outSlotData.map
            (lookupSlotDataVal (A₀.outSlotData.zip outVals₀ ++ outTable₁))))
          Ψ
      irevert HΨ₁
      dsimp only [Ψ₁, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_bind_eq]
      iintro Hwp₀
      have hsplit₁ : FracMap.add c keep₁ = f_out₁ := by
        funext ℓ; simp only [FracMap.add_apply, c, keep₁]; split <;> simp
      have hsplit_ent : shrTokBag (GF := GF) γt L S f_out₁ ls_o1 ⊢
          shrTokBag γt L S c ls_o1 ∗ shrTokBag γt L S keep₁ ls_o1 := by
        rw [← hsplit₁]; exact (shrTokBag_add γt L S c keep₁ ls_o1).1
      icases hsplit_ent $$ Hsh_o1 with ⟨Hc, Hkeep⟩
      have hlen_b1 : (outHVs₁.take A₁.numBorrowsMut).length = (regionAbsBorrowMutTys A₁).length := by
        rw [List.length_take, regionAbsBorrowMutTys_length]
        rw [RegionAbs.numOutSlots_eq] at hlen_o1
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o1 ⊢; omega
      have hperm_b1 : slotListSep (slotSepKP A₁.projs) (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) ⊢
          slotListSep (slotSepKP A₁.projs) (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) := by
        have hc_eq : hvs_canc = canc.map (fun p => lookupLoanDataVal ((regionAbsBorrowMutTys A₁).map toTypedSlot |>.zip (outHVs₁.take A₁.numBorrowsMut)) (toTypedSlot p)) := by
          simp [hvs_canc, mrg_borrowsMutData_eq_map, outTable₁_mut]
        have hb_eq : hvs_bm1 = bm₁_rem.map (fun p => lookupLoanDataVal ((regionAbsBorrowMutTys A₁).map toTypedSlot |>.zip (outHVs₁.take A₁.numBorrowsMut)) (toTypedSlot p)) := by
          simp [hvs_bm1, mrg_borrowsMutData_eq_map, outTable₁_mut]
        rw [hc_eq, hb_eq, ← List.map_append]
        exact slotListSep_perm (slotSepKP A₁.projs) hp_bm1.symm hnd_bm₁ hlen_b1
      have hlen_canc : hvs_canc.length = canc.length := List.length_map _
      ihave Hbm1_sl : slotListSep (slotSepKP A₁.projs) (regionAbsBorrowMutTys A₁) (outHVs₁.take A₁.numBorrowsMut) $$ [Hbm1_all]
      · rw [← absMutBorrowOutputsWithKP_eq_slotListSep]; iexact Hbm1_all
      ihave Hbm1_sp : slotListSep (slotSepKP A₁.projs) (canc ++ bm₁_rem) (hvs_canc ++ hvs_bm1) $$ [Hbm1_sl]
      · iapply hperm_b1; iexact Hbm1_sl
      icases (slotListSep_append (slotSepKP A₁.projs) hlen_canc).1 $$ Hbm1_sp with ⟨Hcanc_kp, Hbm1_kp⟩
      ihave Hcanc : slotListSep slotSep canc hvs_canc $$ [Hcanc_kp]
      · iapply (slotListSep_congr (P := slotSepKP A₁.projs) (Q := slotSep) fun p hp hv => by
          have h0 : A₀.containsLoanMut p.1 = Bool.true :=
            mem_regionAbsLoanMutTys_containsLoanMut (hp_lm0.symm.subset (List.mem_append_left _ hp))
          dsimp only [slotSepKP, slotSep]; rw [hkp_nl1 p.1 h0])
        iexact Hcanc_kp
      ihave Hbm1 : slotListSep (slotSepKP A.projs) bm₁_rem hvs_bm1 $$ [Hbm1_kp]
      · iapply (slotListSep_congr (P := slotSepKP A₁.projs) (Q := slotSepKP A.projs) fun p hp hv => by
          have h1 : A₁.containsBorrowMut p.1 = Bool.true :=
            mem_regionAbsBorrowMutTys_containsBorrowMut (hp_bm1.symm.subset (List.mem_append_right _ hp))
          dsimp only [slotSepKP]; rw [(hkp_bm1 p.1 h1).symm])
        iexact Hbm1_kp
      have hargs0_eq : argsFor₀_mut = (regionAbsLoanMutTys A₀).map (fun p =>
          lookupLoanDataVal (((canc ++ lm₀_rem).map toTypedSlot).zip (hvs_canc ++ hvs_lm0)) (toTypedSlot p)) := by
        simp only [argsFor₀_mut, mrg_loansMutData_eq_map, List.map_map, Function.comp_def]
        refine List.map_congr_left fun p hp => ?_
        have hnd_canc : (canc.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.1
        have hnd_lr' : (lm₀_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_lm_c0; exact hnd_lm_c0.2.1
        have hp_c0 := hp_lm0.subset hp
        rcases List.mem_append.mp hp_c0 with hpc | hpl
        · rw [mrg_lookupLoanDataVal_append_left hlen_canc hpc]
          have hmem_o1 : toTypedSlot p ∈ outTable₁_mut.map Prod.fst := by
            rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
              mrg_borrowsMutData_eq_map]
            exact List.mem_map_of_mem (hp_bm1.symm.subset (List.mem_append_left _ hpc))
          rw [lookupLoanDataVal_append_of_mem hmem_o1]
          dsimp only [hvs_canc]
          exact (mrg_lookupLoanDataVal_zip_map canc (fun q => lookupLoanDataVal outTable₁_mut q) hnd_canc hpc).symm
        · have hnot_c : p.1 ∉ canc.map Prod.fst := fun hm => by
            rw [List.map_append, List.nodup_append] at hnd_lm_c0
            exact hnd_lm_c0.2.2 p.1 hm p.1 (List.mem_map_of_mem hpl) rfl
          have hnot_b1 : p.1 ∉ (regionAbsBorrowMutTys A₁).map Prod.fst := fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
            have hcA := mem_regionAbsLoanMutTys_containsLoanMut (A := A) (hp_lmA.symm.subset (List.mem_append_left _ hpl))
            have hc0 := mem_regionAbsLoanMutTys_containsLoanMut hp
            have hc1 := mem_regionAbsBorrowMutTys_containsBorrowMut hq
            rw [hqp] at hc1
            rw [hnoUncanc p.1 hc0 hc1] at hcA; cases hcA
          have hnot_o1 : (toTypedSlot p).1 ∉ outTable₁_mut.map (fun e => e.1.1) := by
            rw [show outTable₁_mut.map (fun e => e.1.1) = (outTable₁_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
              List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length]; exact (hlen_b1.trans (regionAbsBorrowMutTys_length A₁)).symm)),
              mrg_borrowsMutData_eq_map, List.map_map]
            simpa [toTypedSlot, Function.comp_def] using hnot_b1
          rw [mrg_lookupLoanDataVal_append_right hlen_canc hnot_c, lookupLoanDataVal_append_of_not_mem hnot_o1]
          dsimp only [hvs_lm0]
          exact (mrg_lookupLoanDataVal_zip_map lm₀_rem (fun q => lookupLoanDataVal inTable_mut q) hnd_lr' hpl).symm
      ihave Hlm0_in : absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A₀) (argsFor₀_vals.take A₀.numLoansMut) $$ [Hcanc Hlm0]
      · rw [hargs0_take, absMutLoanInputs_eq_slotListSep, hargs0_eq]
        iapply (slotListSep_perm slotSep hp_lm0 hnd_lm_c0 (by simp [hvs_canc, hvs_lm0]))
        iapply (slotListSep_append slotSep hlen_canc).2; iframe Hcanc Hlm0
      have hcov_c : ∀ ℓ, (c ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
        simp only [c] at hs; split at hs
        · simp at hs
        · exact hcov_o1 ℓ hs
      have hcov_q0' : ∀ ℓ, ((fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) ℓ).isSome = Bool.true → ℓ ∈ ls_in :=
        fun ℓ hs => hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, hs, Bool.true_or])
      ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c)
          (mergeLoans ls_in ls_o1) $$ [Hq₀' Hc]
      · iapply (shrTokBag_merge hnd_in hnd_o1 hcov_q0' hcov_c); iframe Hq₀' Hc
      have hle0 : ∀ ℓ, optQpLe (q_req₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q_req₀ ℓ) (c ℓ)) c ℓ) :=
        fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self _ _
      icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hq₀, _⟩
      have hcov₀ : (mergeLoans ls_in ls_o1).Nodup ∧
          ∀ ℓ, (q_req₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := by
        refine ⟨mergeLoans_nodup hnd_in, fun ℓ hs => ?_⟩
        have h := optQpLe_isSome (hle0 ℓ) hs
        rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
        rcases h with h | h
        · exact mem_mergeLoans.mpr (.inl (hcov_q0' ℓ h))
        · exact mem_mergeLoans.mpr (.inr (hcov_c ℓ h))
      imod Hfun₀ $$ %argsFor₀_vals %Φ_panic %Ψ₀ %(mergeLoans ls_in ls_o1) %⟨hlen_a0, hcov₀⟩ Hwp₀ Hlm0_in Hpmut0 Hpm₀ Hq₀ Hraw₀ Hpsh₀ Hpsi₀ with
        ⟨%outHVs₀, %ls_o0, ⟨%hlen_o0, %hnd_o0, %hcov_o0⟩, HΨ₀, Hbm0, Hpout0, Hsh_o0, Hpso0⟩
      irevert HΨ₀
      dsimp only [Ψ₀, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro HΨ_fupd
      imod HΨ_fupd with HΨ
      let outTable₀ := A₀.outSlotData.zip outHVs₀
      let outTable₀_mut := A₀.borrowsMutData.zip (outHVs₀.take A₀.numBorrowsMut)
      let mergedOut_vals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
      let mergedOut_mut := A.borrowsMutData.map (lookupLoanDataVal (outTable₀_mut ++ outTable₁_mut))
      have hlen_mout : mergedOut_vals.length = A.numOutSlots := by
        dsimp only [mergedOut_vals, RegionAbs.outSlotData]
        rw [List.length_map, List.length_append, List.length_map, A.borrowsMutData_length,
          RegionAbs.numOutSlots_eq]
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData]
      have hmout_take : mergedOut_vals.take A.numBorrowsMut = mergedOut_mut := by
        dsimp only [mergedOut_vals, mergedOut_mut, RegionAbs.outSlotData]
        rw [List.map_append, List.take_left' (by
          rw [List.length_map, List.length_map, A.borrowsMutData_length]),
          List.map_map]
        exact List.map_congr_left fun p _ => mergeAbs_lookup_loan_out hlen_o0 hlen_o1 p.1 p.2
      have hlen_b0 : (outHVs₀.take A₀.numBorrowsMut).length = (regionAbsBorrowMutTys A₀).length := by
        rw [List.length_take, regionAbsBorrowMutTys_length]
        rw [RegionAbs.numOutSlots_eq] at hlen_o0
        dsimp only [RegionAbs.numBorrowsMut, RegionAbs.projBorrowsData] at hlen_o0 ⊢; omega
      have hmout_eq : mergedOut_mut = (regionAbsBorrowMutTys A).map (fun p =>
          lookupLoanDataVal (((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map toTypedSlot).zip
            (outHVs₀.take A₀.numBorrowsMut ++ hvs_bm1)) (toTypedSlot p)) := by
        simp only [mergedOut_mut, mrg_borrowsMutData_eq_map, List.map_map, Function.comp_def]
        refine List.map_congr_left fun p hp => ?_
        have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
        rcases List.mem_append.mp (hp_bmA.subset hp) with hp0 | hp1
        · rw [mrg_lookupLoanDataVal_append_left hlen_b0 hp0]
          have hmem_o0 : toTypedSlot p ∈ outTable₀_mut.map Prod.fst := by
            rw [List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
              mrg_borrowsMutData_eq_map]
            exact List.mem_map_of_mem hp0
          rw [lookupLoanDataVal_append_of_mem hmem_o0]; simp [outTable₀_mut, mrg_borrowsMutData_eq_map]
        · have hnot_b0 : p.1 ∉ (regionAbsBorrowMutTys A₀).map Prod.fst := fun hm => by
            rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
            exact hdisj_bm q hq p (hp_bm1.symm.subset (List.mem_append_right _ hp1)) hqp
          have hnot_o0 : (toTypedSlot p).1 ∉ outTable₀_mut.map (fun e => e.1.1) := by
            rw [show outTable₀_mut.map (fun e => e.1.1) = (outTable₀_mut.map Prod.fst).map Prod.fst from (List.map_map).symm,
              List.map_fst_zip (Nat.le_of_eq (by rw [mrg_borrowsMutData_length]; exact (hlen_b0.trans (regionAbsBorrowMutTys_length A₀)).symm)),
              mrg_borrowsMutData_eq_map, List.map_map]
            simpa [toTypedSlot, Function.comp_def] using hnot_b0
          rw [mrg_lookupLoanDataVal_append_right hlen_b0 hnot_b0, lookupLoanDataVal_append_of_not_mem hnot_o0]
          dsimp only [hvs_bm1]
          exact (mrg_lookupLoanDataVal_zip_map bm₁_rem (fun q => lookupLoanDataVal outTable₁_mut q) hnd_br hp1).symm
      have hnd_bm_comb : ((regionAbsBorrowMutTys A₀ ++ bm₁_rem).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        have hnd_br : (bm₁_rem.map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append] at hnd_bm_c1; exact hnd_bm_c1.2.1
        exact ⟨hnd_bm₀, hnd_br, fun a ha b hb heq => by
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
          exact hdisj_bm p hp q (hp_bm1.symm.subset (List.mem_append_right _ hq)) heq⟩
      have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
        simp only [keep₁] at hs; split at hs
        · exact hcov_o1 ℓ hs
        · simp at hs
      imodintro
      iexists mergedOut_vals, mergeLoans ls_o0 ls_o1
      isplitl []
      · ipureintro
        refine ⟨hlen_mout, mergeLoans_nodup hnd_o0, fun ℓ hs => ?_⟩
        rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at hs
        rcases hs with h | h
        · exact mem_mergeLoans.mpr (.inl (hcov_o0 ℓ h))
        · exact mem_mergeLoans.mpr (.inr (hcov_keep ℓ h))
      iframe HΨ
      isplitl [Hbm0 Hbm1]
      · ihave Hbm0_sl : slotListSep (slotSepKP A.projs) (regionAbsBorrowMutTys A₀) (outHVs₀.take A₀.numBorrowsMut) $$ [Hbm0]
        · iapply (slotListSep_congr (P := slotSepKP A₀.projs) (Q := slotSepKP A.projs) fun p hp hv => by
            have h0 : A₀.containsBorrowMut p.1 = Bool.true := mem_regionAbsBorrowMutTys_containsBorrowMut hp
            dsimp only [slotSepKP]; rw [(hkp_bm0 p.1 h0).symm])
          rw [← absMutBorrowOutputsWithKP_eq_slotListSep]; iexact Hbm0
        rw [hmout_take, absMutBorrowOutputsWithKP_eq_slotListSep, hmout_eq]
        iapply (slotListSep_perm (slotSepKP A.projs) hp_bmA hnd_bm_comb (by simp [hlen_b0, hvs_bm1]))
        iapply (slotListSep_append (slotSepKP A.projs) hlen_b0).2
        iframe Hbm0_sl Hbm1
      isplitl [Hpout0 HU_out1_mut]
      · dsimp only [mergedOut_vals, RegionAbs.outSlotData]
        rw [List.map_append, List.drop_left' (by
          rw [List.length_map, List.length_map, A.borrowsMutData_length])]
        have hd_eq : A.projBorrowsData.map (lookupSlotDataVal (outTable₀ ++ outTable₁)) =
            ((A.outSlotData.map (lookupSlotDataVal (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁))).drop A.numBorrowsMut) := by
          dsimp only [RegionAbs.outSlotData, outTable₀, outTable₁]
          rw [List.map_append, List.drop_left' (by
            rw [List.length_map, List.length_map, A.borrowsMutData_length])]
        rw [hd_eq]
        iapply (hmut_3 outHVs₀ outHVs₁ hlen_o0 hlen_o1); iframe Hpout0 HU_out1_mut
      isplitl [Hsh_o0 Hkeep]
      · iapply (shrTokBag_merge hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
      · iapply hshr_3; iframe Hpso0 HU_out₁

theorem stateRel_mergeAbs_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree Eff R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hchild₀ : A₀.childOutTys = []) (hchild₁ : A₁.childOutTys = [])
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext
          (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  let Ω₁ := Ω_l.removeAbs A₀.absId; let Ω₂ := Ω₁.removeAbs A₁.absId; let Ω_r := Ω₂.pushAbs A
  have hmem₀ := List.mem_of_find?_eq_some hA₀; have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem₁' : A₁ ∈ Ω₁.abs := List.mem_filter.mpr ⟨hmem₁, by simp [hne.symm]⟩
  have hnd_lm₀ := nodup_loansMut_of_mem hwf.wf hmem₀; have hnd_lm₁ := nodup_loansMut_of_mem hwf.wf hmem₁
  have hdisj_lm := disj_loansMut_of_mem hwf.wf hmem₀ hmem₁ hne
  have hnd_bm₀ := nodup_borrowsMut_of_mem hwf.wf hmem₀; have hnd_bm₁ := nodup_borrowsMut_of_mem hwf.wf hmem₁
  have hdisj_bm := disj_borrowsMut_of_mem hwf.wf hmem₀ hmem₁ hne
  have hfind_st : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_mergeAbs hwf.wf.allUniqueAbs hwf.uniqueLoanShr hA₀ hA₁ hne hm.toMergeAbs ℓ
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
    %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := State.absIds_nodup_removeAbs hnd A₀.absId
  have hfreshA : A.absId ∉ Ω₂.abs.map RegionAbs.absId := fun hm_a => by
    rcases List.mem_map.mp hm_a with ⟨B, hB, hBid⟩
    exact hfreshAbs ⟨B, hB, hBid⟩
  icases (OwnAbsList.focus_abs hnd hmem₀).1 $$ Habs with ⟨HA₀, Habs₁⟩
  ihave Habs₁' : OwnAbsList (GF := GF) γt E L S S_sym ρ fracsReq fracsOut Ω₁.abs $$ [Habs₁]
  · dsimp only [Ω₁, State.removeAbs]; iexact Habs₁
  icases (OwnAbsList.focus_abs hnd₁ hmem₁').1 $$ Habs₁' with ⟨HA₁, Hrest⟩
  icases OwnAbsEntry.extract_getBack $$ HA₀ with ⟨HA₀, %hb₀⟩
  icases OwnAbsEntry.extract_getBack $$ HA₁ with ⟨HA₁, %hb₁⟩
  cases hget₀ : ρ.getBack A₀.absId with
  | none => simp [hget₀] at hb₀
  | some f₀ =>
  cases hget₁ : ρ.getBack A₁.absId with
  | none => simp [hget₁] at hb₁
  | some f₁ =>
  let back : BackClosure Eff := fun inVals =>
    let inTable := A.inSlotData.zip inVals
    let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
    LeanDev.ITree.ITree.bind (f₁ argsFor₁) fun outVals₁ =>
      let outTable₁ := A₁.outSlotData.zip outVals₁
      let argsFor₀ := A₀.inSlotData.map
        (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
      LeanDev.ITree.ITree.bind (f₀ argsFor₀) fun outVals₀ =>
        let outTable₀ := A₀.outSlotData.zip outVals₀
        let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
        LeanDev.ITree.ITree.ret mergedOutVals
  let ρ' := ρ.setBack A.absId back
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => rfl
  have hwf' := hwf.preserves_mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
    hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hchild₀ hchild₁ hρ_sym
  have hm0 := hm.toMergeAbs
  irevert Hwp
  cases hm
  dsimp only [synthesizeMergeAbsITree]
  rw [hget₁, hget₀]
  iintro Hwp
  imodintro; iexists ρ'; isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · let mergeF : (AbsId → FracMap) → AbsId → FracMap := fun fr a =>
      if a == A.absId then FracMap.add (fr A₀.absId) (fr A₁.absId) else fr a
    let cF : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then none else fracsOut A₁.absId ℓ
    let keepF : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ = Bool.true then fracsOut A₁.absId ℓ else none
    let fracsReq' : AbsId → FracMap := fun a => if a == A.absId then
        FracMap.add (fun ℓ => optQpSub (fracsReq A₀.absId ℓ) (cF ℓ)) (fracsReq A₁.absId) else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a == A.absId then FracMap.add (fracsOut A₀.absId) keepF
      else fracsOut a
    have hmF_ne : ∀ fr : AbsId → FracMap, ∀ B ∈ Ω₂.abs, mergeF fr B.absId = fr B.absId := fun fr B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [mergeF, hne_B]
    have hmF_A : ∀ fr : AbsId → FracMap, mergeF fr A.absId = FracMap.add (fr A₀.absId) (fr A₁.absId) :=
      fun fr => by simp [mergeF]
    have hfold_gen : ∀ fr : AbsId → FracMap, foldAbsFrac Ω_r.abs (mergeF fr) = foldAbsFrac Ω_l.abs fr := by
      intro fr
      have hf0 : foldAbsFrac Ω_l.abs fr = FracMap.add (fr A₀.absId) (foldAbsFrac Ω₁.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₀ hnd
      have hf1 : foldAbsFrac Ω₁.abs fr = FracMap.add (fr A₁.absId) (foldAbsFrac Ω₂.abs fr) :=
        foldAbsFrac_removeAbs fr hmem₁' hnd₁
      have hf_con : foldAbsFrac Ω₂.abs (mergeF fr) = foldAbsFrac Ω₂.abs fr :=
        foldAbsFrac_congr fun B hB => hmF_ne fr B hB
      change foldAbsFrac (Ω₂.abs ++ [A]) (mergeF fr) = foldAbsFrac Ω_l.abs fr
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, hf_con, FracMap.add_empty, hmF_A]
      rw [FracMap.add_comm (f := foldAbsFrac Ω₂.abs fr), FracMap.add_assoc, ← hf1, ← hf0]
    have hfo_ne : ∀ B ∈ Ω₂.abs, fracsOut' B.absId = fracsOut B.absId := fun B hB => by
      have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB)
      simp [fracsOut', hne_B]
    have hfold_r : ∀ fr : AbsId → FracMap,
        foldAbsFrac Ω_r.abs fr = FracMap.add (foldAbsFrac Ω₂.abs fr) (fr A.absId) := by
      intro fr; change foldAbsFrac (Ω₂.abs ++ [A]) fr = _
      rw [foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
    have hsplit₁ : ∀ ℓ, fracsOut A₁.absId ℓ = optQpAdd (cF ℓ) (keepF ℓ) := fun ℓ => by
      simp only [cF, keepF]; split <;> simp
    have hfold_c : ∀ ℓ, foldAbsFrac Ω_l.abs fracsOut ℓ =
        optQpAdd (foldAbsFrac Ω_r.abs fracsOut' ℓ) (cF ℓ) := by
      intro ℓ
      have hL : foldAbsFrac Ω_l.abs fracsOut ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (fracsOut A₁.absId ℓ)) := by
        have h1 := congrFun (hfold_gen fracsOut) ℓ
        rw [← h1, hfold_r, FracMap.add_apply, hmF_A, FracMap.add_apply,
          foldAbsFrac_congr (fun B hB => hmF_ne fracsOut B hB)]
      have hR : foldAbsFrac Ω_r.abs fracsOut' ℓ =
          optQpAdd (foldAbsFrac Ω₂.abs fracsOut ℓ) (optQpAdd (fracsOut A₀.absId ℓ) (keepF ℓ)) := by
        rw [hfold_r, FracMap.add_apply, foldAbsFrac_congr hfo_ne]
        simp only [fracsOut', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
      rw [hL, hR, hsplit₁ ℓ]; exact mrg_optQp_rearrange _ _ _ _
    have hFt : ∀ ℓ, FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        optQpAdd (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_r.env fracsEnv) (foldAbsFrac Ω_r.abs fracsOut')) ℓ)
          (cF ℓ) := by
      intro ℓ; simp only [FracMap.add_apply]; rw [hfold_c ℓ]; exact mrg_optQp_assoc3 _ _ _ _
    have henv_r : Ω_r.env = Ω_l.env := rfl
    icases OwnAbsEntry.extract_dom $$ HA₀ with ⟨HA₀, %hdom₀⟩
    icases OwnAbsEntry.extract_dom $$ HA₁ with ⟨HA₁, %hdom₁⟩
    ihave HA : OwnAbsEntry (GF := GF) γt E L S S_sym ρ' (fracsReq' A.absId) (fracsOut' A.absId) A $$ [HA₀ HA₁]
    · simp only [fracsReq', fracsOut', beq_self_eq_true, ↓reduceIte]
      iapply (ownAbsEntry_mergeAbs hm0 hget₀ hget₁ hnoUncanc hnoUncancProj hdisjProjBorrows
        hdisjKeyPres huniqProjCancel
        (List.nodup_append.mp (hwf.projWF.inSlotNodup A₀ hmem₀)).2.1
        (List.nodup_append.mp (hwf.projWF.inSlotNodup A₁ hmem₁)).2.1
        (List.nodup_append.mp (hwf.projWF.outSlotNodup A₀ hmem₀)).2.1
        (List.nodup_append.mp (hwf.projWF.outSlotNodup A₁ hmem₁)).2.1
        (hwf.projWF.mergeAbs_disj_projLoansData hmem₀ hmem₁ hne)
        hnd_lm₀ hnd_lm₁ hdisj_lm hnd_bm₀ hnd_bm₁ hdisj_bm) $$ HA₀ HA₁
    obtain ⟨_, _, _, _, _, _, _, _, hcb₂, hcb₃, _⟩ := MergeAbs.slot_decomp hm0
    have hcF : ∀ ℓ, (cF ℓ).isSome = Bool.true → A₀.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
      simp only [cF] at hs; split at hs
      · simp at hs
      · rename_i hA; rw [hdom₁.2 ℓ] at hs; exact hcb₃ ℓ hs (Bool.eq_false_iff.mpr hA)
    have hcF_none : ∀ ℓ, A₀.containsLoanShr ℓ = Bool.false → cF ℓ = none := fun ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hcF ℓ (by simpa using hs)] at h; cases h)
    have hreq_none : ∀ {B : RegionAbs} {fr : FracMap},
        (∀ ℓ, (fr ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true) →
        ∀ ℓ, B.containsLoanShr ℓ = Bool.false → fr ℓ = none := fun hd ℓ h =>
      Option.not_isSome_iff_eq_none.mp (fun hs => by rw [hd ℓ (by simpa using hs)] at h; cases h)
    have hmemR : ∀ {B}, B ∈ Ω_r.abs ↔ (B ∈ Ω₂.abs ∨ B = A) := fun {B} => by
      simp only [Ω_r, State.pushAbs, List.mem_append, List.mem_singleton]
    have hmem₂ : ∀ {B}, B ∈ Ω₂.abs ↔ ((B ∈ Ω_l.abs ∧ B.absId ≠ A₀.absId) ∧ B.absId ≠ A₁.absId) := fun {B} => by
      simp [Ω₂, Ω₁, State.removeAbs, List.mem_filter]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
    have hcl_imp : ∀ ℓ, Ω_r.containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanShr_imp hm0 hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcbr_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ¬ Ω_l.containsLoanShr ℓ → Ω_r.containsBorrowShrRes ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns
      · exact .inl h
      · by_cases h0 : B.absId = A₀.absId
        · rw [mem_abs_eq_of_nodup hnd hmem₀ hB h0] at hc
          exact .inr ⟨A, hmemR.mpr (.inr rfl), hcb₂ ℓ hc⟩
        · by_cases h1 : B.absId = A₁.absId
          · rw [mem_abs_eq_of_nodup hnd hmem₁ hB h1] at hc
            cases hA : A.containsBorrowShrRes ℓ
            · exact absurd (.inr ⟨A₀, hmem₀, hcb₃ ℓ hc hA⟩) hns
            · exact .inr ⟨A, hmemR.mpr (.inr rfl), hA⟩
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    have hclm_imp : ∀ ℓ, Ω_r.containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩)
      · exact .inl h
      · rcases hmemR.mp hB with hB2 | rfl
        · exact .inr ⟨B, (hmem₂.mp hB2).1.1, hc⟩
        · rcases MergeAbs.containsLoanMut_imp hm0 hc with h0 | h1
          · exact .inr ⟨A₀, hmem₀, h0⟩
          · exact .inr ⟨A₁, hmem₁, h1⟩
    have hcl_pin : ∀ ℓ, Ω_l.containsLoan ℓ → ¬ Ω_l.containsLoanShr ℓ → ¬ Ω_l.containsLoanMut ℓ →
        Ω_r.containsLoan ℓ := by
      rintro ℓ (h | ⟨B, hB, hc⟩) hns hnm
      · exact .inl h
      · have hnls₀ : A₀.containsLoanShr ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hns (.inr ⟨A₀, hmem₀, h⟩)
        have hnlm₀ : A₀.containsLoanMut ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hnm (.inr ⟨A₀, hmem₀, h⟩)
        have hpart := (regionAbs_containsLoan_iff_parts B ℓ).mp hc
        have hbor : B.containsBorrowShrRes ℓ = Bool.true ∨ B.containsBorrowMut ℓ = Bool.true ∨
            B.containsKeyPresLoan ℓ = Bool.true := by
          rcases hpart with h1 | h2 | h3 | h4 | h5
          · exact absurd (.inr ⟨B, hB, h1⟩) hns
          · exact .inl h2
          · exact absurd (.inr ⟨B, hB, h3⟩) hnm
          · exact .inr (.inl h4)
          · exact .inr (.inr h5)
        have hext := MergeAbs.merge_ext_props hm0 hnlm₀ hnls₀
        by_cases h0 : B.absId = A₀.absId
        · rw [mem_abs_eq_of_nodup hnd hmem₀ hB h0] at hbor
          refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts A ℓ).mpr ?_⟩
          rcases hbor with h2 | h4 | h5
          · exact .inr (.inl (hext.2.2 (.inl h2)))
          · exact .inr (.inr (.inr (.inl (hext.2.1 (.inl h4)))))
          · exact .inr (.inr (.inr (.inr (mrg_containsKeyPresLoan_imp hm0
              (hwf.noPendingProjs A₀ hmem₀) (hwf.noPendingProjs A₁ hmem₁) (.inl h5)))))
        · by_cases h1 : B.absId = A₁.absId
          · rw [mem_abs_eq_of_nodup hnd hmem₁ hB h1] at hbor
            refine .inr ⟨A, hmemR.mpr (.inr rfl), (regionAbs_containsLoan_iff_parts A ℓ).mpr ?_⟩
            rcases hbor with h2 | h4 | h5
            · exact .inr (.inl (hext.2.2 (.inr h2)))
            · exact .inr (.inr (.inr (.inl (hext.2.1 (.inr h4)))))
            · exact .inr (.inr (.inr (.inr (mrg_containsKeyPresLoan_imp hm0
                (hwf.noPendingProjs A₀ hmem₀) (hwf.noPendingProjs A₁ hmem₁) (.inr h5)))))
          · exact .inr ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), hc⟩
    have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
      have hp0 := absValSymBs_removeAbs hmem₀ hnd
      have hp1 := absValSymBs_removeAbs hmem₁' hnd₁
      have hpA := MergeAbs.vals_symBs_perm hm0
      have habs_perm : (Ω_r.abs.flatMap fun B => B.vals.flatMap valAllSymBs).Perm
          (Ω_l.abs.flatMap fun B => B.vals.flatMap valAllSymBs) := by
        change ((Ω₂.abs ++ [A]).flatMap fun B => B.vals.flatMap valAllSymBs).Perm _
        rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ((List.perm_append_comm).trans ?_).trans hp0.symm
        exact (hpA.append_right _).trans (by rw [List.append_assoc]; exact hp1.symm.append_left _)
      exact habs_perm.append_left _
    have hproj_some' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true := by
      intro B hB p hp
      rcases hmemR.mp hB with hB2 | rfl
      · exact hproj_some B (hmem₂.mp hB2).1.1 p hp
      · rcases MergeAbs.projs_mem_imp hm0 hp with hp0 | hp1
        · exact hproj_some A₀ hmem₀ p hp0
        · exact hproj_some A₁ hmem₁ p hp1
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
    isplitl []
    · ipureintro
      intro σ sr hs
      obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
      obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition hm0
      have hex : ∃ B' ∈ Ω_r.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
        by_cases h0 : B.absId = A₀.absId
        · rw [mem_abs_eq_of_nodup hnd hmem₀ hB h0] at hp
          rcases List.mem_append.mp (hp₀.subset hp) with hc | hu
          · rcases List.mem_map.mp hc with ⟨⟨p₀, p₁⟩, hcm, hpe⟩
            obtain ⟨σ', τ₀, R₀, τ₁, R₁, hceq, _⟩ := hspec _ hcm
            rw [hceq] at hpe; cases hpe
          · exact ⟨A, hmemR.mpr (.inr rfl), τ, R, hpA.symm.subset (List.mem_append_left _ hu)⟩
        · by_cases h1 : B.absId = A₁.absId
          · rw [mem_abs_eq_of_nodup hnd hmem₁ hB h1] at hp
            rcases List.mem_append.mp (hp₁.subset hp) with hc | hu
            · rcases List.mem_map.mp hc with ⟨⟨p₀, p₁⟩, hcm, hpe⟩
              obtain ⟨σ', τ₀, R₀, τ₁, R₁, hceq, _⟩ := hspec _ hcm
              rw [hceq] at hpe; dsimp only at hpe; cases hpe
              have hp_l : AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs :=
                hp₀.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨_, hcm, by cases hceq; simp⟩))
              exact absurd rfl (hnopl A₀ hmem₀ (.projLoans σ τ₀ R₀) hp_l rfl)
            · exact ⟨A, hmemR.mpr (.inr rfl), τ, R, hpA.symm.subset (List.mem_append_right _ hu)⟩
          · exact ⟨B, hmemR.mpr (.inl (hmem₂.mpr ⟨⟨hB, h0⟩, h1⟩)), τ, R, hp⟩
      refine ⟨hex, ?_, fun hc => ?_, hS⟩
      · intro C hC p hpc hpl
        rcases hmemR.mp hC with hC2 | rfl
        · exact hnopl C (hmem₂.mp hC2).1.1 p hpc hpl
        · rcases MergeAbs.projs_mem_imp hm0 hpc with hp' | hp'
          · exact hnopl A₀ hmem₀ p hp' hpl
          · exact hnopl A₁ hmem₁ p hp' hpl
      · apply hnv
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases hmemR.mp hC with hC2 | rfl
          · exact .inr ⟨C, (hmem₂.mp hC2).1.1, hcw⟩
          · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw
            rcases hcw with ⟨w, hw, hcw⟩
            rcases MergeAbs.vals_mem_imp hm0 w hw with h0 | h1
            · exact .inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, h0, hcw⟩⟩
            · exact .inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, h1, hcw⟩⟩
    isplitl []
    · ipureintro
      refine ⟨hwf'.wf.allUniqueAbs, (hsb_perm.nodup_iff.mpr hsb_nd),
        (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)), hproj_some',
        hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ h
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 =>
          mrg_abs_loanShr_not_env hwf.uniqueLoanShr hmem₀ h0 h)
        have := hshr_e ℓ h; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
      · intro ℓ B hB hc
        rcases hmemR.mp hB with hB2 | rfl
        · have hneA : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB2)
          simp only [fracsReq', beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte]
          have hB0 := (hmem₂.mp hB2).1.1
          have hneB0 : A₀.absId ≠ B.absId := fun he => (hmem₂.mp hB2).1.2 he.symm
          have hcn : cF ℓ = none :=
            hcF_none ℓ (Bool.eq_false_iff.mpr fun h0 => by
              rw [mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₀ hB0 hneB0 h0] at hc; cases hc)
          have := hshr_a ℓ B hB0 hc; rw [hFt ℓ, hcn, optQpAdd_none_right] at this; exact this
        · simp only [fracsReq', beq_self_eq_true, ↓reduceIte, FracMap.add_apply]
          rcases MergeAbs.containsLoanShr_imp hm0 hc with h0 | h1
          · have h1n := mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₀ hmem₁ hne h0
            rw [hreq_none hdom₁.1 ℓ h1n, optQpAdd_none_right]
            have h00 := hshr_a ℓ A₀ hmem₀ h0; rw [hFt ℓ] at h00
            exact optQpLe_optQpSub h00
          · have h0n := mrg_abs_loanShr_unique hwf.uniqueLoanShr hmem₁ hmem₀ (Ne.symm hne) h1
            have hcn : cF ℓ = none := hcF_none ℓ h0n
            rw [hreq_none hdom₀.1 ℓ h0n, hcn, optQpSub_none_left, optQpAdd_none_left]
            have h11 := hshr_a ℓ A₁ hmem₁ h1; rw [hFt ℓ, hcn, optQpAdd_none_right] at h11
            exact h11
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        have hcn : cF ℓ = none := hcF_none ℓ (Bool.eq_false_iff.mpr fun h => hnoc (.inr ⟨A₀, hmem₀, h⟩))
        refine ⟨hcbr_imp ℓ hbor hnoc, fun hc => hnoc (hcl_imp ℓ hc), ?_⟩
        rw [hFt ℓ, hcn, optQpAdd_none_right] at hft; exact hft
      · intro ℓ hs; exact hS ℓ (by rw [hFt ℓ, mrg_optQpAdd_isSome, hs, Bool.true_or])
      · intro ℓ v_shr hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hmv⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf)
        exact ⟨u_pl, hv_s, hSℓ, hns, hmv.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · exact (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state
          (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        exact ⟨hcl_pin ℓ hcl hnshr hnmut, fun hc => hnshr (hcl_imp ℓ hc), fun hc => hnmut (hclm_imp ℓ hc), hLeq⟩
      · exact hS_ext
    · isplitl [Henv]
      · dsimp only [State.pushAbs, State.removeAbs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
      isplitl [Hrest HA]
      · dsimp only [OwnAbsList, State.pushAbs, State.removeAbs]
        iapply BI.BigSepL.bigSepL_append.2; isplitl [Hrest]
        · ihave Hrest' : ([∗list] A ∈ ((Ω_l.abs.filter (fun B => B.absId != A₀.absId)).filter (fun B => B.absId != A₁.absId)),
              OwnAbsEntry (GF := GF) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A) $$ [Hrest]
          · dsimp only [Ω₁, State.removeAbs]; iexact Hrest
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hB => ?_) $$ Hrest'
          have hB' : B ∈ Ω₂.abs := List.mem_of_getElem? hB
          have hne_B : B.absId ≠ A.absId := fun he => hfreshA (he ▸ List.mem_map_of_mem hB')
          simp only [fracsReq', fracsOut', beq_false_of_ne hne_B, Bool.false_eq_true, ↓reduceIte]
          exact OwnAbsEntry.congr_env (by simp [ρ', SemEnv.getBack, SemEnv.setBack, hne_B])
        · iapply BI.BigSepL.bigSepL_cons.2; isplitl [HA]; · iexact HA
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
      · isplitl [Hpool]
        · iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp

-- @@REGION sr-merge END

-- @@REGION sr-toabs BEGIN
/-! #### `toAbs` (Option A): anonymous values carry no outer loans -/

private theorem toabs_ownValCellsNoAddr_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (v : LLBC.Val), LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ⊢ ⌜v.hasOuterLoan = Bool.false⌝
  | .lit _ | .rawPtr _ _ | .bot _ | .borrowShr _ | .borrowRes _ | .borrowMut _ _
  | .unsafeCell _ _ _ | .adt _ _ _ _ => by
      iintro _; ipureintro; rfl
  | .pair v₀ v₁ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨H₀, H₁⟩
      icases toabs_ownValCellsNoAddr_noOuterLoan v₀ $$ H₀ with %h₀
      icases toabs_ownValCellsNoAddr_noOuterLoan v₁ $$ H₁ with %h₁
      ipureintro; simp [LLBC.Val.hasOuterLoan, h₀, h₁]
  | .left v _ | .right v _ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro H; icases toabs_ownValCellsNoAddr_noOuterLoan v $$ H with %h
      ipureintro; simpa [LLBC.Val.hasOuterLoan] using h
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _
  | .unsafeCellShr _ _ _ | .adtShr _ _ _ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]; iintro %h; exact h.elim

private theorem OwnValLoanFrac.toabs_hasOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
        ⌜v_llbc.hasOuterLoan = Bool.false → v.hasOuterLoan = Bool.false⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | loanMut ℓ τ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%τ_llbc, %heq, _⟩; subst heq; ipureintro; intro h; simp [LLBC.Val.hasOuterLoan] at h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, ⟨%_, %heq, _⟩, _⟩; subst heq; ipureintro; intro h
    simp [LLBC.Val.hasOuterLoan] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro h
    simp only [LLBC.Val.hasOuterLoan, Bool.or_eq_false_iff] at h
    simp [Val.hasOuterLoan, g₀ h.1, g₁ h.2]
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | _ => intro _ _; iintro _; ipureintro; intro _; rfl

private theorem toabs_hasOuterLoan_of_noBorrowMutAndLoans {v : Val}
    (h : valHasNoBorrowMutAndLoans v = Bool.true) : v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [valHasNoBorrowMutAndLoans, Val.hasOuterLoan]
private theorem llbcVal_update_update_same {v : LLBC.Val} {vh : LLBC.ValHole} {a v₁ b v₂ : LLBC.Val}
    (h₁ : v.update vh a = some v₁) (h₂ : v₁.update vh b = some v₂) :
    v.update vh b = some v₂ := by
  induction vh generalizing a v₁ b v₂ with
  | here => cases h₁; exact h₂
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.update] at h₁ h₂ ⊢
    all_goals split at h₁ <;> try cases h₁
    all_goals
      rename_i heq
      obtain ⟨v', hv', hlk⟩ := LLBC.Val.update_lookup_self v vh heq _
      rw [h₁] at hv'; cases hv'
      split at h₂ <;> try cases h₂
      rename_i heq2
      rw [hlk] at heq2; cases heq2
      exact ih h₁ h₂

private theorem reconstructBorrowedValITree_eq_ret_of_empty {E : LeanDev.ITree.Effect}
    {w : Val} {dv : DataVal} {table : List ((Loan × DataTy) × DataVal)}
    (hem : w.activeLoansMutI = []) :
    reconstructBorrowedValITree (E := E) w dv table = LeanDev.ITree.ITree.ret dv := by
  induction w with
  | pair v₀ v₁ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | left v₀ _ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | right v₁ _ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | loanMut _ _ => simp [Val.activeLoansMutI] at hem
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.activeLoansMutI] at hem; exact ih hem
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl

private theorem reconstructBorrowedValITree_congr_table {E : LeanDev.ITree.Effect} :
    ∀ {w : Val} {dv : DataVal} {t₁ t₂ : List ((Loan × DataTy) × DataVal)},
      (∀ p ∈ w.activeLoansMutData, lookupLoanDataVal t₁ p = lookupLoanDataVal t₂ p) →
      reconstructBorrowedValITree (E := E) w dv t₁ = reconstructBorrowedValITree (E := E) w dv t₂ := by
  intro w; induction w with
  | loanMut ℓ τ =>
    intro dv t₁ t₂ hcon
    simp only [reconstructBorrowedValITree]
    exact congrArg LeanDev.ITree.ITree.ret (hcon _ (by simp [Val.activeLoansMutData]))
  | pair v₀ v₁ ih₀ ih₁ =>
    intro dv t₁ t₂ hcon
    simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | pair dv₀ dv₁ =>
        dsimp only
        rw [ih₀ (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp])),
          ih₁ (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | left v₀ _ ih =>
    intro dv t₁ t₂ hcon; simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | inl dv₀ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | right v₁ _ ih =>
    intro dv t₁ t₂ hcon; simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | inr dv₁ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro dv t₁ t₂ hcon; exact ih fun p hp => hcon p (by simp [Val.activeLoansMutData, hp])
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro _ _ _ _; rfl

private theorem activeLoansMutData_eq_map_tys (w : Val) :
    w.activeLoansMutData = (activeLoanMutTys w).map toTypedSlot := by
  induction w <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot, *]

private theorem activeLoansMutI_length_eq (w : Val) :
    w.activeLoansMutI.length = w.activeLoansMutData.length := by
  induction w with
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeLoansMutI, Val.activeLoansMutData, List.length_append]
    rw [ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.activeLoansMutI, Val.activeLoansMutData]; exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl


/-- Pure `DataVal` shape of a value, looking through shared loans and mutable borrows. -/
private def toabsShape : Val → DataVal → Prop
  | .left v _, .inl hv => toabsShape v hv
  | .right v _, .inr hv => toabsShape v hv
  | .pair a b, .pair ha hb => toabsShape a ha ∧ toabsShape b hb
  | .loanShr _ v, hv => toabsShape v hv
  | .borrowMut _ v, hv => toabsShape v hv
  | .left _ _, _ | .right _ _, _ | .pair _ _, _ => False
  | _, _ => True

private theorem OwnShrPayload.toabs_shape {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {q : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnShrPayload (GF := GF) γt L S ρ q a f_bor f_loan v v_llbc hv S_sym ⊢ ⌜toabsShape v hv⌝ := by
  intro q a f_bor f_loan v; induction v generalizing q a f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %_, %_, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, _, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

private theorem OwnValLoanFrac.toabs_shape {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜toabsShape v hv⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, _, _, H⟩
    icases OwnShrPayload.toabs_shape $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

private theorem toabs_reconstructBorrowedValITree_of_shape {E : LeanDev.ITree.Effect}
    (table : List ((Loan × DataTy) × DataVal)) :
    ∀ {w : Val} {hv : DataVal}, toabsShape w hv →
      ∃ hv_out, reconstructBorrowedValITree (E := E) w hv table = LeanDev.ITree.ITree.ret hv_out := by
  intro w; induction w with
  | loanMut ℓ τ => intro _ _; exact ⟨_, rfl⟩
  | left v₀ τ₁ ih =>
    intro hv h
    cases hv with
    | inl hv₀ =>
      obtain ⟨hv₀', hr⟩ := ih (hv := hv₀) h
      refine ⟨.inl hv₀', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; rw [reconstructBorrowedValITree_eq_ret_of_empty (List.isEmpty_iff.mp hem)] at hr
        cases LeanDev.ITree.ret_inj.mp hr; rfl
      · rw [hr, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | right v₁ τ₀ ih =>
    intro hv h
    cases hv with
    | inr hv₁ =>
      obtain ⟨hv₁', hr⟩ := ih (hv := hv₁) h
      refine ⟨.inr hv₁', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; rw [reconstructBorrowedValITree_eq_ret_of_empty (List.isEmpty_iff.mp hem)] at hr
        cases LeanDev.ITree.ret_inj.mp hr; rfl
      · rw [hr, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv h
    cases hv with
    | pair hv₀ hv₁ =>
      obtain ⟨hv₀', hr₀⟩ := ih₀ (hv := hv₀) h.1
      obtain ⟨hv₁', hr₁⟩ := ih₁ (hv := hv₁) h.2
      refine ⟨.pair hv₀' hv₁', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        rw [reconstructBorrowedValITree_eq_ret_of_empty hem.1] at hr₀
        rw [reconstructBorrowedValITree_eq_ret_of_empty hem.2] at hr₁
        cases LeanDev.ITree.ret_inj.mp hr₀; cases LeanDev.ITree.ret_inj.mp hr₁; rfl
      · rw [hr₀, LeanDev.ITree.bind_ret, hr₁, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | loanShr _ _ ih | borrowMut _ _ ih => intro hv h; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => intro hv _; exact ⟨hv, rfl⟩

/-- Ending all loans of a loan-carrying, borrow-free value `w` at physical address `a`:
    mutable loans consume detached `↦mut[γt]` tokens from `absMutLoanInputs`, and shared
    loans consume their pool tokens (taken from `shrTokBag γt L S F ls`) and are unshared via
    `OwnValLoanFrac.end_top_loanShr_at_hole` (`↑syncN ⊆ E`). Completely `LLBCThread`-free! -/
private theorem toabs_resolve {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ls : List Loan}
    (hls : ls.Nodup) :
    ∀ {w : Val} {fb fl F : FracMap} {a : PL.Addr} {w_llbc : LLBC.Val} {hv_u : DataVal}
      {loanHVs : List DataVal},
      w.hasNoBorrowsOrBot = Bool.true → w.isEnvVal = Bool.true →
      ((w.activeLoansMutData.map Prod.fst).Nodup) →
      (∀ ℓ, w.countLoanShr ℓ ≤ 1) →
      (∀ ℓ, w.containsLoanShr ℓ = Bool.true → F ℓ = fl ℓ) →
      (∀ ℓ, (F ℓ).isSome = Bool.true → ℓ ∈ ls) →
      loanHVs.length = w.activeLoansMutData.length →
      absMutLoanInputs (GF := GF) γt L (activeLoanMutTys w) loanHVs -∗
      shrTokBag γt L S F ls -∗
      OwnValLoanFrac γt L S ρ fb fl w w_llbc hv_u S_sym -∗
      LLBC.Iris.ownValCells γt a w_llbc ={E}=∗
      ∃ w_out_llbc hv_out,
        ⌜reconstructBorrowedValITree (E := Eff) w hv_u (w.activeLoansMutData.zip loanHVs) =
            LeanDev.ITree.ITree.ret hv_out ∧
         w_out_llbc.sizeof = w_llbc.sizeof ∧
         OwnPlainValTy w.ty w_out_llbc hv_out⌝ ∗
        shrTokBag γt L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else F ℓ) ls ∗
        LLBC.Iris.ownValCells γt a w_out_llbc := by
  intro w; induction w with
  | lit l =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    obtain ⟨hvl, hhv, _⟩ := h
    subst hvl; subst hhv
    have hF : (fun ℓ => if (Val.lit l).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists .lit (toLLBCLit l), .lit (evalLitData l)
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, ?_⟩
      cases l <;> simp [Val.ty, toLLBCLit, evalLitData] <;> constructor
    iframe Hbag Hcells
  | rawPtr bi off τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    obtain ⟨hvl, hhv, _⟩ := h
    subst hvl; subst hhv
    have hF : (fun ℓ => if (Val.rawPtr bi off τ).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists .rawPtr bi off, .rawPtr bi off
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, .rawPtr bi off τ⟩
    iframe Hbag Hcells
  | sym σ τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    have hF : (fun ℓ => if (Val.sym σ τ).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists w_llbc, hv_u
    isplitl []; · ipureintro; exact ⟨rfl, rfl, h.2.1⟩
    iframe Hbag Hcells
  | loanMut ℓ τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ hlen
    have hF : (fun ℓ' => if (Val.loanMut ℓ τ).containsLoanShr ℓ' = Bool.true then none else F ℓ') = F := by
      funext ℓ'; simp [Val.containsLoanShr]
    rw [hF]
    cases loanHVs with
    | nil => cases hlen
    | cons hv₀ rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        iintro Hmut Hbag; dsimp only [OwnValLoanFrac]; iintro ⟨%τ_llbc, %h⟩ Hcells
        obtain ⟨hvl, hsz, _⟩ := h
        subst hvl
        dsimp only [activeLoanMutTys, absMutLoanInputs] at *
        icases Hmut with ⟨⟨%v_i_llbc, Hmut_tok, %hp⟩, _⟩
        ihave Haddr : ((L ℓ ↦addr a) : IProp GF) $$ [Hcells]
        · dsimp only [LLBC.Iris.ownValCells]; iexact Hcells
        icases (LLBC.Iris.mutLoanTok_addr_equiv (GF := GF)).1 $$ [Haddr Hmut_tok] with ⟨_, Hcells_out⟩
        · iframe Haddr Hmut_tok
        imodintro; iexists v_i_llbc, hv₀
        isplitl []
        · ipureintro
          exact ⟨by simp [reconstructBorrowedValITree, lookupLoanDataVal, Val.activeLoansMutData],
            hp.sizeof_eq.trans hsz.symm, hp⟩
        iframe Hbag Hcells_out
  | left v₀ τ₁ ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀_llbc, %τ₁_llbc, %hv₀, %h, Hv₀⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Htag, Hcells₀, Hpad⟩
    ihave Hmut₀ : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₀) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) (a := a.shift 1) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlen) $$ Hmut₀ Hbag Hv₀ Hcells₀ with
      ⟨%w₀_out, %hv₀_out, %hres, Hbag', Hcells₀'⟩
    obtain ⟨hrec₀, hsz₀, hp₀⟩ := hres
    have hrec : reconstructBorrowedValITree (E := Eff) (.left v₀ τ₁) (.inl hv₀)
        ((Val.left v₀ τ₁).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.inl hv₀_out) := by
      simp only [reconstructBorrowedValITree, Val.activeLoansMutData]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutData, ← activeLoansMutI_length_eq, hem]; rfl)
        subst hnil; rw [reconstructBorrowedValITree_eq_ret_of_empty hem] at hrec₀
        cases LeanDev.ITree.ret_inj.mp hrec₀; rfl
      · rw [hrec₀, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₀.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.left v₀ τ₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists .left w₀_out τ₁_llbc, .inl hv₀_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₀], .left hp₀ hsz⟩
    rw [← hFeq]; isplitl [Hbag']; · iexact Hbag'
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₀]; iframe Htag Hcells₀' Hpad
  | right v₁ τ₀ ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁_llbc, %τ₀_llbc, %hv₁, %h, Hv₁⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Htag, Hcells₁, Hpad⟩
    ihave Hmut₁ : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₁) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) (a := a.shift 1) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlen) $$ Hmut₁ Hbag Hv₁ Hcells₁ with
      ⟨%w₁_out, %hv₁_out, %hres, Hbag', Hcells₁'⟩
    obtain ⟨hrec₁, hsz₁, hp₁⟩ := hres
    have hrec : reconstructBorrowedValITree (E := Eff) (.right v₁ τ₀) (.inr hv₁)
        ((Val.right v₁ τ₀).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.inr hv₁_out) := by
      simp only [reconstructBorrowedValITree, Val.activeLoansMutData]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutData, ← activeLoansMutI_length_eq, hem]; rfl)
        subst hnil; rw [reconstructBorrowedValITree_eq_ret_of_empty hem] at hrec₁
        cases LeanDev.ITree.ret_inj.mp hrec₁; rfl
      · rw [hrec₁, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.right v₁ τ₀).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists .right w₁_out τ₀_llbc, .inr hv₁_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₁], .right hp₁ hsz⟩
    rw [← hFeq]; isplitl [Hbag']; · iexact Hbag'
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₁]; iframe Htag Hcells₁' Hpad
  | pair v₀ v₁ ih₀ ih₁ =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutData, List.map_append, List.nodup_append] at hnd
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀_llbc, %v₁_llbc, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %h, Hv₀, Hv₁⟩
    obtain ⟨hvl, hhv, _, hfl⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Hcells₀, Hcells₁⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₀
      with ⟨Hv₀, %hfl₀⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₁
      with ⟨Hv₁, %hfl₁⟩
    have hcnt₀ : ∀ ℓ, v₀.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt₁ : ∀ ℓ, v₁.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hdisj : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → v₁.containsLoanShr ℓ = Bool.false := fun ℓ h₀ => by
      have h := hcnt ℓ; simp only [Val.countLoanShr] at h
      have p₀ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₀
      cases h₁ : v₁.containsLoanShr ℓ
      · rfl
      · have p₁ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₁; omega
    have hnone : ∀ {fl' : FracMap} {v' : Val} (hfl' : ∀ ℓ, (fl' ℓ).isSome = v'.containsLoanShr ℓ) ℓ,
        v'.containsLoanShr ℓ = Bool.false → fl' ℓ = none := fun hfl' ℓ h => by
      have := hfl' ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
    have hF₀ : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → F ℓ = fl₀ ℓ := fun ℓ h₀ => by
      rw [hF ℓ (by simp [Val.containsLoanShr, h₀]), hfl, FracMap.add_apply,
        hnone hfl₁ ℓ (hdisj ℓ h₀), optQpAdd_none_right]
    have hF₁ : ∀ ℓ, v₁.containsLoanShr ℓ = Bool.true →
        (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ = fl₁ ℓ := fun ℓ h₁ => by
      have h₀ : v₀.containsLoanShr ℓ = Bool.false := by
        cases h : v₀.containsLoanShr ℓ
        · rfl
        · rw [hdisj ℓ h] at h₁; cases h₁
      simp only [h₀, Bool.false_eq_true, ↓reduceIte]
      rw [hF ℓ (by simp [Val.containsLoanShr, h₁]), hfl, FracMap.add_apply, hnone hfl₀ ℓ h₀,
        optQpAdd_none_left]
    have hcov₁ : ∀ ℓ, ((fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ).isSome =
        Bool.true → ℓ ∈ ls := fun ℓ h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ h
    let hvs₀ := loanHVs.take v₀.activeLoansMutData.length
    let hvs₁ := loanHVs.drop v₀.activeLoansMutData.length
    have hsplit : loanHVs = hvs₀ ++ hvs₁ := (List.take_append_drop _ _).symm
    have hlen₀ : hvs₀.length = v₀.activeLoansMutData.length :=
      List.length_take_of_le (by rw [hlen]; simp [Val.activeLoansMutData])
    have hlen₁ : hvs₁.length = v₁.activeLoansMutData.length := by
      have h := congrArg List.length hsplit; rw [hlen, List.length_append, hlen₀] at h
      simp only [Val.activeLoansMutData, List.length_append] at h; omega
    let slotSep : (Loan × Ty) → DataVal → IProp GF := fun p hv => iprop(∃ (v_llbc : LLBC.Val),
      ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
    ihave Hmut_sl : slotListSep slotSep (activeLoanMutTys v₀ ++ activeLoanMutTys v₁) (hvs₀ ++ hvs₁) $$ [Hmut]
    · rw [← hsplit, ← absMutLoanInputs_eq_slotListSep]
      simp only [activeLoanMutTys]; iexact Hmut
    icases (slotListSep_append slotSep (by rw [hlen₀, activeLoansMutData_eq_map_tys, List.length_map])).1
      $$ Hmut_sl with ⟨Hmut₀, Hmut₁⟩
    ihave Hmut₀' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₀) hvs₀ $$ [Hmut₀]
    · rw [absMutLoanInputs_eq_slotListSep]; iexact Hmut₀
    ihave Hmut₁' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₁) hvs₁ $$ [Hmut₁]
    · rw [absMutLoanInputs_eq_slotListSep]; iexact Hmut₁
    imod (ih₀ (fb := fb₀) (fl := fl₀) (F := F) (a := a) hnb.1 henv.1 hnd.1 hcnt₀ hF₀ hcov hlen₀) $$
      Hmut₀' Hbag Hv₀ Hcells₀ with ⟨%w₀_out, %hv₀_out, %hres₀, Hbag₁, Hcells₀'⟩
    obtain ⟨hrec₀, hsz₀, hp₀⟩ := hres₀
    imod (ih₁ (fb := fb₁) (fl := fl₁) (F := fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ')
      (a := a.shift v₀_llbc.sizeof) hnb.2 henv.2 hnd.2.1 hcnt₁ hF₁ hcov₁ hlen₁) $$
      Hmut₁' Hbag₁ Hv₁ Hcells₁ with ⟨%w₁_out, %hv₁_out, %hres₁, Hbag₂, Hcells₁'⟩
    obtain ⟨hrec₁, hsz₁, hp₁⟩ := hres₁
    have hrec : reconstructBorrowedValITree (E := Eff) (.pair v₀ v₁) (.pair hv₀ hv₁)
        ((Val.pair v₀ v₁).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.pair hv₀_out hv₁_out) := by
      rw [hsplit]; simp only [Val.activeLoansMutData]; rw [List.zip_append hlen₀.symm]
      let t₀ := v₀.activeLoansMutData.zip hvs₀; let t₁ := v₁.activeLoansMutData.zip hvs₁
      have hzip_eq : t₀ ++ t₁ = ((activeLoanMutTys v₀ ++ activeLoanMutTys v₁).map toTypedSlot).zip (hvs₀ ++ hvs₁) := by
        rw [List.map_append, List.zip_append (by rw [hlen₀, activeLoansMutData_eq_map_tys, List.length_map])]
        simp only [t₀, t₁, activeLoansMutData_eq_map_tys]
      have hc₀ : reconstructBorrowedValITree (E := Eff) v₀ hv₀ (t₀ ++ t₁) = LeanDev.ITree.ITree.ret hv₀_out := by
        refine (reconstructBorrowedValITree_congr_table fun p hp => ?_).trans hrec₀
        rw [activeLoansMutData_eq_map_tys, List.mem_map] at hp
        rcases hp with ⟨p', hp', rfl⟩
        rw [hzip_eq, activeLoansMutData_eq_map_tys]
        exact mrg_lookupLoanDataVal_append_left (by rw [hlen₀, activeLoansMutData_eq_map_tys, List.length_map]) hp'
      have hc₁ : reconstructBorrowedValITree (E := Eff) v₁ hv₁ (t₀ ++ t₁) = LeanDev.ITree.ITree.ret hv₁_out := by
        refine (reconstructBorrowedValITree_congr_table fun p hp => ?_).trans hrec₁
        rw [activeLoansMutData_eq_map_tys, List.mem_map] at hp
        rcases hp with ⟨p', hp', rfl⟩
        rw [hzip_eq, activeLoansMutData_eq_map_tys]
        refine mrg_lookupLoanDataVal_append_right (by rw [hlen₀, activeLoansMutData_eq_map_tys, List.length_map]) fun hm => ?_
        have hm' : p'.1 ∈ v₀.activeLoansMutData.map Prod.fst := by
          rw [activeLoansMutData_eq_map_tys, List.map_map]; simpa [toTypedSlot] using hm
        have hp_mem : p'.1 ∈ v₁.activeLoansMutData.map Prod.fst := by
          rw [activeLoansMutData_eq_map_tys, List.map_map]; exact List.mem_map.mpr ⟨p', hp', rfl⟩
        exact hnd.2.2 p'.1 hm' p'.1 hp_mem rfl
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        have hn₀ : hvs₀ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₀, ← activeLoansMutI_length_eq, hem.1]; rfl)
        have hn₁ : hvs₁ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₁, ← activeLoansMutI_length_eq, hem.2]; rfl)
        rw [hn₀, reconstructBorrowedValITree_eq_ret_of_empty hem.1] at hrec₀
        rw [hn₁, reconstructBorrowedValITree_eq_ret_of_empty hem.2] at hrec₁
        cases LeanDev.ITree.ret_inj.mp hrec₀; cases LeanDev.ITree.ret_inj.mp hrec₁; rfl
      · dsimp only [t₀, t₁] at hc₀ hc₁; rw [hc₀, LeanDev.ITree.bind_ret, hc₁, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else
          (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ) =
        (fun ℓ => if (Val.pair v₀ v₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := by
      funext ℓ; simp only [Val.containsLoanShr]
      rcases Bool.eq_false_or_eq_true (v₀.containsLoanShr ℓ) with h₀ | h₀ <;>
        rcases Bool.eq_false_or_eq_true (v₁.containsLoanShr ℓ) with h₁ | h₁ <;> simp [h₀, h₁]
    imodintro; iexists .pair w₀_out w₁_out, .pair hv₀_out hv₁_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₀, hsz₁], .pair hp₀ hp₁⟩
    rw [← hFeq]; isplitl [Hbag₂]; · iexact Hbag₂
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₀]; iframe Hcells₀' Hcells₁'
  | loanShr ℓ x ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag Hv Hcells
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv
      with ⟨Hv, %hfl⟩
    have hcont : (Val.loanShr ℓ x).containsLoanShr ℓ = Bool.true := by simp [Val.containsLoanShr]
    have hFℓ : F ℓ = fl ℓ := hF ℓ hcont
    obtain ⟨q, hq⟩ : ∃ q, fl ℓ = some q := Option.isSome_iff_exists.mp (by rw [hfl ℓ]; exact hcont)
    have hmem : ℓ ∈ ls := hcov ℓ (by rw [hFℓ, hq]; rfl)
    icases (shrTokBag_extract_single γt L S (hFℓ.trans hq) hmem hls).1 $$ Hbag with ⟨Htok, Hbag'⟩
    have hcnt_node : (Val.loanShr ℓ x).countLoanShr ℓ ≤ 1 := hcnt ℓ
    ihave Htok' : optShrTok γt L S ℓ (fl ℓ) $$ [Htok]
    · rw [hq]; iexact Htok
    have hnil_nb : ∀ w : Val, w.hasNoBorrowsOrBot = Bool.true → valAllSymBs w = [] := fun w hw => by
      induction w <;> simp_all [Val.hasNoBorrowsOrBot, valAllSymBs]
    have hnil_x : valAllSymBs x = [] := hnil_nb x hnb
    ihave Hv_emp : OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ x) w_llbc hv_u SymCtx.empty $$ [Hv]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty) (fun σ hc => by
        have hm := mem_valAllSymBs_iff.mpr hc
        change σ ∈ valAllSymBs x at hm; rw [hnil_x] at hm; cases hm)).mp
      iexact Hv
    imod (OwnValLoanFrac.end_top_loanShr_at_hole hsub (v := .loanShr ℓ x) (w := x) (v' := x)
      (vh := .here) rfl rfl rfl hcnt_node) $$ Htok' Hv_emp with
      ⟨%x_llbc, %w_own, %v_llbc', %a_shr, %hlk, #Haddr_shr, Hmut_w, Hx_emp⟩
    ihave Hx : OwnValLoanFrac (GF := GF) γt L S ρ fb (fun ℓ' => if (ℓ' == ℓ) = true then none else fl ℓ')
        x v_llbc' hv_u S_sym $$ [Hx_emp]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym) (fun σ hc => by
        have hm := mem_valAllSymBs_iff.mpr hc; rw [hnil_x] at hm; cases hm)).mp
      iexact Hx_emp
    obtain ⟨hll, hlu, hrel⟩ := hlk
    have hw_eq : w_llbc = .loanShr (L ℓ) x_llbc := by
      simpa [toLLBCValHole, LLBC.Val.lookup] using hll
    subst hw_eq
    have hv'_eq : v_llbc' = w_own := by
      simp only [toLLBCValHole, LLBC.Val.update] at hlu; exact (Option.some.inj hlu).symm
    subst hv'_eq
    ihave Haddr_a : ((L ℓ ↦addr a) : IProp GF) $$ [Hcells]
    · dsimp only [LLBC.Iris.ownValCells]; iexact Hcells
    icases (LLBC.Iris.mutLoanTok_addr_equiv (GF := GF)).1 $$ [Haddr_a Hmut_w] with ⟨_, Hcells_w⟩
    · iframe Haddr_a Hmut_w
    have hxF : ∀ ℓ', x.containsLoanShr ℓ' = Bool.true →
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ' =
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'') ℓ' := fun ℓ' h => by
      simp only; split
      · rfl
      · exact hF ℓ' (by simp [Val.containsLoanShr, h])
    have hxcov : ∀ ℓ', ((fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ').isSome = Bool.true →
        ℓ' ∈ ls := fun ℓ' h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ' h
    ihave Hmut' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys x) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (hv_u := hv_u) (a := a)
      (fl := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'')
      (F := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'')
      hnb henv hnd (fun ℓ' => by have := hcnt ℓ'; simp only [Val.countLoanShr] at this; omega)
      hxF hxcov hlen) $$ Hmut' Hbag' Hx Hcells_w with
      ⟨%w_out, %hv_out, %hres, Hbag'', Hcells_out⟩
    obtain ⟨hrec, hsz_w, hp⟩ := hres
    have hFeq : (fun ℓ' => if x.containsLoanShr ℓ' = Bool.true then none else
          (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ') =
        (fun ℓ' => if (Val.loanShr ℓ x).containsLoanShr ℓ' = Bool.true then none else F ℓ') := by
      funext ℓ'; simp only [Val.containsLoanShr]
      by_cases h : ℓ' = ℓ
      · subst h; simp
      · simp [h]
    imodintro; iexists w_out, hv_out
    isplitl []; · ipureintro; exact ⟨hrec, hsz_w.trans hrel.sizeof_eq.symm, hp⟩
    rw [← hFeq]; iframe Hbag'' Hcells_out
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    intro _ _ _ _ _ _ _ hnb; cases hnb
  | ignored _ =>
    intro _ _ _ _ _ _ _ _ henv; cases henv

private theorem toabs_noBor_props {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.activeBorrowsMut = [] ∧ activeBorrowMutTys v = [] ∧ (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    absValNoNestedRef v = Bool.true := by
  refine ⟨?_, ?_, fun ℓ => ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.activeBorrowsMut, Val.activeBorrowsMutI,
      activeBorrowMutTys, valContainsBorrowShrRes, absValNoNestedRef]

private theorem toabs_plain_props {v : Val} {ℓ : Loan} (h : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true ∧ v.containsLoanShr ℓ = Bool.false := by
  refine ⟨?_, ?_⟩ <;> induction v <;> simp_all [Val.isPlainVal, absValNoNestedRef, Val.containsLoanShr]

private theorem ToAbs.toabs_activeLoanMutTys_eq {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, activeLoanMutTys]
  | mutLoan | sharedLoan => simp [activeLoanMutTys]
  | sharedBorrow | mutBorrow | symB => cases hnb

private theorem ToAbs.toabs_activeLoansMutData_eq {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData = w.activeLoansMutData := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.activeLoansMutData = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutData]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → v.activeLoansMutData = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutData]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, Val.activeLoansMutData]
  | mutLoan | sharedLoan => simp [Val.activeLoansMutData]
  | sharedBorrow | mutBorrow | symB => cases hnb

private theorem ToAbs.toabs_borrows_of_noBor {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMut = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = [] ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, absValNoNestedRef v = Bool.true) := by
  induction h with
  | empty _ => simp
  | plain _ _ hp =>
    have hb : ∀ v : Val, v.isPlainVal = Bool.true → v.hasNoBorrowsOrBot = Bool.true := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrowsOrBot]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props (hb _ hp)
    refine ⟨by simp [h₁], by simp [h₂], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · exact h₃
    · exact h₄
  | mutLoan =>
    refine ⟨by simp [Val.activeBorrowsMut, Val.activeBorrowsMutI], by simp [activeBorrowMutTys], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · intro ℓ; rfl
    · rfl
  | sharedLoan _ _ ℓ v =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props (v := v) (by simpa [Val.hasNoBorrowsOrBot] using hnb)
    refine ⟨by simp [Val.activeBorrowsMut, Val.activeBorrowsMutI] at *; simpa [Val.activeBorrowsMut, Val.activeBorrowsMutI] using h₁,
      by simp [activeBorrowMutTys, h₂], ?_, ?_⟩ <;>
      intro B hB v' hv' <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv' <;> subst hv'
    · intro ℓ'; simpa [valContainsBorrowShrRes] using h₃ ℓ'
    · simpa [absValNoNestedRef] using h₄
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ihl hnb.1; obtain ⟨b₁, b₂, b₃, b₄⟩ := ihr hnb.2
    refine ⟨by simp [List.flatMap_append, a₁, b₁], by simp [List.flatMap_append, a₂, b₂], ?_, ?_⟩ <;>
      intro B hB <;> rcases List.mem_append.mp hB with hl | hr
    · exact a₃ B hl
    · exact b₃ B hr
    · exact a₄ B hl
    · exact b₄ B hr
  | sharedBorrow | mutBorrow | symB => cases hnb

private theorem ToAbs.toabs_noNestedRef {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, ∀ x ∈ A.vals, absValNoNestedRef x = Bool.true := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ hp =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx
    exact (toabs_plain_props (ℓ := default) hp).1
  | sharedBorrow =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx; rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno)
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl hno.1 A hl
    · exact ihr hno.2 A hr
  | mutBorrow _ _ hnoBorBot hinner _ _ _ =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx'
      exact (ToAbs.toabs_borrows_of_noBor hinner hnoBorBot).2.2.2 B hB x hxB
  | symB =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA; cases hx

private theorem ToAbs.toabs_containsLoanShr_mem {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.true → ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
  induction h with
  | empty hp =>
    intro hc; exfalso
    have : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.containsLoanShr ℓ = Bool.false := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
    rw [this _ hp] at hc; cases hc
  | plain _ _ hp => intro hc; rw [(toabs_plain_props (ℓ := ℓ) hp).2] at hc; cases hc
  | sharedBorrow | mutLoan => intro hc; simp [Val.containsLoanShr] at hc
  | sharedLoan =>
    intro hc; exact ⟨_, List.mem_singleton_self _, by simp [RegionAbs.containsLoanShr, hc]⟩
  | sumLeft _ ih | sumRight _ ih => intro hc; exact ih (by simpa [Val.containsLoanShr] using hc)
  | pair _ _ _ ihl ihr =>
    intro hc; simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨A, hA, hcA⟩ := ihl hc; exact ⟨A, List.mem_append_left _ hA, hcA⟩
    · obtain ⟨A, hA, hcA⟩ := ihr hc; exact ⟨A, List.mem_append_right _ hA, hcA⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro hc
    obtain ⟨B, hB, hcB⟩ := ih (by simpa [Val.containsLoanShr] using hc)
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
    obtain ⟨x, hx, hcx⟩ := hcB
    exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩
  | symB => intro hc; simp [Val.containsLoanShr] at hc

private theorem toabs_hasNoBorrows_of_noLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.hasNoBorrows]

private theorem toabs_hasNoBorrows_of_plain {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

private theorem toabs_hasNoBorrows_of_noBorBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasNoBorrows]

private theorem toAbs_no_keyPres {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (∀ A ∈ As, ∀ p ∈ A.projs, ∃ σ τ R, p = .projBorrows σ τ R) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, valContainsSymB σ w = Bool.true → valContainsSymB σ v = Bool.true) := by
  induction h with
  | empty => exact ⟨fun _ hA => (nomatch hA), fun _ hA => (nomatch hA)⟩
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    refine ⟨(fun _ hA _ hp => by rcases List.mem_singleton.mp hA with rfl; cases hp),
      (fun _ hA _ hw _ hs => by rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hs)⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, fun A hA w hw σ hs => by simpa [valContainsSymB] using ih.2 A hA w hw σ hs⟩
  | pair _ _ _ ihl ihr =>
    refine ⟨(fun A hA => by rcases List.mem_append.mp hA with h | h; exact ihl.1 A h; exact ihr.1 A h),
      (fun A hA w hw σ hs => by
        simp only [valContainsSymB, Bool.or_eq_true]
        rcases List.mem_append.mp hA with h | h
        · exact Or.inl (ihl.2 A h w hw σ hs)
        · exact Or.inr (ihr.2 A h w hw σ hs))⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    refine ⟨(fun A hA p hp => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_flatMap.mp hp with ⟨B, hB, hpB⟩; exact ih.1 B hB p hpB),
      (fun A hA w hw σ hs => by
        rcases List.mem_singleton.mp hA with rfl
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp [valContainsSymB] at hs
        · rcases List.mem_flatMap.mp hmem with ⟨B, hB, hwB⟩
          simpa [valContainsSymB] using ih.2 B hB w hwB σ hs)⟩
  | symB =>
    exact ⟨(fun A hA p hp => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact ⟨_, _, _, rfl⟩),
      (fun A hA _ hw => by rcases List.mem_singleton.mp hA with rfl; cases hw)⟩

private theorem ToAbs.toabs_exists_containsLoan {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hcon : v.containsLoan ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoan ℓ = Bool.true := by
  induction hto with
  | empty hp => rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | plain _ _ hp => rw [Val.containsLoan_false_of_isPlainVal hp ℓ] at hcon; cases hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hl | hr
    · obtain ⟨A, hA, hc⟩ := ihl hl; exact ⟨A, List.mem_append_left _ hA, hc⟩
    · obtain ⟨A, hA, hc⟩ := ihr hr; exact ⟨A, List.mem_append_right _ hA, hc⟩
  | sharedBorrow a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | sharedLoan a r ℓ' w =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | mutLoan a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | @mutBorrow ℓ' w As_in a r τ' _ hinner _ _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hEq | hw
    · exact ⟨_, List.mem_singleton.mpr rfl, by
        simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Val.containsLoan, hEq]⟩
    · obtain ⟨B, hB, hBc⟩ := ih hw
      have hno_kp : B.containsKeyPresLoan ℓ = Bool.false := by
        simp only [RegionAbs.containsKeyPresLoan, List.any_eq_false]
        intro p hp
        rcases (toAbs_no_keyPres hinner).1 B hB p hp with ⟨_, _, _, rfl⟩
        simp [AbsProj.containsLoan]
      simp only [RegionAbs.containsLoan, hno_kp, Bool.or_false, RegionAbs.containsValsLoan,
        List.any_eq_true] at hBc
      obtain ⟨z, hz, hzc⟩ := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨z, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hz⟩), hzc⟩
  | symB => simp [Val.containsLoan] at hcon

private def optCellsNoAddr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (hasPt : Bool) (v_llbc : LLBC.Val) : IProp GF :=
  if hasPt then LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc else iprop(emp)

private theorem optCellsNoAddr_unwrap_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₀ : LLBC.Val} {τ₁ : LLBC.Ty} :
    optCellsNoAddr (GF := GF) γt hasPt (.left v₀ τ₁) ⊢
      optCellsNoAddr (GF := GF) γt hasPt v₀ := by
  cases hasPt <;> dsimp only [optCellsNoAddr, LLBC.Iris.ownValCellsNoAddr] <;> exact .rfl

private theorem optCellsNoAddr_unwrap_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₁ : LLBC.Val} {τ₀ : LLBC.Ty} :
    optCellsNoAddr (GF := GF) γt hasPt (.right v₁ τ₀) ⊢
      optCellsNoAddr (GF := GF) γt hasPt v₁ := by
  cases hasPt <;> dsimp only [optCellsNoAddr, LLBC.Iris.ownValCellsNoAddr] <;> exact .rfl

private theorem optCellsNoAddr_split_pair {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₀ v₁ : LLBC.Val} :
    optCellsNoAddr (GF := GF) γt hasPt (.pair v₀ v₁) ⊢
      optCellsNoAddr (GF := GF) γt hasPt v₀ ∗ optCellsNoAddr (GF := GF) γt hasPt v₁ := by
  cases hasPt
  · dsimp only [optCellsNoAddr]; exact BI.emp_sep.mpr
  · dsimp only [optCellsNoAddr, LLBC.Iris.ownValCellsNoAddr]; exact .rfl

private theorem flatMap_activeLoansMut_length_eq (vs : List Val) :
    (vs.flatMap Val.activeLoansMut).length = (vs.flatMap Val.activeLoansMutData).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, Nat.add_right_cancel_iff]
    exact (congrArg List.length (show v.activeLoansMut = v.activeLoansMutI from rfl)).trans
      (activeLoansMutI_length_eq v)

private theorem hasNoLoansOrBorrows_noBorShr {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false := fun ℓ => by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, valContainsBorrowShrRes]

private theorem isPlainVal_props {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
    v.activeLoansMut = [] ∧ v.activeBorrowsMut = [] := by
  refine ⟨fun ℓ => ?_, ?_, ?_, ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.isPlainVal, valContainsBorrowShrRes, activeLoanMutTys,
      activeBorrowMutTys, Val.activeLoansMut, Val.activeLoansMutI,
      Val.activeBorrowsMut, Val.activeBorrowsMutI]

private theorem ToAbs.containsBorrowShrRes_iff' {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (∃ A ∈ As, A.containsBorrowShrRes ℓ = Bool.true) ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hplain =>
    have hno := hasNoLoansOrBorrows_noBorShr hplain ℓ
    rw [valContainsBorrowShrRes_eq] at hno; simp [hno]
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [List.mem_append, Val.containsBorrowShrRes, Bool.or_eq_true, ← ih_l, ← ih_r]
    constructor
    · rintro ⟨A, hl | hr, hcon⟩
      · exact Or.inl ⟨A, hl, hcon⟩
      · exact Or.inr ⟨A, hr, hcon⟩
    · rintro (⟨A, hl, hcon⟩ | ⟨A, hr, hcon⟩)
      · exact ⟨A, Or.inl hl, hcon⟩
      · exact ⟨A, Or.inr hr, hcon⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩
  | symB _ _ _ _ _ _ => simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]

private theorem nodup_activeLoansMutData_of_env {Ω : State} (hwf : PartialStateWF Ω)
    {id : Ident} {v : Val} (hget : Ω id = some v) :
    (v.activeLoansMutData.map Prod.fst).Nodup := by
  have hcv : ∀ w : Val, ∀ ℓ, ((w.activeLoansMutData).map Prod.fst).count ℓ = w.countLoanMut ℓ := by
    intro w ℓ; induction w with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [Val.activeLoansMutData, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.activeLoansMutData, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [Val.activeLoansMutData, Val.countLoanMut]
  refine nodup_of_count_le_one fun ℓ => ?_
  rw [hcv]
  exact (hwf.uniqueLoanMut ℓ).1 id v hget


private theorem valAllSymBs_nil_of_noBorBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, valAllSymBs]

private theorem valAllSymBs_nil_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.isPlainVal, valAllSymBs]

private theorem toAbs_projs_nil_of_noBorBot {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hnb : v.hasNoBorrowsOrBot = Bool.true) :
    ∀ A ∈ As, A.projs = [] := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl hnb.1 A h
    · exact ihr hnb.2 A h
  | mutBorrow | symB => cases hnb

private theorem toAbs_abs_valAllSymBs_nil {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, A.vals.flatMap valAllSymBs = [] := by
  intro A hA
  induction h generalizing A with
  | empty => cases hA
  | plain _ _ hp =>
    rcases List.mem_singleton.mp hA with rfl
    simp [valAllSymBs_nil_of_isPlainVal hp]
  | sharedBorrow => rcases List.mem_singleton.mp hA with rfl; rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno) A hA
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    rcases List.mem_append.mp hA with h | h
    · exact ihl hno.1 A h
    · exact ihr hno.2 A h
  | @mutBorrow _ w As_m _ _ _ hnb hinner _ _ _ =>
    rcases List.mem_singleton.mp hA with rfl
    simp only [List.flatMap_cons, valAllSymBs, List.nil_append, List.flatMap_eq_nil_iff]
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨B, hB, hzB⟩
    refine List.eq_nil_iff_forall_not_mem.mpr fun σ hσ => ?_
    have hc := (toAbs_no_keyPres hinner).2 B hB z hzB σ (mem_valAllSymBs_iff.mp hσ)
    have hnw := valAllSymBs_nil_of_noBorBot hnb
    have hm := mem_valAllSymBs_iff.mpr hc
    rw [hnw] at hm; cases hm
  | symB => rcases List.mem_singleton.mp hA with rfl; rfl

private theorem toAbs_proj_mem {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, p.symId ∈ valAllSymBs v := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro _ hA _ hp; rcases List.mem_singleton.mp hA with rfl; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA p hp; simp only [valAllSymBs, List.mem_append]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h p hp)
    · exact .inr (ihr A h p hp)
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_flatMap.mp hp with ⟨B, hB, hpB⟩
    simpa [valAllSymBs] using ih B hB p hpB
  | symB =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
    simp [AbsProj.symId, valAllSymBs]

private theorem toAbs_ownAbsList {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} (hsub : ↑LLBC.Iris.syncN ⊆ E) {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} :
    ∀ {m_u : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
      {v : Val} {As : List RegionAbs} {k k_out : ContITree Eff R}
      {ρ_cur : SemEnv Eff} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_u : DataVal}
      {hasPt : Bool},
      ToAbsITree m_u v As k k_out →
      v.hasOuterLoan = Bool.false →
      v.isEnvVal = Bool.true →
      (v.activeLoansMutData.map Prod.fst).Nodup →
      (∀ ℓ, v.countLoanShr ℓ ≤ 1) →
      (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true) →
      (∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars → m_u ρ' = LeanDev.ITree.ITree.ret hv_u) →
      optCellsNoAddr (GF := GF) γt hasPt v_llbc -∗
      symRawShrBagOf γt S_sym (valAllSymBs v) -∗
      OwnValLoanFrac γt L S ρ_cur.vars fb fl v v_llbc hv_u S_sym -∗
      |={E}=> ∃ (ρ_out : SemEnv Eff) (fracsReq_As fracsOut_As : AbsId → FracMap),
        ⌜ρ_out.vars = ρ_cur.vars ∧
         (∀ a, a ∉ As.map RegionAbs.absId → ρ_out.getBack a = ρ_cur.getBack a) ∧
         (∀ A ∈ As, (ρ_out.getBack A.absId).isSome = Bool.true) ∧
         foldAbsFrac As fracsOut_As = fb ∧
         (∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq_As A.absId ℓ) (fl ℓ)) ∧
         k_out ρ_cur = k ρ_out⌝ ∗
        OwnAbsList γt E L S S_sym ρ_out fracsReq_As fracsOut_As As := by
  intro m_u v As k k_out ρ_cur fb fl v_llbc hv_u hasPt htr
  induction htr generalizing ρ_cur fb fl v_llbc hv_u hasPt with
  | @empty _ w _ hplain =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noLoansOrBorrows hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    imodintro; iexists ρ_cur, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      exact ⟨rfl, fun _ _ => rfl, fun _ hA => False.elim (List.not_mem_nil hA), hf_eq.symm,
        fun _ hA => False.elim (List.not_mem_nil hA), rfl⟩
    · dsimp only [OwnAbsList]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | @plain _ absId regions w k' hplain =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    obtain ⟨hno, hl_nil, hb_nil, _, _⟩ := isPlainVal_props hplain
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_plain hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    let v_back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
    let ρ_out := ρ_cur.setBack absId v_back
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
      · simp only [List.mem_singleton] at hA; subst hA
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
      · rw [foldAbsFrac_cons, foldAbsFrac_nil, FracMap.empty_add, hf_eq]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz
        exact valNoNestedLoanShr_of_valHasNoLoanShr
          (valHasNoLoanShr_of_valHasNoBorrowMutAndLoans (valHasNoBorrowMutAndLoans_of_isPlainVal hplain))
      iexists v_back, [], iprop(emp), iprop(emp)
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      iapply (InterpAbs.of_det_noProjs rfl
        (fun ℓ => by simp [FracMap.empty, RegionAbs.containsBorrowShrRes]; simpa [valContainsBorrowShrRes_eq] using hno ℓ)
        (Or.inr rfl))
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero (by
        rw [← mrg_loansMutData_length, mrg_loansMutData_eq_map] at hlen
        simpa [regionAbsLoanMutTys, hl_nil] using hlen)
      subst hnl
      iexists []
      isplitl []
      · ipureintro
        refine ⟨by rw [← mrg_borrowsMutData_length, mrg_borrowsMutData_eq_map]; simp [regionAbsBorrowMutTys, hb_nil],
          fun Φ_panic Ψ => ?_⟩
        dsimp only [v_back, LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      imodintro; iexists ls_in; isplitl []
      · ipureintro; exact ⟨hls, fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb_nil]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag
  | @sharedBorrow _ absId regions ℓ τ k' =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Hshr, Haddr⟩
    obtain ⟨_, hS, _, hf, _⟩ := h
    let v_back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
    let ρ_out := ρ_cur.setBack absId v_back
    let f_out := fun a => if a == absId then FracMap.single ℓ q.toShrFrac else FracMap.empty
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), f_out
    isplitl []
    · ipureintro
      refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
      · simp only [List.mem_singleton] at hA; subst hA
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
      · simp [foldAbsFrac, f_out, hf]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz; rfl
      iexists v_back, [], iprop(emp), iprop(emp)
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], fun ℓ' h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      iapply (InterpAbs.of_det_noProjs rfl
        (fun ℓ' => by
          simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single, RegionAbs.containsBorrowShrRes,
            List.any_cons, List.any_nil, Bool.or_false, Val.containsBorrowShrRes]
          by_cases he : ℓ = ℓ'
          · subst he; simp
          · simp [Ne.symm he])
        (Or.inl (by rw [← mrg_loansMutData_length, mrg_loansMutData_eq_map]; simp [regionAbsLoanMutTys, activeLoanMutTys])))
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero (by
        rw [← mrg_loansMutData_length, mrg_loansMutData_eq_map] at hlen
        simpa [regionAbsLoanMutTys, activeLoanMutTys] using hlen)
      subst hnl; iexists []
      isplitl []
      · ipureintro
        refine ⟨by rw [← mrg_borrowsMutData_length, mrg_borrowsMutData_eq_map]; simp [regionAbsBorrowMutTys, activeBorrowMutTys],
          fun Φ_panic Ψ => ?_⟩
        dsimp only [v_back, LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      let ls_out := if ℓ ∈ ls_in then ls_in else ℓ :: ls_in
      have hnd' : ls_out.Nodup := by
        dsimp only [ls_out]; by_cases hm : ℓ ∈ ls_in <;> simp [hm, hls]
      have hcov_emp : ∀ ℓ', (FracMap.empty ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun _ h => by
        simp [FracMap.empty] at h
      ihave Hbag' : shrTokBag γt L S (f_out absId) ls_out $$ [Hshr Haddr Hbag]
      · simp only [f_out, beq_self_eq_true, ↓reduceIte]
        rw [← FracMap.add_empty (FracMap.single ℓ q.toShrFrac)]
        iapply (shrTokBag_deposit_single γt L S ℓ q.toShrFrac hls hcov_emp)
        isplitr [Hbag]
        · dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; isplitl []; (· ipureintro; exact hS)
          iframe Hshr Haddr
        · iexact Hbag
      imodintro; iexists ls_out; isplitl []
      · ipureintro; refine ⟨hnd', fun ℓ' h' => ?_⟩
        simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single] at h'
        split at h' <;> simp_all
        by_cases hm : ℓ ∈ ls_in <;> simp [ls_out, hm]
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag'
  | sharedLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | mutLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | @sumLeft m_u' v' τ₁ As' k' k_out' hinner ih =>
    intro hno henv hnd hcnt hopt hm_u
    iintro Hpt Hsb Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₁_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    ihave Hpt' : optCellsNoAddr (GF := GF) γt hasPt v'_llbc $$ [Hpt]
    · iapply optCellsNoAddr_unwrap_left; iexact Hpt
    have hm_next : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .inl dv' => LeanDev.ITree.ITree.ret dv' | _ => LeanDev.ITree.ITree.panic)) ρ' =
          LeanDev.ITree.ITree.ret hv' := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    ihave Hsb' : symRawShrBagOf γt S_sym (valAllSymBs v') $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    imod (ih hno henv hnd hcnt hopt hm_next) $$ Hpt' Hsb' Hvf' with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact hres
    · iexact Habs
  | @sumRight m_u' v' τ₀ As' k' k_out' hinner ih =>
    intro hno henv hnd hcnt hopt hm_u
    iintro Hpt Hsb Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₀_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    ihave Hpt' : optCellsNoAddr (GF := GF) γt hasPt v'_llbc $$ [Hpt]
    · iapply optCellsNoAddr_unwrap_right; iexact Hpt
    have hm_next : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .inr dv' => LeanDev.ITree.ITree.ret dv' | _ => LeanDev.ITree.ITree.panic)) ρ' =
          LeanDev.ITree.ITree.ret hv' := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    ihave Hsb' : symRawShrBagOf γt S_sym (valAllSymBs v') $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    imod (ih hno henv hnd hcnt hopt hm_next) $$ Hpt' Hsb' Hvf' with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact hres
    · iexact Habs
  | @pair m_u' v_l v_r As_l As_r k' k_mid k_out' hl hr hdisj ihl ihr =>
    intro hno henv hnd hcnt hopt hm_u
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutData, List.map_append, List.nodup_append] at hnd
    have hcnt_l : ∀ ℓ, v_l.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt_r : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    iintro Hpt Hsb Hvf
    ihave Hsb_app : symRawShrBagOf γt S_sym (valAllSymBs v_l ++ valAllSymBs v_r) $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (valAllSymBs v_l) (valAllSymBs v_r)).mp $$ Hsb_app with ⟨Hsb_l, Hsb_r⟩
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v_l_llbc, %v_r_llbc, %hv_l, %hv_r, %fb_l, %fb_r, %fl_l, %fl_r, %h, Hvf_l, Hvf_r⟩
    obtain ⟨hvl, hhv, hfb_eq, hfl_eq⟩ := h
    subst hvl; subst hhv
    icases optCellsNoAddr_split_pair $$ Hpt with ⟨Hpt_l, Hpt_r⟩
    have hopt_l' : hasPt = Bool.false → valHasNoBorrowMutAndLoans v_l = Bool.true := fun h => by
      have := hopt h; simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.1
    have hopt_r' : hasPt = Bool.false → valHasNoBorrowMutAndLoans v_r = Bool.true := fun h => by
      have := hopt h; simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.2
    have hm_l : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .pair dv_l _ => LeanDev.ITree.ITree.ret dv_l | _ => LeanDev.ITree.ITree.panic)) ρ' =
          LeanDev.ITree.ITree.ret hv_l := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    imod (ihl hno.1 henv.1 hnd.1 hcnt_l hopt_l' hm_l) $$ Hpt_l Hsb_l Hvf_l with
      ⟨%ρ₁, %req_l, %out_l, %hres_l, Habs_l⟩
    obtain ⟨hvars₁, hnot₁, hback_l, hf_l, hreq_l, hk_l⟩ := hres_l
    ihave Hvf_r' : OwnValLoanFrac γt L S ρ₁.vars fb_r fl_r v_r v_r_llbc hv_r S_sym $$ [Hvf_r]
    · rw [hvars₁]; iexact Hvf_r
    have hm_r : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ₁.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .pair _ dv_r => LeanDev.ITree.ITree.ret dv_r | _ => LeanDev.ITree.ITree.panic)) ρ' =
          LeanDev.ITree.ITree.ret hv_r := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' (hvars.trans hvars₁), LeanDev.ITree.bind_ret]
    imod (ihr hno.2 henv.2 hnd.2.1 hcnt_r hopt_r' hm_r) $$ Hpt_r Hsb_r Hvf_r' with
      ⟨%ρ_out, %req_r, %out_r, %hres_r, Habs_r⟩
    obtain ⟨hvars_r, hnot_r, hback_r, hf_r, hreq_r, hk_r⟩ := hres_r
    have hback_l_out : ∀ A ∈ As_l, ρ_out.getBack A.absId = ρ₁.getBack A.absId := fun A hA =>
      hnot_r A.absId fun hm => hdisj A.absId (List.mem_map_of_mem hA) hm
    have hnot_out : ∀ a, a ∉ (As_l ++ As_r).map RegionAbs.absId → ρ_out.getBack a = ρ_cur.getBack a := fun a ha => by
      simp only [List.map_append, List.mem_append, not_or] at ha
      exact (hnot_r a ha.2).trans (hnot₁ a ha.1)
    let fracsReq : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then req_l a else req_r a
    let fracsOut : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then out_l a else out_r a
    have hql' : ∀ A ∈ As_l, fracsReq A.absId = req_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hqr' : ∀ A ∈ As_r, fracsReq A.absId = req_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    have hfl' : ∀ A ∈ As_l, fracsOut A.absId = out_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfr' : ∀ A ∈ As_r, fracsOut A.absId = out_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    imodintro; iexists ρ_out, fracsReq, fracsOut
    isplitl []
    · ipureintro
      refine ⟨hvars_r.trans hvars₁, hnot_out, fun A hA => ?_, ?_, fun A hA ℓ => ?_, hk_l.trans hk_r⟩
      · rcases List.mem_append.mp hA with hl | hr
        · rw [hback_l_out A hl]; exact hback_l A hl
        · exact hback_r A hr
      · rw [foldAbsFrac_append, foldAbsFrac_congr hfl', foldAbsFrac_congr hfr', hf_l, hf_r, hfb_eq]
      · rw [hfl_eq, FracMap.add_apply]
        rcases List.mem_append.mp hA with hl | hr
        · rw [hql' A hl]; exact optQpLe_trans (hreq_l A hl ℓ) (optQpLe_add_left _ _)
        · rw [hqr' A hr]; exact optQpLe_trans (hreq_r A hr ℓ) (optQpLe_add_right _ _)
    · iapply (OwnAbsList.pushAbsList As_l As_r).2
      isplitl [Habs_l]
      · iapply (OwnAbsList.congr_fracs hql' hfl'); iapply (OwnAbsList.congr_env hback_l_out); iexact Habs_l
      · iapply (OwnAbsList.congr_fracs hqr' hfr'); iexact Habs_r
  | @mutBorrow m_u' ℓ_m w As_m absId regions τ_m k' hnoBorBot hinner hnotMem hsize hty =>
    intro hno henv hnd hcnt hopt hm_u
    cases hasPt with
    | false => simp [valHasNoBorrowMutAndLoans] at hopt
    | true =>
      iintro Hpt _ Hvf
      dsimp only [OwnValLoanFrac]
      icases Hvf with ⟨%w_llbc, %hvl, Hvf_w⟩
      subst hvl
      have hnb_w : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noBorBot hnoBorBot
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb_w)).trans
        BI.persistent_and_sep_mp) $$ Hvf_w with ⟨Hvf_w, %hfb⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hfl⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_shape).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hshape⟩
      icases OwnValLoanFrac.addrAgree $$ Hvf_w with ⟨#HagW, Hvf_w⟩
      let loansTyped := (As_m.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData
      let back : BackClosure Eff := fun inVals =>
        LeanDev.ITree.ITree.bind (reconstructBorrowedValITree w hv_u (loansTyped.zip inVals)) fun out_dv =>
          LeanDev.ITree.ITree.ret [out_dv]
      let ρ_out := ρ_cur.setBack absId back
      have hk_eq : synthesizeToAbsMutBorrowITree m_u' w As_m absId k' ρ_cur = k' ρ_out := by
        dsimp only [synthesizeToAbsMutBorrowITree]
        rw [hm_u ρ_cur rfl, LeanDev.ITree.bind_ret]
      have hlt_eq : loansTyped = w.activeLoansMutData := ToAbs.toabs_activeLoansMutData_eq hinner hnoBorBot
      have hltys_eq : (As_m.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w :=
        ToAbs.toabs_activeLoanMutTys_eq hinner hnoBorBot
      obtain ⟨hb1, hb2, hbrs, _⟩ := ToAbs.toabs_borrows_of_noBor hinner hnoBorBot
      let A : RegionAbs :=
        { absId := absId, regions := regions,
          vals := .borrowMut ℓ_m (.ignored τ_m) :: As_m.flatMap RegionAbs.vals,
          projs := As_m.flatMap RegionAbs.projs }
      have hcbr : ∀ ℓ', RegionAbs.containsBorrowShrRes ℓ' A = Bool.false := fun ℓ' => by
        simp only [A, RegionAbs.containsBorrowShrRes, List.any_cons, Val.containsBorrowShrRes, Bool.false_or,
          List.any_eq_false]
        intro v' hv'; simp only [List.mem_flatMap] at hv'; rcases hv' with ⟨B, hB, hvB⟩
        rw [← valContainsBorrowShrRes_eq]; exact Bool.eq_false_iff.mp (hbrs B hB v' hvB ℓ')
      have hreqA : ∀ ℓ, (fl ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := fun ℓ h => by
        rw [hfl ℓ] at h
        obtain ⟨B, hB, hcB⟩ := ToAbs.toabs_containsLoanShr_mem hinner ℓ h
        simp only [A, RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
        obtain ⟨x, hx, hcx⟩ := hcB
        exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩
      imodintro; iexists ρ_out, (fun _ => fl), (fun _ => FracMap.empty)
      isplitl []
      · ipureintro
        refine ⟨rfl, fun a ha => ?_, fun B hB => ?_, ?_, fun _ _ ℓ => optQpLe_refl _, hk_eq⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
        · simp only [List.mem_singleton] at hB; subst hB
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
        · simp [foldAbsFrac, FracMap.empty_add, hfb]
      · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
        dsimp only [OwnAbsEntry]
        isplitl []
        · iapply (TriplesAddrAgree.mono (R := valShrTriples w) fun ℓs p ℓ ⟨z, hz, hT⟩ => by
            rcases List.mem_cons.mp hz with rfl | hz
            · cases hT
            · obtain ⟨C, hC, hzC⟩ := List.mem_flatMap.mp hz
              exact ToAbs.triples_sub hinner C hC z hzC ℓs p ℓ hT) $$ HagW
        iexists back, [], iprop(emp), iprop(emp)
        isplitl []
        · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], hreqA⟩
        isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        have hprojs_nil : A.projs = [] := List.flatMap_eq_nil_iff.mpr (toAbs_projs_nil_of_noBorBot hinner hnoBorBot)
        iapply (InterpAbs.of_det_noProjs hprojs_nil
          (fun ℓ' => by dsimp only [A] at hcbr; rw [show (FracMap.empty ℓ').isSome = Bool.false from rfl, hcbr ℓ'])
          (Or.inr rfl))
        iintro %loanHVs %hlen
        have hnumL : A.numLoansMut = w.activeLoansMutData.length := by
          rw [← mrg_loansMutData_length, mrg_loansMutData_eq_map]
          simp [A, regionAbsLoanMutTys, activeLoanMutTys, hltys_eq, activeLoansMutData_eq_map_tys]
        have hlen_w : loanHVs.length = w.activeLoansMutData.length := hlen.trans hnumL
        obtain ⟨hv_out, hrec_lt⟩ := toabs_reconstructBorrowedValITree_of_shape (E := Eff) (loansTyped.zip loanHVs) hshape
        iexists [hv_out]
        isplitl []
        · ipureintro; refine ⟨?_, fun Φ_panic Ψ => ?_⟩
          · rw [← mrg_borrowsMutData_length, mrg_borrowsMutData_eq_map]
            simp [A, regionAbsBorrowMutTys, activeBorrowMutTys, hb2]
          · dsimp only [back, LeanDev.ITree.Iris.wpMWith]
            rw [hrec_lt, LeanDev.ITree.bind_ret, LeanDev.ITree.Iris.wpWith_ret]
        iintro %ls_in ⟨%hls, %hcov⟩ Hmut Hbag _
        ihave Hmut' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys w) loanHVs $$ [Hmut]
        · simp only [A, regionAbsLoanMutTys, List.flatMap_cons, activeLoanMutTys, List.nil_append, hltys_eq]
          iexact Hmut
        ihave Hpt_bm : (∃ a', ((L ℓ_m) ↦addr a') ∗ LLBC.Iris.ownValCells γt a' w_llbc) $$ [Hpt]
        · simp only [optCellsNoAddr, ↓reduceIte, LLBC.Iris.ownValCellsNoAddr]; iexact Hpt
        icases Hpt_bm with ⟨%a, #Haddr_m, Hcells_w⟩
        imod (toabs_resolve (Eff := Eff) hsub hls (F := fl) (fl := fl)
          hnoBorBot henv hnd hcnt (fun _ _ => rfl) hcov hlen_w) $$ Hmut' Hbag Hvf_w Hcells_w with
          ⟨%w_out_llbc, %hv_out', %hres, Hbag', Hcells_out⟩
        obtain ⟨hrec', _, hp'⟩ := hres
        have heq_hv : hv_out' = hv_out := by
          have hrec'' := hrec'
          rw [← hlt_eq, hrec_lt] at hrec''
          cases LeanDev.ITree.ret_inj.mp hrec''; rfl
        subst heq_hv
        rw [hty] at hp'
        have hFe : (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ) = FracMap.empty := by
          funext ℓ; split
          · rfl
          · rename_i h
            have := hfl ℓ; rw [Bool.not_eq_true] at h
            rw [h] at this
            simpa [FracMap.empty] using this
        have hbag_eq : shrTokBag (GF := GF) γt L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ)
            ls_in ⊢ shrTokBag γt L S FracMap.empty ls_in := by rw [hFe]
        imodintro; iexists ls_in
        isplitl []; · ipureintro; exact ⟨hls, fun ℓ' h' => by simp [FracMap.empty] at h'⟩
        isplitl [Hcells_out]
        · simp only [A, regionAbsBorrowMutTys, List.flatMap_cons, activeBorrowMutTys, hb2, List.append_nil,
            absMutBorrowOutputs]
          isplitl [Hcells_out]
          · iexists w_out_llbc
            isplitl [Hcells_out]
            · dsimp only [LLBC.Iris.mutLoanTok]; iexists a; iframe Haddr_m Hcells_out
            · ipureintro; exact hp'
          · ipureintro; trivial
        · iapply hbag_eq; iexact Hbag'
  | @symB m_u' absId regions σ τ k' hflat hforget =>
    intro _ _ _ _ hopt hm_u
    cases hasPt with
    | false => simp [valHasNoBorrowMutAndLoans] at hopt
    | true =>
      iintro Hpt Hsb Hvf
      dsimp only [OwnValLoanFrac]
      icases Hvf with ⟨%shrOrig, %h⟩
      obtain ⟨_, hS_sym, hmatch, htok, _, hfb, _⟩ := h
      ihave Hraw : symRawShrTokBag (GF := GF) γt shrOrig $$ [Hsb]
      · dsimp only [valAllSymBs, symRawShrBagOf]
        rw [hS_sym]; dsimp only [SymReal.shrOrig]
        icases Hsb with ⟨H, _⟩; iexact H
      ihave Hcells : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc $$ [Hpt]
      · simp only [optCellsNoAddr, ↓reduceIte]; iexact Hpt
      let outVals := τ.distinctRegions.filterMap fun r => symGiveBackData? [r] τ hv_u
      let back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret outVals
      let ρ_out := ρ_cur.setBack absId back
      have hk_eq : synthesizeToAbsSymBITree m_u' τ absId k' ρ_cur = k' ρ_out := by
        dsimp only [synthesizeToAbsSymBITree]
        rw [hm_u ρ_cur rfl, LeanDev.ITree.bind_ret]
      imod (toAbs_symB_ownAbsEntry (Eff := Eff) hsub hS_sym hmatch htok hforget hflat) $$ [Hraw Hcells] with HA
      · iframe Hraw Hcells
      imodintro; iexists ρ_out, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
      isplitl []
      · ipureintro
        refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, hk_eq⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
        · simp only [List.mem_singleton] at hA; subst hA
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
        · simp [foldAbsFrac, hfb]
      · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2; iexact HA

private theorem toabs_optCellsNoAddr_noOuterLoan {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {hasPt : Bool} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hopt : hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true) :
    ⊢@{IProp GF} optCellsNoAddr γt hasPt v_llbc -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym -∗
      ⌜v.hasOuterLoan = Bool.false⌝ ∗ optCellsNoAddr γt hasPt v_llbc ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym := by
  cases hasPt with
  | false =>
    iintro Hpt Hv
    isplitl []; · ipureintro; exact toabs_hasOuterLoan_of_noBorrowMutAndLoans (hopt rfl)
    iframe Hpt Hv
  | true =>
    iintro Hpt Hv
    ihave Hcells : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc $$ [Hpt]
    · simp only [optCellsNoAddr, ↓reduceIte]; iexact Hpt
    icases ((BI.and_intro .rfl (toabs_ownValCellsNoAddr_noOuterLoan v_llbc)).trans
      BI.persistent_and_sep_mp) $$ Hcells with ⟨Hcells, %hno⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_hasOuterLoan).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %himp⟩
    isplitl []; · ipureintro; exact himp hno
    isplitl [Hcells]; · simp only [optCellsNoAddr, ↓reduceIte]; iexact Hcells
    iexact Hv

private theorem toabs_containsLoanShr_unique {Ω : State} (hu : Ω.UniqueLoanShr) {id₁ id₂ : Ident}
    {v₁ v₂ : Val} {ℓ : Loan} (hne : id₁ ≠ id₂) (h₁ : Ω id₁ = some v₁) (h₂ : Ω id₂ = some v₂)
    (hc : v₁.containsLoanShr ℓ = Bool.true) : v₂.containsLoanShr ℓ = Bool.false := by
  have h0 := (hu ℓ).2.1 id₁ id₂ v₁ v₂ hne h₁ h₂ (Val.containsLoanShr_iff_countLoanShr_pos.mp hc)
  cases hc₂ : v₂.containsLoanShr ℓ
  · rfl
  · have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc₂; omega

private theorem toAbs_containsSym_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl
    exact hs
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA w hw σ hs
    simp only [Val.containsSym, Bool.or_eq_true]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h w hw σ hs)
    · exact .inr (ihr A h w hw σ hs)
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · cases hs
    · rcases List.mem_flatMap.mp hw with ⟨B, hB, hwB⟩
      exact ih B hB w hwB σ hs
  | symB =>
    intro A hA w hw
    rcases List.mem_singleton.mp hA with rfl
    cases hw

theorem stateRel_toAbs_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l : State} {ρ : SemEnv Eff} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbsITree (fun ρ => match ρ.getVar (.anon u) with
      | some dv => LeanDev.ITree.ITree.ret dv | none => LeanDev.ITree.ITree.panic) v As k_r k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true) {S_sym_ext : SymCtx} :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E
        iprop(∃ ρ', ⌜ReorgWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ'⌝ ∗
          OwnStateFrameAt γt E bMap qTargets L_ext S_ext ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  unfold OwnStateFrameAt OwnStateWith LLBC.Iris.LUpd
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin,
    ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩⟩ Hwp Hth
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hlook).1 $$ Henv with ⟨Hid, Henv_rest⟩
  have herase_imp : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → Ω_l id' = some w := fun {id' w} hg => by
    rw [State.erase_apply] at hg; split at hg
    · cases hg
    · exact hg
  have herase_of : ∀ {id' w}, Ω_l id' = some w → id' ≠ .unnamed u → (Ω_l.erase (.unnamed u)) id' = some w :=
    fun {id' w} hg hne => by simp only [State.erase_apply, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hg
  have herase_ne : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → id' ≠ .unnamed u := fun {id' w} hg heq => by
    subst heq; simp [State.erase_apply] at hg
  have hnd_lm := nodup_activeLoansMutData_of_env hwf.wf hlook
  have henv := hwf.wf.envIsEnvVal (.unnamed u) v hlook
  have hcnt : ∀ ℓ, v.countLoanShr ℓ ≤ 1 := fun ℓ => (hwf.uniqueLoanShr ℓ).1 _ _ hlook
  ihave Hpt_vf : LLBC.Iris.LUpd γt E iprop(∃ (hasPt : Bool) (v_llbc : LLBC.Val) (hv_u : DataVal),
      ⌜(v.isBot = Bool.false → ρ.vars.lookup? (.anon u) = some hv_u) ∧
        (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
      optCellsNoAddr (GF := GF) γt hasPt v_llbc ∗
      OwnValLoanFrac γt L S ρ.vars (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) v v_llbc hv_u S_sym) $$ [Hid]
  · dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
    | none =>
      icases Hid with ⟨%v_llbc, %hv_u, %h, Hvf⟩
      iapply LLBC.Iris.LUpd_intro
      iexists Bool.false, v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨h.2, fun _ => h.1⟩
      isplitl []; · simp only [optCellsNoAddr, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iexact Hvf
    | some u_anon =>
      icases Hid with ⟨%v_llbc, %hv_u, %hlk, Hpt, Hvf⟩
      unfold LLBC.Iris.LUpd
      iintro Hth_in
      imod (LLBC.Iris.llbcThread_unpack_anon (GF := GF) (γt := γt) (u := u_anon) (v := v_llbc)) $$
        Hth_in Hpt with ⟨Hth_out, %_, Hcells⟩
      imodintro; isplitl [Hth_out]; · iexact Hth_out
      iexists Bool.true, v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨hlk, fun h => nomatch h⟩
      isplitl [Hcells]; · simp only [optCellsNoAddr, ↓reduceIte]; iexact Hcells
      · iexact Hvf
  ihave Hpt_vf' : (LLBC.Iris.LLBCThread γt -∗ |={E}=> LLBC.Iris.LLBCThread γt ∗
      ∃ (hasPt : Bool) (v_llbc : LLBC.Val) (hv_u : DataVal),
        ⌜(v.isBot = Bool.false → ρ.vars.lookup? (.anon u) = some hv_u) ∧
          (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optCellsNoAddr (GF := GF) γt hasPt v_llbc ∗
        OwnValLoanFrac γt L S ρ.vars (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) v v_llbc hv_u S_sym) $$ [Hpt_vf]
  · unfold LLBC.Iris.LUpd; iexact Hpt_vf
  imod Hpt_vf' $$ Hth with ⟨Hth, %hasPt, %v_llbc, %hv_u, ⟨%hlk_anon, %hopt_pt⟩, Hpt, Hvf⟩
  icases (toabs_optCellsNoAddr_noOuterLoan hopt_pt) $$ Hpt Hvf with ⟨%hno_outer, Hpt, Hvf⟩
  have hnn_as := ToAbs.toabs_noNestedRef htoAbs.toToAbs hno_outer
  icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf
    with ⟨Hvf, %hfl_iff⟩
  have hloan_u_none : ∀ ℓ, v.containsLoanShr ℓ = Bool.false → loanFracsEnv (.unnamed u) ℓ = none := fun ℓ h => by
    have := hfl_iff ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
  have hfoldL := foldEnvFrac_delete loanFracsEnv hlook
  have hfoldE := foldEnvFrac_delete fracsEnv hlook
  -- shared-loan ownership facts on `Ω_l` restricted to the erased environment
  have hshr_e' : ∀ ℓ, (∃ id w, (Ω_l.erase (.unnamed u)) id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) loanFracsEnv ℓ := by
    rintro ℓ ⟨id', w', hg, hc⟩
    rw [hshr_e ℓ ⟨id', w', herase_imp hg, hc⟩, hfoldL, FracMap.add_apply,
      hloan_u_none ℓ (toabs_containsLoanShr_unique hwf.uniqueLoanShr (herase_ne hg) (herase_imp hg) hlook hc),
      optQpAdd_none_left]
  have hle_fl : ∀ ℓ, v.containsLoanShr ℓ = Bool.true →
      optQpLe (loanFracsEnv (.unnamed u) ℓ)
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ) := by
    intro ℓ hc
    rw [hshr_e ℓ ⟨_, _, hlook, hc⟩, hfoldL, FracMap.add_apply]
    exact optQpLe_add_left _ _
  cases hv_bot : v.isBot with
  | true =>
    have hbot : ∃ τ, v = .bot τ := by cases v <;> simp_all [Val.isBot]
    rcases hbot with ⟨τ, rfl⟩
    cases htoAbs with
    | plain _ _ hpl => cases hpl
    | empty _ =>
      ihave Hfrac_u : ⌜fracsEnv (.unnamed u) = FracMap.empty⌝ $$ [Hvf]
      · dsimp only [OwnValLoanFrac]; icases Hvf with ⟨%_, %h⟩; ipureintro; exact h.2.2.1
      icases Hfrac_u with %hf_emp
      have hfold_eq : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv =
          foldEnvFrac Ω_l.env fracsEnv := by
        rw [hfoldE, hf_emp, FracMap.empty_add]
      have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList []).findSharedLoanVal? ℓ =
          Ω_l.findSharedLoanVal? ℓ :=
        fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook (.empty (by rfl)) ℓ
      have hpush_nil : (Ω_l.erase (.unnamed u)).pushAbsList [] = Ω_l.erase (.unnamed u) := by
        cases h_e : Ω_l.erase (.unnamed u); simp [State.pushAbsList]
      have hwf' := ReorgWF.preserves_toAbs (k_r := k_r) (k_l := k_r) hwf hlook
        (.empty (m_u := _) (k := k_r) (by rfl)) hnodup hfresh (fun _ h => by cases h) hnn_as (fun _ => rfl)
      rw [hpush_nil] at hwf' hfind_eq ⊢
      have hagree' : ShrCtxLocalEvalAgree qTargets (Ω_l.erase (.unnamed u)) ρ.vars S :=
        ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
      have hcl_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hcm_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → (Ω_l.erase (.unnamed u)).containsLoan ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsLoan] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.erase (.unnamed u)).containsBorrowShrRes ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsBorrowShrRes] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      have hperm_bot : (stateValSymBs Ω_l).Perm (stateValSymBs (Ω_l.erase (.unnamed u))) := by
        dsimp only [stateValSymBs, State.erase]
        have he := stateEnvSymBs_delete hlook
        simp only [valAllSymBs, List.nil_append] at he
        exact he.append_right _
      have hsb_nd' : (stateValSymBs (Ω_l.erase (.unnamed u))).Nodup := hperm_bot.nodup_iff.mp hsb_nd
      have hsb_some' : ∀ σ ∈ stateValSymBs (Ω_l.erase (.unnamed u)), (S_sym σ).isSome = Bool.true :=
        fun σ hm => hsb_some σ (hperm_bot.symm.subset hm)
      have hproj_some' : ∀ B ∈ (Ω_l.erase (.unnamed u)).abs, ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true :=
        hproj_some
      imodintro; isplitl [Hth]; · iexact Hth
      iexists ρ; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
        isplitl []
        · ipureintro
          intro σ sr hs
          obtain ⟨⟨B, hB, τ', R', hp⟩, hnopl, hnv, hS_σ⟩ := hpin σ sr hs
          refine ⟨⟨B, hB, τ', R', hp⟩, hnopl, fun hc => ?_, hS_σ⟩
          apply hnv
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
          · exact .inl ⟨id, w, herase_imp hg, hcw⟩
          · exact .inr ⟨C, hC, hcw⟩
        isplitl []
        · ipureintro
          dsimp only [State.erase]
          simp only [hfold_eq]
          refine ⟨hnd_abs, hsb_nd', hsb_some', hproj_some', hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
            fun ℓ h => ?_, hshr_a, fun ℓ q hq => ?_, hS,
            fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf), hagree',
            fun ℓ ℓ_pl he => ?_, hS_ext⟩
          · exact hshr_e' ℓ h
          · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
            exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
            exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
        ihave Hsb' : symRawShrBagOf γt S_sym (stateValSymBs (Ω_l.erase (.unnamed u))) $$ [Hsb]
        · iapply (symRawShrBagOf_perm hperm_bot).mp; iexact Hsb
        dsimp only [State.erase]
        isplitr [Habs Hpool Hsb']; · iexact Henv_rest
        isplitr [Hpool Hsb']; · iexact Habs
        isplitl [Hpool]; · iexact Hpool
        · iexact Hsb'
      · iexact Hwp
  | false =>
    have hperm_sb : (stateValSymBs Ω_l).Perm (valAllSymBs v ++ stateValSymBs (Ω_l.erase (.unnamed u))) := by
      dsimp only [stateValSymBs, State.erase]
      simpa only [List.append_assoc] using (stateEnvSymBs_delete hlook).append_right _
    icases ((symRawShrBagOf_perm hperm_sb).trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_v, Hsb_rem⟩
    imod (toAbs_ownAbsList hsub htoAbs hno_outer henv hnd_lm hcnt hopt_pt
      (fun ρ' hvars => by simp only [SemEnv.getVar]; rw [hvars, hlk_anon hv_bot])) $$
      Hpt Hsb_v Hvf with ⟨%ρ', %fracsReq_As, %fracsOut_As, %hres, Habs_new⟩
    obtain ⟨hvars', hnot_back, _, hfold_As, hreq_As, hk_eq⟩ := hres
    have hsym' : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by rw [hvars']
    have hwf_res := ReorgWF.preserves_toAbs hwf hlook htoAbs hnodup hfresh hnonNested hnn_as hsym'
    have hdisj_id : ∀ B ∈ Ω_l.abs, ∀ A ∈ As, B.absId ≠ A.absId := fun B hB A hA heq =>
      hfresh A hA (by simp only [State.containsAbsId]; exact ⟨B, hB, by simp [heq]⟩)
    have hnd_abs' : (((Ω_l.erase (.unnamed u)).pushAbsList As).abs.map RegionAbs.absId).Nodup := by
      simp only [State.pushAbsList, State.erase, List.map_append]
      exact List.nodup_append.mpr ⟨hnd_abs, hnodup, fun a hm₁ b hm₂ heq => by
        rcases List.mem_map.mp hm₁ with ⟨B, hB, rfl⟩; rcases List.mem_map.mp hm₂ with ⟨A, hA, rfl⟩
        exact hdisj_id B hB A hA heq⟩
    let fracsReq' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsReq_As a else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsOut_As a else fracsOut a
    have hold : ∀ (f₁ f₂ : AbsId → FracMap), ∀ B ∈ Ω_l.abs,
        (if B.absId ∈ As.map RegionAbs.absId then f₁ B.absId else f₂ B.absId) = f₂ B.absId := fun f₁ f₂ B hB =>
      ite_eq_right_iff.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨A, hA, hAB⟩; exact absurd hAB.symm (hdisj_id B hB A hA)
    have hnew : ∀ (f₁ f₂ : AbsId → FracMap), ∀ A ∈ As,
        (if A.absId ∈ As.map RegionAbs.absId then f₁ A.absId else f₂ A.absId) = f₁ A.absId := fun f₁ f₂ A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfl_o : ∀ B ∈ Ω_l.abs, fracsOut' B.absId = fracsOut B.absId := hold _ _
    have hfl_n : ∀ A ∈ As, fracsOut' A.absId = fracsOut_As A.absId := hnew _ _
    have hrq_o : ∀ B ∈ Ω_l.abs, fracsReq' B.absId = fracsReq B.absId := hold _ _
    have hrq_n : ∀ A ∈ As, fracsReq' A.absId = fracsReq_As A.absId := hnew _ _
    have hfo_split : foldAbsFrac (Ω_l.abs ++ As) fracsOut' =
        FracMap.add (foldAbsFrac Ω_l.abs fracsOut) (fracsEnv (.unnamed u)) := by
      rw [foldAbsFrac_append, foldAbsFrac_congr hfl_o, foldAbsFrac_congr hfl_n, hfold_As]
    have hfold_tot : FracMap.add f_pool
          (FracMap.add (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv)
            (foldAbsFrac (Ω_l.abs ++ As) fracsOut')) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) := by
      rw [hfo_split, hfoldE]; funext ℓ
      simp only [FracMap.add_apply]; apply srQv_inj; intro p; simp only [srQv_add]; grind
    have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
      fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook htoAbs.toToAbs ℓ
    have hagree' : ShrCtxLocalEvalAgree qTargets ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ'.vars S :=
      ShrCtxLocalEvalAgree.congr_state
        (ShrCtxLocalEvalAgree.congr_env hagree (fun σ _ => (hsym' σ).symm))
        (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
    have hmemΩ' : ∀ {B}, B ∈ ((Ω_l.erase (.unnamed u)).pushAbsList As).abs ↔ B ∈ Ω_l.abs ∨ B ∈ As := by
      intro B; simp [State.pushAbsList]
    have hcl_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc⟩
    have hcm_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanMut_imp htoAbs.toToAbs B hBA hc⟩
    have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoan ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := ToAbs.toabs_exists_containsLoan htoAbs.toToAbs hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsBorrowShrRes ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := (ToAbs.containsBorrowShrRes_iff' htoAbs.toToAbs ℓ).mpr hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    have hpush_sb : stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As) = stateValSymBs (Ω_l.erase (.unnamed u)) := by
      dsimp only [stateValSymBs, State.pushAbsList, State.erase]
      rw [List.flatMap_append]
      have hnil : As.flatMap (fun A => A.vals.flatMap valAllSymBs) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => toAbs_abs_valAllSymBs_nil htoAbs.toToAbs hno_outer A hA
      rw [hnil, List.append_nil]
    have hsb_nd' : (stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As)).Nodup := by
      rw [hpush_sb]
      have hnd2 := hperm_sb.nodup_iff.mp hsb_nd
      rw [List.nodup_append] at hnd2; exact hnd2.2.1
    have hsb_some' : ∀ σ ∈ stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As), (S_sym σ).isSome = Bool.true := by
      rw [hpush_sb]
      exact fun σ hm => hsb_some σ (hperm_sb.symm.subset (List.mem_append_right _ hm))
    have hproj_some' : ∀ B ∈ ((Ω_l.erase (.unnamed u)).pushAbsList As).abs,
        ∀ p ∈ B.projs, (S_sym p.symId).isSome = Bool.true := by
      intro B hB p hp
      rcases hmemΩ'.mp hB with hB₀ | hBA
      · exact hproj_some B hB₀ p hp
      · exact hsb_some p.symId (hperm_sb.symm.subset (List.mem_append_left _ (toAbs_proj_mem htoAbs.toToAbs B hBA p hp)))
    imodintro; isplitl [Hth]; · iexact Hth
    iexists ρ'; isplitl []; · ipureintro; exact hwf_res
    isplitr [Hwp]
    · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
      isplitl []
      · ipureintro
        intro σ sr hs
        obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS_σ⟩ := hpin σ sr hs
        refine ⟨⟨B, hmemΩ'.mpr (.inl hB), τ, R, hp⟩, ?_, fun hc => ?_, hS_σ⟩
        · intro C hC p hpc hpl
          rcases hmemΩ'.mp hC with hC₀ | hCA
          · exact hnopl C hC₀ p hpc hpl
          · obtain ⟨σp, τp, Rp, rfl⟩ := (toAbs_no_keyPres htoAbs.toToAbs).1 C hCA p hpc
            cases hpl
        · apply hnv
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
          · exact .inl ⟨id, w, herase_imp hg, hcw⟩
          · rcases hmemΩ'.mp hC with hC₀ | hCA
            · exact .inr ⟨C, hC₀, hcw⟩
            · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw
              rcases hcw with ⟨w, hw, hcw⟩
              exact .inl ⟨.unnamed u, v, hlook, toAbs_containsSym_imp htoAbs.toToAbs C hCA w hw σ hcw⟩
      isplitl []
      · ipureintro; dsimp only [State.pushAbsList, State.erase] at hsb_nd' hsb_some' hproj_some' ⊢; rw [hfold_tot]
        refine ⟨hnd_abs', hsb_nd', hsb_some', hproj_some', hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
          fun ℓ h => hshr_e' ℓ h, fun ℓ B hB hc => ?_, fun ℓ q hq => ?_, hS,
          fun ℓ v_shr hf => ?_, hagree', fun ℓ ℓ_pl he => ?_, hS_ext⟩
        · simp only [List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · rw [hrq_o B hB₀]; exact hshr_a ℓ B hB₀ hc
          · rw [hrq_n B hBA]
            exact optQpLe_trans (hreq_As B hBA ℓ) (hle_fl ℓ (ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc))
        · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
          exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
        · obtain ⟨u_pl, hv_s, hSℓ, hnl, hmv⟩ := hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf)
          exact ⟨u_pl, hv_s, hSℓ, hnl, hmv.congr_env fun σ _ => (hsym' σ).symm⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
          exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
      isplitr [Habs Habs_new Hpool Hsb_rem]
      · dsimp only [State.pushAbsList, State.erase]
        rw [hvars']; iexact Henv_rest
      isplitr [Hpool Hsb_rem]
      · dsimp only [State.pushAbsList, State.erase]
        iapply (OwnAbsList.pushAbsList Ω_l.abs As).2
        isplitl [Habs]
        · have hbo : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB =>
            hnot_back B.absId fun hm => by
              rcases List.mem_map.mp hm with ⟨A, hA, hAB⟩
              exact hdisj_id B hB A hA hAB.symm
          iapply (OwnAbsList.congr_fracs hrq_o hfl_o); iapply (OwnAbsList.congr_env hbo); iexact Habs
        · iapply (OwnAbsList.congr_fracs hrq_n hfl_n); iexact Habs_new
      · isplitl [Hpool]; · iexact Hpool
        · rw [← hpush_sb]; iexact Hsb_rem
    · rw [← hk_eq]; iexact Hwp
-- @@REGION sr-toabs END

-- @@REGION sr-absend BEGIN
-- @@REGION sr-absend END

-- @@REGION sr-reborrow BEGIN

/-! ### Shared reborrow (core: `v.allLoansShr = []`) -/

/-- Renaming a single `borrow^{s,r} ℓ₀` node to `ℓ₁` inside an environment entry, when `ℓ₁` is
    interpreted exactly like `ℓ₀` (`L ℓ₁ = L ℓ₀`, `S ℓ₁ = S ℓ₀`): the node keeps its token and its
    fraction moves from `ℓ₀` to `ℓ₁` in the entry's fraction map. -/
theorem rb_entry_rename {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v v' w w' : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hlook : v.lookup vh = some w) (hupd : v.update vh w' = some v') :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v ⊢
      ∃ q fb_ctx, ⌜FE id = FracMap.add (FracMap.single ℓ₀ q) fb_ctx⌝ ∗
        OwnIdEntry γt L S S_sym ρ uMap bMap
          (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id') LE id v' := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v'.isBot = v.isBot :=
    val_isBot_eq_of_update hlook hupd (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v' = Bool.true := fun hn => by
    have hv0 := hno hn
    rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact valHasNoBorrowMutAndLoans_of_update hv0 rfl hupd
    · have := valHasNoBorrowMutAndLoans_of_lookup hv0 hlook
      simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnValLoanFrac (GF := GF) γt L S ρ (FracMap.single ℓ₁ q) fl_u w' u_llbc hu S_sym $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %hu %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    have hhe : hv' = hv := by
      rw [dataValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hve; subst hhe
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv'
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
    ihave Hw : ∃ q, ⌜fb_u = FracMap.single ℓ₀ q⌝ ∗
        OwnShrPayload (GF := GF) γt L S ρ q_u a_u (FracMap.single ℓ₁ q) fl_u w' u_llbc hu S_sym $$ [Hu]
    · rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
      · dsimp only [OwnShrPayload]
        icases Hu with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Htok, Haddr, Hcells⟩
        obtain ⟨hul, hS0, hhu, hfbu, hflu⟩ := h
        iexists q.toShrFrac; isplitl []; · ipureintro; exact hfbu
        iexists q, a_pl, u_pl, hv_s; rw [hLℓ]; iframe Htok Haddr Hcells; ipureintro
        exact ⟨by rw [hul], by rw [hSℓ, hS0], hhu, rfl, hflu⟩
    icases Hw with ⟨%q, %hfbu, Hw⟩
    icases Hclose $$ %L %S %ρ %w' %u_llbc %(FracMap.single ℓ₁ q) %fl_u %v'
      %⟨hupd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', _, _⟩ := h'
    have hve : v_llbc' = v_llbc := by
      rw [llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hve
    iexists q, fb_ctx; isplitl []; · ipureintro; rw [hfb, hfbu]
    iapply (OwnIdEntry_equiv id v').mpr
    iexists v_llbc', hv
    isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
    iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfl]; iexact Hv'

/-- Post-composition of an abstraction's outgoing shared-borrow bag. -/
theorem rb_interpAbs_post {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {A A' : RegionAbs} {v_back : BackClosure Eff} {q_req f_out f_out' : FracMap}
    {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld : IProp GF}
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hprojs : A'.projs = A.projs)
    (hfout' : ∀ ℓ, (f_out' ℓ).isSome = A'.containsBorrowShrRes ℓ)
    (hpost : ∀ ls, ls.Nodup → (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls) →
      shrTokBag (GF := GF) γt L S f_out ls ⊢
        ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (f_out' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag γt L S f_out' ls') :
    InterpAbs (GF := GF) γt E L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbs γt E L S S_sym A' v_back q_req rawHeld projShrHeld projMutHeld f_out' := by
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnum_in : A'.numInSlots = A.numInSlots := by
    simp only [RegionAbs.numInSlots_eq, hmut_len, hprojs]
  have hnum_out : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hbor_len, hprojs]
  dsimp only [InterpAbs]
  rw [hmut, hbor, hmut_len, hbor_len, hprojs, hnum_in, hnum_out]
  iintro ⟨%_, Hboth⟩
  isplitl []; · ipureintro; exact hfout'
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hcov Hshr Hraw Hpsh Hpsi
    imod Hrel $$ %hp %ls_in %hcov Hshr Hraw Hpsh Hpsi with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpso⟩
    icases (hpost ls_out hnd_out hcov_out) $$ Hshr_out with ⟨%ls', %hls', Hshr'⟩
    imodintro; iexists ls'
    isplitl []; · ipureintro; exact hls'
    iframe Hshr' Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
    imod Hfun $$ %loanHVs %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩ Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi
      with ⟨%retHVs, %ls_out, ⟨%hret, %hnd_out, %hcov_out⟩, HΨ, Hout, Hpout, Hshr_out, Hpso⟩
    icases (hpost ls_out hnd_out hcov_out) $$ Hshr_out with ⟨%ls', %hls', Hshr'⟩
    imodintro; iexists retHVs, ls'
    isplitl []; · ipureintro; exact ⟨hret, hls'⟩
    iframe HΨ Hout Hpout Hshr' Hpso

/-- Depositing a token at `ℓ₁` into a bag (generic list bookkeeping). -/
theorem rb_bag_deposit {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap} {ls : List Loan}
    (ℓ : Loan) (q : ShrFrac)
    (hls : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    optShrTok (GF := GF) γt L S ℓ (some q) ∗ shrTokBag γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ', ((FracMap.add (FracMap.single ℓ q) f) ℓ').isSome = Bool.true → ℓ' ∈ ls'⌝ ∗
        shrTokBag γt L S (FracMap.add (FracMap.single ℓ q) f) ls' := by
  iintro H
  ihave H' := (shrTokBag_deposit_single γt L S ℓ q hls hcov) $$ H
  iexists (if ℓ ∈ ls then ls else ℓ :: ls); iframe H'; ipureintro
  refine ⟨by by_cases hm : ℓ ∈ ls <;> simp [hm, hls], fun ℓ' h => ?_⟩
  rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
  rcases h with h | h
  · have : ℓ' = ℓ := by by_cases he : ℓ' = ℓ; exact he; simp [FracMap.single, he] at h
    subst this; by_cases hm : ℓ' ∈ ls <;> simp [hm]
  · have := hcov ℓ' h; by_cases hm : ℓ ∈ ls <;> simp [hm, this]

/-- Moving (part of) the `ℓ₀`-token of a bag onto `ℓ₁` when `ℓ₁` is interpreted like `ℓ₀`. -/
theorem rb_bag_move {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (keep : Bool) {f : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) (hf₀ : (f ℓ₀).isSome = Bool.true) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, ((fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ℓ).isSome =
          Bool.true → ℓ ∈ ls'⌝ ∗
        shrTokBag γt L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
  obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hf₀
  have hmem : ℓ₀ ∈ ls := hcov ℓ₀ hf₀
  have hren : ∀ q, optShrTok (GF := GF) γt L S ℓ₀ (some q) ⊢ optShrTok γt L S ℓ₁ (some q) := fun q => by
    dsimp only [optShrTok]; rw [hLℓ, hSℓ]
  let fm : FracMap := fun ℓ' => if ℓ' == ℓ₀ then none else f ℓ'
  have hcovm : ∀ ℓ, (fm ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ h => by
    simp only [fm] at h; split at h
    · simp at h
    · exact hcov ℓ h
  iintro Hbag
  icases (shrTokBag_extract_single γt L S hq₀ hmem hls).1 $$ Hbag with ⟨Htok, Hrest⟩
  ihave Hmid : (∃ (qm : ShrFrac) (g : FracMap) (lsg : List Loan),
      ⌜lsg.Nodup ∧ (∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ lsg) ∧
        (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) = some qm ∧
        g = fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none) else f ℓ⌝ ∗
      optShrTok (GF := GF) γt L S ℓ₁ (some qm) ∗ shrTokBag γt L S g lsg) $$ [Htok Hrest]
  · cases keep with
    | true =>
      ihave Hsplit : optShrTok (GF := GF) γt L S ℓ₀ (some q₀.half) ∗ optShrTok γt L S ℓ₀ (some q₀.half) $$ [Htok]
      · iapply (optShrTok_split γt L S ℓ₀ (some q₀.half) (some q₀.half)).1
        have : optQpAdd (some q₀.half) (some q₀.half) = some q₀ := optQpAdd_half_self (some q₀)
        rw [this]; iexact Htok
      icases Hsplit with ⟨Hk, Hm⟩
      icases (rb_bag_deposit ℓ₀ q₀.half hls hcovm) $$ [Hk Hrest] with ⟨%lsg, ⟨%hlsg, %hcovg⟩, Hg⟩
      · iframe Hk Hrest
      iexists q₀.half, _, lsg
      isplitl []
      · ipureintro
        refine ⟨hlsg, hcovg, by simp [hq₀], ?_⟩
        funext ℓ; simp only [FracMap.add_apply, FracMap.single, fm, hq₀, Option.map_some, ↓reduceIte]
        by_cases h0 : ℓ = ℓ₀
        · subst h0; simp [optQpAdd]
        · simp [h0, optQpAdd]
      iframe Hg; iapply (hren q₀.half) $$ Hm
    | false =>
      iexists q₀, fm, ls
      isplitl []
      · ipureintro; refine ⟨hls, hcovm, by simp [hq₀], ?_⟩
        funext ℓ; simp only [fm]; by_cases h0 : ℓ = ℓ₀ <;> simp [h0]
      iframe Hrest; iapply (hren q₀) $$ Htok
  icases Hmid with ⟨%qm, %g, %lsg, ⟨%hlsg, %hcovg, %hqm, %hg⟩, Hm, Hg⟩
  icases (rb_bag_deposit ℓ₁ qm hlsg hcovg) $$ [Hm Hg] with ⟨%ls', ⟨%hls', %hcov'⟩, Hres⟩
  · iframe Hm Hg
  have hfeq : FracMap.add (FracMap.single ℓ₁ qm) g =
      (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) := by
    funext ℓ; rw [hg, hqm]; simp only [FracMap.add_apply, FracMap.single]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hne.symm, optQpAdd]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, h0, beq_iff_eq]
        exact optQpAdd_comm (some qm) (f ℓ)
      · simp [h0, h1, optQpAdd]
  rw [hfeq] at hcov'
  iexists ls'; isplitl []; · ipureintro; exact ⟨hls', hcov'⟩
  have hent : shrTokBag (GF := GF) γt L S (FracMap.add (FracMap.single ℓ₁ qm) g) ls' ⊢
      shrTokBag γt L S (fun ℓ => if ℓ == ℓ₀ then (if keep then (f ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if keep then (f ℓ₀).map ShrFrac.half else f ℓ₀) else f ℓ) ls' := by
    rw [hfeq]
  iapply hent; iexact Hres

/-- Renaming one `borrow^{s,r} ℓ₀` node of an abstraction to `ℓ₁` (with `ℓ₁` interpreted like
    `ℓ₀`): the outgoing bag splits/moves its `ℓ₀`-token onto `ℓ₁`. -/
theorem rb_abs_rename {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {B B' : RegionAbs} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hid : B'.absId = B.absId)
    (hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B)
    (hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B)
    (hprojs : B'.projs = B.projs)
    (hb₀ : B.containsBorrowShrRes ℓ₀ = Bool.true) (hb₁ : B'.containsBorrowShrRes ℓ₁ = Bool.true)
    (hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple B'.vals ℓs p ℓ → NestedShrTriple B.vals ℓs p ℓ) :
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req f_out B ⊢
      OwnAbsEntry γt E L S S_sym ρ q_req
        (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f_out ℓ₁)
            (if B'.containsBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else f_out ℓ₀) else f_out ℓ) B' := by
  iintro HB
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %hdom⟩
  have hf₀ : (f_out ℓ₀).isSome = Bool.true := by rw [hdom.2 ℓ₀]; exact hb₀
  dsimp only [OwnAbsEntry]
  icases HB with ⟨#HagB, %v_back, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq⟩, Hraw, Hpsh, Hpmh, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ HagB
  iexists v_back, rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; rw [hid]; exact ⟨hlook, fun ℓ h => by rw [hlshr]; exact hq ℓ h⟩
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hpsh]; · iexact Hpsh
  isplitl [Hpmh]; · iexact Hpmh
  iapply (rb_interpAbs_post hmut hbor hprojs ?_ (fun ls hls hcov =>
    rb_bag_move hne hLℓ hSℓ (B'.containsBorrowShrRes ℓ₀) hls hcov hf₀)) $$ Hinterp
  intro ℓ
  by_cases h0 : ℓ = ℓ₀
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    cases hc : B'.containsBorrowShrRes ℓ <;> simp [hf₀]
  · by_cases h1 : ℓ = ℓ₁
    · subst h1
      simp only [beq_iff_eq, h0, ↓reduceIte, beq_self_eq_true, hb₁, mrg_optQpAdd_isSome]
      cases B'.containsBorrowShrRes ℓ₀ <;> simp [hf₀]
    · simp only [beq_iff_eq, h0, h1, ↓reduceIte]; rw [hdom.2 ℓ, hbo ℓ h0 h1]

theorem rb_val_activeLoanMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeLoanMutTys w = activeLoanMutTys u) :
    activeLoanMutTys v_r' = activeLoanMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeLoanMutTys] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeLoanMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeLoanMutTys, ih₁ hvl hup]

theorem rb_val_activeBorrowMutTys_of_update {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : activeBorrowMutTys w = activeBorrowMutTys u) (hty : w.ty = u.ty) :
    activeBorrowMutTys v_r' = activeBorrowMutTys v_r := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [activeBorrowMutTys] using ih hvl hup
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [activeBorrowMutTys, val_ty_update hvl hup hty]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [activeBorrowMutTys, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [activeBorrowMutTys, ih₁ hvl hup]

theorem rb_val_containsLoanShr_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsLoanShr ℓ = u.containsLoanShr ℓ) :
    v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanShr] using ih hvl hup
  | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoanShr, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanShr, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanShr, ih₁ hvl hup]

theorem rb_val_containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsBorrowShrRes, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hvl]
      · simp [Val.containsBorrowShrRes, ih₁ hvl]

/-- Accounting relation for moving fractions between `ℓ₀` and `ℓ₁`. -/
def rbAcct (ℓ₀ ℓ₁ : Loan) (T T' : FracMap) : Prop :=
  (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → T' ℓ = T ℓ) ∧ optQpAdd (T' ℓ₀) (T' ℓ₁) = optQpAdd (T ℓ₀) (T ℓ₁)

theorem rbAcct.refl (ℓ₀ ℓ₁ : Loan) (T : FracMap) : rbAcct ℓ₀ ℓ₁ T T := ⟨fun _ _ _ => rfl, rfl⟩

theorem rbAcct.trans {ℓ₀ ℓ₁ : Loan} {T T' T'' : FracMap} (h₁ : rbAcct ℓ₀ ℓ₁ T T')
    (h₂ : rbAcct ℓ₀ ℓ₁ T' T'') : rbAcct ℓ₀ ℓ₁ T T'' :=
  ⟨fun ℓ h0 h1 => (h₂.1 ℓ h0 h1).trans (h₁.1 ℓ h0 h1), h₂.2.trans h₁.2⟩

theorem rbAcct.add_right {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add T R) (FracMap.add T' R) := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.add_left {ℓ₀ ℓ₁ : Loan} {T T' : FracMap} (h : rbAcct ℓ₀ ℓ₁ T T') (R : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add R T) (FracMap.add R T') := by
  refine ⟨fun ℓ h0 h1 => by simp only [FracMap.add_apply, h.1 ℓ h0 h1], ?_⟩
  simp only [FracMap.add_apply]
  apply srQv_inj; intro p; have := congrArg (fun x => srQv x p) h.2; simp only [srQv_add] at this ⊢; grind

theorem rbAcct.single_move {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (q : ShrFrac) (c : FracMap) :
    rbAcct ℓ₀ ℓ₁ (FracMap.add (FracMap.single ℓ₀ q) c) (FracMap.add (FracMap.single ℓ₁ q) c) := by
  refine ⟨fun ℓ h0 h1 => by simp [FracMap.add_apply, FracMap.single, h0, h1], ?_⟩
  simp only [FracMap.add_apply, FracMap.single, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, Ne.symm hne]
  apply srQv_inj; intro p; simp only [srQv_add, srQv_none]; grind

theorem rb_acct_keep (x y : Option ShrFrac) :
    optQpAdd (x.map ShrFrac.half) (optQpAdd y (x.map ShrFrac.half)) = optQpAdd x y := by
  apply srQv_inj; intro p; have hh := congrArg (fun z => srQv z p) (optQpAdd_half_self x)
  simp only [srQv_add] at hh ⊢; grind

theorem rb_step_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {LE : Ident → FracMap}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (FE : Ident → FracMap) :
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v) ⊢
      ∃ FE', ⌜Ω'.abs = Ω.abs ∧ rbAcct ℓ₀ ℓ₁ (foldEnvFrac Ω.env FE) (foldEnvFrac Ω'.env FE')⌝ ∗
        ([∗map] id ↦ v ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ uMap bMap FE' LE id v) := by
  obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  subst hΩ'
  iintro Henv
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (rb_entry_rename hLℓ hSℓ hnode hvl hvu) $$ Hid with ⟨%q, %fb_ctx, %hFE, Hid'⟩
  iexists (fun id' => if id' == id then FracMap.add (FracMap.single ℓ₁ q) fb_ctx else FE id')
  isplitl []
  · ipureintro; refine ⟨rfl, ?_⟩
    have hset := foldEnvFrac_set_of_some FE (FracMap.add (FracMap.single ℓ₁ q) fb_ctx) (w := v_root') hget
    simp only at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete FE hget, hFE]
    exact (rbAcct.single_move hne q fb_ctx).add_right _
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
    · cases hdel
    · rename_i hne_id
      have hne' : id' ≠ id := fun he => hne_id (by subst he; rfl)
      exact OwnIdEntry.congr_frac (by simp [beq_false_of_ne hne'])

theorem rb_step_abs {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {FR : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (FO : AbsId → FracMap) :
    OwnAbsList (GF := GF) γt E L S S_sym ρ FR FO Ω.abs ⊢
      ∃ FO', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (foldAbsFrac Ω.abs FO) (foldAbsFrac Ω'.abs FO')⌝ ∗
        OwnAbsList γt E L S S_sym ρ FR FO' Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl w'
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hb₀ : B.containsBorrowShrRes ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rb_val_containsBorrowShrRes_of_lookup hvl
      (by rcases hnode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.containsBorrowShrRes])⟩
  have hb₁ : B'.containsBorrowShrRes ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rb_val_containsBorrowShrRes_of_lookup hlk''
      (by rcases hnode with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsBorrowShrRes])⟩
  have hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ h0 h1 =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu (by
      rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Val.containsBorrowShrRes, beq_false_of_ne h0, beq_false_of_ne h1]))
  have hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ := fun ℓ =>
    list_set_any_eq _ hidx (rb_val_containsLoanShr_of_update hvl hvu
      (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  iintro Habs
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  ihave HB' := (rb_abs_rename (B := B) (B' := B') hne hLℓ hSℓ rfl hmut hbor rfl hb₀ hb₁ hbo hlshr
    (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
      (ShrSkelLe.of_noLoanShr (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))))) $$ HB
  iexists (fun a => if a == B.absId then
    (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
      else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
        (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
      else FO B.absId ℓ) else FO a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · simp only [State.updateAbsVals]
      rw [foldAbsFrac_updateAbsVals, foldAbsFrac_removeAbs FO hB hnd, foldAbsFrac_removeAbs _ hB hnd]
      have hcongr : foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId)
          (fun a => if a == B.absId then
            (fun ℓ => if ℓ == ℓ₀ then (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
              else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
                (if B'.containsBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
              else FO B.absId ℓ) else FO a) =
          foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId) FO := by
        refine foldAbsFrac_congr fun C hC => ?_
        have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
        simp [hne_C]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hcongr]
      refine rbAcct.add_right ⟨fun ℓ h0 h1 => by simp [beq_false_of_ne h0, beq_false_of_ne h1], ?_⟩ _
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne]
      cases B'.containsBorrowShrRes ℓ₀
      · simp only [Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left]; exact optQpAdd_comm _ _
      · simp only [↓reduceIte]; exact rb_acct_keep _ _
  · simp only [State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsList.congr_fracs (fun _ _ => rfl) fun C hC => ?_) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

/-- Multi-step borrow renaming `ℓ₀ → ℓ₁` (`RewriteBorrowShrRes`) on raw environment/abstraction
    ownership, tracking the aggregated fraction accounting. -/
theorem rb_rewrite_steps {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {LE : Ident → FracMap} {FR : AbsId → FracMap}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {Ωa Ωb : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb) :
    ∀ (FE : Ident → FracMap) (FO : AbsId → FracMap), (Ωa.abs.map RegionAbs.absId).Nodup →
      ([∗map] id ↦ v ∈ Ωa.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id v) ∗
        OwnAbsList γt E L S S_sym ρ FR FO Ωa.abs ⊢
      ∃ FE' FO', ⌜Ωb.abs.map RegionAbs.absId = Ωa.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (FracMap.add (foldEnvFrac Ωa.env FE) (foldAbsFrac Ωa.abs FO))
            (FracMap.add (foldEnvFrac Ωb.env FE') (foldAbsFrac Ωb.abs FO'))⌝ ∗
        ([∗map] id ↦ v ∈ Ωb.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE' LE id v) ∗
        OwnAbsList γt E L S S_sym ρ FR FO' Ωb.abs := by
  induction hrew with
  | refl =>
    intro FE FO _
    iintro ⟨Henv, Habs⟩; iexists FE, FO; isplitl []; · ipureintro; exact ⟨rfl, rbAcct.refl _ _ _⟩
    iframe Henv Habs
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁

/-- `w'` is `w` with some `borrow^{s,r} ℓ₀` nodes renamed to `ℓ₁`. -/
inductive RbRen (ℓ₀ ℓ₁ : Loan) : Val → Val → Prop where
  | refl (w : Val) : RbRen ℓ₀ ℓ₁ w w
  | shr (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowShr ℓ₀ τ) (.borrowShr ℓ₁ τ)
  | res (τ : Ty) : RbRen ℓ₀ ℓ₁ (.borrowRes ℓ₀ τ) (.borrowRes ℓ₁ τ)
  | pair {a a' b b' : Val} : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ b b' → RbRen ℓ₀ ℓ₁ (.pair a b) (.pair a' b')
  | left {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.left a τ) (.left a' τ)
  | right {a a' : Val} (τ : Ty) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.right a τ) (.right a' τ)
  | borrowMut {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.borrowMut ℓ a) (.borrowMut ℓ a')
  | loanShr {a a' : Val} (ℓ : Loan) : RbRen ℓ₀ ℓ₁ a a' → RbRen ℓ₀ ℓ₁ (.loanShr ℓ a) (.loanShr ℓ a')

theorem RbRen.trans {ℓ₀ ℓ₁ : Loan} {a b c : Val} (h₁ : RbRen ℓ₀ ℓ₁ a b) (h₂ : RbRen ℓ₀ ℓ₁ b c) :
    RbRen ℓ₀ ℓ₁ a c := by
  induction h₁ generalizing c with
  | refl => exact h₂
  | shr τ => cases h₂ with
    | refl => exact .shr τ
    | shr => exact .shr τ
  | res τ => cases h₂ with
    | refl => exact .res τ
    | res => exact .res τ
  | pair _ _ ih₀ ih₁ => cases h₂ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | left τ _ ih => cases h₂ with
    | refl => exact .left τ (ih (.refl _))
    | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases h₂ with
    | refl => exact .right τ (ih (.refl _))
    | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases h₂ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases h₂ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ h => exact .loanShr ℓ (ih h)

/-- A single-node rename at a hole is an `RbRen`. -/
theorem RbRen.of_update {ℓ₀ ℓ₁ : Loan} {v v' w w' : Val} {vh : ValHole}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hvl : v.lookup vh = some w) (hvu : v.update vh w' = some v') :
    RbRen ℓ₀ ℓ₁ v v' := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .left τ (ih hvl hup)
  | right z τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .right τ (ih hvl hup)
  | borrowMut ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .borrowMut ℓ (ih hvl hup)
  | loanShr ℓ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; exact .loanShr ℓ (ih hvl hup)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact .pair (ih₀ hvl hup) (.refl _)
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact .pair (.refl _) (ih₁ hvl hup)

def rbOptRel (ℓ₀ ℓ₁ : Loan) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => RbRen ℓ₀ ℓ₁ x x'
  | _, _ => False

theorem rbOptRel_refl (ℓ₀ ℓ₁ : Loan) : ∀ o : Option Val, rbOptRel ℓ₀ ℓ₁ o o
  | none => trivial
  | some x => RbRen.refl x

/-- State-level partial renaming of `borrow^{s,r} ℓ₀` nodes to `ℓ₁`. -/
structure RbStRen (ℓ₀ ℓ₁ : Loan) (Ωa Ωb : State) : Prop where
  env : ∀ id, rbOptRel ℓ₀ ℓ₁ (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ωa.abs Ωb.abs

theorem rbOptRel_trans {ℓ₀ ℓ₁ : Loan} : ∀ {a b c : Option Val},
    rbOptRel ℓ₀ ℓ₁ a b → rbOptRel ℓ₀ ℓ₁ b c → rbOptRel ℓ₀ ℓ₁ a c
  | none, none, none, _, _ => trivial
  | some _, some _, some _, h₁, h₂ => RbRen.trans h₁ h₂
  | none, some _, _, h, _ => h.elim
  | some _, none, _, h, _ => h.elim
  | none, none, some _, _, h => h.elim
  | some _, some _, none, _, h => h.elim

theorem forall₂_rbRen_trans {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys zs : List Val},
    List.Forall₂ (RbRen ℓ₀ ℓ₁) xs ys → List.Forall₂ (RbRen ℓ₀ ℓ₁) ys zs → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (RbRen.trans h₁ h₂) (forall₂_rbRen_trans t₁ t₂)

theorem forall₂_rbRen_refl {ℓ₀ ℓ₁ : Loan} : ∀ (xs : List Val), List.Forall₂ (RbRen ℓ₀ ℓ₁) xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_rbRen_refl xs)

theorem rb_forall₂_map {α : Type} {R : α → α → Prop} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x (f x)) → List.Forall₂ R xs (xs.map f)
  | [], _ => .nil
  | x :: _, h => .cons (h x (List.mem_cons_self ..)) (rb_forall₂_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem rb_forall₂_abs_refl {ℓ₀ ℓ₁ : Loan} : ∀ (As₀ : List RegionAbs),
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) As₀ As₀
  | [] => .nil
  | _ :: As => .cons ⟨rfl, forall₂_rbRen_refl _⟩ (rb_forall₂_abs_refl As)

theorem RbStRen.refl (ℓ₀ ℓ₁ : Loan) (Ω : State) : RbStRen ℓ₀ ℓ₁ Ω Ω :=
  ⟨fun _ => rbOptRel_refl _ _ _, rb_forall₂_abs_refl _⟩

theorem RbStRen.trans {ℓ₀ ℓ₁ : Loan} {Ωa Ωb Ωc : State} (h₁ : RbStRen ℓ₀ ℓ₁ Ωa Ωb)
    (h₂ : RbStRen ℓ₀ ℓ₁ Ωb Ωc) : RbStRen ℓ₀ ℓ₁ Ωa Ωc := by
  refine ⟨fun id => rbOptRel_trans (h₁.env id) (h₂.env id), ?_⟩
  have key : ∀ {Aa Ab Ac : List RegionAbs},
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ab →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Ab Ac →
      List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) Aa Ac := by
    intro Aa Ab Ac h h'
    induction h generalizing Ac with
    | nil => cases h'; exact .nil
    | cons hab _ ih =>
      cases h' with
      | cons hbc t => exact .cons ⟨hab.1.trans hbc.1, forall₂_rbRen_trans hab.2 hbc.2⟩ (ih t)
  exact key h₁.abs h₂.abs

theorem forall₂_set_rbRen {ℓ₀ ℓ₁ : Loan} : ∀ {xs : List Val} {i : Nat} {a b : Val},
    xs[i]? = some a → RbRen ℓ₀ ℓ₁ a b → List.Forall₂ (RbRen ℓ₀ ℓ₁) xs (xs.set i b)
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, a, b, h, hr => by simp at h; subst h; exact .cons hr (forall₂_rbRen_refl xs)
  | x :: xs, i + 1, a, b, h, hr => .cons (.refl x) (forall₂_set_rbRen (by simpa using h) hr)

/-- One renaming step yields an `RbStRen`. -/
theorem RbStRen.of_step {ℓ₀ ℓ₁ : Loan} {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hw : RbRen ℓ₀ ℓ₁ w w') (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) :
    RbStRen ℓ₀ ℓ₁ Ω Ω' := by
  cases hia : h.insideAbs
  · obtain ⟨id, v_root, v_root', _, hget, hvl, hvu, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => ?_, ?_⟩
    · simp only [State.set_apply]; split
      · rename_i he; have : id' = id := by simpa using he
        subst this; rw [hget]; exact RbRen.of_update hw hvl hvu
      · exact rbOptRel_refl _ _ _
    · exact rb_forall₂_abs_refl _
  · obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'
    refine ⟨fun id' => rbOptRel_refl _ _ _, ?_⟩
    simp only [State.updateAbsVals]
    have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hBid : B.absId = absId := by simpa using List.find?_some hfind
    refine rb_forall₂_map fun C hC => ?_
    by_cases hCid : C.absId = absId
    · have hCB : C = B := abs_eq_of_nodup_absId hnd hC hB (hCid.trans hBid.symm)
      subst hCB
      simp only [hCid, beq_self_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_set_rbRen hidx (RbRen.of_update hw hvl hvu)⟩
    · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, forall₂_rbRen_refl _⟩

theorem rb_absIds_eq {ℓ₀ ℓ₁ : Loan} : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ₀ ℓ₁) A.vals B.vals) xs ys →
    ys.map RegionAbs.absId = xs.map RegionAbs.absId
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [h.1, rb_absIds_eq t]

theorem RbStRen.of_rewrite {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (hnd : (Ωa.abs.map RegionAbs.absId).Nodup) : RbStRen ℓ₀ ℓ₁ Ωa Ωb := by
  induction hrew with
  | refl => exact RbStRen.refl _ _ _
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.shr τ) hlook hupd hnd₁)
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    have h₁ := ih
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := (rb_absIds_eq h₁.abs) ▸ hnd
    exact h₁.trans (RbStRen.of_step (.res τ) hlook hupd hnd₁)

theorem rb_rewriteBorrowShr_toRes {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq

/-! #### Reborrow core (`v.allLoansShr = []`): pure value facts -/

theorem rb_srv_fresh_syms {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∀ σ, v_f.containsSym σ = Bool.true → Ω.FreshSym σ := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => intro σ hc; simp [Val.containsSym] at hc
  | @sym _ σ' _ _ hfresh _ _ =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
  | left _ _ ih | right _ _ ih => intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)
  | pair _ _ _ iha ihb =>
    intro σ hc; simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact iha σ hc
    · exact ihb σ hc
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    intro σ hc; exact ih σ (by simpa [Val.containsSym] using hc)

theorem rb_plain_props {v : Val} (hp : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoan ℓ = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h1, h2⟩ := ih hp; exact ⟨fun ℓ => h1 ℓ, fun ℓ => h2 ℓ⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨a1, a2⟩ := ih₀ hp.1; obtain ⟨b1, b2⟩ := ih₁ hp.2
    exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsLoan, a2 ℓ, b2 ℓ]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

/-- A loan whose shared value mentions a borrow of itself makes every value mentioning that borrow
    non-evaluable (derivations are finite). -/
theorem rb_evalVal_noSelf {Ω : State} {ρ : DataEnv} {ℓ : Loan} {w : Val}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (hw : w.containsBorrowShrRes ℓ = Bool.true) :
    ∀ {z : Val} {hv? : Option DataVal}, EvalValData Ω ρ z hv? → z.containsBorrowShrRes ℓ = Bool.true → False := by
  intro z hv? hev
  induction hev with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ => intro h; simp [Val.containsBorrowShrRes] at h
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih₀ h
    · exact ih₁ h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | @borrowShr ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw
  | @borrowRes ℓ' _ w' _ hf _ ih =>
    intro h
    have he : ℓ = ℓ' := by simpa [Val.containsBorrowShrRes] using h
    subst he; rw [hfind] at hf; cases hf; exact ih hw

theorem rb_evalVal_left_inv {Ω : State} {ρ : DataEnv} {v : Val} {τ : Ty} {hv : DataVal}
    (h : EvalValData Ω ρ (.left v τ) (some hv)) : ∃ hv', hv = .inl hv' ∧ EvalValData Ω ρ v (some hv') := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | left _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_right_inv {Ω : State} {ρ : DataEnv} {v : Val} {τ : Ty} {hv : DataVal}
    (h : EvalValData Ω ρ (.right v τ) (some hv)) : ∃ hv', hv = .inr hv' ∧ EvalValData Ω ρ v (some hv') := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | right _ h₀ =>
    rename_i hv?
    cases hv? with
    | none => cases hx
    | some a => simp only [Option.map_some, Option.some.injEq] at hx; exact ⟨a, hx, h₀⟩

theorem rb_evalVal_pair_inv {Ω : State} {ρ : DataEnv} {a b : Val} {hv : DataVal}
    (h : EvalValData Ω ρ (.pair a b) (some hv)) :
    ∃ ha hb, hv = .pair ha hb ∧ EvalValData Ω ρ a (some ha) ∧ EvalValData Ω ρ b (some hb) := by
  generalize hx : (some hv : Option DataVal) = x at h
  cases h with
  | pair h₀ h₁ =>
    rename_i hv₀? hv₁?
    cases hv₀? with
    | none => simp [pairDataOpt] at hx
    | some a' =>
      cases hv₁? with
      | none => simp [pairDataOpt] at hx
      | some b' => simp only [pairDataOpt, Option.some.injEq] at hx; exact ⟨a', b', hx, h₀, h₁⟩

theorem rb_mem_allSyms_iff {v : Val} {σ : SymId} : σ ∈ v.allSyms ↔ v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' _ | symB σ' _ => simp [Val.allSyms, Val.containsSym]
  | pair _ _ ih₀ ih₁ => simp [Val.allSyms, Val.containsSym, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.allSyms, Val.containsSym, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.allSyms, Val.containsSym]

theorem rb_plain_ownPlainValTy {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} :
    ∀ {z : Val} {u : LLBC.Val} {hv : DataVal}, z.isPlainVal = Bool.true →
      ValMatchesLLBC L S ρ z u hv → OwnPlainValTy z.ty u hv
  | .lit (.bool b), _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .bool b
  | .lit (.int n), _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .int n
  | .lit .unit, _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .unit
  | .rawPtr bi off τ, _, _, _, hm => by rcases hm with ⟨rfl, rfl⟩; exact .rawPtr bi off τ
  | .sym _ _, _, _, _, hm => hm.2.1
  | .pair _ _, _, _, hp, hm => by
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, h₀, h₁⟩
    exact .pair (rb_plain_ownPlainValTy hp.1 h₀) (rb_plain_ownPlainValTy hp.2 h₁)
  | .left _ _, _, _, hp, hm => by
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩
    exact .left (rb_plain_ownPlainValTy hp h₀) hsz
  | .right _ _, _, _, hp, hm => by
    rcases hm with ⟨u₀, τ_l, hv₀, rfl, hsz, rfl, h₀⟩
    exact .right (rb_plain_ownPlainValTy hp h₀) hsz
  | .bot _, _, _, hp, _ | .loanMut _ _, _, _, hp, _ | .borrowMut _ _, _, _, hp, _
  | .loanShr _ _, _, _, hp, _ | .borrowShr _ _, _, _, hp, _ | .borrowRes _ _, _, _, hp, _
  | .ignored _, _, _, hp, _ => by simp [Val.isPlainVal] at hp

theorem rb_find_pushAbs_none {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = none) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  unfold State.findSharedLoanVal?
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, List.findSome?_nil, hA]
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> rfl

theorem rb_find_pushAbs_some {Ω : State} {A : RegionAbs} {ℓ : Loan} {w : Val}
    (hΩ : Ω.findSharedLoanVal? ℓ = none)
    (hA : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = some w) :
    (Ω.pushAbs A).findSharedLoanVal? ℓ = some w := by
  unfold State.findSharedLoanVal? at hΩ ⊢
  simp only [State.pushAbs, List.findSome?_append, List.findSome?_cons, hA]
  revert hΩ
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> simp

theorem rb_bag_congr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f g : FracMap} {ls : List Loan}
    (h : ∀ ℓ, f ℓ = g ℓ) :
    shrTokBag (GF := GF) γt L S f ls ⊢ shrTokBag γt L S g ls := by
  have hfg : f = g := funext h
  subst hfg; exact .rfl

/-- Moving half of the `ℓ₀`-token of a bag onto the (empty) entry `ℓ₁` interpreted like `ℓ₀`. -/
theorem rb_bag_move_half {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀)
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {f g : FracMap} {ls : List Loan}
    (hls : ls.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls) {p : ShrFrac}
    (hf₀ : f ℓ₀ = some p) (hf₁ : f ℓ₁ = none)
    (hg : ∀ ℓ, g ℓ = if ℓ = ℓ₀ then some p.half else if ℓ = ℓ₁ then some p.half else f ℓ) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag γt L S g ls' := by
  have hF : (fun ℓ => if ℓ == ℓ₀ then (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else none)
      else if ℓ == ℓ₁ then optQpAdd (f ℓ₁) (if Bool.true = Bool.true then (f ℓ₀).map ShrFrac.half else f ℓ₀)
      else f ℓ) = g := by
    funext ℓ; rw [hg ℓ]
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp [hf₀]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1; simp [h0, hf₀, hf₁, optQpAdd]
      · simp [h0, h1]
  have h := rb_bag_move (GF := GF) (γt := γt) (L := L) (S := S) (f := f) (ls := ls) hne hLℓ hSℓ
    Bool.true hls hcov (by rw [hf₀]; rfl)
  rw [hF] at h
  exact h

theorem rb_update_foldEnv {Ω Ω' : State} {h : Hole} {w w' : Val}
    (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω') (F : Ident → FracMap) :
    foldEnvFrac Ω'.env F = foldEnvFrac Ω.env F := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id, v_root, v_root', _, hget, _, _, hΩ'⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ'
    have hset := foldEnvFrac_set_of_some F (F id) (w := v_root') hget
    have hF : (fun id' => if id' == id then F id else F id') = F := funext fun id' => by
      by_cases he : id' = id
      · subst he; simp
      · simp [beq_false_of_ne he]
    simp only [hF] at hset
    dsimp only [State.set]
    rw [hset, foldEnvFrac_delete F hget]
  | true =>
    obtain ⟨absId, idx, B, v_r, v_r', _, _, _, _, _, _, hΩ'⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    subst hΩ'; rfl

theorem rb_rewrite_foldEnv {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb)
    (F : Ident → FracMap) : foldEnvFrac Ωb.env F = foldEnvFrac Ωa.env F := by
  induction hrew with
  | refl => rfl
  | stepShr _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]
  | stepRes _ hlook hupd _ ih => rw [rb_update_foldEnv hlook hupd F, ih]

theorem rb_pushAbs_contains {Ω : State} {A : RegionAbs} {P : Val → Bool} :
    ((∃ id v, (Ω.pushAbs A) id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ (Ω.pushAbs A).abs, B.vals.any P = Bool.true)) ↔
    (((∃ id v, Ω id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω.abs, B.vals.any P = Bool.true)) ∨
      A.vals.any P = Bool.true) := by
  constructor
  · rintro (⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩)
    · exact .inl (.inl ⟨id, v, hg, hp⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inl (.inr ⟨B, hB, hp⟩)
      · exact .inr hp
  · rintro ((⟨id, v, hg, hp⟩ | ⟨B, hB, hp⟩) | hp)
    · exact .inl ⟨id, v, hg, hp⟩
    · exact .inr ⟨B, by simp [State.pushAbs, hB], hp⟩
    · exact .inr ⟨A, by simp [State.pushAbs], hp⟩

theorem rb_core_fold {Ω₂ : State} {A : RegionAbs} {FE' : Ident → FracMap}
    {FO' FO'' : AbsId → FracMap} {pool₃ fNew : FracMap}
    (hFO : ∀ B ∈ Ω₂.abs, FO'' B.absId = FO' B.absId) (hA : FO'' A.absId = fNew) (ℓ : Loan) :
    FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs A).env FE') (foldAbsFrac (Ω₂.pushAbs A).abs FO'')) ℓ =
      optQpAdd (pool₃ ℓ) (optQpAdd (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ) (fNew ℓ)) := by
  simp only [State.pushAbs, foldAbsFrac_append, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty, hA,
    foldAbsFrac_congr hFO, FracMap.add_apply, optQpAdd_assoc]

theorem rb_containsLoan_of_cbr {v : Val} {ℓ : Loan} (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, ih₀ h]
    · simp [Val.containsLoan, ih₁ h]

theorem rb_evalHoleITree_congr_setSym {E : LeanDev.ITree.Effect} {h : Hole}
    {f : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
    (he : evalHoleITree h = some f) (ρ : SemEnv E) (σ : SymId) (dv : DataVal) :
    f (ρ.setVar (.sym σ) dv) = f ρ := by
  induction h generalizing f with
  | id x =>
    simp only [evalHoleITree, Option.some.injEq] at he; subst he
    simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, identKey_ne_sym]
  | abs _ _ => cases he
  | step h' δ ih =>
    cases δ <;> simp only [evalHoleITree, Option.map_eq_some_iff] at he
    · obtain ⟨f', hf', rfl⟩ := he; dsimp only; rw [ih hf']
    · obtain ⟨f', hf', rfl⟩ := he; dsimp only; rw [ih hf']
    · obtain ⟨f', hf', rfl⟩ := he; dsimp only; rw [ih hf']
    · obtain ⟨f', hf', rfl⟩ := he; dsimp only; rw [ih hf']
    · exact ih he
    · exact ih he

theorem rb_translateValITree_congr_setSym {E : LeanDev.ITree.Effect} {Ω : State} {u : Val}
    {f : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
    (htr : TranslateValITree Ω u f) {σ : SymId} (hfresh : Ω.FreshSym σ)
    (hsym : ∀ σ', u.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ')
    (ρ : SemEnv E) (dv : DataVal) :
    f (ρ.setVar (.sym σ) dv) = f ρ := by
  induction htr with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ' _ | symB σ' _ =>
    have hne : σ' ≠ σ := fun h => by subst h; exact hsym σ' (by simp [Val.containsSym]) hfresh
    simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
  | pair _ _ ih₀ ih₁ =>
    dsimp only
    rw [ih₀ (fun s h => hsym s (by simp [Val.containsSym, h])),
      ih₁ (fun s h => hsym s (by simp [Val.containsSym, h]))]
  | left _ _ ih | right _ _ ih =>
    dsimp only; rw [ih (fun s h => hsym s (by simpa [Val.containsSym] using h))]
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (fun s h => hsym s (by simpa [Val.containsSym] using h))
  | borrowShr _ hf _ ih | borrowRes _ hf _ ih =>
    exact ih (fun s h hfs => hfs (EnvStateITree.containsSym_of_findSharedLoanVal? hf h))

theorem rb_containsSym_of_stripLoans {w : Val} {σ : SymId} {τ : Ty}
    (h : w.stripLoans = .sym σ τ ∨ ∃ ℓ, w.stripLoans = .borrowMut ℓ (.sym σ τ)) :
    w.containsSym σ = Bool.true := by
  induction w with
  | sym σ' _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.sym.injEq] at hs; simp [Val.containsSym, hs.1]
    · simp [Val.stripLoans] at hs
  | borrowMut _ u _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; simp [Val.containsSym, hs.2]
  | loanShr _ u ih => simpa [Val.containsSym] using ih (by simpa [Val.stripLoans] using h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | symB _ _ | ignored _ =>
    rcases h with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem rb_containsSym_of_stripLoans_symB {w : Val} {σ : SymId} {τ : Ty}
    (h : w.stripLoans = .symB σ τ ∨ ∃ ℓ, w.stripLoans = .borrowMut ℓ (.symB σ τ)) :
    w.containsSym σ = Bool.true := by
  induction w with
  | symB σ' _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.symB.injEq] at hs; simp [Val.containsSym, hs.1]
    · simp [Val.stripLoans] at hs
  | borrowMut _ u _ =>
    rcases h with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; simp [Val.containsSym, hs.2]
  | loanShr _ u ih => simpa [Val.containsSym] using ih (by simpa [Val.stripLoans] using h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
    rcases h with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem rb_holeOrVal_congr_setSym {E : LeanDev.ITree.Effect} {Ω : State} {h : Hole} {w v : Val}
    {f : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
    (hlook : Ω.lookup h = some w) (htr : HoleOrValITree Ω h v f) {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hsym : ∀ σ', v.containsSym σ' = Bool.true → ¬ Ω.FreshSym σ')
    (ρ : SemEnv E) (dv : DataVal) :
    f (ρ.setVar (.sym σ) dv) = f ρ := by
  cases htr with
  | noneHole _ htr_v => exact rb_translateValITree_congr_setSym htr_v hfresh hsym ρ dv
  | someHole hsome =>
    dsimp [holeToITreeState] at hsome; rw [hlook, Option.map_some] at hsome
    generalize hst : w.stripLoans = u at hsome
    cases u with
    | sym σ' τ' =>
      injection hsome with he; subst he
      have hne : σ' ≠ σ := fun hc => by
        subst hc; exact hfresh (EnvStateITree.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans (.inl hst)))
      simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
    | symB σ' τ' =>
      injection hsome with he; subst he
      have hne : σ' ≠ σ := fun hc => by
        subst hc; exact hfresh (EnvStateITree.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans_symB (.inl hst)))
      simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
    | borrowMut ℓ' z =>
      cases z with
      | sym σ' τ' =>
        injection hsome with he; subst he
        have hne : σ' ≠ σ := fun hc => by
          subst hc
          exact hfresh (EnvStateITree.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans (.inr ⟨ℓ', hst⟩)))
        simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
      | symB σ' τ' =>
        injection hsome with he; subst he
        have hne : σ' ≠ σ := fun hc => by
          subst hc
          exact hfresh (EnvStateITree.containsSym_of_lookup hlook (rb_containsSym_of_stripLoans_symB (.inr ⟨ℓ', hst⟩)))
        simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
      | _ => exact rb_evalHoleITree_congr_setSym hsome ρ σ dv
    | bot _ | loanMut _ _ => cases hsome
    | _ => exact rb_evalHoleITree_congr_setSym hsome ρ σ dv

theorem rb_srv_valLiveAgree_fresh {Ω : State} {ρ : DataEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {hv : DataVal}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hev : EvalValData Ω ρ v (some hv)) :
    ValLiveAgreeData v_f hv hv := by
  induction hpart generalizing hv with
  | lit l => cases hev; exact .lit l _
  | rawPtr bi off τ => cases hev; exact .rawPtr bi off τ _
  | borrowShr ℓ τ => exact .borrowShr ℓ τ hv
  | sym _ _ _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? with
    | none => simp [pairDataOpt] at hout
    | some a =>
      cases b? with
      | none => simp [pairDataOpt] at hout
      | some b => simp only [pairDataOpt_some_some, Option.some.injEq] at hout; subst hout; exact .pair (ih₀ g₀) (ih₁ g₁)
  | left τ _ ih =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @left _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .left τ (ih g₀)
  | right τ _ ih =>
    generalize hout : (some hv : Option DataVal) = out at hev
    cases hev with | @right _ _ a? g₀ =>
    cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
    subst hout; exact .right τ (ih g₀)
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ g₀ => exact ih g₀
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ g₀ => exact .loanShr _ (ih g₀)

/-! #### Reborrow of a shared loan (core): node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` -/

theorem rbl_val_cls_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      all_goals simp [Val.containsLoanShr, ih hvl]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; exact hc
    · rw [Val.lookup_prepend] at hvl
      cases δ₀ <;> simp only [Val.lookup] at hvl <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hvl]
      · simp [Val.containsLoanShr, ih₁ hvl]


theorem rb_findSharedLoan?_none {w : Val} {ℓ : Loan} (h : w.containsLoanShr ℓ = Bool.false) :
    w.findSharedLoan? ℓ = none := by
  cases hf : w.findSharedLoan? ℓ with
  | none => rfl
  | some _ => rw [val_containsLoanShr_of_findSharedLoan? hf] at h; cases h

theorem rb_atMostOne_of_pushAbs {cnt : Val → Nat} {Ω : State} {A : RegionAbs}
    (h : AtMostOneOf cnt (Ω.pushAbs A)) : AtMostOneOf cnt Ω := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hle : absSumCnt cnt Ω.abs ≤ absSumCnt cnt (Ω.pushAbs A).abs := by
    simp only [State.pushAbs, absSumCnt_append]; omega
  exact ⟨fun id w hg => h1 id w hg, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => h2 id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos,
    Nat.le_trans hle h3, fun ⟨he, ha⟩ => h4 ⟨he, Nat.le_trans ha hle⟩⟩

theorem rb_cls_of_find {Ω : State} {ℓ : Loan} {w : Val} (hf : Ω.findSharedLoanVal? ℓ = some w) :
    Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := List.exists_of_findSome?_eq_some h₁
    have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem
    exact .inl ⟨id, z, hget, val_containsLoanShr_of_findSharedLoan? hfz⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨z, hmemz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨z, hmemz, val_containsLoanShr_of_findSharedLoan? hfz⟩⟩

theorem rb_foldAbs_of_ids {F : AbsId → FracMap} : ∀ {abs₁ abs₂ : List RegionAbs},
    abs₁.map RegionAbs.absId = abs₂.map RegionAbs.absId → foldAbsFrac abs₁ F = foldAbsFrac abs₂ F
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | A :: as₁, B :: as₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [foldAbsFrac_cons, foldAbsFrac_cons, h.1, rb_foldAbs_of_ids h.2]

-- @@REGION sr-reborrow END

theorem frame_ent_to_wp {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext) :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ := by
  iintro Hfr Hwp; icases hstep $$ Hfr with ⟨%hwf', Hfr'⟩
  imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hfr' Hwp

theorem frame_fupd_to_wp {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ={E}=∗
      ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext) :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ := by
  iintro Hfr Hwp; imod hstep $$ Hfr with ⟨%hwf', Hfr'⟩
  imodintro; iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hfr' Hwp

theorem frame_LUpd_to_wp {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hstep : OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      LLBC.Iris.LUpd γt E iprop(⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext)) :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E
        iprop(∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ') Φ) := by
  unfold LLBC.Iris.LUpd
  iintro Hfr Hwp Hth
  ihave Hstep := hstep $$ Hfr
  ihave Hstep' : (LLBC.Iris.LLBCThread γt -∗ |={E}=>
      LLBC.Iris.LLBCThread γt ∗ ⌜ReorgWF Ω_r ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ S_sym_ext) $$ [Hstep]
  · unfold LLBC.Iris.LUpd; iexact Hstep
  imod Hstep' $$ Hth with ⟨Hth', %hwf', Hfr'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hfr' Hwp
