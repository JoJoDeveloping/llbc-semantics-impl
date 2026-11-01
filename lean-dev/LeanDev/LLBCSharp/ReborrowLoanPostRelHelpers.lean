import LeanDev.LLBCSharp.ReborrowPostRelHelpers
import LeanDev.LLBCSharp.ReborrowLoanInsideHelpers

namespace LeanDev.LLBCSharp

/-!
# Post-State `ValStateRel` Helpers for `StateRel.reborrowSharedLoan`

Provides the 5 symmetric post-state `ValStateRel` theorems for `reborrowSharedLoan`:
- `reborrowSharedLoan_post_rel_fresh_wrap`
- `reborrowSharedLoan_post_rel_fresh_split`
- `reborrowSharedLoan_post_rel_keep_wrap`
- `reborrowSharedLoan_post_rel_keep_sym_wrap`
- `reborrowSharedLoan_post_rel_keep_split`
-/

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` (so `h_r = (h_loan.step .loanShr).append vh_f`) and `v` is directly wrapped at `vh_l`. -/
theorem reborrowSharedLoan_post_rel_fresh_wrap
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_f v'_l u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal Ω_l v'_l v_keep v'_f splits) :
    ∃ Ω'_l u_r Ω'_r,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) :=
  reborrowSL_post_rel_fresh_wrap
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_f hupd_f hlook_l hupd_l hpart'

/-- Split-Kept branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedLoan_post_rel_fresh_split
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v_keep v_fresh v'_f u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal Ω_l v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    ∃ u_r Ω'_r,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
        (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) :=
  reborrowSL_post_rel_fresh_split
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_f hupd_f hlook_l hsplit_eq hpart'

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v` is directly wrapped at `vh_l` into `v'_l`. -/
theorem reborrowSharedLoan_post_rel_keep_wrap
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_k v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal Ω_l v'_l v'_k v_fresh splits) :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) :=
  reborrowSL_post_rel_keep_wrap
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hupd_l hpart'

/-- Sym-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    inside a `.sym σ τ`-coarsened subvalue of `v_fresh`. -/
theorem reborrowSharedLoan_post_rel_keep_sym_wrap
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_k v'_l v_f_mid w_l w_sym : Val} {vh_l vh_f_sym : ValHole}
    {σ : SymId} {τ : Ty}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart_mid : SharedReborrowVal Ω_l v'_l v'_k v_f_mid splits)
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true)
    (hfreshSym : Ω_l.FreshSym σ)
    (hsize : w_sym.sizeof = τ.sizeof)
    (hty : w_sym.ty = τ)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false) :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) :=
  reborrowSL_post_rel_keep_sym_wrap
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hupd_l hpart_mid hlook_sym hupd_sym
    hplain hfreshSym hsize hty hnot_sym_mid

/-- Split-Fresh branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedLoan_post_rel_keep_split
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v_keep v_fresh v'_k w_l : Val} {vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal Ω_l v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
    ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) :=
  reborrowSL_post_rel_keep_split
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hsplit_eq hpart'

end LeanDev.LLBCSharp
