import LeanDev.LLBCSharp.IrisWP.FnSoundProj

/-!
# Stage 1a Return Extraction & FinalSym Projector Helpers (`FnSoundFinalProj`)

Companion helper module for `FnSound.lean`:
1. `RetMutLeaf`, `RetShrLeaf`, `RetSymBLeaf`, `retShrFold`, and `RetProjBundle` for Stage 1a
   function-exit projection (`FinalSym`).
2. `retProjOutput_extract`: decomposes `OwnValLoanFrac ... ∗ symRawShrBagOf γt S_sym (valAllSymBs v_out)`
   at `FinalSym` into `RetProjBundle`, `rawShrTokBag γt (shrRets.map ...)`, plus
   `concreteProjMut ⊢ absProjMutInputs` and `rawShrTokBag ∗ concreteProjShr ⊢ absProjShrInputs`.
3. `symRawShrBagOf_split_var` and small projector list helpers used at `FinalSym` exit.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure & Bag Utilities -/

theorem shrTokAt_perm (r : RegionVar)
    {xs ys : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hp : xs.Perm ys) :
    (shrTokAt r xs).Perm (shrTokAt r ys) :=
  List.Perm.map _ (List.Perm.filter _ hp)

theorem symRawShrBagOf_split_var {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {Ω : State} {x : Var} {v : Val}
    (hg : Ω (.var x) = some v) :
    symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω) ⊢
      symRawShrBagOf γt S_sym (valAllSymBs v) := by
  have hg' : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env (.var x) = some v := hg
  have hp : (stateEnvSymBs Ω.env).Perm
      (valAllSymBs v ++ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x))) :=
    stateEnvSymBs_delete hg'
  dsimp only [stateValSymBs]
  iintro Hsb
  icases (symRawShrBagOf_append _ _).mp $$ Hsb with ⟨Henv, _⟩
  icases ((symRawShrBagOf_perm hp).trans (symRawShrBagOf_append _ _)).mp $$ Henv with ⟨Hv, _⟩
  iexact Hv

theorem absProjMutInputs_emp_of_noProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, (AbsProj.projLoansSlotData? p).isSome = Bool.false) →
      (emp : IProp GF) ⊢ absProjMutInputs γt S_sym ps []
  | [], _ => .rfl
  | p :: ps, h => by
    have hp0 := h p List.mem_cons_self
    have ih := absProjMutInputs_emp_of_noProjLoans (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | projLoans σ τ R =>
      dsimp only [AbsProj.projLoansSlotData?] at hp0
      cases hgb : giveBackDataTy? R τ
      · dsimp only [absProjMutInputs]; rw [hgb]; exact ih
      · rw [hgb] at hp0; cases hp0
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih

theorem absProjShrInputs_emp_of_noProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps → False) →
      (emp : IProp GF) ⊢ absProjShrInputs γt S_sym ps
  | [], _ => .rfl
  | p :: ps, h => by
    have ih := absProjShrInputs_emp_of_noProjLoans (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps := ps) fun σ τ R hm => h σ τ R (List.mem_cons_of_mem _ hm)
    cases p with
    | projLoans σ τ R => exact False.elim (h σ τ R List.mem_cons_self)
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih

theorem absProjMutOutputs_emp_of_noProjBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, (AbsProj.projBorrowsSlotData? p).isSome = Bool.false) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] ⊢ emp
  | [], _ => .rfl
  | p :: ps, h => by
    have hp0 := h p List.mem_cons_self
    have ih := absProjMutOutputs_emp_of_noProjBorrows (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | projBorrows σ τ R =>
      dsimp only [AbsProj.projBorrowsSlotData?] at hp0
      cases hgb : giveBackDataTy? R τ
      · dsimp only [absProjMutOutputs]; rw [hgb]; exact ih
      · rw [hgb] at hp0; cases hp0
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih

private theorem shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.false →
      ShrPlainValTy τ v_llbc hv → OwnPlainValTy τ v_llbc hv := by
  intro τ v_llbc hv hunf hnb hsp
  induction hsp with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hunf.1 hnb.1) (ih₁ hunf.2 hnb.2)
  | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ | left _ _ | right _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem symTyMatchesShr_of_canUnfoldShared :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      τ.canUnfoldShared = Bool.true →
      TyMatchesLLBC τ v_llbc hv →
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) →
      SymTyMatchesShr τ v_llbc hv := by
  intro τ v_llbc hv xs hunf hm htok
  induction hm generalizing xs with
  | @plain τ' v_llbc' hv' hnb hown =>
    exact SymTyMatchesShr.of_shrPlainValTy (hown.to_shrPlainValTy_of_canUnfoldShared hunf)
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    dsimp only [llbcShrLeaves] at htok
    obtain ⟨xs₀, xs₁, _, htok₀, htok₁⟩ := htok.split_append
    exact .pair (ih₀ hunf.1 htok₀) (ih₁ hunf.2 htok₁)
  | @shr ρ₀ τ_in ℓ_pl hv' hnb =>
    dsimp only [llbcShrLeaves] at htok
    cases xs with
    | nil => simp at htok
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
      rw [ShrTokMatch_cons_cons] at htok
      rcases htok with ⟨_, rfl, hp, _, _⟩
      have hnr := Ty.hasRef_eq_false_of_hasBorrows_false hnb
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hp
      exact .ref hp.valHasType
  | left _ _ | right _ _ => simp [Ty.canUnfoldShared] at hunf
  | @shrProj _ _ _ _ _ _ hdt => exact .ref hdt
  | «mut» _ _ | mutProj _ _ _ | adt _ _ _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem projOutput_canUnfoldShared_ret_facts {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) (hunf : τ.canUnfoldShared = Bool.true) :
    v.activeBorrowsMutData = [] ∧ activeLoanMutTys v = [] := by
  induction h with
  | @symbolic τ₀ σ₀ _ =>
    cases htb : τ₀.hasBorrows <;>
      simp [Val.activeBorrowsMutData, activeLoanMutTys]
  | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ _ =>
    simp [Val.activeBorrowsMutData, activeLoanMutTys]
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    exact ⟨by simp [Val.activeBorrowsMutData, (ih₀ hunf.1).1, (ih₁ hunf.2).1],
      by simp [activeLoanMutTys, (ih₀ hunf.1).2, (ih₁ hunf.2).2]⟩
  | «mut» _ _ _ => simp [Ty.canUnfoldShared] at hunf
  | symProj _ _ _ hhead _ =>
    rw [Ty.canUnfoldShared_false_of_isSymProjHead hhead] at hunf; cases hunf

/-! ## Section 2: Return Leaves, `RetProjBundle`, and `retProjOutput_extract` -/

/-- Return mutable-borrow leaf extracted from `ProjOutput` + `OwnValLoanFrac` at `FinalSym`. -/
structure RetMutLeaf where
  ρ : RegionVar
  ℓ_ret : Loan
  ℓ_pl : LLBC.Loan
  τ : Ty

/-- Return shared-borrow leaf extracted from `ProjOutput` + `OwnValLoanFrac` at `FinalSym`. -/
structure RetShrLeaf where
  ρ : RegionVar
  ℓ_ret : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : DataVal
  σ : SymId
  τ : Ty
  v_in : Val := Val.mkSym σ τ
  isInRet : Bool := Bool.true
  isUnfolded : Bool := Bool.false

/-- Return symbolic-projector leaf extracted from `ProjOutput` + `OwnValLoanFrac` + `symRawShrBagOf`. -/
structure RetSymBLeaf where
  σ : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  flatMut : τ.flatMut = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrRets (llbcShrLeaves τ lv hv) ∧
        shrOrig = shrRets.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrRets = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ isOwned = Bool.false

def retShrFold (shrs : List RetShrLeaf) : FracMap :=
  shrs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) acc) FracMap.empty

theorem retShrFold_append (xs ys : List RetShrLeaf) :
    retShrFold (xs ++ ys) = FracMap.add (retShrFold xs) (retShrFold ys) := by
  induction xs with
  | nil => simp [retShrFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (retShrFold (xs ++ ys)) = FracMap.add (FracMap.add _ (retShrFold xs)) _
    rw [ih, FracMap.add_assoc]

theorem retShrFold_apply {es : List RetShrLeaf}
    (hnd : (es.map RetShrLeaf.ℓ_ret).Nodup) (ℓ : Loan) :
    retShrFold es ℓ = ((es.find? (fun e => e.ℓ_ret == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : retShrFold (e :: es) ℓ = optQpAdd (FracMap.single e.ℓ_ret e.q.toShrFrac ℓ) (retShrFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_ret == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_ret == e.ℓ_ret) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_ret := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

def retShrEnvFold (shrs : List RetShrLeaf) : FracMap :=
  retShrFold (shrs.filter RetShrLeaf.isInRet)

def retShrPoolFold (shrs : List RetShrLeaf) : FracMap :=
  retShrFold (shrs.filter fun e => !e.isInRet)

theorem retShrEnvFold_append (xs ys : List RetShrLeaf) :
    retShrEnvFold (xs ++ ys) = FracMap.add (retShrEnvFold xs) (retShrEnvFold ys) := by
  simp only [retShrEnvFold, List.filter_append, retShrFold_append]

theorem retShrPoolFold_append (xs ys : List RetShrLeaf) :
    retShrPoolFold (xs ++ ys) = FracMap.add (retShrPoolFold xs) (retShrPoolFold ys) := by
  simp only [retShrPoolFold, List.filter_append, retShrFold_append]

theorem retShrEnvFold_add_retShrPoolFold (shrs : List RetShrLeaf) :
    FracMap.add (retShrEnvFold shrs) (retShrPoolFold shrs) = retShrFold shrs := by
  induction shrs with
  | nil => exact FracMap.empty_add _
  | cons e es ih =>
    cases h : e.isInRet
    · have h1 : retShrEnvFold (e :: es) = retShrEnvFold es := by
        simp [retShrEnvFold, h]
      have h2 : retShrPoolFold (e :: es) =
          FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrPoolFold es) := by
        simp [retShrPoolFold, retShrFold, h]
      have h3 : retShrFold (e :: es) =
          FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) := rfl
      rw [h1, h2, h3, FracMap.add_comm (FracMap.single _ _), ← FracMap.add_assoc, ih, FracMap.add_comm]
    · have h1 : retShrEnvFold (e :: es) =
          FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrEnvFold es) := by
        simp [retShrEnvFold, retShrFold, h]
      have h2 : retShrPoolFold (e :: es) = retShrPoolFold es := by
        simp [retShrPoolFold, h]
      have h3 : retShrFold (e :: es) =
          FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) := rfl
      rw [h1, h2, h3, FracMap.add_assoc, ih]

theorem retShrEnvFold_eq_empty_of_all_notInRet {shrs : List RetShrLeaf}
    (h : ∀ e ∈ shrs, e.isInRet = Bool.false) : retShrEnvFold shrs = FracMap.empty := by
  have hf : shrs.filter RetShrLeaf.isInRet = [] :=
    List.filter_eq_nil_iff.mpr fun e he htr => by rw [h e he] at htr; cases htr
  simp [retShrEnvFold, retShrFold, hf]

theorem retShrPoolFold_eq_retShrFold_of_all_notInRet {shrs : List RetShrLeaf}
    (h : ∀ e ∈ shrs, e.isInRet = Bool.false) : retShrPoolFold shrs = retShrFold shrs := by
  have hf : (shrs.filter fun e => !e.isInRet) = shrs :=
    List.filter_eq_self.mpr fun e he => by simp [h e he]
  simp [retShrPoolFold, hf]

structure RetProjBundle (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (τ : Ty)
    (A_out_ret : RegionVar → List Val × List AbsProj) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (f_bor f_loan : FracMap) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (symBs : List RetSymBLeaf) : Prop where
  f_loan_empty : f_loan = FracMap.empty
  f_bor_eq : f_bor = retShrEnvFold shrs
  ty_match : TyMatchesLLBC τ v_ret_llbc hv_ret
  shr_match : ShrTokMatch shrRets (llbcShrLeaves τ v_ret_llbc hv_ret)
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeaf.shrRets)
  shr_LS : ∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)
  symB_S : ∀ b ∈ symBs, S_sym b.σ = some b.real
  v_in_noBorrowMut : ∀ e ∈ shrs, e.v_in.activeBorrowsMutData = []
  mut_out : ∀ r, (A_out_ret r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_ret_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)
  out_mem : ∀ r w, w ∈ (A_out_ret r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_ret m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_out_ret r).2 ↔
    ∃ b ∈ symBs, b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  shrs_nodup : (shrs.map RetShrLeaf.ℓ_ret).Nodup
  projLoans_len : ∀ r, ((A_out_ret r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_ret_llbc).length

private theorem retProjOutput_extract_unfolded {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_in : Val} {A_in : RegionVar → List Val × List AbsProj}
    (hret : ProjOutput Ω₀ τ v_in A_in) (hunf : τ.canUnfoldShared = Bool.true)
    (hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_in r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v u_pl hv_s S_sym)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup) :
    ∀ {f_pool : FracMap} {v_in_llbc : LLBC.Val} {hv_in : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ r ℓ v, .loanShr ℓ v ∈ (A_in r).1 → optFracIsPos (f_pool ℓ)) →
      ValMatchesLLBCShr L S ρ v_in v_in_llbc hv_in S_sym →
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
        ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (shrs : List RetShrLeaf) (f_pool' : FracMap),
          ⌜TyMatchesLLBC τ v_in_llbc hv_in ∧
            ShrTokMatch shrRets (llbcShrLeaves τ v_in_llbc hv_in) ∧
            shrRets.Perm (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ∧
            f_pool = FracMap.add (retShrFold shrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ)) ∧
            (∀ e ∈ shrs, e.isInRet = Bool.false ∧ e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv) ∧
              e.v_in.activeBorrowsMutData = []) ∧
            (∀ r, (A_in r).1.flatMap activeLoanMutTys = []) ∧
            (∀ r w, w ∈ (A_in r).1 ↔ ∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret e.v_in) ∧
            (∀ r, (A_in r).2 = []) ∧
            (shrs.map RetShrLeaf.ℓ_ret).Nodup⌝ ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool' ls_pool := by
  revert hunf
  induction hret with
  | @symbolic τ₀ σ₀ hnb _ =>
    intro hunf f_pool v_in_llbc hv_in hf_cov hf_pos hvm
    obtain ⟨_, hsp, _⟩ := hvm
    have hown := shrPlainValTy_to_ownPlainValTy_of_canUnfoldShared hunf hnb hsp
    iintro Hbag
    iexists [], [], f_pool
    isplitl []
    · ipureintro
      refine ⟨.plain hnb hown, ?_, .nil, (FracMap.empty_add f_pool).symm,
        hf_cov, (fun _ h => h), (by nofun), fun _ => rfl, fun _ _ => by simp, fun _ => rfl, .nil⟩
      rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]; exact .nil
    · isplitl []
      · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      · iexact Hbag
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro hunf f_pool v_in_llbc hv_in hf_cov hf_pos hvm
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rcases hvm with ⟨vl₀, vl₁, hv₀, hv₁, rfl, rfl, hvm₀, hvm₁⟩
    iintro Hbag
    icases (ih₀ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_left _ hm)) hunf.1
      hf_cov (fun r ℓ v hm => hf_pos r ℓ v (List.mem_append_left _ hm)) hvm₀) $$ Hbag with
      ⟨%xr₀, %sh₀, %f_pool₁,
        ⟨%htm₀, %hsm₀, %hpm₀, %hf₀, %hcov₁, %hpos₁, %hsh₀, %hm₀, %hom₀, %hp₀, %hnd₀⟩,
        Hraw₀, Hbag₁⟩
    icases (ih₁ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm)) hunf.2
      hcov₁ (fun r ℓ v hm => hpos₁ _ (hf_pos r ℓ v (List.mem_append_right _ hm))) hvm₁) $$ Hbag₁ with
      ⟨%xr₁, %sh₁, %f_pool₂,
        ⟨%htm₁, %hsm₁, %hpm₁, %hf₁, %hcov₂, %hpos₂, %hsh₁, %hm₁, %hom₁, %hp₁, %hnd₁⟩,
        Hraw₁, Hbag₂⟩
    iexists (xr₀ ++ xr₁), (sh₀ ++ sh₁), f_pool₂
    isplitl []
    · ipureintro
      refine ⟨.pair htm₀ htm₁, by simp only [llbcShrLeaves]; exact hsm₀.append hsm₁,
        by rw [List.map_append]; exact List.Perm.append hpm₀ hpm₁,
        by rw [retShrFold_append, FracMap.add_assoc, ← hf₁, ← hf₀],
        hcov₂, fun ℓ hp => hpos₂ ℓ (hpos₁ ℓ hp),
        fun e he => (List.mem_append.mp he).elim (hsh₀ e) (hsh₁ e),
        fun r => by simp [hm₀ r, hm₁ r], ?_, fun r => by simp [hp₀ r, hp₁ r], ?_⟩
      · intro r w; rw [List.mem_append, hom₀ r w, hom₁ r w]
        constructor
        · rintro (⟨e, h, hr, hw⟩ | ⟨e, h, hr, hw⟩)
          · exact ⟨e, List.mem_append_left _ h, hr, hw⟩
          · exact ⟨e, List.mem_append_right _ h, hr, hw⟩
        · rintro ⟨e, he, hr, hw⟩
          exact (List.mem_append.mp he).elim (fun h => .inl ⟨e, h, hr, hw⟩) (fun h => .inr ⟨e, h, hr, hw⟩)
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd₀, hnd₁, fun _ ha _ hb heq => ?_⟩
        obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
        have hlo₀ : AbsMap.containsLoan A₀ a.ℓ_ret :=
          ⟨a.ρ, .inl ⟨.loanShr a.ℓ_ret a.v_in,
            (hom₀ a.ρ _).mpr ⟨a, ha_m, rfl, rfl⟩, by simp [Val.containsLoan]⟩⟩
        have hlo₁ : AbsMap.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, .inl ⟨.loanShr b.ℓ_ret b.v_in,
            (hom₁ b.ρ _).mpr ⟨b, hb_m, rfl, rfl⟩, by simp [Val.containsLoan]⟩⟩
        exact (hdisj.2 a.ℓ_ret (.inr hlo₀)).2 (heq ▸ hlo₁)
    · isplitl [Hraw₀ Hraw₁]
      · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr; iframe Hraw₀ Hraw₁
      · iexact Hbag₂
  | @shared ρ₀ τ₀ σ₀ ℓ_ret _ _ _ _ hnoTopRef =>
    intro hunf f_pool v_in_llbc hv_in hf_cov hf_pos hvm
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb₀ : τ₀.hasBorrows = Bool.false := by
      rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf, hnoTopRef]
    have hnr₀ : τ₀.hasRef = Bool.false := Ty.hasRef_eq_false_of_hasBorrows_false hnb₀
    rcases hvm with ⟨u_s, rfl, hS_vm⟩
    obtain ⟨u_s', hv', hS', hvm_sym⟩ := hshr_val ρ₀ ℓ_ret (Val.mkSym σ₀ τ₀) (by simp)
    rw [hS_vm] at hS'; cases hS'
    simp only [Val.mkSym, hnb₀] at hvm_sym
    obtain ⟨_, hsp, hsz⟩ := hvm_sym
    have hpos_ℓ : optFracIsPos (f_pool ℓ_ret) := hf_pos ρ₀ ℓ_ret (Val.mkSym σ₀ τ₀) (by simp)
    iintro Hbag
    icases (shrTokBag_split_half_pos (GF := GF) γt L S hpos_ℓ hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag'⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS_t, Hshr, #Haddr⟩
    rw [hS_vm] at hS_t; cases hS_t
    let e_out : RetShrLeaf := ⟨ρ₀, ℓ_ret, L ℓ_ret, q.half, u_s, hv_in, σ₀, τ₀, Val.mkSym σ₀ τ₀, Bool.false, Bool.false⟩
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ_ret then some q.half.toShrFrac else f_pool ℓ'
    have hadd_eq : f_pool = FracMap.add (retShrFold [e_out]) f_pool' := by
      have hsf : retShrFold [e_out] = FracMap.single ℓ_ret q.half.toShrFrac := by
        simp [retShrFold, e_out, FracMap.add_empty]
      rw [hsf]; funext ℓ'; dsimp only [FracMap.add, FracMap.single, f_pool']
      by_cases he : ℓ' = ℓ_ret
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases f_pool ℓ' <;> rfl
    have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_pool'] at hs
      by_cases he : ℓ' = ℓ_ret
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        rw [hne] at hs; exact hf_cov ℓ' hs
    have hpos' : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := fun ℓ' hp => by
      dsimp only [f_pool']
      by_cases he : ℓ' = ℓ_ret
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hp
    iexists [(ρ₀, L ℓ_ret, q.half, u_s)], [e_out], f_pool'
    isplitl []
    · ipureintro
      refine ⟨.shr hnb₀,
        ShrTokMatch.cons_noNested (l := (ρ₀, L ℓ_ret, τ₀, hv_in)) hnr₀
          ⟨rfl, rfl, (by simp [hnb₀, hsp]), hsz⟩ ShrTokMatch.nil,
        .refl _, hadd_eq, hcov', hpos', ?_, fun r => ?_, fun r w => ?_, fun _ => rfl, by simp⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact ⟨rfl, rfl, hS_vm, by simp [e_out, Val.mkSym, hnb₀, Val.activeBorrowsMutData]⟩
      · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp [e_out]
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, e_out, h_ne]
    · isplitl [Hshr]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
      · iexact Hbag'
  | @sharedUnfold ρ₀ τ₀ ℓ_ret v_sub A_sub hbor hunf_sub _ hinner hdisj ih =>
    intro _ f_pool v_in_llbc hv_in hf_cov hf_pos hvm
    rcases hvm with ⟨u_s, rfl, hS_vm⟩
    obtain ⟨u_s', hv', hS', hvm_sub⟩ := hshr_val ρ₀ ℓ_ret v_sub (by simp)
    rw [hS_vm] at hS'; cases hS'
    have hpos_ℓ : optFracIsPos (f_pool ℓ_ret) := hf_pos ρ₀ ℓ_ret v_sub (by simp)
    iintro Hbag
    icases (shrTokBag_split_half_pos (GF := GF) γt L S hpos_ℓ hls_nd hf_cov) $$ Hbag with
      ⟨%q, %hfq, Htok, Hbag₁⟩
    irevert Htok; dsimp only [optShrTok]; iintro ⟨%a_pl, %u', %hv', %hS_t, Hshr, #Haddr⟩
    rw [hS_vm] at hS_t; cases hS_t
    let f_pool₁ : FracMap := fun ℓ' => if ℓ' == ℓ_ret then some q.half.toShrFrac else f_pool ℓ'
    have hadd₁ : f_pool = FracMap.add (FracMap.single ℓ_ret q.half.toShrFrac) f_pool₁ := by
      funext ℓ'; dsimp only [FracMap.add, FracMap.single, f_pool₁]
      by_cases he : ℓ' = ℓ_ret
      · subst he; simp only [beq_self_eq_true, ↓reduceIte, hfq, PosFrac.half_toShrFrac]
        exact (optQpAdd_half_self (some q.toShrFrac)).symm
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases f_pool ℓ' <;> rfl
    have hcov₁ : ∀ ℓ', (f_pool₁ ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
      dsimp only [f_pool₁] at hs
      by_cases he : ℓ' = ℓ_ret
      · subst he; exact hf_cov ℓ' (by rw [hfq]; rfl)
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        rw [hne] at hs; exact hf_cov ℓ' hs
    have hpos₁ : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool₁ ℓ') := fun ℓ' hp => by
      dsimp only [f_pool₁]
      by_cases he : ℓ' = ℓ_ret
      · subst he; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
      · have hne : (ℓ' == ℓ_ret) = Bool.false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hp
    icases (ih (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm)) hunf_sub
      hcov₁ (fun r ℓ v hm => hpos₁ _ (hf_pos r ℓ v (List.mem_append_right _ hm))) hvm_sub) $$ Hbag₁ with
      ⟨%xr_sub, %sh_sub, %f_pool₂,
        ⟨%htm_sub, %hsm_sub, %hpm_sub, %hf₂, %hcov₂, %hpos₂, %hsh_sub, %hm_sub, %hom_sub, %hp_sub, %hnd_sub⟩,
        Hraw_sub, Hbag₂⟩
    have hsym_sub : SymTyMatchesShr τ₀ u_s hv_in :=
      symTyMatchesShr_of_canUnfoldShared hunf_sub htm_sub hsm_sub
    have hflat_sub : τ₀.flatMut = Bool.true := Ty.canUnfoldShared_flatMut hunf_sub
    have htr_sub : τ₀.hasTopRef = Bool.true :=
      (Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf_sub).symm.trans hbor
    have hhr_sub : τ₀.hasRef = Bool.true := Ty.hasRef_of_hasTopRef htr_sub
    have hfacts_sub := projOutput_canUnfoldShared_ret_facts hinner hunf_sub
    let e_out : RetShrLeaf := ⟨ρ₀, ℓ_ret, L ℓ_ret, q.half, u_s, hv_in, 0, τ₀, v_sub, Bool.false, Bool.true⟩
    iexists ((ρ₀, L ℓ_ret, q.half, u_s) :: xr_sub), (e_out :: sh_sub), f_pool₂
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat_sub hsym_sub.valHasType, ?_, .cons _ hpm_sub,
        by change f_pool = FracMap.add (FracMap.add (FracMap.single ℓ_ret q.half.toShrFrac) (retShrFold sh_sub)) f_pool₂
           rw [FracMap.add_assoc, ← hf₂, ← hadd₁],
        hcov₂, fun ℓ hp => hpos₂ ℓ (hpos₁ ℓ hp), ?_, fun r => ?_, ?_, fun r => hp_sub r, ?_⟩
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_sub, hflat_sub], htm_sub.sizeof_eq, ?_⟩
        simp only [hhr_sub, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_sub hsm_sub]
        exact ⟨hsm_sub, ShrTokMatch.nil⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he_in
        · exact ⟨rfl, rfl, hS_vm, hfacts_sub.1⟩
        · exact hsh_sub e he_in
      · simp only [List.flatMap_append]
        by_cases hr : r == ρ₀
        · simp [hr, activeLoanMutTys, hfacts_sub.2, hm_sub r]
        · simp [hr, hm_sub r]
      · intro r w; rw [List.mem_append, hom_sub r w]
        constructor
        · rintro (hm | ⟨e, he, hr, hw⟩)
          · by_cases hr : r == ρ₀
            · simp only [hr, ↓reduceIte, List.mem_singleton] at hm
              exact ⟨e_out, .head _, (beq_iff_eq.mp hr).symm, hm⟩
            · simp [hr] at hm
          · exact ⟨e, .tail _ he, hr, hw⟩
        · rintro ⟨e, he, hr, hw⟩
          rcases List.mem_cons.mp he with rfl | he_in
          · exact .inl (by simp [e_out, ← hr, hw])
          · exact .inr ⟨e, he_in, hr, hw⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_sub⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
        have hlo : AbsMap.containsLoan A_sub ℓ_ret :=
          ⟨e.ρ, .inl ⟨.loanShr e.ℓ_ret e.v_in, (hom_sub e.ρ _).mpr ⟨e, he, rfl, rfl⟩,
            by simp [e_out, heq, Val.containsLoan]⟩⟩
        exact hdisj.2 hlo
    · isplitl [Hshr Hraw_sub]
      · dsimp only [List.map, rawShrTokBag, rawShrTok]
        isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
        · iexact Hraw_sub
      · iexact Hbag₂
  | «mut» _ _ _ => intro hunf; simp [Ty.canUnfoldShared] at hunf
  | symProj _ _ _ hhead _ =>
    intro hunf; rw [Ty.canUnfoldShared_false_of_isSymProjHead hhead] at hunf; cases hunf

theorem retProjOutput_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_out : Val} {A_out_ret : RegionVar → List Val × List AbsProj}
    (hret : ProjOutput Ω₀ τ v_out A_out_ret)
    (hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v u_pl hv_s S_sym)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup) :
    ∀ {f_bor f_loan f_pool : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret r).1 → optFracIsPos (f_pool ℓ)) →
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_out v_ret_llbc hv_ret S_sym ∗
        symRawShrBagOf γt S_sym (valAllSymBs v_out) ∗
        shrTokBag γt L S f_pool ls_pool ⊢
        ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (symBs : List RetSymBLeaf)
            (f_pool' : FracMap),
          ⌜RetProjBundle L S S_sym τ A_out_ret v_ret_llbc hv_ret f_bor f_loan shrRets muts shrs symBs ∧
            f_pool = FracMap.add (retShrPoolFold shrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool' ls_pool ∗
          ⌜(∀ r hvs, hvs.length = (llbcMutProjSlotsAt r τ v_ret_llbc).length →
            (concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r τ v_ret_llbc) hvs ⊢
              absProjMutInputs γt S_sym (A_out_ret r).2 hvs)) ∧
           (∀ r,
            (rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeaf.shrRets)) ∗
              concreteProjShr γt r (adtShrSlotsAt r τ v_ret_llbc) ⊢
              absProjShrInputs γt S_sym (A_out_ret r).2))⌝ := by
  induction hret with
  | @symbolic τ σ hnb _ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%_, %hp, %_, %hfb, %hfl⟩, _, Hbag⟩
    iexists [], [], [], [], f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, hfb, .plain hnb hp, ?_, .nil, (by nofun), (by nofun), (by nofun), fun _ => rfl,
          fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
          fun _ _ => by simp, fun _ _ => by simp, .nil, fun r => ?_⟩,
        (FracMap.empty_add f_pool).symm, hf_cov, fun _ h => h⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]; exact .nil
      · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]; rfl
    isplitl []
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl [Hbag]; · iexact Hbag
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @«mut» ρ₀ τ σ ℓ_ret hnb _ _ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%v_in, %hveq, %_, %hp, %_, %hfb, %hfl⟩, _, Hbag⟩
    subst hveq
    iexists [], [⟨ρ₀, ℓ_ret, L ℓ_ret, τ⟩], [], [], f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, hfb, .mut hnb hp,
          (by simp only [llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]; exact ShrTokMatch.nil),
          .nil, (by nofun), (by nofun), (by nofun), fun r => ?_, fun r => ?_,
          fun r w => ?_, fun _ _ => by simp, .nil, fun _ => rfl⟩,
        (FracMap.empty_add f_pool).symm, hf_cov, fun _ h => h⟩
      · by_cases hr : r == ρ₀
        · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
          simp [hr, hr', activeLoanMutTys]
        · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, hr']
      · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, h_ne]
    isplitl []
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl [Hbag]; · iexact Hbag
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @shared ρ₀ τ σ ℓ_ret hflat _ _ hnoRefInRef hnoTopRef =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfb, %hfl⟩, Hshr, #Haddr⟩, _, Hbag⟩
    subst hveq hheq
    obtain ⟨u', hv', hS', hvm⟩ := hshr_val ρ₀ ℓ_ret (Val.mkSym σ τ) (by simp)
    rw [hS] at hS'; cases hS'
    have hnr : τ.hasRef = Bool.false := by
      suffices hgo : ∀ (t : Ty), t.hasTopRef = Bool.false → t.flatMut = Bool.true →
          t.hasRef = Bool.false from hgo τ hnoTopRef hflat
      intro t htop hfl
      induction t with
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
      | ref _ _ => simp [Ty.hasTopRef] at htop
      | refMut _ _ =>
        simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
        simp [Ty.hasRef, Ty.hasRef_eq_false_of_hasBorrows_false hfl]
      | pair τ₀ τ₁ ih₀ ih₁ =>
        simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
        simp only [Ty.flatMut, Bool.and_eq_true] at hfl
        simp [Ty.hasRef, ih₀ htop.1 hfl.1, ih₁ htop.2 hfl.2]
      | sum τ₀ τ₁ ih₀ ih₁ =>
        simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
        simp only [Ty.flatMut, Bool.and_eq_true] at hfl
        simp [Ty.hasRef, ih₀ htop.1 hfl.1, ih₁ htop.2 hfl.2]
    have hcase : ∃ symBs : List RetSymBLeaf,
        TyMatchesLLBC (.ref ρ₀ τ) (.borrowShr (L ℓ_ret)) hv_ret ∧
        ShrTokMatch [(ρ₀, L ℓ_ret, q, u_pl)] (llbcShrLeaves (.ref ρ₀ τ) (.borrowShr (L ℓ_ret)) hv_ret) ∧
        symBs.flatMap RetSymBLeaf.shrRets = [] ∧
        (∀ b ∈ symBs, S_sym b.σ = some b.real) ∧
        (∀ b ∈ symBs, b.isOwned = Bool.false) := by
      by_cases hbor : τ.hasBorrows = Bool.true
      · rw [Val.mkSym, hbor] at hvm
        obtain ⟨shrOrig, _, hS_sym, hsym_shr, hsm_orig, hsz⟩ := hvm
        rw [symShrLeaves_eq_nil_of_hasTopRef_false_of_flatMut hnoTopRef hflat, SymShrTokMatch.nil_iff] at hsm_orig
        subst hsm_orig
        refine ⟨[⟨σ, τ, hv_ret, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
            ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz, rfl⟩⟩],
          .shrProj hbor hflat hsym_shr.valHasType,
          ShrTokMatch.cons_noNested (l := (ρ₀, L ℓ_ret, τ, hv_ret)) hnr
            ⟨rfl, rfl, (by simp [hbor, hsym_shr, hflat]), hsz⟩ ShrTokMatch.nil,
          rfl, ?_, ?_⟩
        · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact hS_sym
        · intro b hb; simp only [List.mem_singleton] at hb; subst hb; rfl
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        rw [Val.mkSym, hbf] at hvm
        obtain ⟨_, hp_shr, hsz⟩ := hvm
        exact ⟨[], .shr hbf,
          ShrTokMatch.cons_noNested (l := (ρ₀, L ℓ_ret, τ, hv_ret)) hnr
            ⟨rfl, rfl, (by simp [hbf, hp_shr]), hsz⟩ ShrTokMatch.nil,
          rfl, (by nofun), (by nofun)⟩
    obtain ⟨symBs, htm_s, hsm_s, hsr_nil, hsb_S, hsb_n_own⟩ := hcase
    iexists [(ρ₀, L ℓ_ret, q, u_pl)], [], [{ ρ := ρ₀, ℓ_ret := ℓ_ret, ℓ_pl := L ℓ_ret, q := q, u_pl := u_pl, hv := hv_ret, σ := σ, τ := τ }], symBs, f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, ?_, htm_s, hsm_s, ?_, ?_, hsb_S, ?_, fun r => ?_, fun _ => rfl, fun r w => ?_,
          fun r p => ⟨by nofun, fun ⟨b, hb, hown, _⟩ => by rw [hsb_n_own b hb] at hown; cases hown⟩,
          by simp, fun _ => rfl⟩,
        by simp [retShrPoolFold, retShrFold], hf_cov, fun _ h => h⟩
      · simp [retShrEnvFold, retShrFold, hfb]
      · rw [hsr_nil, List.append_nil]; exact .refl _
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, hS⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he
        cases htb : τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
      · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, h_ne]
    isplitl [Hshr]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
    isplitl [Hbag]; · iexact Hbag
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @sharedUnfold ρ₀ τ₀ ℓ_ret v_in A_in hbor hunf _ hinner hdisj =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfb, %hfl⟩, Hshr, #Haddr⟩, _, Hbag⟩
    subst hveq hheq
    obtain ⟨u', hv', hS', hvm_in⟩ := hshr_val ρ₀ ℓ_ret v_in (by simp)
    rw [hS] at hS'; cases hS'
    icases (retProjOutput_extract_unfolded (GF := GF) (γt := γt) hinner hunf
      (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm)) hls_nd
      hf_cov (fun r ℓ v hm => hf_pos r ℓ v (List.mem_append_right _ hm)) hvm_in) $$ Hbag with
      ⟨%xr_in, %sh_in, %f_pool',
        ⟨%htm_in, %hsm_in, %hpm_in, %hf_p', %hcov', %hpos', %hsh_in, %hm_in, %hom_in, %hp_in, %hnd_in⟩,
        Hraw_in, Hbag'⟩
    have hsym_in : SymTyMatchesShr τ₀ u_pl hv_ret :=
      symTyMatchesShr_of_canUnfoldShared hunf htm_in hsm_in
    have hflat_in : τ₀.flatMut = Bool.true := Ty.canUnfoldShared_flatMut hunf
    have htr_in : τ₀.hasTopRef = Bool.true :=
      (Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hunf).symm.trans hbor
    have hhr_in : τ₀.hasRef = Bool.true := Ty.hasRef_of_hasTopRef htr_in
    have hfacts_in := projOutput_canUnfoldShared_ret_facts hinner hunf
    let outerLeaf : RetShrLeaf :=
      ⟨ρ₀, ℓ_ret, L ℓ_ret, q, u_pl, hv_ret, 0, τ₀, v_in, Bool.true, Bool.true⟩
    let shrs := outerLeaf :: sh_in
    have hall_notInRet : ∀ e ∈ sh_in, e.isInRet = Bool.false := fun e he => (hsh_in e he).1
    iexists ((ρ₀, L ℓ_ret, q, u_pl) :: xr_in), [], shrs, [], f_pool'
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, ?_, .shrProj hbor hflat_in hsym_in.valHasType, ?_, ?_, ?_, (by nofun), ?_,
          fun r => ?_, fun _ => rfl, fun r w => ?_, fun r p => ?_, ?_, fun r => ?_⟩,
        ?_, hcov', hpos'⟩
      · have he1 : retShrEnvFold shrs = FracMap.add (FracMap.single ℓ_ret q.toShrFrac) (retShrEnvFold sh_in) := by
          simp [retShrEnvFold, retShrFold, shrs, outerLeaf]
        rw [he1, retShrEnvFold_eq_empty_of_all_notInRet hall_notInRet, FracMap.add_empty]; exact hfb
      · dsimp only [llbcShrLeaves]
        rw [ShrTokMatch_cons_cons]
        refine ⟨rfl, rfl, by simp [hbor, hsym_in, hflat_in], htm_in.sizeof_eq, ?_⟩
        simp only [hhr_in, ↓reduceIte]
        rw [ShrTokMatch_splitCallShrFor_eq_some_of_shr hsym_in hsm_in]
        exact ⟨hsm_in, ShrTokMatch.nil⟩
      · rw [List.flatMap_nil, List.append_nil]; exact .cons _ hpm_in
      · intro e he
        rcases List.mem_cons.mp he with rfl | he_in
        · exact ⟨rfl, hS⟩
        · exact ⟨(hsh_in e he_in).2.1, (hsh_in e he_in).2.2.1⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he_in
        · exact hfacts_in.1
        · exact (hsh_in e he_in).2.2.2
      · simp only [List.flatMap_append]
        by_cases hr : r == ρ₀
        · simp [hr, activeLoanMutTys, hfacts_in.2, hm_in r]
        · simp [hr, hm_in r]
      · rw [List.mem_append, hom_in r w]
        constructor
        · rintro (hm | ⟨e, he, hr, hw⟩)
          · by_cases hr : r == ρ₀
            · simp only [hr, ↓reduceIte, List.mem_singleton] at hm
              exact .inl ⟨outerLeaf, .head _, (beq_iff_eq.mp hr).symm, hm⟩
            · simp [hr] at hm
          · exact .inl ⟨e, .tail _ he, hr, hw⟩
        · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, _⟩)
          · rcases List.mem_cons.mp he with rfl | he_in
            · exact .inl (by simp [outerLeaf, ← hr, hw])
            · exact .inr ⟨e, he_in, hr, hw⟩
          · cases hm
      · constructor
        · intro hp; rw [hp_in r] at hp; cases hp
        · rintro ⟨b, hb, _⟩; cases hb
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_in⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
        have hlo : AbsMap.containsLoan A_in ℓ_ret :=
          ⟨e.ρ, .inl ⟨.loanShr e.ℓ_ret e.v_in, (hom_in e.ρ _).mpr ⟨e, he, rfl, rfl⟩,
            by simp [outerLeaf, heq, Val.containsLoan]⟩⟩
        exact hdisj.2 hlo
      · rw [hp_in r]; rfl
      · have hp1 : retShrPoolFold shrs = retShrPoolFold sh_in := by
          simp [retShrPoolFold, shrs, outerLeaf]
        rw [hp1, retShrPoolFold_eq_retShrFold_of_all_notInRet hall_notInRet]; exact hf_p'
    isplitl [Hshr Hraw_in]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
      · iexact Hraw_in
    isplitl [Hbag']; · iexact Hbag'
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen
        cases hvs with
        | nil => rw [hp_in r]; dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · rw [hp_in r]; dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @symProj τ₀ σ hbor hflat _ hhead hnoRefInRef =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%shrOrig, %_, %hS_sym, %hsym_own, %hsm_orig, %hsz, %hfb, %hfl⟩, Hsb, Hbag⟩
    irevert Hsb; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
    obtain ⟨shrRets, hsm_r, hmap_eq⟩ := symShrLeaves_to_shrTokMatch_refl hflat hsym_own hsm_orig
    let b : RetSymBLeaf := ⟨σ, τ₀, hv_ret, .owned v_ret_llbc shrOrig, shrRets, true,
      hnoRefInRef, hflat, hbor, ⟨hsym_own, hsm_orig, hsm_r, hmap_eq.symm, rfl⟩⟩
    have htm_r : TyMatchesLLBC τ₀ v_ret_llbc hv_ret := hsym_own.to_tyMatchesLLBC_of_flatMut hflat
    have hA_eq : ∀ r, (if τ₀.containsRegion r then ([AbsProj.projLoans σ τ₀ [r]] : List AbsProj) else []) =
        (if τ₀.containsRegion r = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else []) := fun _ => rfl
    iexists shrRets, [], [], [b], f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, hfb, htm_r, hsm_r, ?_, (by nofun), ?_, (by nofun),
          fun r => by by_cases hcr : τ₀.containsRegion r <;> simp [hcr],
          fun _ => llbcLoansAt_eq_nil_of_isSymProjHead v_ret_llbc hhead,
          fun r _ => by by_cases hcr : τ₀.containsRegion r <;> simp [hcr],
          fun r p => ?_, .nil, fun r => ?_⟩,
        (FracMap.empty_add f_pool).symm, hf_cov, fun _ h => h⟩
      · simp [b]
      · intro b' hb'; simp only [List.mem_singleton] at hb'; subst hb'; exact hS_sym
      · by_cases hcr : τ₀.containsRegion r = Bool.true
        · simp [hcr, b]
        · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp [hcf, b]
      · by_cases hcr : τ₀.containsRegion r = Bool.true
        · cases τ₀ with
          | adt s =>
            have hsb : s.hasBorrows = Bool.true := hbor
            simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
              List.filterMap_cons, List.filterMap_nil]
            cases giveBackDataTy? [r] (.adt s) <;> rfl
          | sum τ_l τ_r =>
            have hsb : (τ_l.sum τ_r).hasBorrows = Bool.true := hbor
            simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
              List.filterMap_cons, List.filterMap_nil]
            cases giveBackDataTy? [r] (.sum τ_l τ_r) <;> rfl
          | _ => simp [Ty.isSymProjHead] at hhead
        · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.length_nil]
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf]; rfl
    isplitl [Htok]
    · have hmap_fr : shrOrig.map (fun x => (x.1, x.2.1.toShrFrac, x.2.2)) =
          shrRets.map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
        rw [← hmap_eq, List.map_map]; rfl
      rw [← hmap_fr]
      iapply (symRawShrTokBag_iff_rawShrTokBag (GF := GF) (γt := γt) shrOrig).mp $$ Htok
    isplitl [Hbag]; · iexact Hbag
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · by_cases hcr : τ₀.containsRegion r = Bool.true
        · simp only [hcr, ↓reduceIte]
          cases τ₀ with
          | adt s =>
            have hsb : s.hasBorrows = Bool.true := hbor
            simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
            cases hgb : giveBackDataTy? [r] (.adt s) with
            | none =>
              simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
              cases hvs with
              | nil => dsimp only [absProjMutInputs]; rw [hgb]; iintro _; ipureintro; trivial
              | cons _ _ => simp at hlen
            | some _ =>
              simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
              cases hvs with
              | nil => simp at hlen
              | cons dv rest =>
                cases rest with
                | cons _ _ => simp at hlen
                | nil =>
                  dsimp only [concreteProjMut, absProjMutInputs, projMutAtom]
                  rw [hS_sym, hgb]; dsimp only [SymReal.lv]
                  iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                  · ipureintro; trivial
          | sum τ_l τ_r =>
            have hsb : (τ_l.sum τ_r).hasBorrows = Bool.true := hbor
            simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
            cases hgb : giveBackDataTy? [r] (.sum τ_l τ_r) with
            | none =>
              simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
              cases hvs with
              | nil => dsimp only [absProjMutInputs]; rw [hgb]; iintro _; ipureintro; trivial
              | cons _ _ => simp at hlen
            | some _ =>
              simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
              cases hvs with
              | nil => simp at hlen
              | cons dv rest =>
                cases rest with
                | cons _ _ => simp at hlen
                | nil =>
                  dsimp only [concreteProjMut, absProjMutInputs, projMutAtom]
                  rw [hS_sym, hgb]; dsimp only [SymReal.lv]
                  iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                  · ipureintro; trivial
          | _ => simp [Ty.isSymProjHead] at hhead
        · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf] at hlen
          cases hvs with
          | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, b]
        by_cases hcr : τ₀.containsRegion r = Bool.true
        · simp only [hcr, ↓reduceIte, absProjShrInputs, projShrAtom]
          rw [hS_sym]; dsimp only [SymReal.shrOrig, SymReal.lv]
          rw [← hmap_eq]
          iintro ⟨Hraw, Hconc⟩
          isplitl [Hraw Hconc]
          · iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm_r hflat hsm_r).mpr
            iframe Hraw Hconc
          · ipureintro; trivial
        · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, absProjShrInputs]
          iintro _; ipureintro; trivial
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfb, %hfl⟩, Hv₀, Hv₁⟩, Hsb, Hbag⟩
    subst hveq hheq
    icases (symRawShrBagOf_append _ _).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
    icases ih₀ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_left _ hm)) hf_cov
      (fun r ℓ v hm => hf_pos r ℓ v (List.mem_append_left _ hm)) $$ [Hv₀ Hsb₀ Hbag] with
      ⟨%xr₀, %m₀, %sh₀, %sb₀, %f_pool₁, ⟨%hb₀, %hfp₀, %hcov₁, %hpos₁⟩, Hraw₀, Hbag₁, ⟨%hpm₀, %hps₀⟩⟩
    · iframe Hv₀ Hsb₀ Hbag
    icases ih₁ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm)) hcov₁
      (fun r ℓ v hm => hpos₁ _ (hf_pos r ℓ v (List.mem_append_right _ hm))) $$ [Hv₁ Hsb₁ Hbag₁] with
      ⟨%xr₁, %m₁, %sh₁, %sb₁, %f_pool₂, ⟨%hb₁, %hfp₁, %hcov₂, %hpos₂⟩, Hraw₁, Hbag₂, ⟨%hpm₁, %hps₁⟩⟩
    · iframe Hv₁ Hsb₁ Hbag₁
    iexists xr₀ ++ xr₁, m₀ ++ m₁, sh₀ ++ sh₁, sb₀ ++ sb₁, f_pool₂
    isplitl []
    · ipureintro
      refine ⟨⟨by rw [hfl, hb₀.f_loan_empty, hb₁.f_loan_empty, FracMap.empty_add],
          by rw [hfb, hb₀.f_bor_eq, hb₁.f_bor_eq, retShrEnvFold_append],
          .pair hb₀.ty_match hb₁.ty_match,
          by simp only [llbcShrLeaves]; exact hb₀.shr_match.append hb₁.shr_match,
          ?_,
          fun e he => (List.mem_append.mp he).elim (hb₀.shr_LS e) (hb₁.shr_LS e),
          fun b hb => (List.mem_append.mp hb).elim (hb₀.symB_S b) (hb₁.symB_S b),
          fun e he => (List.mem_append.mp he).elim (hb₀.v_in_noBorrowMut e) (hb₁.v_in_noBorrowMut e),
          fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
          fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
          ?_, ?_, ?_, ?_⟩,
        by rw [retShrPoolFold_append, FracMap.add_assoc, ← hfp₁, ← hfp₀],
        hcov₂, fun ℓ hp => hpos₂ ℓ (hpos₁ ℓ hp)⟩
      · refine (List.Perm.append hb₀.shrRets_perm hb₁.shrRets_perm).trans ?_
        rw [List.map_append, List.flatMap_append]
        simp only [List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans
          (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
      · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
        constructor
        · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
          · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
          · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
        · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
          · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
          · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
      · intro r p; rw [List.mem_append, hb₀.out_projs_mem r p, hb₁.out_projs_mem r p]
        constructor
        · rintro (⟨b, h, h1, h2, h3⟩ | ⟨b, h, h1, h2, h3⟩)
          · exact ⟨b, List.mem_append_left _ h, h1, h2, h3⟩
          · exact ⟨b, List.mem_append_right _ h, h1, h2, h3⟩
        · rintro ⟨b, hb, h1, h2, h3⟩
          exact (List.mem_append.mp hb).elim (fun h => .inl ⟨b, h, h1, h2, h3⟩) (fun h => .inr ⟨b, h, h1, h2, h3⟩)
      · rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_nodup, hb₁.shrs_nodup, fun _ ha _ hb heq => ?_⟩
        obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
        have hlo₀ : AbsMap.containsLoan A₀ a.ℓ_ret :=
          ⟨a.ρ, .inl ⟨.loanShr a.ℓ_ret a.v_in,
            (hb₀.out_mem a.ρ _).mpr (.inl ⟨a, ha_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        have hlo₁ : AbsMap.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, .inl ⟨.loanShr b.ℓ_ret b.v_in,
            (hb₁.out_mem b.ρ _).mpr (.inl ⟨b, hb_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        exact (hdisj.2 a.ℓ_ret (.inr hlo₀)).2 (heq ▸ hlo₁)
      · intro r; simp [List.filterMap_append, llbcMutProjSlotsAt, hb₀.projLoans_len r, hb₁.projLoans_len r]
    isplitl [Hraw₀ Hraw₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
    isplitl [Hbag₂]; · iexact Hbag₂
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen ⊢
        exact concreteProjMut_ent_absProjMutInputs_append (hb₀.projLoans_len r) (hpm₀ r) (hpm₁ r) hvs hlen
      · dsimp only [adtShrSlotsAt]
        rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap RetSymBLeaf.shrRets ++ sb₁.flatMap RetSymBLeaf.shrRets) =
          shrTokAt r (sb₀.flatMap RetSymBLeaf.shrRets) ++ shrTokAt r (sb₁.flatMap RetSymBLeaf.shrRets) from by simp [shrTokAt]]
        iintro ⟨Htok_app, Hconc_app⟩
        icases (rawShrTokBag_append _ _).mp $$ Htok_app with ⟨Ht₀, Ht₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hconc_app with ⟨Hc₀, Hc₁⟩
        iapply (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
        isplitl [Ht₀ Hc₀]
        · iapply hps₀ r; iframe Ht₀ Hc₀
        · iapply hps₁ r; iframe Ht₁ Hc₁

end LeanDev.LLBCSharp.IrisWP
