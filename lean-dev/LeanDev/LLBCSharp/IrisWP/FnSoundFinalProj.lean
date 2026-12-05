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

structure RetProjBundle (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (τ : Ty)
    (A_out_ret : RegionVar → List Val × List AbsProj) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (f_bor f_loan : FracMap) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (symBs : List RetSymBLeaf) : Prop where
  f_loan_empty : f_loan = FracMap.empty
  f_bor_eq : f_bor = retShrFold shrs
  ty_match : TyMatchesLLBC τ v_ret_llbc hv_ret
  shr_match : ShrTokMatch shrRets (llbcShrLeaves τ v_ret_llbc hv_ret)
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeaf.shrRets)
  shr_LS : ∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)
  symB_S : ∀ b ∈ symBs, S_sym b.σ = some b.real
  mut_out : ∀ r, (A_out_ret r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_ret_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)
  out_mem : ∀ r w, w ∈ (A_out_ret r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret (Val.mkSym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_ret m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_out_ret r).2 ↔
    ∃ b ∈ symBs, b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  shrs_nodup : (shrs.map RetShrLeaf.ℓ_ret).Nodup
  projLoans_len : ∀ r, ((A_out_ret r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_ret_llbc).length

theorem retProjOutput_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_out : Val} {A_out_ret : RegionVar → List Val × List AbsProj}
    (hret : ProjOutput Ω₀ τ v_out A_out_ret)
    (hshr_val : ∀ r ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ (A_out_ret r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ (Val.mkSym σ τ') u_pl hv_s S_sym) :
    ∀ {f_bor f_loan : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_out v_ret_llbc hv_ret S_sym ∗
        symRawShrBagOf γt S_sym (valAllSymBs v_out) ⊢
        ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (symBs : List RetSymBLeaf),
          ⌜RetProjBundle L S S_sym τ A_out_ret v_ret_llbc hv_ret f_bor f_loan shrRets muts shrs symBs⌝ ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          ⌜(∀ r hvs, hvs.length = (llbcMutProjSlotsAt r τ v_ret_llbc).length →
            (concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r τ v_ret_llbc) hvs ⊢
              absProjMutInputs γt S_sym (A_out_ret r).2 hvs)) ∧
           (∀ r,
            (rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeaf.shrRets)) ∗
              concreteProjShr γt r (adtShrSlotsAt r τ v_ret_llbc) ⊢
              absProjShrInputs γt S_sym (A_out_ret r).2))⌝ := by
  induction hret with
  | @symbolic τ σ hnb _ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%_, %hp, %_, %hfb, %hfl⟩, _⟩
    iexists [], [], [], []
    isplitl []
    · ipureintro
      refine ⟨hfl, hfb, .plain hnb hp, ?_, .nil, (by nofun), (by nofun), fun _ => rfl,
        fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb,
        fun _ _ => by simp, fun _ _ => by simp, .nil, fun r => ?_⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb]; exact .nil
      · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]; rfl
    isplitl []
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @«mut» ρ₀ τ σ ℓ_ret hnb _ _ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%v_in, %hveq, %_, %hp, %_, %hfb, %hfl⟩, _⟩
    subst hveq
    iexists [], [⟨ρ₀, ℓ_ret, L ℓ_ret, τ⟩], [], []
    isplitl []
    · ipureintro
      refine ⟨hfl, hfb, .mut hnb hp,
        (by simp only [llbcShrLeaves, Ty.hasRef_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]; exact ShrTokMatch.nil),
        .nil, (by nofun), (by nofun), fun r => ?_, fun r => ?_,
        fun r w => ?_, fun _ _ => by simp, .nil, fun _ => rfl⟩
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
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @shared ρ₀ τ σ ℓ_ret hflat _ _ hnoRefInRef hnoTopRef =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfb, %hfl⟩, Hshr, #Haddr⟩, _⟩
    subst hveq hheq
    obtain ⟨u', hv', hS', hvm⟩ := hshr_val ρ₀ ℓ_ret σ τ (by simp)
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
    iexists [(ρ₀, L ℓ_ret, q, u_pl)], [], [⟨ρ₀, ℓ_ret, L ℓ_ret, q, u_pl, hv_ret, σ, τ⟩], symBs
    isplitl []
    · ipureintro
      refine ⟨hfl, ?_, htm_s, hsm_s, ?_, ?_, hsb_S, fun r => ?_, fun _ => rfl, fun r w => ?_,
        fun r p => ⟨by nofun, fun ⟨b, hb, hown, _⟩ => by rw [hsb_n_own b hb] at hown; cases hown⟩,
        by simp, fun _ => rfl⟩
      · simp [retShrFold, hfb, FracMap.add_empty]
      · rw [hsr_nil, List.append_nil]; exact .refl _
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, hS⟩
      · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, h_ne]
    isplitl [Hshr]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
    · ipureintro
      refine ⟨fun r hvs hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt] at hlen
        cases hvs with
        | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
        | cons _ _ => simp at hlen
      · dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial
  | @symProj τ₀ σ hbor hflat _ hhead hnoRefInRef =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%shrOrig, %_, %hS_sym, %hsym_own, %hsm_orig, %hsz, %hfb, %hfl⟩, Hsb⟩
    irevert Hsb; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
    obtain ⟨shrRets, hsm_r, hmap_eq⟩ := symShrLeaves_to_shrTokMatch_refl hflat hsym_own hsm_orig
    let b : RetSymBLeaf := ⟨σ, τ₀, hv_ret, .owned v_ret_llbc shrOrig, shrRets, true,
      hnoRefInRef, hflat, hbor, ⟨hsym_own, hsm_orig, hsm_r, hmap_eq.symm, rfl⟩⟩
    have htm_r : TyMatchesLLBC τ₀ v_ret_llbc hv_ret := hsym_own.to_tyMatchesLLBC_of_flatMut hflat
    have hA_eq : ∀ r, (if τ₀.containsRegion r then ([AbsProj.projLoans σ τ₀ [r]] : List AbsProj) else []) =
        (if τ₀.containsRegion r = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else []) := fun _ => rfl
    iexists shrRets, [], [], [b]
    isplitl []
    · ipureintro
      refine ⟨hfl, hfb, htm_r, hsm_r, ?_, (by nofun), ?_,
        fun r => by by_cases hcr : τ₀.containsRegion r <;> simp [hcr],
        fun _ => llbcLoansAt_eq_nil_of_isSymProjHead v_ret_llbc hhead,
        fun r _ => by by_cases hcr : τ₀.containsRegion r <;> simp [hcr],
        fun r p => ?_, .nil, fun r => ?_⟩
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
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfb, %hfl⟩, Hv₀, Hv₁⟩, Hsb⟩
    subst hveq hheq
    icases (symRawShrBagOf_append _ _).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
    icases ih₀ (fun r ℓ σ τ' hm => hshr_val r ℓ σ τ' (List.mem_append_left _ hm)) $$ [Hv₀ Hsb₀] with
      ⟨%xr₀, %m₀, %sh₀, %sb₀, %hb₀, Hraw₀, ⟨%hpm₀, %hps₀⟩⟩
    · iframe Hv₀ Hsb₀
    icases ih₁ (fun r ℓ σ τ' hm => hshr_val r ℓ σ τ' (List.mem_append_right _ hm)) $$ [Hv₁ Hsb₁] with
      ⟨%xr₁, %m₁, %sh₁, %sb₁, %hb₁, Hraw₁, ⟨%hpm₁, %hps₁⟩⟩
    · iframe Hv₁ Hsb₁
    iexists xr₀ ++ xr₁, m₀ ++ m₁, sh₀ ++ sh₁, sb₀ ++ sb₁
    isplitl []
    · ipureintro
      refine ⟨by rw [hfl, hb₀.f_loan_empty, hb₁.f_loan_empty, FracMap.empty_add],
        by rw [hfb, hb₀.f_bor_eq, hb₁.f_bor_eq, retShrFold_append],
        .pair hb₀.ty_match hb₁.ty_match,
        by simp only [llbcShrLeaves]; exact hb₀.shr_match.append hb₁.shr_match,
        ?_,
        fun e he => (List.mem_append.mp he).elim (hb₀.shr_LS e) (hb₁.shr_LS e),
        fun b hb => (List.mem_append.mp hb).elim (hb₀.symB_S b) (hb₁.symB_S b),
        fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
        fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
        ?_, ?_, ?_, ?_⟩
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
          ⟨a.ρ, .inl ⟨.loanShr a.ℓ_ret (Val.mkSym a.σ a.τ),
            (hb₀.out_mem a.ρ _).mpr (.inl ⟨a, ha_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        have hlo₁ : AbsMap.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, .inl ⟨.loanShr b.ℓ_ret (Val.mkSym b.σ b.τ),
            (hb₁.out_mem b.ρ _).mpr (.inl ⟨b, hb_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        exact (hdisj.2 a.ℓ_ret (.inr hlo₀)).2 (heq ▸ hlo₁)
      · intro r; simp [List.filterMap_append, llbcMutProjSlotsAt, hb₀.projLoans_len r, hb₁.projLoans_len r]
    isplitl [Hraw₀ Hraw₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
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
