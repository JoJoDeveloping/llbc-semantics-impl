import LeanDev.LLBCSharp.IrisWP.FnSoundNestedFinal

/-!
# Stage 1b Function-Level Exit Extraction & Top-Level Soundness (`FnSoundNestedTop`)

Completes Stage 1b `FnSoundNested`:
1. `BranchNestedInvPost`, `StmtNestedInvGoal`, `StateRelNestedInvProp`, and
   `StmtNestedInvProp` parameterized over `CtxInv : NestedResCtx GF → State → Prop`.
2. `finalSym_mk_exit_to_funSpecPostNested`: Stage 1a `FinalSym.mk` exit extraction over
   `OwnStateNestedBaseFrameAt`.
3. `finalSym_mkNested_exit_to_funSpecPostNested`: Stage 1b `FinalSym.mkNested` exit
   extraction (`ConcreteAbsInterpPipeG`, `ConcreteAbsInterpMainNestedG`,
   `ConcreteAbsInterpOuterNestedG`) with approved Batch 2 Fixes #17/#18/#19 guards.
4. `fn_body_sound_sym_flat_in_nested_gen`, `fn_body_sound_sym_nested_gen`, and Stage 1a
   compatibility (`funSpecPreNested_eq_funSpecPre`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Invariant-Parameterized Stage 1b Statement & Relation Contracts -/

section ParameterizedContracts

def BranchNestedInvPost {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (CtxInv : NestedResCtx GF → State → Prop)
    (γt : LLBC.ThreadId) (E : CoPset) (bMap : Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (S : List (Outcome × State)) (K : List (ContITree Eff R))
    (Φ_panic : IProp GF) (Ψ : R → IProp GF) (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .panic⌝ ∗ Φ_panic) ∨
    ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length)
      (ρ' : SemEnv Eff) (ctx' : NestedResCtx GF),
      ⌜w = outcomeToRtVal (S[i]'hi).1 ∧ (S[i]'hi).1 ≠ .panic ∧
        NestedReorgBaseWF (S[i]'hi).2 ρ' ∧ CtxInv ctx' (S[i]'hi).2⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (S[i]'hi).2 ρ' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic ((K[i]'hk) ρ') Ψ)

def StmtNestedInvGoal {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (CtxInv : NestedResCtx GF → State → Prop)
    (prog : Prog) (fnEnv : FnEnv Eff)
    (env : PL.Iris.VarEnv) (bMap : Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx) (ctx : NestedResCtx GF)
    (Ω : State) (s : Stmt) (S : List (Outcome × State))
    (K : List (ContITree Eff R)) (e : ContITree Eff R) : IProp GF :=
  iprop(□ ProgFnSpecsNested γt st E prog fnEnv -∗
    ∀ (ρ : SemEnv Eff) (Φ_panic : IProp GF) (Ψ : R → IProp GF),
      ⌜NestedReorgBaseWF Ω ρ ∧ CtxInv ctx Ω⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (e ρ) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s)) st E
        (fun w => BranchNestedInvPost CtxInv γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w))

def StateRelNestedInvProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxInv : NestedResCtx GF → State → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF},
    StateRelITree Ω_l Ω_r k_r k_l → NestedReorgBaseWF Ω_l ρ → CtxInv ctx Ω_l →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF Ω_r ρ' ∧ CtxInv ctx' Ω_r⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ)

def StmtNestedInvProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxInv : NestedResCtx GF → State → Prop) (prog : Prog) : Prop :=
  ∀ {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {R : Type} {fnEnv : FnEnv Eff}
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_sym_ext : SymCtx} {ctx : NestedResCtx GF},
    ↑LLBC.Iris.syncN ⊆ E →
    (∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup) →
    (∀ fn fd, prog.findFun? fn = some fd →
      wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) →
    EnvMatchesBMap bMap env →
    ∀ {Ω : State} {s : Stmt}
      {S : List (Outcome × State)} {K : List (ContITree Eff R)} {e : ContITree Eff R},
      SymEvalStmtITree prog fnEnv Ω s S K e →
      ⊢ StmtNestedInvGoal CtxInv (γt := γt) (st := st) (E := E) (GF := GF)
        prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ctx Ω s S K e

end ParameterizedContracts

/-! ## Section 2: Stage 1a-in-Nested Exit (`finalSym_mk_exit_to_funSpecPostNested`) -/

section Stage1aExitNested

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

private theorem llbcLoansAt_map_eraseTyData_direct_ns {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    (llbcLoansAt r τ v_llbc).map (fun p => eraseTyData p.2) = τ.directMutDataTysAt r := by
  induction htm with
  | @plain τ₀ _ _ hnb _ =>
    rw [llbcLoansAt_eq_nil_of_hasBorrows_false hnb]
    have hd : ∀ t : Ty, t.hasBorrows = Bool.false → t.directMutDataTysAt r = [] := fun t ht => by
      induction t with
      | pair _ _ i0 i1 =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.directMutDataTysAt, i0 ht.1, i1 ht.2]
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
      | sum _ _ | unsafeCell _ | adt _ | bool | int | unit | rawPtr _ => rfl
    simp [hd τ₀ hnb]
  | pair _ _ ih₀ ih₁ =>
    simp only [llbcLoansAt, List.map_append, Ty.directMutDataTysAt]; rw [ih₀, ih₁]
  | @«mut» ρ _ _ _ _ | @mutProj ρ _ _ _ _ _ _ =>
    simp only [llbcLoansAt, Ty.directMutDataTysAt]
    by_cases h : ρ == r <;> simp [h]
  | shr _ | shrProj _ _ _ | left _ _ | right _ _ | adt _ _ _ _ => rfl

private theorem absMutLoanInputs_extract_dataValHasTy_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      absMutLoanInputs (GF := GF) γt L slots hvs ⊢
        absMutLoanInputs γt L slots hvs ∗ ⌜List.Forall₂ DataValHasTy hvs (slots.map fun p => eraseTyData p.2)⌝
  | [], [] => by
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact .nil
  | [], _ :: _ | _ :: _, [] => BI.false_elim
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutLoanInputs, List.map_cons]
    iintro ⟨⟨%v_in, Hpt, %hp⟩, Htl⟩
    icases absMutLoanInputs_extract_dataValHasTy_ns (slots := rest) (hvs := hvs) $$ Htl with ⟨Htl', %hfa⟩
    isplitl [Hpt Htl']
    · isplitl [Hpt]
      · iexists v_in
        isplitl [Hpt]
        · iexact Hpt
        · ipureintro; exact hp
      · iexact Htl'
    · ipureintro; exact .cons hp.valHasType hfa

private theorem exit_shr_in_to_req_ns {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool q_req : FracMap}
    {es : List RetShrLeaf}
    (hLS : ∀ e ∈ es, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hle : ∀ e ∈ es, optQpLe (q_req e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac))) :
    shrTokBag (GF := GF) γt L S f_pool (es.map RetShrLeaf.ℓ_ret) ∗
      rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag γt L S q_req (es.map RetShrLeaf.ℓ_ret) := by
  induction es with
  | nil => dsimp only [List.map, shrTokBag, rawShrTokBag]; iintro ⟨_, _⟩; ipureintro; trivial
  | cons e es ih =>
    dsimp only [List.map, shrTokBag, rawShrTokBag, rawShrTok]
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    iintro ⟨⟨Hp_hd, Hp_tl⟩, ⟨⟨%a_pl, Hshr, Haddr⟩, Hr_tl⟩⟩
    isplitl [Hp_hd Hshr Haddr]
    · iapply optShrTok_of_optQpLe (hle := hle e (.head _))
      iapply (optShrTok_split γt L S e.ℓ_ret (f_pool e.ℓ_ret) (some e.q.toShrFrac)).mpr
      isplitl [Hp_hd]; · iexact Hp_hd
      · dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
        rw [← hLe]; isplitl []; · ipureintro; exact hSe
        · iframe Hshr Haddr
    · iapply (ih (fun x hx => hLS x (.tail _ hx)) (fun x hx => hle x (.tail _ hx)))
      iframe Hp_tl Hr_tl

private theorem exit_shr_out_to_raw_ns {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool f_out : FracMap}
    {es : List InitShrLeaf}
    (hLS : ∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hsum : ∀ e ∈ es, optQpAdd (f_pool e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    shrTokBag (GF := GF) γt L S f_pool (es.map InitShrLeaf.ℓ_ext) ∗
      shrTokBag γt L S f_out (es.map InitShrLeaf.ℓ_ext) ⊢
      rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  induction es with
  | nil => dsimp only [List.map, shrTokBag, rawShrTokBag]; iintro ⟨_, _⟩; ipureintro; trivial
  | cons e es ih =>
    dsimp only [List.map, shrTokBag, rawShrTokBag, rawShrTok]
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    iintro ⟨⟨Hp_hd, Hp_tl⟩, ⟨Ho_hd, Ho_tl⟩⟩
    ihave Hcomb : optShrTok γt L S e.ℓ_ext (some e.q.toShrFrac) $$ [Hp_hd Ho_hd]
    · rw [← hsum e (.head _)]
      iapply (optShrTok_split γt L S e.ℓ_ext (f_pool e.ℓ_ext) (f_out e.ℓ_ext)).mpr
      iframe Hp_hd Ho_hd
    dsimp only [optShrTok]
    icases Hcomb with ⟨%a_pl, %u_pl, %hv_s, %hS_eq, Hshr, Haddr⟩
    rw [hSe] at hS_eq; cases hS_eq
    isplitl [Hshr Haddr]
    · rw [hLe]; iexists a_pl; iframe Hshr Haddr
    · iapply (ih (fun x hx => hLS x (.tail _ hx)) (fun x hx => hsum x (.tail _ hx)))
      iframe Hp_tl Ho_tl

private theorem absMutLoanInputs_id_map_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (xs : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt id (xs.map fun p => (L p.1, p.2)) hvs ⊢
      absMutLoanInputs γt L xs hvs := by
  induction xs generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons p xs ih => cases hvs with | nil => exact .rfl | cons hv hvs => exact BI.sep_mono .rfl (ih hvs)

private theorem absMutBorrowOutputs_map_id_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ℓ_pl : Loan → LLBC.Loan} :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ xs, L p.1 = ℓ_pl p.1) →
      absMutBorrowOutputs (GF := GF) γt L xs hvs ⊢
        absMutBorrowOutputs γt id (xs.map fun p => (ℓ_pl p.1, p.2)) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [List.map_cons, absMutBorrowOutputs]
    rw [h (ℓ, τ) (.head _)]
    exact BI.sep_mono .rfl (absMutBorrowOutputs_map_id_ns fun p hp => h p (.tail _ hp))

theorem shrTokAt_map_eq_ns {α : Type} (r : RegionVar) (ρ_of : α → RegionVar)
    (tok_of : α → LLBC.Loan × PosFrac × LLBC.Val) (xs : List α) :
    shrTokAt r (xs.map fun x => (ρ_of x, tok_of x)) =
      (xs.filter (fun x => ρ_of x == r)).map (fun x =>
        let t := tok_of x; (t.1, t.2.1.toShrFrac, t.2.2)) := by
  unfold shrTokAt
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases ρ_of x == r <;> simp [ih]

private theorem concreteAbsMutOutputs_eq_absMutBorrowOutputs_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      concreteAbsMutOutputs (GF := GF) γt slots hvs = absMutBorrowOutputs γt id slots hvs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [concreteAbsMutOutputs, absMutBorrowOutputs]
    exact congrArg _ (concreteAbsMutOutputs_eq_absMutBorrowOutputs_ns (slots := rest) (hvs := hvs))

private theorem concreteAbsInterpProjG_to_concreteAbsInterpG_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar}
    {loansIn borrowsOut : List (LLBC.Loan × Ty)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpProjG (GF := GF) γt E r loansIn [] []
      borrowsOut [] [] shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpG γt E loansIn borrowsOut shrIn shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpProjG, ConcreteAbsInterpG]
  iintro H
  isplit
  · iintro %hp Hshr
    icases BI.and_elim_l $$ H with Hl
    have HshrE : ⊢@{IProp GF} concreteProjShr (GF := GF) γt r [] := by
      dsimp only [concreteProjShr]; ipureintro; trivial
    ihave HshrE := HshrE
    imod Hl $$ %hp [Hshr HshrE] with ⟨Hshr', _⟩
    · iframe Hshr HshrE
    · imodintro; iexact Hshr'
  · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp Hmut Hshr
    icases BI.and_elim_r $$ H with Hr
    have hlen' : loanHVs.length = loansIn.length + ([] : List (Ty × LLBC.Val)).length := by simpa using hlen
    have hdrop : loanHVs.drop loansIn.length = [] := List.drop_eq_nil_of_le (by omega)
    have htake : loanHVs.take loansIn.length = loanHVs := List.take_of_length_le (by omega)
    have Hpm : ⊢@{IProp GF} concreteProjMut (GF := GF) γt r [] (loanHVs.drop loansIn.length) := by
      rw [hdrop]; dsimp only [concreteProjMut]; ipureintro; trivial
    have Hps : ⊢@{IProp GF} concreteProjShr (GF := GF) γt r [] := by
      dsimp only [concreteProjShr]; ipureintro; trivial
    ihave Hpm := Hpm
    ihave Hps := Hps
    ihave Hmut' : absMutLoanInputs (GF := GF) γt id loansIn (loanHVs.take loansIn.length) $$ [Hmut]
    · rw [htake]; iexact Hmut
    imod Hr $$ %loanHVs %Φ_panic %Ψ %hlen' Hwp [Hmut' Hpm Hshr Hps] with ⟨%retHVs, %hrlen, HΨ, Hbm, _, Hshr', _⟩
    · isplitl [Hmut']; · iexact Hmut'
      isplitl [Hpm]; · iexact Hpm
      isplitl [Hshr]; · iexact Hshr
      · iexact Hps
    imodintro; iexists retHVs
    have htake_r : retHVs.take borrowsOut.length = retHVs :=
      List.take_of_length_le (by simp at hrlen; omega)
    isplitl []; · ipureintro; simpa using hrlen
    iframe HΨ Hshr'
    irevert Hbm; rw [htake_r, concreteAbsMutOutputs_eq_absMutBorrowOutputs_ns]; iintro Hbm; iexact Hbm

theorem shrTokBag_congr_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f g : FracMap} :
    ∀ {ls : List Loan}, (∀ ℓ ∈ ls, f ℓ = g ℓ) →
      shrTokBag (GF := GF) γt L S f ls = shrTokBag γt L S g ls
  | [], _ => rfl
  | ℓ :: ls, h => by
    dsimp only [shrTokBag]
    rw [h ℓ (.head _), shrTokBag_congr_ns fun x hx => h x (.tail _ hx)]

private theorem rawShrTokBag_to_shrTokBag_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {shrs : List RetShrLeaf},
      (∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)) →
      (shrs.map RetShrLeaf.ℓ_ret).Nodup →
      rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
        shrTokBag γt L S (retShrFold shrs) (shrs.map RetShrLeaf.ℓ_ret)
  | [], _, _ => .rfl
  | e :: es, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨⟨%a_pl, Htok, Haddr⟩, Htl⟩
    have hnone_tl : retShrFold es e.ℓ_ret = none := by
      rw [retShrFold_apply hnd_tl]
      have hf : es.find? (fun x => x.ℓ_ret == e.ℓ_ret) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ List.mem_map_of_mem hx)
      simp [hf]
    have hhd : retShrFold (e :: es) e.ℓ_ret = some e.q.toShrFrac := by
      change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) e.ℓ_ret = some e.q.toShrFrac
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    ihave Htail := rawShrTokBag_to_shrTokBag_ns (fun x hx => hLS x (.tail _ hx)) hnd_tl $$ Htl
    isplitl [Htok Haddr]
    · rw [hhd]; dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
      rw [← hLe]; isplitl []; · ipureintro; exact hSe
      · iframe Htok Haddr
    · have hcongr : shrTokBag (GF := GF) γt L S (retShrFold (e :: es))
          (es.map RetShrLeaf.ℓ_ret) =
          shrTokBag γt L S (retShrFold es) (es.map RetShrLeaf.ℓ_ret) := by
        apply shrTokBag_congr_ns
        intro ℓ hmem
        have hne_e : ℓ ≠ e.ℓ_ret := fun heq => hne (heq ▸ hmem)
        change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) ℓ = retShrFold es ℓ
        simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
      rw [hcongr]; iexact Htail

private theorem shrTokBag_to_rawShrTokBag_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {es : List InitShrLeaf},
      (∀ e ∈ es, e.ρ ≠ staticRegion) →
      (∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv)) →
      (es.map InitShrLeaf.ℓ_ext).Nodup →
      shrTokBag (GF := GF) γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl))
  | [], _, _, _ => .rfl
  | e :: es, hns, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hns_e : e.ρ ≠ staticRegion := hns e (.head _)
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨Hhd, Htl⟩
    have hnone_tl : shrExtFullFold es e.ℓ_ext = none := by
      clear hnd_tl hLS hnd hns
      induction es with
      | nil => rfl
      | cons x xs ih =>
        have hmem : x.ℓ_ext ≠ e.ℓ_ext := fun heq => hne (by simp [heq])
        have hne' : e.ℓ_ext ∉ xs.map InitShrLeaf.ℓ_ext := fun hm => hne (by simp [hm])
        dsimp only [shrExtFullFold]
        split
        · exact ih hne'
        · simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hmem.symm, optQpAdd, ih hne']
    have hhd : shrExtFullFold (e :: es) e.ℓ_ext = some e.q.toShrFrac := by
      rw [shrExtFullFold_cons_of_ne_static hns_e]
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    irevert Hhd; rw [hhd]; dsimp only [optShrTok]; iintro Hhd
    icases Hhd with ⟨%a_pl, %u_s, %hv_s, %hS_eq, Htok, Haddr⟩
    rw [hSe] at hS_eq; cases hS_eq
    have hcongr : shrTokBag (GF := GF) γt L S (shrExtFullFold (e :: es))
        (es.map InitShrLeaf.ℓ_ext) =
        shrTokBag γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
      apply shrTokBag_congr_ns
      intro ℓ hmem
      have hne_e : ℓ ≠ e.ℓ_ext := fun heq => hne (heq ▸ hmem)
      rw [shrExtFullFold_cons_of_ne_static hns_e]
      simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
    irevert Htl; rw [hcongr]; iintro Htl
    isplitl [Htok Haddr]
    · rw [← hLe]; iexists a_pl; iframe Htok Haddr
    · iapply (shrTokBag_to_rawShrTokBag_ns (fun x hx => hns x (.tail _ hx))
        (fun x hx => hLS x (.tail _ hx)) hnd_tl)
      iexact Htl

noncomputable def regionPoolInFrac (shrs_ret : List RetShrLeaf) (paramShrs_flat : List InitShrLeaf)
    (fracsAbsReq : AbsId → FracMap) (f_pool : FracMap) (r : RegionVar) (id_r : AbsId) : FracMap :=
  fun ℓ =>
    if ℓ ∈ ((shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret) then
      optQpSub (fracsAbsReq id_r ℓ) (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ)
    else if ℓ ∈ ((paramShrs_flat.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext) then
      f_pool ℓ
    else none

def regionPoolInLs (shrs_ret : List RetShrLeaf) (paramShrs_flat : List InitShrLeaf)
    (r : RegionVar) : List Loan :=
  ((shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret) ++
    ((paramShrs_flat.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)

theorem regionPoolInLs_nodup {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (r : RegionVar) (hne_r : r ≠ staticRegion) : (regionPoolInLs shrs_ret paramShrs_flat r).Nodup := by
  refine List.nodup_append.mpr ⟨
    (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hnd_ret,
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hnd_ext,
    fun x h1 y h2 heq => ?_⟩
  obtain ⟨e_r, her, rfl⟩ := List.mem_map.mp h1
  obtain ⟨e_i, hei, heq2⟩ := List.mem_map.mp h2
  have hei_f := List.mem_filter.mp hei
  exact hdisj e_r (List.mem_filter.mp her).1 e_i hei_f.1
    ((beq_iff_eq.mp hei_f.2).symm ▸ hne_r) (heq.trans heq2.symm)

theorem shrTokBag_split_regions_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    (hls_nd : ls_pool.Nodup) (hcov_pool : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext) :
    ∀ {pairs : List (AbsId × RegionVar)},
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, p.2 ≠ staticRegion) →
      (∀ p ∈ pairs, ∀ ℓ, optQpLe (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool p.2 p.1 ℓ) (f_pool ℓ)) →
      shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
        [∗list] p ∈ pairs,
          shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool p.2 p.1)
            (regionPoolInLs shrs_ret paramShrs_flat p.2)
  | [], _, _, _ => by iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (id_r, r) :: rest, hnd_r, hns_pairs, hle_r => by
    obtain ⟨hr_not, hnd_rest⟩ := List.nodup_cons.mp hnd_r
    have hne_r_st : r ≠ staticRegion := hns_pairs (id_r, r) (.head _)
    let f_hd := regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r
    have hle_hd : ∀ ℓ, optQpLe (f_hd ℓ) (f_pool ℓ) := hle_r (id_r, r) (.head _)
    have hdisj_hd : ∀ q ∈ rest, ∀ ℓ,
        (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ).isSome = Bool.true →
        f_hd ℓ = none := by
      intro q hq ℓ hc
      have hne_r : q.2 ≠ r := fun heq => hr_not (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      dsimp only [f_hd, regionPoolInFrac] at hc ⊢
      by_cases hm1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == q.2).map RetShrLeaf.ℓ_ret
      · obtain ⟨e1, he1, heq1⟩ := List.mem_map.mp hm1
        have he1_f := List.mem_filter.mp he1
        have hn1 : ℓ ∉ (shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret := by
          intro h
          obtain ⟨e2, he2, heq2⟩ := List.mem_map.mp h
          have he2_f := List.mem_filter.mp he2
          have h1 := list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret he1_f.1
          rw [heq1, ← heq2, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret he2_f.1] at h1
          cases h1; exact hne_r ((beq_iff_eq.mp he1_f.2).symm.trans (beq_iff_eq.mp he2_f.2))
        have hn2 : ℓ ∉ (paramShrs_flat.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext := by
          intro h
          obtain ⟨e2, he2, heq2⟩ := List.mem_map.mp h
          have he2_f := List.mem_filter.mp he2
          exact hdisj e1 he1_f.1 e2 he2_f.1 ((beq_iff_eq.mp he2_f.2).symm ▸ hne_r_st) (heq1.trans heq2.symm)
        simp [hn1, hn2]
      · simp only [hm1, ↓reduceIte] at hc
        by_cases hm2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == q.2).map InitShrLeaf.ℓ_ext
        · obtain ⟨e1, he1, heq1⟩ := List.mem_map.mp hm2
          have he1_f := List.mem_filter.mp he1
          have hn1 : ℓ ∉ (shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret := by
            intro h
            obtain ⟨e2, he2, heq2⟩ := List.mem_map.mp h
            exact hdisj e2 (List.mem_filter.mp he2).1 e1 he1_f.1
              ((beq_iff_eq.mp he1_f.2).symm ▸ hns_pairs q (.tail _ hq)) (heq2.trans heq1.symm)
          have hn2 : ℓ ∉ (paramShrs_flat.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext := by
            intro h
            obtain ⟨e2, he2, heq2⟩ := List.mem_map.mp h
            have he2_f := List.mem_filter.mp he2
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hnd_ext he1_f.1
            rw [heq1, ← heq2, list_find?_unique_key InitShrLeaf.ℓ_ext hnd_ext he2_f.1] at h1
            cases h1; exact hne_r ((beq_iff_eq.mp he1_f.2).symm.trans (beq_iff_eq.mp he2_f.2))
          simp [hn1, hn2]
        · simp [hm2] at hc
    have hle_tl : ∀ q ∈ rest, ∀ ℓ,
        optQpLe (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) q.2 q.1 ℓ)
          (FracMap.sub f_pool f_hd ℓ) := by
      intro q hq ℓ
      by_cases hc : (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ).isSome = Bool.true
      · have hzero := hdisj_hd q hq ℓ hc
        have hsub : FracMap.sub f_pool f_hd ℓ = f_pool ℓ := by
          simp [FracMap.sub_apply, hzero]
        have hq_eq : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) q.2 q.1 ℓ =
            regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ := by
          dsimp only [regionPoolInFrac]
          by_cases h1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == q.2).map RetShrLeaf.ℓ_ret
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == q.2).map InitShrLeaf.ℓ_ext
            · simp [h2, FracMap.sub_apply, hzero]
            · simp [h2]
        rw [hq_eq, hsub]; exact hle_r q (.tail _ hq) ℓ
      · have hf : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hc)
        have hf' : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) q.2 q.1 ℓ = none := by
          dsimp only [regionPoolInFrac] at hf ⊢
          by_cases h1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == q.2).map RetShrLeaf.ℓ_ret
          · simp only [h1, ↓reduceIte] at hf ⊢; exact hf
          · simp only [h1, ↓reduceIte] at hf ⊢
            by_cases h2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == q.2).map InitShrLeaf.ℓ_ext
            · simp only [h2, ↓reduceIte] at hf ⊢
              cases hfx : f_pool ℓ with
              | none => simp [FracMap.sub_apply, hfx]
              | some _ => rw [hfx] at hf; simp at hf
            · simp [h2]
        rw [hf']; exact optQpLe_none _
    have hcov_sub : ∀ ℓ, (FracMap.sub f_pool f_hd ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs =>
      hcov_pool ℓ (by
        cases hx : f_pool ℓ with
        | none => simp [FracMap.sub_apply, hx] at hs
        | some _ => rfl)
    have hcov_hd : ∀ ℓ, (f_hd ℓ).isSome = Bool.true →
        ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r := fun ℓ hs => by
      dsimp only [f_hd, regionPoolInFrac] at hs
      by_cases hm1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret
      · exact List.mem_append_left _ hm1
      · simp only [hm1, ↓reduceIte] at hs
        by_cases hm2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext
        · exact List.mem_append_right _ hm2
        · simp [hm2] at hs
    have hrelist := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f_hd)
      hls_nd (regionPoolInLs_nodup hnd_ret hnd_ext hdisj r hne_r_st)
      (fun ℓ hs => hcov_pool ℓ (optQpLe_isSome (hle_hd ℓ) hs)) hcov_hd
    iintro Hpool
    icases (shrTokBag_split_le γt L S hle_hd ls_pool).mp $$ Hpool with ⟨Hhd, Htl⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hhd]
    · iapply hrelist.mp; iexact Hhd
    · ihave Hrest := shrTokBag_split_regions_ns hls_nd hcov_sub hnd_ret hnd_ext hdisj
        hnd_rest (fun q hq => hns_pairs q (.tail _ hq)) hle_tl $$ Htl
      have hcongr_rest : ([∗list] p ∈ rest,
          shrTokBag (GF := GF) γt L S
            (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) p.2 p.1)
            (regionPoolInLs shrs_ret paramShrs_flat p.2)) ⊢
          ([∗list] p ∈ rest,
          shrTokBag (GF := GF) γt L S
            (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool p.2 p.1)
            (regionPoolInLs shrs_ret paramShrs_flat p.2)) := by
        have go : ∀ (xs : List (AbsId × RegionVar)),
            (∀ q ∈ xs, q ∈ rest) →
            ([∗list] p ∈ xs,
              shrTokBag (GF := GF) γt L S
                (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) p.2 p.1)
                (regionPoolInLs shrs_ret paramShrs_flat p.2)) ⊢
            ([∗list] p ∈ xs,
              shrTokBag (GF := GF) γt L S
                (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool p.2 p.1)
                (regionPoolInLs shrs_ret paramShrs_flat p.2)) := by
          intro xs hxs
          induction xs with
          | nil => exact .rfl
          | cons q qs ihq =>
            have hq := hxs q (.head _)
            have heq_hd : shrTokBag (GF := GF) γt L S
                (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq (FracMap.sub f_pool f_hd) q.2 q.1)
                (regionPoolInLs shrs_ret paramShrs_flat q.2) =
                shrTokBag (GF := GF) γt L S
                (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1)
                (regionPoolInLs shrs_ret paramShrs_flat q.2) := by
              apply shrTokBag_congr_ns
              intro ℓ _
              by_cases hc : (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ).isSome = Bool.true
              · have hzero := hdisj_hd q hq ℓ hc
                dsimp only [regionPoolInFrac]
                by_cases h1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == q.2).map RetShrLeaf.ℓ_ret
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == q.2).map InitShrLeaf.ℓ_ext
                  · simp [h2, FracMap.sub_apply, hzero]
                  · simp [h2]
              · have hf : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool q.2 q.1 ℓ = none :=
                  Option.not_isSome_iff_eq_none.mp (by simpa using hc)
                dsimp only [regionPoolInFrac] at hf ⊢
                by_cases h1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == q.2).map RetShrLeaf.ℓ_ret
                · simp only [h1, ↓reduceIte]
                · simp only [h1, ↓reduceIte] at hf ⊢
                  by_cases h2 : ℓ ∈ (paramShrs_flat.filter fun e => e.ρ == q.2).map InitShrLeaf.ℓ_ext
                  · simp only [h2, ↓reduceIte] at hf ⊢
                    cases hfx : f_pool ℓ with
                    | none => simp [FracMap.sub_apply, hfx]
                    | some _ => rw [hfx] at hf; simp at hf
                  · simp [h2]
            iintro Hxs
            icases BI.BigSepL.bigSepL_cons.mp $$ Hxs with ⟨Hh, Ht⟩
            iapply BI.BigSepL.bigSepL_cons.mpr
            isplitl [Hh]
            · rw [← heq_hd]; iexact Hh
            · iapply (ihq fun x hx => hxs x (.tail _ hx)); iexact Ht
        exact go rest fun x hx => hx
      iapply hcongr_rest; iexact Hrest

private theorem hasNestedMut_eq_false_of_flatMut_ns :
    ∀ (τ : Ty), τ.flatMut = Bool.true → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_flatMut_ns τ₀ h.1,
      hasNestedMut_eq_false_of_flatMut_ns τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_flatMut_ns τ₀ h.1,
      hasNestedMut_eq_false_of_flatMut_ns τ₁ h.2]
  | .ref _ τ₀, h => by
    dsimp only [Ty.flatMut] at h
    exact hasNestedMut_eq_false_of_flatMut_ns τ₀ h
  | .refMut _ τ₀, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp [Ty.hasNestedMut, h, hasNestedMut_eq_false_of_hasBorrows_false h]
  | .unsafeCell τ₀, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false h]

private theorem projOutput_hasNestedMut_false_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.hasNestedMut = Bool.false
  | _, _, _, .symbolic hnb _ => hasNestedMut_eq_false_of_hasBorrows_false hnb
  | _, _, _, .pair h0 h1 _ => by
    dsimp only [Ty.hasNestedMut]
    rw [projOutput_hasNestedMut_false_ns h0, projOutput_hasNestedMut_false_ns h1]
  | _, _, _, .shared hflat _ _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut_ns _ hflat
  | _, _, _, .sharedUnfold _ hunf _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut_ns _ (Ty.canUnfoldShared_flatMut hunf)
  | _, _, _, .mut hnb _ _ => by
    simp only [Ty.hasNestedMut, hnb, Bool.false_and, Bool.false_or]
    exact hasNestedMut_eq_false_of_hasBorrows_false hnb
  | _, _, _, .symProj _ hflat _ _ _ => hasNestedMut_eq_false_of_flatMut_ns _ hflat

private theorem llbcNestedRetMutProjSlotsAt_eq_nil_of_hasNestedMut_false_ns {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasNestedMut = Bool.false → llbcNestedRetMutProjSlotsAt r τ v = [] := by
  intro τ v h
  dsimp only [llbcNestedRetMutProjSlotsAt]
  exact llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false h

theorem absMutLoanInputs_eq_nested_of_noNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutLoanInputsNested (GF := GF) γt L slots hvs [] = absMutLoanInputs γt L slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, hn => by
    have hfalse := hn (ℓ, τ) (.head _)
    dsimp only [absMutLoanInputsNested, absMutLoanInputs]
    rw [hfalse]
    change iprop((∃ v_in_llbc, L ℓ ↦mut[γt] v_in_llbc ∗ ⌜OwnPlainValTy τ v_in_llbc hv⌝) ∗
        absMutLoanInputsNested γt L rest hvs []) = _
    rw [absMutLoanInputs_eq_nested_of_noNested fun p hp => hn p (.tail _ hp)]

private def mergeNodupLs (xs ys : List Loan) : List Loan :=
  xs.foldr (fun x acc => if x ∈ acc then acc else x :: acc) ys

private theorem mem_mergeNodupLs {x : Loan} {xs ys : List Loan} :
    x ∈ mergeNodupLs xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [mergeNodupLs]
  | cons a xs ih =>
    dsimp only [mergeNodupLs, List.foldr_cons]
    change (x ∈ if a ∈ mergeNodupLs xs ys then mergeNodupLs xs ys else a :: mergeNodupLs xs ys) ↔ _
    by_cases ha : a ∈ mergeNodupLs xs ys
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; exact h.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr
      · intro h; rcases h with (rfl | h1) | h2
        · exact ih.mp ha
        · exact Or.inl h1
        · exact Or.inr h2
    · simp only [ha, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | h1 | h2
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · intro h; rcases h with (rfl | h1) | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)

private theorem mergeNodupLs_nodup {xs ys : List Loan} (hy : ys.Nodup) :
    (mergeNodupLs xs ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    dsimp only [mergeNodupLs, List.foldr_cons]
    change (if a ∈ mergeNodupLs xs ys then mergeNodupLs xs ys else a :: mergeNodupLs xs ys).Nodup
    by_cases ha : a ∈ mergeNodupLs xs ys
    · simp only [ha, ↓reduceIte]; exact ih
    · simp only [ha, ↓reduceIte]; exact List.nodup_cons.mpr ⟨ha, ih⟩

theorem shrExtFullFold_mem_ns :
    ∀ {es : List InitShrLeaf} {ℓ : Loan},
      (shrExtFullFold es ℓ).isSome = Bool.true → ℓ ∈ es.map InitShrLeaf.ℓ_ext
  | [], _, hs => by simp [shrExtFullFold, FracMap.empty] at hs
  | e :: es, ℓ, hs => by
    dsimp only [shrExtFullFold] at hs
    split at hs
    · exact List.mem_cons_of_mem _ (shrExtFullFold_mem_ns hs)
    · dsimp only [FracMap.add_apply, FracMap.single] at hs
      by_cases heq : ℓ == e.ℓ_ext
      · simp only [beq_iff_eq] at heq; exact heq ▸ List.mem_cons_self
      · have hne : (ℓ == e.ℓ_ext) = Bool.false := Bool.eq_false_iff.mpr heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, optQpAdd] at hs
        exact List.mem_cons_of_mem _ (shrExtFullFold_mem_ns hs)

theorem shrExtFullFold_apply_uniq_ns {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) :
    ∀ e ∈ es, e.ρ ≠ staticRegion → shrExtFullFold es e.ℓ_ext = some e.q.toShrFrac :=
  fun _ he hne => shrExtFullFold_apply_mem_nonStatic hnd he hne

private theorem activeLoanMutTys_length_ns : ∀ (w : Val),
    (activeLoanMutTys w).length = (Val.activeLoansMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ | .loanMut _ _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys_length_ns v
  | .pair v₀ v₁ => by
    simp [activeLoanMutTys, Val.activeLoansMutI, activeLoanMutTys_length_ns v₀,
      activeLoanMutTys_length_ns v₁]

private theorem activeBorrowMutTys_length_ns : ∀ (w : Val),
    (activeBorrowMutTys w).length = (Val.activeBorrowsMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _
  | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ | .borrowMut _ _ => rfl
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowMutTys_length_ns v
  | .pair v₀ v₁ => by
    simp [activeBorrowMutTys, Val.activeBorrowsMutI, activeBorrowMutTys_length_ns v₀,
      activeBorrowMutTys_length_ns v₁]

private theorem absMutLoanInputs_map_eq_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {k₁ : α → Loan} {k₂ : α → LLBC.Loan} {τ_fn : α → Ty} :
    ∀ {ms : List α} {hvs : List DataVal},
      (∀ m ∈ ms, L (k₁ m) = k₂ m) →
      absMutLoanInputs (GF := GF) γt id (ms.map fun m => (k₂ m, τ_fn m)) hvs ⊢
        absMutLoanInputs γt L (ms.map fun m => (k₁ m, τ_fn m)) hvs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | m :: ms, hv :: hvs, h => by
    dsimp only [List.map, absMutLoanInputs]
    rw [h m (.head _)]
    exact BI.sep_mono .rfl (absMutLoanInputs_map_eq_ns fun x hx => h x (.tail _ hx))

private theorem absMutBorrowOutputs_map_eq_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {k₁ : α → Loan} {k₂ : α → LLBC.Loan} {τ_fn : α → Ty} :
    ∀ {ms : List α} {hvs : List DataVal},
      (∀ m ∈ ms, L (k₁ m) = k₂ m) →
      absMutBorrowOutputs (GF := GF) γt L (ms.map fun m => (k₁ m, τ_fn m)) hvs ⊢
        absMutBorrowOutputs γt id (ms.map fun m => (k₂ m, τ_fn m)) hvs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | m :: ms, hv :: hvs, h => by
    dsimp only [List.map, absMutBorrowOutputs]
    rw [h m (.head _)]
    exact BI.sep_mono .rfl (absMutBorrowOutputs_map_eq_ns fun x hx => h x (.tail _ hx))

private theorem absProjShrInputs_nil_of_projBorrows_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps : List AbsProj) (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projBorrows σ τ [r]) :
    absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
    exact ih fun q hq => hps q (.tail _ hq)

private theorem absProjShrOutputs_nil_of_projLoans_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps : List AbsProj) (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r]) :
    absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
    exact ih fun q hq => hps q (.tail _ hq)

private theorem absProjMutInputs_append_projBorrows_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps₁ ps₂ : List AbsProj) (vs : List DataVal)
    (hps₂ : ∀ p ∈ ps₂, ∃ σ τ, p = AbsProj.projBorrows σ τ [r]) :
    absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
      absProjMutInputs γt S_sym ps₁ vs := by
  induction ps₁ generalizing vs with
  | nil =>
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, rfl⟩ := hps₂ p (.head _)
      exact ih fun q hq => hps₂ q (.tail _ hq)
  | cons p ps₁ ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.cons_append, absProjMutInputs]
      cases hgb : giveBackDataTy? R τ with
      | none => dsimp only; exact ih vs
      | some _ =>
        dsimp only
        cases vs with
        | nil => rfl
        | cons hv vs' => dsimp only; rw [ih vs']
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih vs

private theorem absProjMutOutputs_append_projLoans_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps₁ ps₂ : List AbsProj) (vs : List DataVal)
    (hps₁ : ∀ p ∈ ps₁, ∃ σ τ, p = AbsProj.projLoans σ τ [r]) :
    absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
      absProjMutOutputs γt S_sym ps₂ vs := by
  induction ps₁ with
  | nil => rfl
  | cons p ps₁ ih =>
    obtain ⟨σ, τ, rfl⟩ := hps₁ p (.head _)
    exact ih fun q hq => hps₁ q (.tail _ hq)

private theorem absPendingProjInputs_nil_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {r : RegionVar}
    (ps : List AbsProj) (hvs : List DataVal)
    (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r]) :
    absPendingProjInputs (GF := GF) γt ctx ps hvs = if hvs.isEmpty then iprop(emp) else iprop(False) := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases hps p (.head _) with ⟨σ, τ, hp | hp⟩ <;>
      · rw [hp]; simp only [absPendingProjInputs]; exact ih hvs fun q hq => hps q (.tail _ hq)

private theorem absPendingProjShrInputs_nil_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {r : RegionVar}
    (ps : List AbsProj)
    (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r]) :
    absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases hps p (.head _) with ⟨σ, τ, hp | hp⟩ <;>
      · rw [hp]; simp only [absPendingProjShrInputs]; exact ih fun q hq => hps q (.tail _ hq)

private theorem absPendingProjOutputs_nil_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} {r : RegionVar}
    (tab : List ((SlotKey × DataTy) × DataVal)) (ps : List AbsProj) (hvs : List DataVal)
    (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r]) :
    absPendingProjOutputs (GF := GF) γt M ctx tab ps hvs = if hvs.isEmpty then iprop(emp) else iprop(False) := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    rcases hps p (.head _) with ⟨σ, τ, hp | hp⟩ <;>
      · rw [hp]; simp only [absPendingProjOutputs]; exact ih hvs fun q hq => hps q (.tail _ hq)

private theorem ownAbsEntryNested_to_concreteProjG_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out f_pool : FracMap}
    {r : RegionVar} {id_r : AbsId} {A : RegionAbs}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf}
    {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {muts : List InitMutLeaf} {paramShrs_flat : List InitShrLeaf}
    {symBs : List InitSymBLeaf}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {fracsAbsReq : AbsId → FracMap}
    {loansIn borrowsOut : List (LLBC.Loan × Ty)}
    {projMutIn projShrIn projMutOut projShrOut : List (Ty × LLBC.Val)}
    (hctx_ct : ctx.childTys id_r = [])
    (hne_r : r ≠ staticRegion)
    (hA_eq : A = RegionAbs.mk id_r [r] (A_out_ret_vals ++ A_ext_vals) (A_out_ret_projs ++ A_ext_projs) [] [] Bool.false)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hloans_mut : loansIn = (muts_ret.filter fun m => m.ρ == r).map fun m => (L m.ℓ_ret, m.τ))
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
        (muts_ret.filter fun m => m.ρ == r).map fun m => (m.ℓ_ret, m.τ))
    (hmut_ret_noBor : ∀ m ∈ muts_ret, m.τ.hasBorrows = Bool.false)
    (hbor_mut : borrowsOut = (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_pl, m.τ))
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
        (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_ext, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl)
    (hmut_ext_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hpmut_in : ∀ hvs, hvs.length = projMutIn.length →
        concreteProjMut (GF := GF) γt r projMutIn hvs ⊢ absProjMutInputs γt S_sym A_out_ret_projs hvs)
    (hpshr_in : rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r projShrIn ⊢ absProjShrInputs γt S_sym A_out_ret_projs)
    (hpmut_out : ∀ hvs, hvs.length = projMutOut.length →
        absProjMutOutputs (GF := GF) γt S_sym A_ext_projs hvs ⊢ concreteProjMut γt r projMutOut hvs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
        rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r projShrOut)
    (hshr_perm_in : (shrTokAt r shrRets).Perm
        (((shrs_ret.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
          shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)))
    (hshr_perm_out : (shrTokAt r shrArgs).Perm
        (((paramShrs_flat.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
          shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)))
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
        (FracMap.add (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r)
          (retShrFold (shrs_ret.filter fun e => e.ρ == r)) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
        optQpAdd (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r e.ℓ_ext) (f_out e.ℓ_ext) =
          some e.q.toShrFrac)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hdisj_A_shr : ∀ w ∈ A_out_ret_vals ++ A_ext_vals, ∀ e ∈ paramShrs_flat, e.ρ = r →
        w.containsLoanShr e.ℓ_ext = Bool.false) :
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ ctx q_req f_out A [] [] ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back, ⌜ρ.getBack id_r = some v_back⌝ ∗
        ConcreteAbsInterpProjG γt E r loansIn projMutIn projShrIn
          borrowsOut projMutOut projShrOut
          (shrTokAt r shrRets) (shrTokAt r shrArgs) v_back (LeanDev.ITree.Iris.pureShrM GF Eff) := by
  subst hA_eq
  let shrs_ret_r := shrs_ret.filter fun e => e.ρ == r
  let shrs_ext_r := paramShrs_flat.filter fun e => e.ρ == r
  let f_pool_r := regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r
  let ls_pool_r := regionPoolInLs shrs_ret paramShrs_flat r
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hnd_ret
  have hnd_ext_r : (shrs_ext_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hnd_ext
  have hnd_ls_r : ls_pool_r.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r
  have hcov_ret_r : ∀ ℓ, (retShrFold shrs_ret_r ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret := by
    intro ℓ hs; rw [retShrFold_apply hnd_ret_r] at hs
    cases hf : shrs_ret_r.find? (fun e => e.ℓ_ret == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have heq : e.ℓ_ret = ℓ := beq_iff_eq.mp (List.find?_some (p := fun x : RetShrLeaf => x.ℓ_ret == ℓ) hf)
      exact heq ▸ List.mem_map_of_mem hm
  have hcov_pool_r : ∀ ℓ, (f_pool_r ℓ).isSome = Bool.true → ℓ ∈ ls_pool_r := by
    intro ℓ hs; dsimp only [f_pool_r, regionPoolInFrac] at hs
    split at hs
    · exact List.mem_append_left _ ‹_›
    · split at hs
      · exact List.mem_append_right _ ‹_›
      · cases hs
  have hcov_ext_r : ∀ ℓ, (shrExtFullFold shrs_ext_r ℓ).isSome = Bool.true → ℓ ∈ shrs_ext_r.map InitShrLeaf.ℓ_ext :=
    fun _ hs => shrExtFullFold_mem_ns hs
  -- Simplification of regionAbs slots on A:
  let A_abs : RegionAbs :=
    RegionAbs.mk id_r [r] (A_out_ret_vals ++ A_ext_vals) (A_out_ret_projs ++ A_ext_projs) [] [] Bool.false
  have hloan_slots : regionAbsLoanMutTys A_abs =
      (muts_ret.filter fun m => m.ρ == r).map fun m => (m.ℓ_ret, m.τ) := by
    simp [A_abs, regionAbsLoanMutTys, List.flatMap_append, hA_mut_out,
      List.flatMap_eq_nil_iff.mpr hA_ext_noLoan]
  have hbor_slots : regionAbsBorrowMutTys A_abs =
      (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [A_abs, regionAbsBorrowMutTys]
    rw [List.flatMap_append, hA_mut_ext, List.flatMap_eq_nil_iff.mpr hA_out_noBor, List.nil_append]
  have hret_no_sym : A_out_ret_projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p hp; rfl
  have hext_no_loans : A_ext_projs.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p hp; rfl
  have hno_pend_l : A_abs.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData, A_abs]
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨_, _, rfl⟩ := hprojs_ret_only p h1; rfl
    · obtain ⟨_, _, rfl⟩ := hprojs_ext_only p h2; rfl
  have hno_pend_b : A_abs.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData, A_abs]
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨_, _, rfl⟩ := hprojs_ret_only p h1; rfl
    · obtain ⟨_, _, rfl⟩ := hprojs_ext_only p h2; rfl
  have hprojLoans_len : A_abs.projLoansData.length = projMutIn.length := by
    dsimp only [RegionAbs.projLoansData, A_abs]
    rw [List.filterMap_append, hext_no_loans, List.append_nil]; exact hret_proj_len
  have hsymProj_len : A_abs.projBorrowsData.length = projMutOut.length := by
    dsimp only [RegionAbs.projBorrowsData, A_abs]
    rw [List.filterMap_append, hret_no_sym, List.nil_append]; exact hext_proj_len
  have hnumLoans : A_abs.numLoansMut = loansIn.length := by
    change (A_abs.vals.flatMap Val.activeLoansMutI).length = loansIn.length
    have hlen_map : ∀ vs : List Val,
        (vs.flatMap Val.activeLoansMutI).length = (vs.flatMap activeLoanMutTys).length := fun vs => by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp [List.length_append, activeLoanMutTys_length_ns, ih]
    rw [hlen_map]
    change (regionAbsLoanMutTys A_abs).length = loansIn.length
    rw [hloan_slots, hloans_mut, List.length_map, List.length_map]
  have hnumIn : A_abs.numInSlots = loansIn.length + projMutIn.length := by
    simp [RegionAbs.numInSlots, hnumLoans, hprojLoans_len]
  have hnumBor : A_abs.numBorrowsMut = borrowsOut.length := by
    change (A_abs.vals.flatMap Val.activeBorrowsMutI).length = borrowsOut.length
    have hlen_map : ∀ vs : List Val,
        (vs.flatMap Val.activeBorrowsMutI).length = (vs.flatMap activeBorrowMutTys).length := fun vs => by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp [List.length_append, activeBorrowMutTys_length_ns, ih]
    rw [hlen_map]
    change (regionAbsBorrowMutTys A_abs).length = borrowsOut.length
    rw [hbor_slots, hbor_mut, List.length_map, List.length_map]
  have hnumOut : A_abs.numOutSlots = borrowsOut.length + projMutOut.length := by
    simp [RegionAbs.numOutSlots, hnumBor, hsymProj_len]
  have hallIn_len : (A_abs.allInSlotData ctx.edgeChildTys).length = loansIn.length + projMutIn.length := by
    simp [RegionAbs.allInSlotData, hno_pend_l, hnumLoans, hprojLoans_len,
      show A_abs.waitsOn = [] from rfl]
  have hallOut_len : A_abs.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    simp [RegionAbs.allOutSlotData, hno_pend_b, hnumBor, hsymProj_len]
  have hmut_in_noBor : ∀ p ∈ regionAbsLoanMutTys A_abs, isNestedMutSlot p.2 = Bool.false := by
    intro p hp; rw [hloan_slots] at hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    have hb := hmut_ret_noBor m (List.mem_filter.mp hm).1
    simp [isNestedMutSlot, hb]
  have hmut_out_noBor : ∀ p ∈ regionAbsBorrowMutTys A_abs, isNestedMutSlot p.2 = Bool.false := by
    intro p hp; rw [hbor_slots] at hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    have hb := hmut_ext_noBor m (List.mem_filter.mp hm).1
    simp [isNestedMutSlot, hb]
  have hprojs_shr_in : absProjShrInputs (GF := GF) γt S_sym A_abs.projs ⊣⊢
      absProjShrInputs γt S_sym A_out_ret_projs := by
    dsimp only [A_abs]
    have hnil := absProjShrInputs_nil_of_projBorrows_ns (GF := GF) (γt := γt) (S_sym := S_sym) (r := r)
      A_ext_projs hprojs_ext_only
    exact (absProjShrInputs_append _ _).trans (by rw [hnil]; exact BI.sep_emp)
  have hprojs_mut_in : ∀ hvs,
      absProjMutInputs (GF := GF) γt S_sym A_abs.projs hvs =
      absProjMutInputs γt S_sym A_out_ret_projs hvs := fun hvs =>
    absProjMutInputs_append_projBorrows_ns A_out_ret_projs A_ext_projs hvs hprojs_ext_only
  have hprojs_shr_out : absProjShrOutputs (GF := GF) γt S_sym A_abs.projs ⊣⊢
      absProjShrOutputs γt S_sym A_ext_projs := by
    dsimp only [A_abs]
    have hnil := absProjShrOutputs_nil_of_projLoans_ns (GF := GF) (γt := γt) (S_sym := S_sym) (r := r)
      A_out_ret_projs hprojs_ret_only
    exact (absProjShrOutputs_append _ _).trans (by rw [hnil]; exact BI.emp_sep)
  have hprojs_mut_out : ∀ hvs,
      absProjMutOutputs (GF := GF) γt S_sym A_abs.projs hvs =
      absProjMutOutputs γt S_sym A_ext_projs hvs := fun hvs =>
    absProjMutOutputs_append_projLoans_ns A_out_ret_projs A_ext_projs hvs hprojs_ret_only
  have hpend_mem : ∀ p ∈ A_abs.projs, ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∨ p = AbsProj.projBorrows σ τ [r] := by
    intro p hp; rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, .inl rfl⟩
    · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, .inr rfl⟩
  have hpend_in_nil : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A_abs.projs hvs =
      if hvs.isEmpty then iprop(emp) else iprop(False) := fun hvs =>
    absPendingProjInputs_nil_ns A_abs.projs hvs hpend_mem
  have hpend_shr_in_nil : absPendingProjShrInputs (GF := GF) γt ctx A_abs.projs = iprop(emp) :=
    absPendingProjShrInputs_nil_ns A_abs.projs hpend_mem
  have hpend_out_nil : ∀ tab hvs, absPendingProjOutputs (GF := GF) γt E ctx tab A_abs.projs hvs =
      if hvs.isEmpty then iprop(emp) else iprop(False) := fun tab hvs =>
    absPendingProjOutputs_nil_ns tab A_abs.projs hvs hpend_mem
  have hshr_split_step :
      (∀ ℓ, A_abs.containsLoanShr ℓ = Bool.true → ∀ e ∈ shrs_ext_r, ℓ ≠ e.ℓ_ext) →
      (∀ ℓ, (q_req ℓ).isSome = Bool.true → A_abs.containsLoanShr ℓ = Bool.true) →
      shrTokBag (GF := GF) γt L S f_pool_r ls_pool_r ∗
        rawShrTokBag γt (shrs_ret_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
        ∃ ls_in : List Loan,
          ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
          shrTokBag γt L S q_req ls_in ∗
          (∀ ls_out : List Loan,
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ -∗
            shrTokBag γt L S f_out ls_out -∗
            rawShrTokBag γt (shrs_ext_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl))) := by
    intro hdisj_a hq_dom
    let ls_all := mergeNodupLs ls_pool_r (shrs_ret_r.map RetShrLeaf.ℓ_ret)
    have hnd_all : ls_all.Nodup := mergeNodupLs_nodup hnd_ret_r
    have hcov_pool_all : ∀ ℓ, (f_pool_r ℓ).isSome = Bool.true → ℓ ∈ ls_all := fun ℓ hs =>
      mem_mergeNodupLs.mpr (.inl (hcov_pool_r ℓ hs))
    have hcov_ret_all : ∀ ℓ, (retShrFold shrs_ret_r ℓ).isSome = Bool.true → ℓ ∈ ls_all := fun ℓ hs =>
      mem_mergeNodupLs.mpr (.inr (hcov_ret_r ℓ hs))
    have hcov_req_all : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_all := fun ℓ hs => by
      have hle := optQpLe_isSome (hreq_le ℓ) hs
      cases hx : f_pool_r ℓ with
      | some _ => exact hcov_pool_all ℓ (by simp [hx])
      | none =>
        cases hy : retShrFold shrs_ret_r ℓ with
        | some _ => exact hcov_ret_all ℓ (by simp [hy])
        | none =>
          have hx' : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r ℓ = none := hx
          have hy' : retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ = none := hy
          simp [FracMap.add_apply, hx', hy', optQpAdd] at hle
    have hrelist_p := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f_pool_r)
      hnd_ls_r hnd_all hcov_pool_r hcov_pool_all
    have hrelist_r := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S)
      (f := retShrFold shrs_ret_r) hnd_ret_r hnd_all hcov_ret_r hcov_ret_all
    iintro ⟨Hpool, Hret_raw⟩
    have hLS_ret_r : ∀ e ∈ shrs_ret_r, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv) :=
      fun e he => hLS_ret e (List.mem_filter.mp he).1
    ihave Hret_bag := rawShrTokBag_to_shrTokBag_ns hLS_ret_r hnd_ret_r $$ Hret_raw
    ihave Hpool_a : shrTokBag (GF := GF) γt L S f_pool_r ls_all $$ [Hpool]
    · iapply hrelist_p.mp; iexact Hpool
    ihave Hret_a : shrTokBag (GF := GF) γt L S (retShrFold shrs_ret_r) ls_all $$ [Hret_bag]
    · iapply hrelist_r.mp; iexact Hret_bag
    ihave Hcomb : shrTokBag (GF := GF) γt L S (FracMap.add f_pool_r (retShrFold shrs_ret_r)) ls_all $$
        [Hpool_a Hret_a]
    · iapply (shrTokBag_add γt L S f_pool_r (retShrFold shrs_ret_r) ls_all).mpr
      iframe Hpool_a Hret_a
    icases (shrTokBag_split_le γt L S hreq_le ls_all).mp $$ Hcomb with ⟨Hreq, Hrem⟩
    iexists ls_all
    isplitl []; · ipureintro; exact ⟨hnd_all, hcov_req_all⟩
    isplitl [Hreq]; · iexact Hreq
    iintro %ls_out %hls_out Hout
    let ls_comb := mergeNodupLs ls_all ls_out
    have hnd_comb : ls_comb.Nodup := mergeNodupLs_nodup hls_out.1
    have hcov_rem : ∀ ℓ, (FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req ℓ).isSome =
        Bool.true → ℓ ∈ ls_all := fun ℓ hs => by
      cases hx : FracMap.add f_pool_r (retShrFold shrs_ret_r) ℓ with
      | none =>
        have hx' : FracMap.add f_pool_r (retShrFold shrs_ret_r) ℓ = none := hx
        change (optQpSub (FracMap.add f_pool_r (retShrFold shrs_ret_r) ℓ) (q_req ℓ)).isSome = Bool.true at hs
        rw [hx'] at hs; simp [optQpSub_none_left] at hs
      | some _ =>
        dsimp only [FracMap.add_apply] at hx
        cases hp : f_pool_r ℓ with
        | some _ => exact hcov_pool_all ℓ (by simp [hp])
        | none =>
          cases hr : retShrFold shrs_ret_r ℓ with
          | some _ => exact hcov_ret_all ℓ (by simp [hr])
          | none => simp [hp, hr, optQpAdd] at hx
    have hrelist_rem := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S)
      (f := FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req)
      hnd_all hnd_comb hcov_rem (fun ℓ hs => mem_mergeNodupLs.mpr (.inl (hcov_rem ℓ hs)))
    have hrelist_out := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f_out)
      hls_out.1 hnd_comb hls_out.2 (fun ℓ hs => mem_mergeNodupLs.mpr (.inr (hls_out.2 ℓ hs)))
    ihave Hrem_c : shrTokBag (GF := GF) γt L S
        (FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req) ls_comb $$ [Hrem]
    · iapply hrelist_rem.mp; iexact Hrem
    ihave Hout_c : shrTokBag (GF := GF) γt L S f_out ls_comb $$ [Hout]
    · iapply hrelist_out.mp; iexact Hout
    ihave Hmerged : shrTokBag (GF := GF) γt L S
        (FracMap.add (FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req) f_out) ls_comb $$
        [Hrem_c Hout_c]
    · iapply (shrTokBag_add γt L S _ f_out ls_comb).mpr; iframe Hrem_c Hout_c
    have hle_ext : ∀ ℓ, optQpLe (shrExtFullFold shrs_ext_r ℓ)
        (FracMap.add (FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req) f_out ℓ) := by
      intro ℓ
      by_cases hm : ℓ ∈ shrs_ext_r.map InitShrLeaf.ℓ_ext
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have he_f := List.mem_filter.mp he
        have hq_none : q_req e.ℓ_ext = none := by
          cases hq : q_req e.ℓ_ext with
          | none => rfl
          | some _ => exact absurd rfl (hdisj_a e.ℓ_ext (hq_dom e.ℓ_ext (by simp [hq])) e he)
        have hr_none : retShrFold shrs_ret_r e.ℓ_ext = none := by
          rw [retShrFold_apply hnd_ret_r]
          have hf : shrs_ret_r.find? (fun x => x.ℓ_ret == e.ℓ_ext) = none := by
            rw [List.find?_eq_none]; intro x hx; simp only [beq_iff_eq]
            exact hdisj_ri x (List.mem_filter.mp hx).1 e he_f.1 ((beq_iff_eq.mp he_f.2).symm ▸ hne_r)
          simp [hf]
        have he_val : shrExtFullFold shrs_ext_r e.ℓ_ext = some e.q.toShrFrac :=
          shrExtFullFold_apply_uniq_ns hnd_ext_r e he ((beq_iff_eq.mp he_f.2).symm ▸ hne_r)
        have hsum := hout_sum e he_f.1 (beq_iff_eq.mp he_f.2)
        have hadd_eq : FracMap.add (FracMap.sub (FracMap.add f_pool_r (retShrFold shrs_ret_r)) q_req) f_out
            e.ℓ_ext = some e.q.toShrFrac := by
          simp only [FracMap.add_apply, FracMap.sub_apply, hq_none, hr_none, optQpAdd_none_right,
            optQpSub_none_right]
          exact hsum
        rw [he_val, hadd_eq]; exact optQpLe_refl _
      · have hnone : shrExtFullFold shrs_ext_r ℓ = none := by
          cases hs : shrExtFullFold shrs_ext_r ℓ with
          | none => rfl
          | some _ => exact absurd (hcov_ext_r ℓ (by simp [hs])) hm
        rw [hnone]; exact optQpLe_none _
    icases (shrTokBag_split_le γt L S hle_ext ls_comb).mp $$ Hmerged with ⟨Hext_c, _⟩
    have hcov_ext_comb : ∀ ℓ, (shrExtFullFold shrs_ext_r ℓ).isSome = Bool.true → ℓ ∈ ls_comb := by
      intro ℓ hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hcov_ext_r ℓ hs)
      have he_f := List.mem_filter.mp he
      have hsum := hout_sum e he_f.1 (beq_iff_eq.mp he_f.2)
      cases hp : f_pool_r e.ℓ_ext with
      | some _ => exact mem_mergeNodupLs.mpr (.inl (hcov_pool_all e.ℓ_ext (by simp [hp])))
      | none =>
        have hp' : regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_r e.ℓ_ext = none := hp
        rw [hp', optQpAdd_none_left] at hsum
        exact mem_mergeNodupLs.mpr (.inr (hls_out.2 e.ℓ_ext (by simp [hsum])))
    have hrelist_ext := shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S)
      (f := shrExtFullFold shrs_ext_r) hnd_comb hnd_ext_r hcov_ext_comb hcov_ext_r
    ihave Hext_r : shrTokBag (GF := GF) γt L S (shrExtFullFold shrs_ext_r)
        (shrs_ext_r.map InitShrLeaf.ℓ_ext) $$ [Hext_c]
    · iapply hrelist_ext.mp; iexact Hext_c
    have hns_ext_r : ∀ e ∈ shrs_ext_r, e.ρ ≠ staticRegion :=
      fun e he => (beq_iff_eq.mp (List.mem_filter.mp he).2).symm ▸ hne_r
    have hLS_ext_r : ∀ e ∈ shrs_ext_r, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv) :=
      fun e he => hLS_ext e (List.mem_filter.mp he).1 (hns_ext_r e he)
    iapply (shrTokBag_to_rawShrTokBag_ns hns_ext_r hLS_ext_r hnd_ext_r)
    iexact Hext_r
  have hdisj_a : ∀ ℓ, A_abs.containsLoanShr ℓ = Bool.true → ∀ e ∈ shrs_ext_r, ℓ ≠ e.ℓ_ext := by
    intro ℓ hc e he heq; subst heq
    simp only [A_abs, RegionAbs.containsLoanShr, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    have he_f := List.mem_filter.mp he
    rw [hdisj_A_shr w hw e he_f.1 (beq_iff_eq.mp he_f.2)] at hwc; cases hwc
  iintro ⟨Hentry, Hpool⟩
  irevert Hentry
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  unfold InterpAbsNested
  iintro ⟨_Htr, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hget, %hqreq_dom, _, _⟩, HrawHeld, Hpsh, Hpm, Hres, %hfout_dom_A, Hpure_and_main⟩
  iexists v_back
  isplitl []; · ipureintro; exact hget
  dsimp only [ConcreteAbsInterpProjG]
  isplit
  · iintro %hp ⟨HshrIn, HpsIn⟩
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ HshrIn with HshrIn'
    icases (rawShrTokBag_append _ _).mp $$ HshrIn' with ⟨HshrIn_ret, HshrIn_sym⟩
    icases hshr_split_step hdisj_a hqreq_dom $$ [Hpool HshrIn_ret]
      with ⟨%ls_in, %hls_in, Hreq, Hwrap_out⟩
    · iframe Hpool HshrIn_ret
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A_abs.projs $$ [HshrIn_sym HpsIn]
    · iapply hprojs_shr_in.mpr; iapply hpshr_in; iframe HshrIn_sym HpsIn
    have Hpend_s_pf : ⊢@{IProp GF} absPendingProjShrInputs γt ctx A_abs.projs := by
      rw [hpend_shr_in_nil]; ipureintro; trivial
    have Hch_s_pf : ⊢@{IProp GF} absChildOutShrInputs ctx A_abs.absId A_abs.waitsOn := by
      dsimp only [A_abs, absChildOutShrInputs]; ipureintro; trivial
    have Hex_s_pf : ⊢@{IProp GF} extraShrEval ([] : List (AbsId × IProp GF)) := by
      dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    ihave Hpend_s := Hpend_s_pf
    ihave Hch_s := Hch_s_pf
    ihave Hex_s := Hex_s_pf
    ihave Hps_arm := BI.and_elim_l $$ Hpure_and_main
    imod Hps_arm $$ %⟨hp, rfl⟩ %ls_in %hls_in Hreq HrawHeld Hpsh Hpsi Hpend_s Hch_s Hex_s
      with ⟨%ls_out, %hls_out, HshrOut, Hpso, _, _, _⟩
    imodintro
    ihave Hext_raw := Hwrap_out $$ %ls_out %hls_out HshrOut
    ihave Hpso' : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs $$ [Hpso]
    · iapply hprojs_shr_out.mp; iexact Hpso
    icases hpshr_out $$ Hpso' with ⟨Hsym_raw, HpsOut⟩
    isplitl [Hext_raw Hsym_raw]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append _ _).mpr
      iframe Hext_raw Hsym_raw
    · iexact HpsOut
  · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp ⟨Hmut, Hpmut, HshrIn, HpsIn⟩
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ HshrIn with HshrIn'
    icases (rawShrTokBag_append _ _).mp $$ HshrIn' with ⟨HshrIn_ret, HshrIn_sym⟩
    icases hshr_split_step hdisj_a hqreq_dom $$ [Hpool HshrIn_ret]
      with ⟨%ls_in, %hls_in, Hreq, Hwrap_out⟩
    · iframe Hpool HshrIn_ret
    ihave Hmut_ns : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A_abs)
        (loanHVs.take A_abs.numLoansMut) [] $$ [Hmut]
    · rw [hnumLoans, hloan_slots, absMutLoanInputs_eq_nested_of_noNested (by
        intro p hp; rw [← hloan_slots] at hp; exact hmut_in_noBor p hp)]
      iapply (absMutLoanInputs_map_eq_ns (k₁ := RetMutLeaf.ℓ_ret) (k₂ := fun m => L m.ℓ_ret)
        fun _ _ => rfl)
      rw [← hloans_mut]; iexact Hmut
    have hpmut_len : ((loanHVs.drop A_abs.numLoansMut).take A_abs.projLoansData.length).length = projMutIn.length := by
      rw [hnumLoans, hprojLoans_len, List.length_take, List.length_drop]; omega
    ihave Hpmut_in : absProjMutInputs (GF := GF) γt S_sym A_abs.projs
        ((loanHVs.drop A_abs.numLoansMut).take A_abs.projLoansData.length) $$ [Hpmut]
    · rw [hprojs_mut_in]
      iapply (hpmut_in _ hpmut_len)
      rw [hnumLoans, hprojLoans_len, List.take_of_length_le (by rw [List.length_drop]; omega)]
      iexact Hpmut
    have hdrop_in : ((loanHVs.drop A_abs.numInSlots).take A_abs.pendingProjLoansData.length) = [] := by
      rw [hno_pend_l]; rfl
    have hdrop_ch : loanHVs.drop (A_abs.numInSlots + A_abs.pendingProjLoansData.length) = [] := by
      rw [hno_pend_l, List.length_nil, Nat.add_zero, hnumIn]
      exact List.drop_eq_nil_of_le (by omega)
    have Hpend_m_pf : ⊢@{IProp GF} absPendingProjInputs γt ctx A_abs.projs
        ((loanHVs.drop A_abs.numInSlots).take A_abs.pendingProjLoansData.length) := by
      rw [hdrop_in, hpend_in_nil]; simp only [List.isEmpty, ↓reduceIte]; ipureintro; trivial
    have Hch_m_pf : ⊢@{IProp GF} absChildOutInputs ctx A_abs.absId A_abs.waitsOn
        (loanHVs.drop (A_abs.numInSlots + A_abs.pendingProjLoansData.length)) := by
      rw [hdrop_ch]; dsimp only [A_abs, absChildOutInputs]; ipureintro; trivial
    have Hch_shr_m_pf : ⊢@{IProp GF} absChildOutShrInputs ctx A_abs.absId A_abs.waitsOn := by
      dsimp only [A_abs, absChildOutShrInputs]; ipureintro; trivial
    have Hex_m_pf : ⊢@{IProp GF} extraInsEval ctx A_abs.absId []
        (appliedTable ++ (A_abs.allInSlotData ctx.edgeChildTys).zip loanHVs) := by
      dsimp only [extraInsEval, List.foldr]; ipureintro; trivial
    have Hex_shr_m_pf : ⊢@{IProp GF} extraShrEval ([] : List (AbsId × IProp GF)) := by
      dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    ihave Hpend_m := Hpend_m_pf
    ihave Hch_m := Hch_m_pf
    ihave Hch_shr_m := Hch_shr_m_pf
    ihave Hex_m := Hex_m_pf
    ihave Hex_shr_m := Hex_shr_m_pf
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A_abs.projs $$ [HshrIn_sym HpsIn]
    · iapply hprojs_shr_in.mpr; iapply hpshr_in; iframe HshrIn_sym HpsIn
    have hpre_main : loanHVs.length = (A_abs.allInSlotData ctx.edgeChildTys).length ∧
        ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in) :=
      ⟨hlen.trans hallIn_len.symm, hls_in⟩
    let emptyN : List (LLBC.Val × ShrList) := []
    ihave Hmain_arm := BI.and_elim_r $$ Hpure_and_main
    imod Hmain_arm $$ %loanHVs %emptyN %Φ_panic %Ψ %ls_in %hpre_main
      Hwp Hmut_ns Hpmut_in Hpend_m Hch_m Hch_shr_m Hpm Hres Hex_m Hex_shr_m Hreq HrawHeld Hpsh Hpsi
      with ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, _, _, _, _, HshrOut, Hpso, _, _⟩
    imodintro
    obtain ⟨hallOuts_len, hls_out⟩ := hout
    have hallOuts_eq : allOuts.length = borrowsOut.length + projMutOut.length := by
      rw [hallOuts_len, hallOut_len, hctx_ct]; simp
    have htake_all : allOuts.take A_abs.allOutSlotData.length = allOuts :=
      List.take_of_length_le (by rw [hallOut_len]; omega)
    have hdrop_mut : allOuts.drop borrowsOut.length =
        ((allOuts.take A_abs.allOutSlotData.length).take A_abs.numOutSlots).drop A_abs.numBorrowsMut := by
      rw [htake_all, hnumOut, hnumBor, List.take_of_length_le (by omega)]
    iexists allOuts
    isplitl []
    · ipureintro; simpa using hallOuts_eq
    iframe HΨ
    isplitl [Hbm]
    · rw [concreteAbsMutOutputs_eq_absMutBorrowOutputs_ns, hbor_mut]
      irevert Hbm
      rw [htake_all, hnumBor, hbor_mut, absMutBorrowOutputsNested_eq_stage1a hmut_out_noBor, hbor_slots]
      iintro Hbm
      iapply (absMutBorrowOutputs_map_eq_ns (k₁ := InitMutLeaf.ℓ_ext) (k₂ := InitMutLeaf.ℓ_pl)
        fun m hm => by
          obtain ⟨hm_m, hm_r⟩ := List.mem_filter.mp hm
          have hr_eq : m.ρ = r := beq_iff_eq.mp hm_r
          exact hL_mut m hm_m (hr_eq ▸ hne_r))
      iexact Hbm
    isplitl [Hpout]
    · rw [hdrop_mut]
      iapply (hpmut_out _ (by rw [htake_all, hnumOut, hnumBor, List.take_of_length_le (by omega), List.length_drop]; omega))
      rw [← hprojs_mut_out]; iexact Hpout
    ihave Hext_raw := Hwrap_out $$ %ls_out %hls_out HshrOut
    ihave Hpso' : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs $$ [Hpso]
    · iapply hprojs_shr_out.mp; iexact Hpso
    icases hpshr_out $$ Hpso' with ⟨Hsym_raw, HpsOut⟩
    isplitl [Hext_raw Hsym_raw]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append _ _).mpr
      iframe Hext_raw Hsym_raw
    · iexact HpsOut

private theorem concreteAbsInterpProjG_normalizeBackIn_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar}
    {τ_ret : Ty} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (htm_ret : TyMatchesLLBC τ_ret v_ret_llbc hv_ret)
    {projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpProjG (GF := GF) γt E r
        (llbcLoansAt r τ_ret v_ret_llbc) (llbcMutProjSlotsAt r τ_ret v_ret_llbc) projShrIn
        borrowsOut projMutOut projShrOut shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpProjG γt E r
        (llbcLoansAt r τ_ret v_ret_llbc) (llbcMutProjSlotsAt r τ_ret v_ret_llbc) projShrIn
        borrowsOut projMutOut projShrOut shrIn shrOut
        (normalizeBackIn (τ_ret.mutBorrowDataTysAt r) v_back) pureShr := by
  dsimp only [ConcreteAbsInterpProjG]
  iintro H
  isplit
  · iintro %hp Hshr
    icases BI.and_elim_l $$ H with Hl
    iapply Hl; ipureintro; exact hp; iexact Hshr
  · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp ⟨Hmut, Hpmut, Hshr, Hps⟩
    icases absMutLoanInputs_extract_dataValHasTy_ns $$ Hmut with ⟨Hmut', %hfa_loans⟩
    have hfa_take : List.Forall₂ DataValHasTy (loanHVs.take (llbcLoansAt r τ_ret v_ret_llbc).length)
        (τ_ret.directMutDataTysAt r) := by
      rw [← llbcLoansAt_map_eraseTyData_direct_ns htm_ret]; exact hfa_loans
    icases concreteProjMut_extract_dataValHasTy γt r (llbcMutProjSlotsAt r τ_ret v_ret_llbc)
        (loanHVs.drop (llbcLoansAt r τ_ret v_ret_llbc).length) $$ Hpmut with ⟨Hpmut', %hfa_proj⟩
    rw [llbcMutProjSlotsAt_map_giveBackDataTy htm_ret] at hfa_proj
    have hfa_all : List.Forall₂ DataValHasTy loanHVs (τ_ret.mutBorrowDataTysAt r) := by
      rw [← List.take_append_drop (llbcLoansAt r τ_ret v_ret_llbc).length loanHVs, Ty.mutBorrowDataTysAt]
      exact hfa_take.append hfa_proj
    rw [normalizeBackIn_of_forall2 v_back hfa_all]
    icases BI.and_elim_r $$ H with Hr
    iapply Hr $$ %loanHVs %Φ_panic %Ψ %hlen Hwp [Hmut' Hpmut' Hshr Hps]
    · iframe Hmut' Hpmut' Hshr Hps

private theorem bigSepL_zip_normalizeFinalBacks_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {htm_ret : TyMatchesLLBC fd_sym.retTy v_ret_llbc hv_ret}
    {arg_llbcs : List LLBC.Val}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {pureShr : Bool} :
    ∀ {rs : List RegionVar} {bs : List (BackClosure Eff)},
      rs.length = bs.length →
      ([∗list] p ∈ rs.zip bs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          (adtShrSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 pureShr) ⊢
      ([∗list] p ∈ rs.zip (rs.zip bs |>.map fun (r, b) => normalizeBackIn (fd_sym.retTy.mutBorrowDataTysAt r) b),
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          (adtShrSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 pureShr)
  | [], [], _ => .rfl
  | r :: rs, b :: bs, hlen => by
    simp only [List.zip_cons_cons, List.map_cons]
    iintro Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hhd]
    · iapply (concreteAbsInterpProjG_normalizeBackIn_ns htm_ret)
      iexact Hhd
    · iapply (bigSepL_zip_normalizeFinalBacks_ns (htm_ret := htm_ret) (Nat.succ.inj hlen))
      iexact Htl

private theorem bigSepL_zip_extract_backs_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {ρ : SemEnv Eff} {P : RegionVar → BackClosure Eff → IProp GF} :
    ∀ {absIds : List AbsId} {rs : List RegionVar},
      absIds.length = rs.length →
      ([∗list] p ∈ absIds.zip rs, ∃ v_back, ⌜ρ.getBack p.1 = some v_back⌝ ∗ P p.2 v_back) ⊢
      ∃ bs : List (BackClosure Eff),
        ⌜bs.length = rs.length ∧ lookupBacksITree ρ absIds = some bs⌝ ∗
        [∗list] q ∈ rs.zip bs, P q.1 q.2
  | [], [], _ => by
    iintro _; iexists []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    · dsimp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | id_r :: ids, r :: rs, hlen => by
    simp only [List.zip_cons_cons]
    iintro Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%b, %hb, Hhd⟩, Htl⟩
    icases bigSepL_zip_extract_backs_ns (Nat.succ.inj hlen) $$ Htl with ⟨%bs, %⟨hblen, hlook⟩, Hrest⟩
    iexists (b :: bs)
    isplitl []
    · ipureintro
      refine ⟨by simp [hblen], ?_⟩
      dsimp only [lookupBacksITree]; rw [hb, hlook]
    · simp only [List.zip_cons_cons]
      iapply BI.BigSepL.bigSepL_cons.mpr
      iframe Hhd Hrest

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false_ns {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) (r : RegionVar) (v : LLBC.Val) :
    llbcLoansAt r τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v <;> simp [llbcLoansAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ => simp [Ty.hasMutBorrows] at h
  | _ => cases v <;> rfl

private theorem funSpecPost_proj_finish_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hlen_p_sym : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    (hflat : (toSymbolicFunDecl fd).isStage1aFlatSig = Bool.true)
    (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (htm_ret : TyMatchesLLBC (toSymbolicFunDecl fd).retTy v_ret_llbc hv_ret)
    {vs_ret : PL.PLVal} (hsz_vs : vs_ret.length = fd.retTy.sizeof)
    {bs : List (BackClosure Eff)} (hlen_bs : bs.length = (toSymbolicFunDecl fd).regions.length)
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_match : ShrTokMatch shrRets (llbcShrLeaves (toSymbolicFunDecl fd).retTy v_ret_llbc hv_ret))
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      i.Ψ_itree (hv_ret, if (toSymbolicFunDecl fd).hasNonStaticMutSignature then
          normalizeFinalBacks (toSymbolicFunDecl fd) bs else []) -∗
      rawShrTokBag (GF := GF) γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          ((toSymbolicFunDecl fd).params.zip i.arg_llbcs |>.flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) -∗
      funSpecPostNested γt E i (.val vs_ret) := by
  have hflat_i : i.fd.isStage1aFlatSig = Bool.true := by rw [hi_fd]; exact hflat
  rw [funSpecPostNested_eq_funSpecPost γt E i hflat_i]
  have hpost_eq :
      funSpecPost γt E ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs,
        i.hlen_pls, i.Φ_panic, i.Ψ_itree⟩ (.val vs_ret) =
      funSpecPost γt E ⟨i.fnName, toSymbolicFunDecl fd, hi_fd ▸ i.hfd, i.arg_pls, i.arg_llbcs,
        i.arg_hvs, i.shrArgs, (by rw [← hi_fd]; exact i.hlen_pls), i.Φ_panic, i.Ψ_itree⟩ (.val vs_ret) := by
    obtain ⟨fnName, fd_i, hfd_i, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_panic, Ψ_itree⟩ := i
    dsimp only at hi_fd ⊢
    cases hi_fd
    rfl
  rw [hpost_eq]
  dsimp only [funSpecPost]
  rw [show (!(toSymbolicFunDecl fd).emitBack) = Bool.true from rfl]
  let bs_norm := normalizeFinalBacks (toSymbolicFunDecl fd) bs
  have hlen_norm : bs_norm.length = (toSymbolicFunDecl fd).regions.length := by
    simp [bs_norm, normalizeFinalBacks, hlen_bs]
  iintro Hown_ret HΨ Hraw Hconcs
  have hsz_sym : vs_ret.length = (toSymbolicFunDecl fd).retTy.sizeof := by
    have := sizeof_toLLBCTy (toSymbolicFunDecl fd).retTy
    dsimp only [toSymbolicFunDecl] at this ⊢
    rw [toLLBCTy_toSymbolicTy_eq_ns fd.retTy] at this
    exact hsz_vs.trans this
  have hfinish_list : ∀ {bs' : List (BackClosure Eff)},
      ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs',
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
          ((toSymbolicFunDecl fd).params.zip i.arg_llbcs |>.flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
      ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs',
        if (toSymbolicFunDecl fd).hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 (toSymbolicFunDecl fd).params i.arg_llbcs)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
    intro bs'
    cases hp : (toSymbolicFunDecl fd).hasProjSig
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff] at hp
      have hret_np : (toSymbolicFunDecl fd).retTy.hasProjTy = Bool.false := hp.1
      have hps_np : ∀ p ∈ (toSymbolicFunDecl fd).params, p.2.hasProjTy = Bool.false := fun p hpm =>
        Bool.eq_false_iff.mpr fun ht => absurd (List.any_eq_false.mp hp.2 p hpm) (by simp [ht])
      have hpm_r : ∀ r, llbcMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = [] := fun r =>
        llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret_np
      have hps_r : ∀ r, adtShrSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = [] := fun r =>
        adtShrSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret_np
      have hpm_p : ∀ r, ((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := fun r =>
        List.flatMap_eq_nil_iff.mpr fun q hq =>
          llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 (hps_np q.1 (List.of_mem_zip hq).1)
      have hps_p : ∀ r, ((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          (fun q => adtShrSlotsAt r q.1.2 q.2) = [] := fun r =>
        List.flatMap_eq_nil_iff.mpr fun q hq =>
          adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 (hps_np q.1 (List.of_mem_zip hq).1)
      have go_flat : ∀ (qs : List (RegionVar × BackClosure Eff)),
          ([∗list] p ∈ qs,
            ConcreteAbsInterpProjG (GF := GF) γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc) [] []
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2) [] []
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
          ([∗list] p ∈ qs,
            ConcreteAbsInterpG γt E
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
        intro qs
        induction qs with
        | nil => exact .rfl
        | cons x xs ih =>
          iintro Hlist
          icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hh, Ht⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hh]; · iapply concreteAbsInterpProjG_to_concreteAbsInterpG_ns; iexact Hh
          · iapply ih; iexact Ht
      simp only [hpm_r, hps_r, hpm_p, hps_p]
      exact go_flat _
    · simp only [↓reduceIte, llbcBorrowsOutListAt_eq_flatMap]; exact .rfl
  have hnoStaticReg : (toSymbolicFunDecl fd).regions.contains staticRegion = Bool.false :=
    FunDecl.regionsStaticWF_not_contains_static hwf_reg
  have hparamShape : ∀ p ∈ (toSymbolicFunDecl fd).params, p.2.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_params_staticShapeOk hwf_reg
  have hretShape : (toSymbolicFunDecl fd).retTy.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_ret_staticShapeOk hwf_reg
  cases hm : (toSymbolicFunDecl fd).hasNonStaticMutSignature
  · irevert HΨ; simp only [Bool.false_eq_true, ↓reduceIte]; iintro HΨ
    obtain ⟨hno_p, hno_ret⟩ := Bool.or_eq_false_iff.mp hm
    iexists v_ret_llbc, hv_ret, [], shrRets
    isplitl []
    · ipureintro
      exact ⟨hsz_sym, htm_ret.isLLBC, htm_ret.hasOuterLoan_false, htm_ret.sizeof_eq,
        htm_ret, rfl, hshr_match⟩
    iframe Hown_ret Hraw
    isplitl [HΨ]; · imodintro; iexact HΨ
    iapply hfinish_list
    have hunit : ∀ (rs : List RegionVar) (bs' : List (BackClosure Eff)),
        (∀ r ∈ rs, r ≠ staticRegion) →
        rs.length = bs'.length →
        ([∗list] p ∈ rs.zip bs',
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
        ([∗list] p ∈ rs.zip (rs.map fun _ => unitBackITree (Eff := Eff)),
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
      intro rs bs' hrs_ns hrl
      induction rs generalizing bs' with
      | nil => cases bs' with | nil => exact .rfl | cons => simp at hrl
      | cons r rs ih =>
        cases bs' with
        | nil => simp at hrl
        | cons b bs_tl =>
          have hne_r : r ≠ staticRegion := hrs_ns r (.head _)
          simp only [List.map_cons, List.zip_cons_cons]
          iintro Hlist
          icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]
          · have hl_ret : llbcLoansAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = [] :=
              llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hne_r v_ret_llbc hno_ret
            have hpm_ret : llbcMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = [] :=
              llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false v_ret_llbc hretShape hno_ret
            have hl_p : ((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                (fun q => llbcLoansAt r q.1.2 q.2) = [] :=
              List.flatMap_eq_nil_iff.mpr fun q hq =>
                llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hne_r q.2
                  (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1 |> Bool.eq_false_iff.mpr)
            have hpm_p : ((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] :=
              List.flatMap_eq_nil_iff.mpr fun q hq =>
                llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false q.2
                  (hparamShape q.1 (List.of_mem_zip hq).1)
                  (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1 |> Bool.eq_false_iff.mpr)
            dsimp only [ConcreteAbsInterpProjG]
            isplit
            · icases BI.and_elim_l $$ Hhd with Hl; iexact Hl
            · icases BI.and_elim_l $$ Hhd with Hl
              iintro %loanHVs %Φ_panic %Ψ %hlen Hwp ⟨Hmut, Hpmut, Hshr, Hpsi⟩
              have hlvs_nil : loanHVs = [] := by
                apply List.eq_nil_of_length_eq_zero
                rw [hlen, hl_ret, hpm_ret]; rfl
              subst hlvs_nil
              irevert Hwp
              dsimp only [LeanDev.ITree.Iris.wpMWith, unitBackITree]
              rw [LeanDev.ITree.Iris.wpWith_ret]
              iintro Hwp
              imod Hwp with HΨ_u
              ihave Hout : (|={E}=>
                  rawShrTokBag γt (shrTokAt r i.shrArgs) ∗
                  concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                    fun q => adtShrSlotsAt r q.1.2 q.2)) $$ [Hl Hshr Hpsi]
              · iapply Hl
                · ipureintro; rfl
                · iframe Hshr Hpsi
              imod Hout with ⟨Hshr_out, Hpsi_out⟩
              imodintro
              iexists ([] : List DataVal)
              isplitl []; · ipureintro; simp [hl_p, hpm_p]
              isplitl [HΨ_u]; · iexact HΨ_u
              isplitl []; · simp [hl_p, concreteAbsMutOutputs]; ipureintro; trivial
              isplitl []; · simp [hl_p, hpm_p, concreteProjMut]; ipureintro; trivial
              iframe Hshr_out Hpsi_out
          · iapply (ih bs_tl (fun r' hr' => hrs_ns r' (.tail _ hr')) (Nat.succ.inj hrl)); iexact Htl
    iapply (hunit (toSymbolicFunDecl fd).regions bs (fun _ hr => ne_staticRegion_of_mem_regions hnoStaticReg hr) hlen_bs.symm); iexact Hconcs
  · irevert HΨ; simp only [↓reduceIte]; iintro HΨ
    ihave Hconcs_n := bigSepL_zip_normalizeFinalBacks_ns (htm_ret := htm_ret) hlen_bs.symm $$ Hconcs
    have hnorm_eq : bs_norm =
        ((toSymbolicFunDecl fd).regions.zip bs |>.map fun (r, b) =>
          normalizeBackIn ((toSymbolicFunDecl fd).retTy.mutBorrowDataTysAt r) b) := by
      dsimp only [bs_norm, normalizeFinalBacks]
      simp [hlen_bs]
    irevert Hconcs_n; rw [← hnorm_eq]; iintro Hconcs_n
    iexists v_ret_llbc, hv_ret, bs_norm, shrRets
    isplitl []
    · ipureintro
      exact ⟨hsz_sym, htm_ret.isLLBC, htm_ret.hasOuterLoan_false, htm_ret.sizeof_eq,
        htm_ret, by simp [hlen_norm], hshr_match⟩
    iframe Hown_ret Hraw
    isplitl [HΨ]; · imodintro; iexact HΨ
    iapply hfinish_list; iexact Hconcs_n

private theorem ownAbsEntryNested_extract_qreq_dom_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ :=
  ownAbsEntryNested_extract_qreq_dom_static

private theorem projOutput_mem_loanShr_noInner_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ r ℓ w, .loanShr ℓ w ∈ (A r).1 → ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
  | _, _, _, .symbolic _ _ => ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
  | _, _, _, .pair h₀ h₁ _ =>
    let ih₀ := projOutput_mem_loanShr_noInner_ns h₀
    let ih₁ := projOutput_mem_loanShr_noInner_ns h₁
    ⟨fun ℓ => by simp [Val.containsLoanShr, ih₀.1 ℓ, ih₁.1 ℓ],
     fun r ℓ w hw ℓ' => by
       rcases List.mem_append.mp hw with hw₀ | hw₁
       · exact ih₀.2 r ℓ w hw₀ ℓ'
       · exact ih₁.2 r ℓ w hw₁ ℓ'⟩
  | _, _, _, .shared _ _ _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw ℓ' => by
      dsimp only at hw; simp only [List.mem_ite_nil_right] at hw
      rcases hw with ⟨_, hw⟩; rcases List.mem_cons.mp hw with h | h
      · cases h; exact Val.mkSym_containsLoanShr _ _ _
      · cases h⟩
  | _, _, _, .sharedUnfold _ _ _ hinner _ =>
    let ih := projOutput_mem_loanShr_noInner_ns hinner
    ⟨fun _ => rfl, fun r ℓ w hw ℓ' => by
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · split at hw₀
        · simp only [List.mem_singleton] at hw₀; cases hw₀; exact ih.1 ℓ'
        · cases hw₀
      · exact ih.2 r ℓ w hw₁ ℓ'⟩
  | _, _, _, .mut _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw _ => by
      dsimp only at hw; simp only [List.mem_ite_nil_right] at hw
      rcases hw with ⟨_, hw⟩; rcases List.mem_cons.mp hw with h | h <;> cases h⟩
  | _, _, _, .symProj _ _ _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw _ => by
      dsimp only at hw; split at hw <;> cases hw⟩

private theorem projOutput_val_noLoanMut_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → activeLoanMutTys v = []
  | _, _, _, .symbolic _ _ | _, _, _, .shared _ _ _ _ _
  | _, _, _, .sharedUnfold _ _ _ _ _ | _, _, _, .mut _ _ _
  | _, _, _, .symProj _ _ _ _ _ => rfl
  | _, _, _, .pair h₀ h₁ _ => by
    simp [activeLoanMutTys, projOutput_val_noLoanMut_ns h₀, projOutput_val_noLoanMut_ns h₁]

theorem retProjOutput_mut_noBor_ns {Ω₀ : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω₀ τ v A → ∀ r w, w ∈ (A r).1 →
      ∀ ℓ τ', w = .loanMut ℓ τ' → τ'.hasBorrows = Bool.false
  | _, _, _, .symbolic _ _, _, _, h, _, _, _ => by cases h
  | _, _, _, .pair h₀ h₁ _, r, w, hw, ℓ, τ', hwe => by
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact retProjOutput_mut_noBor_ns h₀ r w hw₀ ℓ τ' hwe
    · exact retProjOutput_mut_noBor_ns h₁ r w hw₁ ℓ τ' hwe
  | _, _, _, .shared _ _ _ _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw
    simp only [List.mem_ite_nil_right] at hw
    rcases hw with ⟨_, hw⟩
    rcases List.mem_cons.mp hw with rfl | hnil
    · cases hwe
    · cases hnil
  | _, _, _, .sharedUnfold _ _ _ hinner _, r, w, hw, ℓ, τ', hwe => by
    rcases List.mem_append.mp hw with h0 | h1
    · split at h0
      · simp only [List.mem_singleton] at h0; cases h0.symm.trans hwe
      · cases h0
    · exact retProjOutput_mut_noBor_ns hinner r w h1 ℓ τ' hwe
  | _, _, _, .mut hnb _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw
    simp only [List.mem_ite_nil_right] at hw
    rcases hw with ⟨_, hw⟩
    rcases List.mem_cons.mp hw with rfl | hnil
    · cases hwe; exact hnb
    · cases hnil
  | _, _, _, .symProj _ _ _ _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw; split at hw <;> cases hw

theorem projOutput_hasNoNestedMut_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.hasNestedMut = Bool.false
  | _, _, _, .symbolic hnb _ => hasNestedMut_eq_false_of_hasBorrows_false hnb
  | _, _, _, .pair h₀ h₁ _ => by
    dsimp only [Ty.hasNestedMut]
    rw [projOutput_hasNoNestedMut_ns h₀, projOutput_hasNoNestedMut_ns h₁]
  | _, _, _, .shared hflat _ _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut_ns _ hflat
  | _, _, _, .sharedUnfold _ hunf _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut_ns _ (Ty.canUnfoldShared_flatMut hunf)
  | _, _, _, .mut hnb _ _ => by
    simp only [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false hnb, hnb,
      Bool.false_and, Bool.false_or]
  | _, _, _, .symProj _ hflat _ _ _ => by
    exact hasNestedMut_eq_false_of_flatMut_ns _ hflat

theorem finalSym_mk_exit_to_funSpecPostNested_extract {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (_hi_fd : i.fd = toSymbolicFunDecl fd)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup)
    (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs
      i.shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF Ω₁ ρ₁) :
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁ ρ₁
      (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (bs : List (BackClosure Eff))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            TyMatchesLLBC (toSymbolicFunDecl fd).retTy v_ret_llbc hv_ret ∧
            ShrTokMatch shrRets (llbcShrLeaves (toSymbolicFunDecl fd).retTy v_ret_llbc hv_ret) ∧
            (if (toSymbolicFunDecl fd).retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog (toSymbolicFunDecl fd).retVar) = some hv_ret) ∧
            bs.length = (toSymbolicFunDecl fd).regions.length ∧
            lookupBacksITree ρ₁ absIds = some bs⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs,
            ConcreteAbsInterpProjG (GF := GF) γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (LeanDev.ITree.Iris.pureShrM GF Eff))) := by
  let fd_sym := toSymbolicFunDecl fd
  have hlen_abs : absIds.length = fd_sym.regions.length := InitSym.regions_length hinit
  have hnd_abs : absIds.Nodup := InitSym.absIds_nodup hinit
  obtain ⟨hmap_m, hmap_s⟩ := InitParamsBundle.maps_agree_ns hb hdisjExt
  cases hfinal with
  | mkNested hnest_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hnest_ne
  | @mk v_out A_out_ret A_sig staticId hret₀ hret' hA_sig _ hout hstaticDisj hnoStaticReg hretShape =>
    let A_sig_main : List RegionAbs := (absIds.zip fd_sym.regions).map (fun p =>
      RegionAbs.mk p.1 [p.2] ((A_out_ret p.2).1 ++ (A_ext p.2).1)
        ((A_out_ret p.2).2 ++ (A_ext p.2).2) [] [] Bool.false)
    have hA_sig' : A_sig = A_sig_main ++ mkStaticOutAbs staticId (A_out_ret staticRegion).1 := by
      rw [hA_sig]
      exact congrArg (· ++ mkStaticOutAbs staticId (A_out_ret staticRegion).1)
        (List.map_congr_left fun p _ => rfl)
    have hret_out : ProjOutputNested Ω' fd_sym.retTy v_out A_out_ret (fun _ => []) :=
      ProjOutputNested.base hret'
    have hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret r).1 →
        ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals := by
      intro r ℓ v hm
      by_cases hst : r = staticRegion
      · subst hst
        exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_ret staticRegion).1, projs := [] },
          hA_sig' ▸ List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hm), hm⟩
      · have hr_mem : r ∈ fd_sym.regions :=
          mem_regions_of_allRegions_ne_static
            (FunDecl.regionsStaticWF_ret_nonStaticRegions hwf_reg)
            (projOutput_mem_allRegions_ns hret₀ hm) hst
        obtain ⟨idx_r, hidx_r, hr_eq⟩ := List.getElem_of_mem hr_mem
        have hidx_a : idx_r < absIds.length := hlen_abs.symm ▸ hidx_r
        refine ⟨RegionAbs.mk (absIds[idx_r]'hidx_a) [r] ((A_out_ret r).1 ++ (A_ext r).1)
            ((A_out_ret r).2 ++ (A_ext r).2) [] [] Bool.false, ?_, List.mem_append_left _ hm⟩
        rw [hA_sig']
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx_r) (by simp [List.length_zip]; omega)
        have hz' : (absIds[idx_r]'hidx_a, r) ∈ absIds.zip fd_sym.regions := by
          rw [← hr_eq]
          simpa [List.getElem_zip] using hz
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(absIds[idx_r]'hidx_a, r), hz', rfl⟩)
    have hfinal' : FinalSym fd_sym absIds A_ext Ω₀ Ω' (fd_sym.finalSymState v_out A_sig) :=
      .mk hret₀ hret' hA_sig hnested hout hstaticDisj hnoStaticReg hretShape
    iintro Hst
    imod (finalSym_nested_env_ret_extract (_paramVals := paramVals) hnodupVars hfinal' hret_out hA_ret_mem
        hb.symBs_ext_nodup hb_len hl_loc_len hrwf₁) $$ Hst with
      ⟨%bvs, %v_ret_llbc, %hv_ret, %L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool,
        %edges, %shrRets, %muts_ret, %shrs_ret, %symBs_ret, %nestedSymBs_ret,
        %⟨hbvs_fst, hS_ext, hb_ret, hls_nd, hcov_pool, hshr_a, hqt, hL_ext, hS_ext_map,
          hedges, hfout_dom, hret_cond, hret_mut, hret_shr, hchildTys, _⟩,
        Hbvs, Hret_pt, Hraw_ret, Hpool, Habs⟩
    have hedges_nil : edges = [] := by
      cases hedges_eq : edges with
      | nil => rfl
      | cons e es =>
        exfalso
        obtain ⟨_, ⟨C, hC_mem, _, hC_waits⟩⟩ := hedges e (hedges_eq ▸ .head _)
        rw [FunDecl.finalSymState_abs, hA_sig'] at hC_mem
        rcases List.mem_append.mp hC_mem with hCm | hCs
        · rcases List.mem_map.mp hCm with ⟨_, _, rfl⟩
          cases hC_waits
        · dsimp only [mkStaticOutAbs] at hCs; split at hCs
          · cases hCs
          · simp only [List.mem_singleton] at hCs; subst hCs; cases hC_waits
    have heo : edgesExtraOuts (GF := GF) [] = fun _ => [] := funext edgesExtraOuts_nil
    have hei : edgesExtraIns (GF := GF) [] = fun _ => [] := funext edgesExtraIns_nil
    have heso : edgesExtraShrOuts (GF := GF) [] = fun _ => [] := funext edgesExtraShrOuts_nil
    have hesi : edgesExtraShrIns (GF := GF) [] = fun _ => [] := funext edgesExtraShrIns_nil
    irevert Habs; rw [hedges_nil, heo, hei, heso, hesi]; iintro Habs
    have hA_main_ids : A_sig_main.map RegionAbs.absId = absIds := by
      dsimp only [A_sig_main]
      rw [List.map_map]
      have heq_map : (RegionAbs.absId ∘ fun (p : AbsId × RegionVar) =>
          RegionAbs.mk p.1 [p.2] ((A_out_ret p.2).1 ++ (A_ext p.2).1)
            ((A_out_ret p.2).2 ++ (A_ext p.2).2) [] [] Bool.false) = Prod.fst := rfl
      rw [heq_map, List.map_fst_zip (Nat.le_of_eq hlen_abs)]
    have hA_nd : (A_sig.map RegionAbs.absId).Nodup := by
      rw [hA_sig']
      exact nodup_absId_append_mkStaticOutAbs (hA_main_ids ▸ hnd_abs)
        (fun A hA heq => hstaticDisj (heq ▸ hA_main_ids ▸ List.mem_map_of_mem hA))
    have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext := by
      intro e_r her e_i hei hne_i heq
      have h_ext_q : shrExtFullFold paramShrs.flatten e_i.ℓ_ext = some e_i.q.toShrFrac :=
        shrExtFullFold_apply_mem_nonStatic hb.shrs_ext_nodup hei hne_i
      have hncls := (hqt e_i.ℓ_ext e_i.q.toShrFrac h_ext_q).2.1
      obtain ⟨A_r, hA_m, hw_m⟩ := hA_ret_mem e_r.ρ e_r.ℓ_ret e_r.v_in
        ((hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩))
      have hcls : (fd_sym.finalSymState v_out A_sig).containsLoanShr e_r.ℓ_ret :=
        .inr ⟨A_r, by rw [FunDecl.finalSymState_abs]; exact hA_m, by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr
            ⟨.loanShr e_r.ℓ_ret e_r.v_in, hw_m, by simp [Val.containsLoanShr]⟩⟩
      exact hncls (heq ▸ hcls)
    have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
        (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
        (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := fun r w hw => by
      rcases (hb.ext_mem r w).mp hw with h | ⟨m, _, _, rfl⟩
      · exact .inl h
      · exact .inr ⟨m.ℓ_ext, m.τ, rfl⟩
    have hB_shape : ∀ B ∈ A_sig,
        (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip fd_sym.regions ∧ B.absId = id_b ∧
          ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
            ∃ w ∈ (A_out_ret r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
        (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := by
      intro B hB
      rw [hA_sig'] at hB
      rcases List.mem_append.mp hB with hBm | hBs
      · rcases List.mem_map.mp hBm with ⟨⟨id_b, r_b⟩, hz, rfl⟩
        exact .inl ⟨id_b, r_b, hz, rfl, fun ℓ hc => List.any_eq_true.mp hc⟩
      · exact .inr (containsTopBorrowShrRes_false_of_staticWF
          (mkStaticOutAbs_staticWF (hret'.staticRegion_spec hretShape).2 B hBs).2)
    have hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∃ A ∈ A_sig, A.absId = id_r := by
      intro id_r r hz
      refine ⟨RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
          ((A_out_ret r).2 ++ (A_ext r).2) [] [] Bool.false, ?_, rfl⟩
      rw [hA_sig']; exact List.mem_append_left _ (List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩)
    obtain ⟨hfa_ret, hrf_in, hfa_in⟩ := finalSym_absFrac_values_gen hb_ret hb.shrs_ext_nodup
      hext_shr_mem hlen_abs hnd_abs hnodupReg hnoStaticReg hdisj_ri hA_nd hfout_dom hB_shape hmain_mem
    have hnd_pairs_r : ((absIds.zip fd_sym.regions).map Prod.snd).Nodup := by
      rw [List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)]; exact hnodupReg
    have hle_split : ∀ p ∈ absIds.zip fd_sym.regions, ∀ ℓ,
        optQpLe (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1 ℓ) (f_pool ℓ) := by
      intro ⟨id_r, r⟩ hz ℓ
      dsimp only [regionPoolInFrac]
      by_cases hm_ret : ℓ ∈ ((shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret)
      · simp only [hm_ret, ↓reduceIte]
        rcases List.mem_map.mp hm_ret with ⟨e, he_f, he_ℓ⟩
        rcases List.mem_filter.mp he_f with ⟨he_ret, hr_e⟩
        subst he_ℓ
        have hAr_m : RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
            ((A_out_ret r).2 ++ (A_ext r).2) [] [] Bool.false ∈ A_sig := by
          rw [hA_sig']; exact List.mem_append_left _ (List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩)
        have hcls : (RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
            ((A_out_ret r).2 ++ (A_ext r).2) [] [] Bool.false).containsLoanShr e.ℓ_ret = Bool.true := by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr
            ⟨.loanShr e.ℓ_ret e.v_in,
              List.mem_append_left _ ((hb_ret.out_mem r _).mpr (.inl ⟨e, he_ret, beq_iff_eq.mp hr_e, rfl⟩)),
              by simp [Val.containsLoanShr]⟩
        have hle := hshr_a e.ℓ_ret _ hAr_m hcls
        have hnd_ret_r : ((shrs_ret.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret).Nodup :=
          (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hb_ret.shrs_nodup
        have hfold_eq : retShrFold (shrs_ret.filter fun x => x.ρ == r) e.ℓ_ret =
            retShrFold shrs_ret e.ℓ_ret := by
          rw [retShrFold_apply hnd_ret_r, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret_r he_f,
            retShrFold_apply hb_ret.shrs_nodup, list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup he_ret]
        rw [hfa_ret e he_ret, optQpAdd_none_right] at hle
        rw [hfold_eq]
        exact optQpLe_optQpSub hle
      · simp only [hm_ret, ↓reduceIte]
        by_cases hm_ext : ℓ ∈ ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
        · simp only [hm_ext, ↓reduceIte]; exact optQpLe_refl _
        · simp only [hm_ext, ↓reduceIte]; exact optQpLe_none _
    ihave Hpools := shrTokBag_split_regions_ns hls_nd hcov_pool hb_ret.shrs_nodup hb.shrs_ext_nodup
      hdisj_ri hnd_pairs_r (fun p hp => ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hp).2)
      hle_split $$ Hpool
    irevert Habs; rw [hA_sig']; iintro Habs
    ihave Habs := ownAbsListNested_drop_mkStaticOutAbs $$ Habs
    irevert Habs; dsimp only [A_sig_main]; unfold OwnAbsListNested; rw [BI.BigSepL.bigSepL_map]; iintro Habs
    have hnn_ret : fd_sym.retTy.hasNestedMut = Bool.false := projOutput_hasNoNestedMut_ns hret'
    have hmut_ret_noBor : ∀ m ∈ muts_ret, m.τ.hasBorrows = Bool.false := fun m hm =>
      retProjOutput_mut_noBor_ns hret' m.ρ _ ((hb_ret.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩))
        m.ℓ_ret m.τ rfl
    have hA_out_noBor : ∀ r w, w ∈ (A_out_ret r).1 → activeBorrowMutTys w = [] := fun r w hw => by
      rcases (hb_ret.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · dsimp only [activeBorrowMutTys]
        exact List.eq_nil_of_length_eq_zero
          ((activeBorrowMutTys_length_ns e.v_in).trans
            ((Val.activeBorrowsMutData_length e.v_in).symm.trans (by rw [hb_ret.v_in_noBorrowMut e he]; rfl)))
      · simp [activeBorrowMutTys]
    have hA_ext_noLoan : ∀ r w, w ∈ (A_ext r).1 → activeLoanMutTys w = [] := fun r w hw => by
      rcases (hb.ext_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨m, _, _, rfl⟩ <;> simp [activeLoanMutTys]
    have hprojs_ret_only : ∀ r p, p ∈ (A_out_ret r).2 → ∃ σ τ, p = .projLoans σ τ [r] := fun r p hp => by
      obtain ⟨b, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r p).mp hp
      exact ⟨b.σ, b.τ, rfl⟩
    have hprojs_ext_only : ∀ r p, p ∈ (A_ext r).2 → ∃ σ τ, p = .projBorrows σ τ [r] := fun r p hp => by
      rw [hb.ext_projs_eq] at hp
      rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
      exact ⟨b.σ_ext, b.τ, rfl⟩
    have hdisj_A_shr : ∀ r, r ≠ staticRegion → ∀ w, w ∈ (A_out_ret r).1 ++ (A_ext r).1 →
        ∀ e ∈ paramShrs.flatten, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false := fun r hne_r w hw e hei hr_e => by
      rcases List.mem_append.mp hw with hw_out | hw_ext
      · rcases (hb_ret.out_mem r w).mp hw_out with ⟨er, her, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · have hne := hdisj_ri er her e hei (hr_e.symm ▸ hne_r)
          have hno := (projOutput_mem_loanShr_noInner_ns hret').2 r er.ℓ_ret er.v_in hw_out e.ℓ_ext
          simp [Val.containsLoanShr, hno]
          exact fun heq => hne heq.symm
        · rfl
      · rcases (hb.ext_mem r w).mp hw_ext with ⟨ei, _, _, rfl⟩ | ⟨m, _, _, rfl⟩ <;> rfl
    have hctx_ct : ∀ p ∈ absIds.zip fd_sym.regions, ctx₁.childTys p.1 = [] := fun p hp => by
      have hP := hchildTys
        (RegionAbs.mk p.1 [p.2] ((A_out_ret p.2).1 ++ (A_ext p.2).1)
          ((A_out_ret p.2).2 ++ (A_ext p.2).2) [] [] Bool.false)
        (by rw [hA_sig']; exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      simp [NestedResCtx.childTys, hP.2.2.2, RegionAbs.consumers]
    have Hloop : ∀ (qs : List (AbsId × RegionVar)),
        (∀ p ∈ qs, p ∈ absIds.zip fd_sym.regions) →
        ([∗list] x ∈ qs, OwnAbsEntryNested (GF := GF) (Eff := Eff) γt E L S S_sym ρ₁ ctx₁
            (fracsAbsReq x.1) (fracsAbsOut x.1)
            (RegionAbs.mk x.1 [x.2] ((A_out_ret x.2).1 ++ (A_ext x.2).1)
              ((A_out_ret x.2).2 ++ (A_ext x.2).2) [] [] Bool.false) [] []) ∗
          ([∗list] x ∈ qs, shrTokBag γt L S
            (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool x.2 x.1)
            (regionPoolInLs shrs_ret paramShrs.flatten x.2)) ⊢
          [∗list] p ∈ qs, ∃ v_back, ⌜ρ₁.getBack p.1 = some v_back⌝ ∗
            ConcreteAbsInterpProjG (GF := GF) γt E p.2
              (llbcLoansAt p.2 fd_sym.retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.2 fd_sym.retTy v_ret_llbc)
              (adtShrSlotsAt p.2 fd_sym.retTy v_ret_llbc)
              (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.2 q.1.2 q.2))
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.2 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.2 q.1.2 q.2)
              (shrTokAt p.2 shrRets) (shrTokAt p.2 i.shrArgs) v_back (LeanDev.ITree.Iris.pureShrM GF Eff) := by
          intro qs
          induction qs with
          | nil => intro _; iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
          | cons hd tl ih =>
            rcases hd with ⟨id_r, r⟩
            intro hmem
            have hz : (id_r, r) ∈ absIds.zip fd_sym.regions := hmem (id_r, r) (.head _)
            iintro ⟨Habs_l, Hpool_l⟩
            icases BI.BigSepL.bigSepL_cons.mp $$ Habs_l with ⟨Habs_hd, Habs_tl⟩
            icases BI.BigSepL.bigSepL_cons.mp $$ Hpool_l with ⟨Hpool_hd, Hpool_tl⟩
            icases ownAbsEntryNested_extract_qreq_dom_ns $$ Habs_hd with ⟨Habs_hd, %hqreq_dom⟩
            have hret_nmp_r : llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
              llbcNestedRetMutProjSlotsAt_eq_nil_of_hasNestedMut_false_ns hnn_ret
            have hret_nas_r : llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
              llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false hnn_ret
            have hshr_perm_in : (shrTokAt r shrRets).Perm
                (((shrs_ret.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
                  shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) := by
              have h1 := shrTokAt_perm r hb_ret.shrRets_perm
              rw [shrTokAt_append_ns] at h1
              simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
            have hshr_perm_out : (shrTokAt r i.shrArgs).Perm
                (((paramShrs.flatten.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
                  shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) := by
              have h1 := shrTokAt_perm r hb.shrArgs_perm
              rw [shrTokAt_append_ns] at h1
              simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
            have hreq_le : ∀ ℓ, optQpLe (fracsAbsReq id_r ℓ)
                (FracMap.add (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_r)
                  (retShrFold (shrs_ret.filter fun e => e.ρ == r)) ℓ) := by
              intro ℓ
              cases hq : fracsAbsReq id_r ℓ with
              | none => exact optQpLe_none _
              | some qr =>
                have hcls : (RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
                    ((A_out_ret r).2 ++ (A_ext r).2) [] [] Bool.false).containsLoanShr ℓ = Bool.true :=
                  hqreq_dom ℓ (by rw [hq]; rfl)
                dsimp only [RegionAbs.containsLoanShr] at hcls
                obtain ⟨w, hw_mem, hw_cls⟩ := List.any_eq_true.mp hcls
                have hℓ_ret : ℓ ∈ ((shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret) := by
                  rcases List.mem_append.mp hw_mem with hw_o | hw_e
                  · rcases (hb_ret.out_mem r w).mp hw_o with ⟨er, her, hr_er, rfl⟩ | ⟨m, _, _, rfl⟩
                    · have hno := (projOutput_mem_loanShr_noInner_ns hret').2 r er.ℓ_ret er.v_in hw_o ℓ
                      have h_eq_ℓ : ℓ = er.ℓ_ret := by
                        simpa [Val.containsLoanShr, hno] using hw_cls
                      subst h_eq_ℓ
                      exact List.mem_map.mpr ⟨er, List.mem_filter.mpr ⟨her, beq_iff_eq.mpr hr_er⟩, rfl⟩
                    · cases hw_cls
                  · rcases (hb.ext_mem r w).mp hw_e with ⟨ei, _, _, rfl⟩ | ⟨m, _, _, rfl⟩ <;> cases hw_cls
                dsimp only [FracMap.add, regionPoolInFrac]
                simp only [hℓ_ret, ↓reduceIte, ← hq]
                change optQpLe (fracsAbsReq id_r ℓ)
                  (optQpAdd (optQpSub (fracsAbsReq id_r ℓ) (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ))
                    (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ))
                rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
                intro p
                change ((optToNFrac (fracsAbsReq id_r ℓ)).fn p).val ≤
                  (Qnn.sub ((optToNFrac (fracsAbsReq id_r ℓ)).fn p)
                      ((optToNFrac (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ)).fn p) +
                    (optToNFrac (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ)).fn p).val
                by_cases hlt : ((optToNFrac (retShrFold (shrs_ret.filter fun e => e.ρ == r) ℓ)).fn p).val <
                    ((optToNFrac (fracsAbsReq id_r ℓ)).fn p).val
                · simp [Qnn.sub, hlt]; grind
                · simp [Qnn.sub, hlt]; grind
            have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hz).2
            iapply BI.BigSepL.bigSepL_cons.mpr
            isplitl [Habs_hd Hpool_hd]
            · iapply (ownAbsEntryNested_to_concreteProjG_ns (hctx_ct (id_r, r) hz) hne_r rfl
                (hA_out_noBor r) (hA_ext_noLoan r) (hb_ret.mut_llbc r) (hb_ret.mut_out r)
                hmut_ret_noBor (hb.mut_llbc r) (hb.mut_ext r)
                (fun m hm hne_m => hL_ext m.ℓ_ext m.ℓ_pl ((hmap_m m hm).2.2.1 hne_m)) hb.mut_noBor
                (hprojs_ret_only r) (hprojs_ext_only r)
                (fun hvs hlen => by
                  have h1 := hret_mut r hvs (.inr hret_nmp_r)
                  dsimp only [fd_sym] at h1 hret_nmp_r hlen ⊢
                  rw [hret_nmp_r, List.append_nil] at h1
                  exact h1 hlen)
                (by
                  have h1 := hret_shr r
                  dsimp only [fd_sym] at h1 hret_nas_r ⊢
                  rw [hret_nas_r, List.append_nil] at h1
                  exact h1)
                (hpmut_ext r S_sym hS_ext) (hpshr_ext r S_sym hS_ext)
                hshr_perm_in hshr_perm_out hreq_le
                (fun e hei hr_e => by
                  have hne_e : e.ρ ≠ staticRegion := hr_e.symm ▸ hne_r
                  dsimp only [regionPoolInFrac]
                  have hnot_ret : e.ℓ_ext ∉ ((shrs_ret.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
                    intro hm
                    rcases List.mem_map.mp hm with ⟨er, her_f, her_eq⟩
                    exact hdisj_ri er (List.mem_filter.mp her_f).1 e hei hne_e her_eq
                  have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
                    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hr_e⟩, rfl⟩
                  simp only [hnot_ret, ↓reduceIte, hmem_ext]
                  have h_ext_q : shrExtFullFold paramShrs.flatten e.ℓ_ext = some e.q.toShrFrac :=
                    shrExtFullFold_apply_mem_nonStatic hb.shrs_ext_nodup hei hne_e
                  have hft := (hqt e.ℓ_ext e.q.toShrFrac h_ext_q).2.2
                  rw [hrf_in e hei hne_e, hfa_in id_r r hz e hei hr_e] at hft
                  simpa [optQpAdd] using hft)
                hb_ret.shr_LS hb_ret.shrs_nodup
                (fun e hei hne_e => ⟨hL_ext e.ℓ_ext e.ℓ_pl ((hmap_s e hei).2.2.1 hne_e),
                  hS_ext_map e.ℓ_ext (e.u_pl, e.hv) ((hmap_s e hei).2.2.2.2.2.2.1 hne_e)⟩)
                hb.shrs_ext_nodup hdisj_ri
                (by
                  have h1 := hb_ret.projLoans_len r
                  dsimp only [fd_sym] at hret_nmp_r ⊢
                  rw [hret_nmp_r, List.append_nil] at h1
                  exact h1)
                (hb.projBorrows_len r)
                (hdisj_A_shr r hne_r))
              iframe Habs_hd Hpool_hd
            · iapply ih (fun q hq => hmem q (.tail _ hq)); iframe Habs_tl Hpool_tl
    ihave Hconcs_zip := Hloop (absIds.zip fd_sym.regions) (fun _ h => h) $$ [Habs Hpools]
    · iframe Habs Hpools
    icases bigSepL_zip_extract_backs_ns (P := fun r b =>
        ConcreteAbsInterpProjG (GF := GF) γt E r
          (llbcLoansAt r fd_sym.retTy v_ret_llbc)
          (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
          (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
          (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2))
          ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          (shrTokAt r shrRets) (shrTokAt r i.shrArgs) b (LeanDev.ITree.Iris.pureShrM GF Eff))
      hlen_abs $$ Hconcs_zip with ⟨%bs, %⟨hblen, hlook⟩, Hconcs⟩
    iapply LLBC.Iris.LUpd_intro
    iexists bvs, v_ret_llbc, hv_ret, bs, shrRets
    isplitl []
    · ipureintro
      refine ⟨hbvs_fst, hb_ret.ty_match, ?_, hret_cond, hblen, hlook⟩
      have hne_ret : fd_sym.retTy.hasNestedMut = Bool.false := hnn_ret
      have hs := hb_ret.shr_match
      dsimp only [fd_sym] at hne_ret ⊢
      rw [llbcShrLeavesNested_eq_of_hasNestedMut_false hne_ret hb_ret.ty_match] at hs
      exact hs
    iframe Hbvs Hret_pt Hraw_ret Hconcs

private theorem projOutputList_hasNoNestedMut_ns {Ω : State} :
    ∀ {τs : List Ty} {vs : List Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutputList Ω τs vs A → ∀ τ ∈ τs, τ.hasNestedMut = Bool.false
  | [], _, _, .nil, _, h => by cases h
  | _ :: _, _, _, .cons h₀ h₁ _, τ, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact projOutput_hasNoNestedMut_ns h₀
    · exact projOutputList_hasNoNestedMut_ns h₁ τ htl

theorem finalSym_mk_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup)
    (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs
      i.shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    {S_out : List (Outcome × State)} {K_out : List (ContITree Eff (FnRetData Eff))}
    (hlen_SK : S_out.length = K_out.length)
    (hexit : ∀ (idx : Nat) (hidx : idx < S_out.length),
      (S_out[idx]).1 = .panic ∨
      ((S_out[idx]).1 = .ret ∧ ∃ Ω₁,
        FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ (S_out[idx]).2 Ω₁ ∧
        Nonempty (StateRelITree (S_out[idx]).2 Ω₁ (finalContITree (toSymbolicFunDecl fd) absIds)
          (K_out[idx]'(hlen_SK ▸ hidx)))))
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ∀ w,
      BranchNestedInvPost CtxInv γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtx symBs)
        S_out K_out i.Φ_panic i.Ψ_itree w ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val w))
        st E (funSpecPostNested γt E i) := by
  intro w
  dsimp only [BranchNestedInvPost]
  iintro Hbr
  icases Hbr with (⟨%hw, Hpanic⟩ | ⟨%idx, %hi, %hk, %ρ', %ctx', %⟨hw_eq, hnot_panic, hrwf', hctx'⟩, Hfr, Hwp⟩)
  · subst hw
    iapply LLBC.Iris.lwp_callWrap_panic
    iintro !>
    dsimp only [funSpecPostNested]
    imodintro
    iexact Hpanic
  · rcases hexit idx hi with hp_eq | ⟨hr_eq, Ω₁, hfinal, ⟨hrel⟩⟩
    · exact absurd hp_eq hnot_panic
    · have hw_ret : w = .eff .ret := by rw [hw_eq, hr_eq]; rfl
      subst hw_ret
      iapply LLBC.Iris.LUpd_lwp
      imod (hstateRel hsub hrel hrwf' hctx') $$ Hfr Hwp with ⟨%ρ₁, %ctx₁, %⟨hrwf₁, _⟩, Hfr₁, Hwp₁⟩
      imod (finalSym_mk_exit_to_funSpecPostNested_extract hi_fd hinit hfinal hnested
          hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt hb_len hl_loc_len hrwf₁)
          $$ Hfr₁ with ⟨%bvs, %v_ret_llbc, %hv_ret, %bs, %shrRets,
            %⟨hbvs_fst, htm_ret, hsm_ret, hret_cond, hblen, hlook⟩,
            Hbvs, Hret_pt, Hraw_ret, Hconcs⟩
      have hcont_eq : finalContITree (toSymbolicFunDecl fd) absIds ρ₁ =
          LeanDev.ITree.ITree.ret (hv_ret,
            if (toSymbolicFunDecl fd).hasNonStaticMutSignature then
              normalizeFinalBacks (toSymbolicFunDecl fd) bs
            else []) := by
        dsimp only [finalContITree]
        cases hu : (toSymbolicFunDecl fd).retTy == .unit <;>
          simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret_cond ⊢
        · simp [hret_cond]
          cases hm : (toSymbolicFunDecl fd).hasNonStaticMutSignature <;> simp [hlook]
        · subst hret_cond
          simp
          cases hm : (toSymbolicFunDecl fd).hasNonStaticMutSignature <;> simp [hlook]
      have hwp_ret_eq :
          LeanDev.ITree.Iris.wpMWith E i.Φ_panic (finalContITree (toSymbolicFunDecl fd) absIds ρ₁) i.Ψ_itree =
          iprop(|={E}=> i.Ψ_itree (hv_ret,
            if (toSymbolicFunDecl fd).hasNonStaticMutSignature then
              normalizeFinalBacks (toSymbolicFunDecl fd) bs
            else [])) := by
        rw [hcont_eq]; exact LeanDev.ITree.Iris.wpWith_ret _ _
      irevert Hwp₁; rw [hwp_ret_eq]; iintro Hwp₁
      ihave Hwp_lup : LLBC.Iris.LUpd γt E (i.Ψ_itree (hv_ret,
          if (toSymbolicFunDecl fd).hasNonStaticMutSignature then
            normalizeFinalBacks (toSymbolicFunDecl fd) bs
          else [])) $$ [Hwp₁]
      · iapply LLBC.Iris.fupd_LUpd; iexact Hwp₁
      imod Hwp_lup with HΨ
      have hconcs_lift : ∀ (qs : List (RegionVar × BackClosure Eff)),
          ([∗list] p ∈ qs,
            ConcreteAbsInterpProjG (GF := GF) γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (LeanDev.ITree.Iris.pureShrM GF Eff)) ⊢
          ([∗list] p ∈ qs,
            ConcreteAbsInterpProjG (GF := GF) γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
        intro qs
        rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
        · induction qs with
          | nil => exact .rfl
          | cons q qs ih =>
            iintro H
            icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
            iapply BI.BigSepL.bigSepL_cons.mpr
            isplitl [Hhd]
            · dsimp only [ConcreteAbsInterpProjG]
              isplit
              · iintro _ _
                imodintro
                rw [hnil]
                isplitl []
                · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
                · iapply (concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false γt q.1 hno_shr)
                  ipureintro; trivial
              · icases BI.and_elim_r $$ Hhd with Hr; iexact Hr
            · iapply ih; iexact Htl
        · rw [hpure]
      ihave Hconcs' := hconcs_lift _ $$ Hconcs
      have hret_sz_eq : (toSymbolicFunDecl fd).retTy.sizeof = fd.retTy.sizeof := by
        dsimp only [toSymbolicFunDecl]
        have h1 := sizeof_toLLBCTy (toSymbolicTy fd.retTy)
        rw [toLLBCTy_toSymbolicTy_eq_ns fd.retTy] at h1
        exact h1.symm
      iapply LLBC.Iris.LUpd_intro
      iapply (LLBC.Iris.lwp_callWrap_llbc_ret bvs hbvs_fst htm_ret.hasOuterLoan_false
        (htm_ret.sizeof_eq.trans hret_sz_eq)) $$ Hbvs Hret_pt
      iintro !> %vs_ret %hlen_vs_ret Hown_ret
      have hflat_fd : (toSymbolicFunDecl fd).isStage1aFlatSig = Bool.true := by
        have hp_out :
            (∀ τ ∈ (toSymbolicFunDecl fd).params.map Prod.snd, τ.hasNestedMut = Bool.false) ∧
            (toSymbolicFunDecl fd).outlives = [] := by
          cases hinit with
          | mkNested hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hne
          | @mk _ _ _ _ _ _ _ _ hparams _ _ _ _ _ _ _ hout _ _ _ =>
            exact ⟨projOutputList_hasNoNestedMut_ns hparams, hout⟩
        have hr : (toSymbolicFunDecl fd).retTy.hasNestedMut = Bool.false := by
          cases hfinal with
          | mkNested hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hne
          | @mk _ _ _ _ _ hret' _ _ _ _ _ _ => exact projOutput_hasNoNestedMut_ns hret'
        obtain ⟨hp, hout⟩ := hp_out
        exact isStage1aFlatSig_of_hasNestedMut_false_outlives_empty (toSymbolicFunDecl fd) hp hr hout
      iapply (funSpecPost_proj_finish_ns hi_fd hlen_llbcs hflat_fd hwf_reg htm_ret hlen_vs_ret hblen hsm_ret hshr_pure)
        $$ Hown_ret HΨ Hraw_ret Hconcs'

end Stage1aExitNested

/-! ## Section 3: Stage 1b `FinalSym.mkNested` Exit Extraction (`finalSym_mkNested_exit_to_funSpecPostNested`) -/

section Stage1bExitNested

/-- Count direct `&^ρ mut τ_in` slots with `isNestedMutSlot (&^ρ mut τ_in) = true` in a `Ty`
    without descending inside `&mut`/`&`. -/
def countDirectNestedMutSlots : Ty → Nat
  | .pair τ₀ τ₁ => countDirectNestedMutSlots τ₀ + countDirectNestedMutSlots τ₁
  | .refMut _ τ_in => if τ_in.hasBorrows && τ_in.flatMut then 1 else 0
  | _ => 0

theorem projOutput_activeLoanMut_nested_nil {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → ∀ (r : RegionVar),
      (((A r).1.flatMap activeLoanMutTys).filter fun p => isNestedMutSlot p.2) = [] := by
  intro τ v A h r
  induction h with
  | symbolic _ _ => rfl
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    simp only [List.flatMap_append, List.filter_append, ih₀, ih₁, List.append_nil]
  | @shared ρ' τ' σ' _ _ _ _ _ _ =>
    dsimp only; split
    · cases hb : τ'.hasBorrows <;> simp [Val.mkSym, hb, activeLoanMutTys]
    · simp
  | @sharedUnfold ρ' τ' ℓ_ret v_in A_in _ _ _ hinner _ ih =>
    have hact_nil : activeLoanMutTys v_in = [] := projOutput_val_noLoanMut_ns hinner
    dsimp only; rw [List.flatMap_append, List.filter_append, ih, List.append_nil]
    split
    · simp [activeLoanMutTys, hact_nil]
    · simp
  | «mut» hnb _ _ =>
    dsimp only; split <;> simp [activeLoanMutTys, isNestedMutSlot, hnb]
  | symProj _ _ _ _ _ =>
    dsimp only; split <;> simp

theorem projOutputNested_activeLoanMut_nested_count {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P →
      ∀ {rs : List RegionVar}, rs.Nodup →
        (rs.flatMap fun r => ((A r).1.flatMap activeLoanMutTys).filter (fun p => isNestedMutSlot p.2)).length ≤
          countDirectNestedMutSlots τ := by
  intro τ v A P hpn
  induction hpn with
  | @base τ v A_m hp =>
    intro rs _
    have hnil : (rs.flatMap fun r => ((A_m r).1.flatMap activeLoanMutTys).filter
        fun p => isNestedMutSlot p.2) = [] :=
      List.flatMap_eq_nil_iff.mpr fun r _ => projOutput_activeLoanMut_nested_nil hp r
    simp [hnil]
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ h₀ h₁ _ ih₀ ih₁ =>
    intro rs hnd
    have hle0 := ih₀ hnd
    have hle1 := ih₁ hnd
    have hlen_eq :
        (rs.flatMap fun r => ((((A₀ r).1 ++ (A₁ r).1).flatMap activeLoanMutTys).filter
          fun p => isNestedMutSlot p.2)).length =
        (rs.flatMap fun r => (((A₀ r).1.flatMap activeLoanMutTys).filter fun p => isNestedMutSlot p.2)).length +
        (rs.flatMap fun r => (((A₁ r).1.flatMap activeLoanMutTys).filter fun p => isNestedMutSlot p.2)).length := by
      clear hle0 hle1 hnd h₀ h₁
      induction rs with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.flatMap_cons, List.flatMap_append, List.filter_append, List.length_append] at ihr ⊢
        omega
    rw [hlen_eq]; dsimp only [countDirectNestedMutSlots]; omega
  | @refMutNested ρ' τ_in ℓ σ hbor hflat _ _ _ _ =>
    intro rs hnd
    dsimp only [countDirectNestedMutSlots]
    simp only [hbor, hflat, Bool.and_self, ↓reduceIte]
    induction rs with
    | nil => simp
    | cons r rs ihr =>
      obtain ⟨hr_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, List.length_append]
      by_cases hrr : r == ρ'
      · have h_eq : r = ρ' := beq_iff_eq.mp hrr
        subst h_eq
        have hzero : ∀ s ∈ rs,
            (((if s == r then [Val.loanMut ℓ τ_in] else []).flatMap activeLoanMutTys).filter
              fun p => isNestedMutSlot p.2) = [] := fun s hs => by
          have hne : s ≠ r := fun he => hr_not (he ▸ hs)
          simp [hne]
        have hnil_rs : (rs.flatMap fun s =>
            (((if s == r then [Val.loanMut ℓ τ_in] else []).flatMap activeLoanMutTys).filter
              fun p => isNestedMutSlot p.2)) = [] :=
          List.flatMap_eq_nil_iff.mpr hzero
        rw [hnil_rs, List.length_nil]
        simp [activeLoanMutTys, isNestedMutSlot, hbor, Ty.flatMut_imp_nestedMutShapeOk hflat]
      · simp only [hrr, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.filter_nil,
          List.length_nil, Nat.zero_add]
        exact ihr hnd_tl

theorem muts_ret_nested_subsingleton_of_count_le_one {Ω : State}
    {retTy : Ty} {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    (hret' : ProjOutputNested Ω retTy v_out A_out_ret_main A_out_ret_pipe)
    (hcnt : countDirectNestedMutSlots retTy ≤ 1)
    {regions : List RegionVar} (hnd_reg : regions.Nodup)
    {muts_ret : List RetMutLeaf}
    (hmut_out : ∀ r, (A_out_ret_main r).1.flatMap activeLoanMutTys =
      (muts_ret.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hmut_regs : ∀ m ∈ muts_ret, m.ρ ∈ regions) :
    ∀ m₁ ∈ muts_ret, ∀ m₂ ∈ muts_ret,
      isNestedMutSlot m₁.τ = Bool.true → isNestedMutSlot m₂.τ = Bool.true →
      m₁.ℓ_ret = m₂.ℓ_ret := by
  have hle_cnt := projOutputNested_activeLoanMut_nested_count hret' hnd_reg
  have hsub : (regions.flatMap fun r =>
      ((muts_ret.filter fun m => m.ρ == r).filter fun m => isNestedMutSlot m.τ).map
        fun m => m.ℓ_ret).length ≤ 1 := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hle_cnt hcnt)
    clear hle_cnt hcnt hmut_regs hnd_reg
    induction regions with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, ih]
      congr 1
      rw [hmut_out r, List.filter_map, List.length_map, List.length_map]; rfl
  intro m₁ hm₁ m₂ hm₂ hn₁ hn₂
  have hnodup_m : ∀ (l : List Loan), l.length ≤ 1 → ∀ a ∈ l, ∀ b ∈ l, a = b := by
    intro l hl a ha b hb
    cases l with
    | nil => cases ha
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at ha hb
        exact ha.trans hb.symm
      | cons _ _ => simp at hl
  refine hnodup_m _ hsub m₁.ℓ_ret ?_ m₂.ℓ_ret ?_
  · refine List.mem_flatMap.mpr ⟨m₁.ρ, hmut_regs m₁ hm₁, List.mem_map.mpr ⟨m₁, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm₁, by simp⟩, hn₁⟩
  · refine List.mem_flatMap.mpr ⟨m₂.ρ, hmut_regs m₂ hm₂, List.mem_map.mpr ⟨m₂, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm₂, by simp⟩, hn₂⟩

theorem llbcLoansAt_mem_regions {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {retTy : Ty} {v_out : Val} {A_m : RegionVar → List Val × List AbsProj}
    {A_p : RegionVar → List AbsProj} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_b f_l : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs nSymBs : List RetSymBLeaf}
    (_hb_ret : RetProjBundleNested L S S_sym retTy A_m A_p v_ret_llbc hv_ret f_b f_l shrRets
      muts_ret shrs_ret symBs nSymBs)
    (_hret' : ProjOutputNested Ω retTy v_out A_m A_p) :
    ∀ {τ : Ty} {v : LLBC.Val} {r : RegionVar} {ℓ : LLBC.Loan} {τ_m : Ty},
      (ℓ, τ_m) ∈ llbcLoansAt r τ v → r ∈ τ.allRegions := by
  intro τ v r ℓ τ_m hm
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcLoansAt, List.mem_append] at hm
      cases hm with
      | inl h0 => exact List.mem_append_left _ (ih₀ h0)
      | inr h1 => exact List.mem_append_right _ (ih₁ h1)
    | _ => simp [llbcLoansAt] at hm
  | refMut ρ' τ_in =>
    cases v with
    | borrowMut ℓ' _ =>
      simp only [llbcLoansAt] at hm
      by_cases hrr : ρ' == r
      · simp only [hrr, ↓reduceIte, List.mem_singleton] at hm
        cases hm; rw [← beq_iff_eq.mp hrr]; exact List.mem_cons_self
      · simp [hrr] at hm
    | _ => simp [llbcLoansAt] at hm
  | _ => cases v <;> simp [llbcLoansAt] at hm

theorem muts_ret_rho_mem_allRegions {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {retTy : Ty} {v_out : Val} {A_m : RegionVar → List Val × List AbsProj}
    {A_p : RegionVar → List AbsProj} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_b f_l : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs nSymBs : List RetSymBLeaf}
    (hb_ret : RetProjBundleNested L S S_sym retTy A_m A_p v_ret_llbc hv_ret f_b f_l shrRets
      muts_ret shrs_ret symBs nSymBs)
    (hret' : ProjOutputNested Ω retTy v_out A_m A_p) :
    ∀ m ∈ muts_ret, m.ρ ∈ retTy.allRegions := by
  intro m hm
  have hmem : (L m.ℓ_ret, m.τ) ∈ llbcLoansAt m.ρ retTy v_ret_llbc := by
    rw [hb_ret.mut_llbc m.ρ]
    exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩
  exact llbcLoansAt_mem_regions hb_ret hret' hmem

theorem llbcBorrowsOutListAtNested_eq_flatMap (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val},
      ps.length = vs.length →
      llbcBorrowsOutListAtNested r ps vs =
        (ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2
  | [], [], _ => rfl
  | (_, τ) :: ps, v :: vs, hlen => by
    have h1 : ∀ (τ' : Ty) (v' : LLBC.Val),
        llbcBorrowsOutAtNested r τ' v' = llbcLoansAt r τ' v' := by
      intro τ' v'
      induction τ' generalizing v' with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        cases v' with
        | pair v₀ v₁ =>
          simp only [llbcBorrowsOutAtNested, llbcLoansAt, ih₀, ih₁]
        | _ => simp [llbcBorrowsOutAtNested, llbcLoansAt]
      | refMut ρ' τ_in =>
        cases v' with
        | borrowMut ℓ' v_in =>
          simp only [llbcBorrowsOutAtNested, llbcLoansAt]
        | _ => simp [llbcBorrowsOutAtNested, llbcLoansAt]
      | _ => cases v' <;> simp [llbcBorrowsOutAtNested, llbcLoansAt]
    simp only [llbcBorrowsOutListAtNested, List.zip_cons_cons, List.flatMap_cons,
      h1, llbcBorrowsOutListAtNested_eq_flatMap r (Nat.succ.inj hlen)]

private theorem eraseDups_eq_nil_ns {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (h : xs.eraseDups = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hm : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm

private theorem nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil_ns {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegions r = [] → τ.nestedMutInnerDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .pair τ₀ τ₁, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_ns h)
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil_ns happ.1,
      nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil_ns happ.2]
  | .sum _ _, _ => rfl
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h
      cases eraseDups_eq_nil_ns h
    · simp [Ty.nestedMutInnerDataTysAt, hcond]

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_ns {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] →
      llbcNestedParamMutSlotsAt r τ v = []
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> rfl
  | .pair τ₀ τ₁, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_ns h)
    cases v <;> simp [llbcNestedParamMutSlotsAt,
      llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_ns happ.1,
      llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_ns happ.2]
  | .refMut ρ' τ_in, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h
      cases eraseDups_eq_nil_ns h
    · cases v <;> simp [llbcNestedParamMutSlotsAt, hcond]

private theorem llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_ns {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] →
      llbcNestedAdtShrSlotsAt r τ v = []
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> rfl
  | .pair τ₀ τ₁, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_ns h)
    cases v <;> simp [llbcNestedAdtShrSlotsAt,
      llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_ns happ.1,
      llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_ns happ.2]
  | .refMut ρ' τ_in, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h
      cases eraseDups_eq_nil_ns h
    · cases v <;> simp [llbcNestedAdtShrSlotsAt, hcond]

theorem collectNestedOuter_nil_of_not_inner {fd : FunDecl} {r : RegionVar}
    (hr : r ∈ fd.regions) (hnot : r ∉ fd.nestedInnerRegions) :
    (∀ p ∈ fd.params, p.2.collectNestedOuterRegions r = []) ∧
      fd.retTy.collectNestedOuterRegions r = [] := by
  have hni_f : isNestedInnerRegion fd.params fd.retTy r = Bool.false := by
    by_cases hc : isNestedInnerRegion fd.params fd.retTy r = Bool.true
    · exact absurd (List.mem_filter.mpr ⟨hr, hc⟩) hnot
    · exact Bool.eq_false_iff.mpr hc
  simp only [isNestedInnerRegion, Bool.not_eq_false', List.isEmpty_iff,
    outerRegionsOfInner] at hni_f
  have hemp : (fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions r) ++
      fd.retTy.collectNestedOuterRegions r) = [] := eraseDups_eq_nil_ns hni_f
  rw [List.append_eq_nil_iff] at hemp
  exact ⟨fun p hp => List.flatMap_eq_nil_iff.mp hemp.1 p hp, hemp.2⟩

private theorem nestedMutInnerDataTysAt_eq_nil_of_noBor (r : RegionVar) :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.nestedMutInnerDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .ref _ _, _ | .unsafeCell _, _
  | .sum _ _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_eq_nil_of_noBor r h.1,
      nestedMutInnerDataTysAt_eq_nil_of_noBor r h.2]
  | .refMut _ _, h => by simp [Ty.hasBorrows] at h

private theorem llbcNestedPendingLoansAt_eq_nil_of_noBor (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcNestedPendingLoansAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ =>
      simp [llbcNestedPendingLoansAt,
        llbcNestedPendingLoansAt_eq_nil_of_noBor r h.1,
        llbcNestedPendingLoansAt_eq_nil_of_noBor r h.2]
    | _ => simp [llbcNestedPendingLoansAt]
  | .refMut _ _, _, h => by simp [Ty.hasBorrows] at h
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> rfl

theorem llbcNestedPendingLoansAt_tys_eq (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v hv →
      (llbcNestedPendingLoansAt r τ v).filterMap (fun p => giveBackDataTy? [r] p.2) =
        τ.nestedMutInnerDataTysAt r := by
  intro τ v hv hm
  induction hm with
  | plain hnb _ =>
    simp [llbcNestedPendingLoansAt_eq_nil_of_noBor r hnb,
      nestedMutInnerDataTysAt_eq_nil_of_noBor r hnb]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcNestedPendingLoansAt, Ty.nestedMutInnerDataTysAt, List.filterMap_append, ih₀, ih₁]
  | @«mut» ρ' τ_in _ _ _ _ =>
    simp only [llbcNestedPendingLoansAt, Ty.nestedMutInnerDataTysAt]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      cases giveBackDataTy? [r] τ_in <;> simp [Option.toList]
    · simp [hc]
  | @mutProj ρ' τ_in _ _ _ _ _ _ =>
    simp only [llbcNestedPendingLoansAt, Ty.nestedMutInnerDataTysAt]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      cases giveBackDataTy? [r] τ_in <;> simp [Option.toList]
    · simp [hc]
  | shr _ | left _ _ | right _ _ | adt _ _ _ _ | shrProj _ _ _ =>
    simp [llbcNestedPendingLoansAt, Ty.nestedMutInnerDataTysAt]

theorem llbcNestedPendingLoansListAt_tys_eq (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vs.zip hvs) →
      ps.length = vs.length →
      (llbcNestedPendingLoansListAt r ps vs).filterMap (fun p => giveBackDataTy? [r] p.2) =
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)
  | [], [], _, _, _ => rfl
  | (_, τ) :: ps, v :: vs, hv :: hvs, hfa, hlen => by
    cases hfa with
    | cons hhd htl =>
      simp only [llbcNestedPendingLoansListAt, List.filterMap_append, List.map_cons,
        List.flatMap_cons, llbcNestedPendingLoansAt_tys_eq r hhd,
        llbcNestedPendingLoansListAt_tys_eq r htl (Nat.succ.inj hlen)]
  | _ :: _, _ :: _, [], hfa, _ => by simp only [List.zip_nil_right] at hfa; cases hfa
  | _ :: _, [], _, _, hlen => by simp at hlen
  | [], _ :: _, _, _, hlen => by simp at hlen

/-- Whether `links_r` consists purely of `.mutLoan`s (with `τ.hasBorrows = false`) followed by `.symProj`s. -/
def sortedMutThenSymProj : List InternalLink → Prop
  | [] => True
  | .mutLoan _ τ :: rest => τ.hasBorrows = Bool.false ∧ sortedMutThenSymProj rest
  | .symProj _ _ :: rest => ∀ l ∈ rest, ∃ σ τ, l = .symProj σ τ

theorem sortedMutThenSymProj_split :
    ∀ {ls : List InternalLink}, sortedMutThenSymProj ls →
      ∃ ls_mut ls_sym, ls = ls_mut ++ ls_sym ∧
        (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∧
        (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
  | [], _ => ⟨[], [], rfl, nofun, nofun⟩
  | .mutLoan ℓ τ :: rest, ⟨hnb, hrest⟩ => by
    obtain ⟨lm, ls, heq, hm, hs⟩ := sortedMutThenSymProj_split hrest
    refine ⟨.mutLoan ℓ τ :: lm, ls, by simp [heq], ?_, hs⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | htl
    · exact ⟨ℓ, τ, rfl, hnb⟩
    · exact hm l htl
  | .symProj σ τ :: rest, hrest => by
    refine ⟨[], .symProj σ τ :: rest, rfl, nofun, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | htl
    · exact ⟨σ, τ, rfl⟩
    · exact hrest l htl

private theorem lookupRegionAbsId?_zip_getElem :
    ∀ {ids : List AbsId} {rs : List RegionVar},
      ids.length = rs.length → rs.Nodup →
      ∀ (k : Nat) (hk : k < ids.length) (hrk : k < rs.length),
        lookupRegionAbsId? (ids.zip rs) (rs[k]'hrk) = some (ids[k]'hk)
  | _ :: _, _ :: _, _, _, 0, _, _ => by simp [lookupRegionAbsId?]
  | _ :: ids, r0 :: rs, hlen, hnd, k' + 1, hk, hrk => by
    obtain ⟨hr0, hnd'⟩ := List.nodup_cons.mp hnd
    have hk' : k' < ids.length := Nat.lt_of_succ_lt_succ hk
    have hrk' : k' < rs.length := Nat.lt_of_succ_lt_succ hrk
    have hne : r0 ≠ rs[k']'hrk' := fun he => hr0 (he ▸ List.getElem_mem hrk')
    simp only [List.getElem_cons_succ, lookupRegionAbsId?, List.zip_cons_cons,
      List.findSome?_cons, beq_iff_eq, hne, ↓reduceIte]
    simpa [lookupRegionAbsId?] using
      lookupRegionAbsId?_zip_getElem (Nat.succ.inj hlen) hnd' k' hk' hrk'

theorem pipeIds_eq_of_hpipe0 {regions nestedInner : List RegionVar}
    {absIds pipeIds₀ pipeIds₁ : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeProjs₀ : RegionVar → List AbsProj}
    {mainVals₀ : RegionVar → List Val} {mainProjs₀ : RegionVar → List AbsProj}
    {A_ext_pipe : RegionVar → List AbsProj}
    (hlen_abs : absIds.length = regions.length)
    (hlen_p0 : pipeIds₀.length = nestedInner.length)
    (hlen_p1 : pipeIds₁.length = nestedInner.length)
    (hnd_reg : regions.Nodup)
    (hnd_ni : nestedInner.Nodup)
    (hsub_ni : ∀ r ∈ nestedInner, r ∈ regions)
    (hnd_all1 : (absIds ++ pipeIds₁).Nodup)
    (hpipe0 : ∀ p ∈ pipeIds₁.zip nestedInner,
      ∃ A ∈ buildNestedAbsList regions nestedInner absIds pipeIds₀ outerOf
          (fun _ => []) pipeProjs₀ mainVals₀ mainProjs₀,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
          A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2) :
    pipeIds₁ = pipeIds₀ := by
  have hlen_eq : pipeIds₁.length = pipeIds₀.length := hlen_p1.trans hlen_p0.symm
  suffices hidx : ∀ (k : Nat) (hk1 : k < pipeIds₁.length) (hk0 : k < pipeIds₀.length),
      pipeIds₁[k]'hk1 = pipeIds₀[k]'hk0 from
    List.ext_getElem hlen_eq hidx
  intro k hk1 hk0
  have hk_ni : k < nestedInner.length := hlen_p1 ▸ hk1
  let r := nestedInner[k]'hk_ni
  have hmem_z : (pipeIds₁[k]'hk1, r) ∈ pipeIds₁.zip nestedInner := by
    have hz := List.getElem_mem (l := pipeIds₁.zip nestedInner) (n := k) (by simp [List.length_zip]; omega)
    simpa [List.getElem_zip] using hz
  obtain ⟨A, hA_mem, hA_id, hA_reg, _⟩ := hpipe0 _ hmem_z
  dsimp only [buildNestedAbsList] at hA_mem
  obtain ⟨ρ, hρ_mem, hA_in⟩ := List.mem_flatMap.mp hA_mem
  have hρ_eq : ρ = r := by
    by_cases hcont : nestedInner.contains ρ = Bool.true
    · simp only [hcont, ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hA_in
      rcases hA_in with rfl | rfl <;> (simp at hA_reg; exact hA_reg)
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA_in
      rw [hA_in] at hA_reg; simp at hA_reg; exact hA_reg
  subst hρ_eq
  have hcont_r : nestedInner.contains r = Bool.true :=
    List.contains_iff_mem.mpr (List.getElem_mem hk_ni)
  simp only [hcont_r, ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hA_in
  rcases hA_in with rfl | rfl
  · dsimp only at hA_id
    have hlu : lookupRegionAbsId? (pipeIds₀.zip nestedInner) r = some (pipeIds₀[k]'hk0) := by
      simpa [r] using lookupRegionAbsId?_zip_getElem hlen_p0 hnd_ni k hk0 hk_ni
    rw [hlu] at hA_id; exact hA_id.symm
  · exfalso
    dsimp only at hA_id
    have hr_idx : ∃ j, ∃ hj : j < regions.length, regions[j]'hj = r :=
      List.getElem_of_mem (hsub_ni r (List.getElem_mem hk_ni))
    obtain ⟨j, hj, hj_eq⟩ := hr_idx
    have hj_a : j < absIds.length := hlen_abs.symm ▸ hj
    have hlu_m : lookupRegionAbsId? (absIds.zip regions) r = some (absIds[j]'hj_a) := by
      simpa [hj_eq] using lookupRegionAbsId?_zip_getElem hlen_abs hnd_reg j hj_a hj
    rw [hlu_m] at hA_id
    have hmem_abs : pipeIds₁[k]'hk1 ∈ absIds := hA_id ▸ List.getElem_mem hj_a
    have hmem_p1 : pipeIds₁[k]'hk1 ∈ pipeIds₁ := List.getElem_mem hk1
    exact ((List.nodup_append.mp hnd_all1).2.2 _ hmem_abs) _ hmem_p1 rfl

theorem buildNestedAbsList_map_absId_eq {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId} {outerOf : RegionVar → List RegionVar}
    {pv₁ pv₂ : RegionVar → List Val} {pp₁ pp₂ : RegionVar → List AbsProj}
    {mv₁ mv₂ : RegionVar → List Val} {mp₁ mp₂ : RegionVar → List AbsProj}
    {pct₁ pct₂ : RegionVar → List DataTy}
    {oet₁ oet₂ : RegionVar → RegionVar → List DataTy}
    {nps₁ nps₂ : Bool} :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv₁ pp₁ mv₁ mp₁ pct₁ oet₁ nps₁).map RegionAbs.absId =
      (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv₂ pp₂ mv₂ mp₂ pct₂ oet₂ nps₂).map RegionAbs.absId := by
  dsimp only [buildNestedAbsList]
  suffices h : ∀ (l : List RegionVar),
      (l.flatMap fun ρ =>
        if nestedInner.contains ρ = Bool.true then
          [{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0,
             regions := [ρ], vals := pv₁ ρ, projs := pp₁ ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)),
             edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, pct₁ ρ)],
             noPureShr := nps₁ },
           { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv₁ ρ, projs := mp₁ ρ,
             waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0],
             noPureShr := nps₁ }]
        else
          [{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv₁ ρ, projs := mp₁ ρ,
             edgeOutTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
               (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, oet₁ ρ r_in),
             noPureShr := nps₁ }]).map RegionAbs.absId =
      (l.flatMap fun ρ =>
        if nestedInner.contains ρ = Bool.true then
          [{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0,
             regions := [ρ], vals := pv₂ ρ, projs := pp₂ ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)),
             edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, pct₂ ρ)],
             noPureShr := nps₂ },
           { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv₂ ρ, projs := mp₂ ρ,
             waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0],
             noPureShr := nps₂ }]
        else
          [{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv₂ ρ, projs := mp₂ ρ,
             edgeOutTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
               (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, oet₂ ρ r_in),
             noPureShr := nps₂ }]).map RegionAbs.absId from h regions
  intro l
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, ih]
    congr 1
    by_cases hc : r ∈ nestedInner <;> simp [hc]

noncomputable def remLinkAtom {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar)
    (l : InternalLink) (hv : DataVal) : IProp GF :=
  match l with
  | .mutLoan ℓ τ =>
      iprop(∃ v_llbc : LLBC.Val,
        (L ℓ ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy τ v_llbc hv⌝)
  | .symProj σ τ =>
      iprop(projMutAtom γt S_sym σ τ [r] hv ∗ projShrAtom γt S_sym σ τ [r])

noncomputable def remLinksRes {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    List InternalLink → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | l :: ls, hvs =>
      match l.dataTy r with
      | some _ =>
          match hvs with
          | hv :: hvs' => iprop(remLinkAtom γt L S_sym r l hv ∗ remLinksRes γt L S_sym r ls hvs')
          | [] => iprop(False)
      | none => remLinksRes γt L S_sym r ls hvs
  | [], _ :: _ => iprop(False)

private theorem remLinksRes_append {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    ∀ {ls₀ ls₁ : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls₀, (l.dataTy r).isSome = Bool.true) →
      (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs.length →
      remLinksRes (GF := GF) γt L S_sym r (ls₀ ++ ls₁) hvs ⊣⊢
        remLinksRes γt L S_sym r ls₀ (hvs.take (ls₀.filterMap (InternalLink.dataTy r)).length) ∗
          remLinksRes γt L S_sym r ls₁ (hvs.drop (ls₀.filterMap (InternalLink.dataTy r)).length)
  | [], ls₁, hvs, _, _ => by simp only [List.nil_append, List.filterMap_nil, List.length_nil,
      List.take_zero, List.drop_zero, remLinksRes]; exact BI.emp_sep.symm
  | l :: ls₀, ls₁, hvs, hvalid, hlen => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    cases hvs with
    | nil => simp [hdty] at hlen
    | cons hv hvs' =>
      simp only [List.cons_append, remLinksRes, hdty, List.filterMap_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]
      have hlen' : (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs'.length := by
        simp [hdty] at hlen; omega
      exact (BI.sep_congr_right (remLinksRes_append γt L S_sym r (fun q hq => hvalid q (.tail _ hq)) hlen')).trans
        BI.sep_assoc.symm

private theorem remLinksRes_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx)
    (r : RegionVar) :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ (∃ σ τ, l = .symProj σ τ)) →
      (∀ l ∈ ls, (l.dataTy r).isSome = Bool.true) →
      remLinksRes (GF := GF) γt L S_sym r ls hvs ⊢
        remLinksRes γt L S_sym r ls hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (ls.filterMap (InternalLink.dataTy r))⌝
  | [], [], _, _ => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _, _, _ => by dsimp only [remLinksRes]; iintro H; iexfalso; iexact H
  | l :: ls, [], _, hvalid => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    dsimp only [remLinksRes]; rw [hdty]; iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs, hclean, hvalid => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    dsimp only [remLinksRes]; rw [hdty]
    simp only [List.filterMap_cons, hdty]
    iintro ⟨Hhd, Htl⟩
    icases remLinksRes_extract_dataValHasTy γt L S_sym r
      (fun q hq => hclean q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)) $$ Htl with ⟨Htl', %hfa⟩
    rcases hclean l (.head _) with ⟨ℓ, τ, rfl, _⟩ | ⟨σ, τ, rfl⟩
    · dsimp only [InternalLink.dataTy] at hdty; cases hdty
      dsimp only [remLinkAtom]
      icases Hhd with ⟨%v_l, Hmut, %hown⟩
      have hdv : DataValHasTy hv (eraseTyData τ) := hown.valHasType
      isplitl [Hmut Htl']
      · isplitl [Hmut]
        · iexists v_l
          isplitl [Hmut]
          · iexact Hmut
          · ipureintro; exact hown
        · iexact Htl'
      · ipureintro; exact .cons hdv hfa
    · dsimp only [InternalLink.dataTy] at hdty
      dsimp only [remLinkAtom]
      icases Hhd with ⟨Hpm, Hps⟩
      ihave Hpm' : projMutAtom γt S_sym σ τ [r] hv ∗ ⌜DataValHasTy hv dty⌝ $$ [Hpm]
      · dsimp only [projMutAtom]
        cases hS : S_sym σ with
        | none => iexfalso; iexact Hpm
        | some r_s =>
          have hgb : giveBackDataTy [r] τ = dty := by simp [giveBackDataTy, hdty]
          ihave Hpm_c : concreteProjMut γt r [(τ, r_s.lv)] [hv] ∗
              ⌜List.Forall₂ DataValHasTy [hv] ([(τ, r_s.lv)].map fun p => giveBackDataTy [r] p.1)⌝ $$ [Hpm]
          · iapply concreteProjMut_extract_dataValHasTy
            dsimp only [concreteProjMut]
            isplitl [Hpm]
            · iexact Hpm
            · ipureintro; trivial
          icases Hpm_c with ⟨Hpm_c', %hfa_c⟩
          have hdef : concreteProjMut (GF := GF) γt r [(τ, r_s.lv)] [hv] ⊢
              iprop(ProjResMut γt [r] τ r_s.lv hv ∗ ⌜True⌝) := by
            dsimp only [concreteProjMut]; iintro H; iexact H
          icases hdef $$ Hpm_c' with ⟨Hpm_r, _⟩
          cases hfa_c with
          | cons hdv _ =>
            dsimp only at hdv; rw [hgb] at hdv
            isplitl [Hpm_r]
            · iexact Hpm_r
            · ipureintro; exact hdv
      icases Hpm' with ⟨Hpm'', %hdv⟩
      isplitl [Hpm'' Hps Htl']
      · isplitl [Hpm'' Hps]
        · isplitl [Hpm'']
          · iexact Hpm''
          · iexact Hps
        · iexact Htl'
      · ipureintro; exact .cons hdv hfa

theorem hasMutBorrows_false_collectNestedOuter_nil (r : RegionVar) {τ : Ty} :
    τ.hasMutBorrows = Bool.false → τ.collectNestedOuterRegions r = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2, List.eraseDups]
  | ref _ _ ih | unsafeCell _ ih =>
    intro h; exact ih h
  | refMut _ _ => intro h; simp [Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem hasMutSignature_true_of_nestedInner_ne_nil (fd : FunDecl)
    (hne : fd.nestedInnerRegions ≠ []) :
    fd.hasMutSignature = Bool.true := by
  by_cases hm : fd.hasMutSignature = Bool.true
  · exact hm
  · exfalso
    have hmf : fd.hasMutSignature = Bool.false := Bool.eq_false_iff.mpr hm
    obtain ⟨_, hp_no, hr_no⟩ := (FunDecl.hasMutSignature_eq_false_iff fd).mp hmf
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil fd.nestedInnerRegions hne
    have hni := (List.mem_filter.mp hr).2
    simp only [isNestedInnerRegion, outerRegionsOfInner] at hni
    have hp_no' : ∀ p ∈ fd.params, p.2.collectNestedOuterRegions r = [] := fun p hp =>
      hasMutBorrows_false_collectNestedOuter_nil r (by
        have h := List.any_eq_false.mp hp_no p hp
        simpa using h)
    have hr_no' : fd.retTy.collectNestedOuterRegions r = [] :=
      hasMutBorrows_false_collectNestedOuter_nil r hr_no
    have hemp : (fd.params.flatMap (fun x => x.2.collectNestedOuterRegions r) ++
        fd.retTy.collectNestedOuterRegions r) = [] := by
      rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      exact ⟨fun p hp => hp_no' p hp, hr_no'⟩
    rw [hemp] at hni; cases hni

theorem wellShapedNested2Sig_facts {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    (∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      ∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ,
        ρ' ∈ regions ∧ ρ' ∉ nestedInnerRegionsOf regions paramTys retTy) ∧
    (∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      retTy.nestedMutInnerDataTysAt ρ = [] ∨ retTy.mayEmitDirectMutProj ρ = Bool.false) := by
  refine ⟨fun ρ hρ ρ' hρ' => ?_, fun ρ hρ => ?_⟩
  · have h1 := LLBCSharp.wellShapedNested2Sig_outer_closed hne hws2 hρ ρ' hρ'
    exact ⟨List.contains_iff_mem.mp h1.1,
      fun hm => by have hc := List.contains_iff_mem.mpr hm; rw [h1.2] at hc; cases hc⟩
  · simpa only [List.isEmpty_iff] using LLBCSharp.wellShapedNested2Sig_ret_directMut hne hws2 hρ

private theorem llbcNestedPendingLoansAt_eq_of_outer {r ρ_out : RegionVar} (hne : ρ_out ≠ r) :
    ∀ {τ : Ty} {v : LLBC.Val},
      (∀ ρ' ∈ τ.collectNestedOuterRegions r, ρ' = ρ_out) →
      llbcNestedPendingLoansAt r τ v =
        (llbcLoansAt ρ_out τ v).filter fun x => x.2.hasBorrows && x.2.flatMut && x.2.containsRegion r
  | .pair τ₀ τ₁, v, h => by
    have h0 : ∀ ρ' ∈ τ₀.collectNestedOuterRegions r, ρ' = ρ_out := fun ρ' hm =>
      h ρ' (by simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]; exact .inl hm)
    have h1 : ∀ ρ' ∈ τ₁.collectNestedOuterRegions r, ρ' = ρ_out := fun ρ' hm =>
      h ρ' (by simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]; exact .inr hm)
    cases v <;> simp [llbcNestedPendingLoansAt, llbcLoansAt, List.filter_append,
      llbcNestedPendingLoansAt_eq_of_outer hne h0, llbcNestedPendingLoansAt_eq_of_outer hne h1]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut ℓ_pl v_in =>
      by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · have hρ'_mem : ρ' ∈ (Ty.refMut ρ' τ_in).collectNestedOuterRegions r := by
          simp only [Ty.collectNestedOuterRegions, hc, ↓reduceIte, List.mem_eraseDups]
          exact .head _
        have hρ'_eq : ρ' = ρ_out := h ρ' hρ'_mem
        subst hρ'_eq
        simp only [Bool.and_eq_true] at hc
        simp [llbcNestedPendingLoansAt, llbcLoansAt,
          hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
      · simp only [llbcNestedPendingLoansAt, hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hro : ρ' == ρ_out
        · have heq : ρ' = ρ_out := beq_iff_eq.mp hro
          rw [heq] at hc
          have hne' : (ρ_out != r) = Bool.true := bne_iff_ne.mpr hne
          have hfalse : (τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false := by
            by_cases hcc : (τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
            · simp only [Bool.and_eq_true] at hcc
              have htrue : (ρ_out != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true := by
                simp [hne', hcc.1.1, hcc.1.2, hcc.2]
              exact absurd htrue hc
            · exact Bool.eq_false_iff.mpr hcc
          simp [llbcLoansAt, heq, hfalse]
        · simp [llbcLoansAt, hro]
    | _ => simp [llbcNestedPendingLoansAt, llbcLoansAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedPendingLoansAt, llbcLoansAt]

theorem llbcNestedPendingLoansAt_eq_nil_of_collectNestedOuter_nil_ns {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] →
      llbcNestedPendingLoansAt r τ v = []
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> rfl
  | .pair τ₀ τ₁, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_ns h)
    cases v <;> simp [llbcNestedPendingLoansAt,
      llbcNestedPendingLoansAt_eq_nil_of_collectNestedOuter_nil_ns happ.1,
      llbcNestedPendingLoansAt_eq_nil_of_collectNestedOuter_nil_ns happ.2]
  | .refMut ρ' τ_in, v, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h
      cases eraseDups_eq_nil_ns h
    · cases v <;> simp [llbcNestedPendingLoansAt, hcond]

theorem collectNestedOuter_mem_of_llbcLoansAt {r ρ' : RegionVar} (hne : ρ' ≠ r) :
    ∀ {τ : Ty} {v : LLBC.Val} {ℓ : LLBC.Loan} {τ_in : Ty},
      (ℓ, τ_in) ∈ llbcLoansAt ρ' τ v →
      isNestedMutSlot τ_in = Bool.true → τ_in.containsRegion r = Bool.true →
      τ_in.flatMut = Bool.true →
      ρ' ∈ τ.collectNestedOuterRegions r
  | .pair τ₀ τ₁, v, ℓ, τ_in, hm, hn, hcr, hflat => by
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcLoansAt, List.mem_append] at hm
      simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append]
      rcases hm with h0 | h1
      · exact .inl (collectNestedOuter_mem_of_llbcLoansAt hne h0 hn hcr hflat)
      · exact .inr (collectNestedOuter_mem_of_llbcLoansAt hne h1 hn hcr hflat)
    | _ => simp [llbcLoansAt] at hm
  | .refMut ρ'' τ', v, ℓ, τ_in, hm, hn, hcr, hflat => by
    cases v with
    | borrowMut ℓ' _ =>
      simp only [llbcLoansAt] at hm
      by_cases hrr : ρ'' == ρ'
      · simp only [hrr, ↓reduceIte, List.mem_singleton] at hm
        cases hm
        have heq : ρ'' = ρ' := beq_iff_eq.mp hrr
        rw [heq]
        simp only [isNestedMutSlot, Bool.and_eq_true] at hn
        have hcond : (ρ' != r && τ'.hasBorrows && τ'.flatMut && τ'.containsRegion r) = Bool.true := by
          simp [hne, hn.1, hflat, hcr]
        simp only [Ty.collectNestedOuterRegions, hcond, ↓reduceIte, List.mem_eraseDups]
        exact List.mem_cons_self
      · simp [hrr] at hm
    | _ => simp [llbcLoansAt] at hm
  | .bool, v, _, _, hm, _, _, _ | .int, v, _, _, hm, _, _, _ | .unit, v, _, _, hm, _, _, _
  | .rawPtr _, v, _, _, hm, _, _, _ | .adt _, v, _, _, hm, _, _, _ | .ref _ _, v, _, _, hm, _, _, _
  | .unsafeCell _, v, _, _, hm, _, _, _ | .sum _ _, v, _, _, hm, _, _, _ => by
    cases v <;> simp [llbcLoansAt] at hm

theorem llbcNestedPendingLoansListAt_eq_of_outer_subsingleton
    {ps : List (Var × Ty)} {retTy : Ty} {arg_llbcs : List LLBC.Val}
    {muts : List InitMutLeaf} {r : RegionVar}
    (hlen : ps.length = arg_llbcs.length)
    (hmut_llbc : ∀ ρ', (ps.zip arg_llbcs).flatMap (fun q => llbcLoansAt ρ' q.1.2 q.2) =
      (muts.filter fun m => m.ρ == ρ').map fun m => (m.ℓ_pl, m.τ))
    (hmut_nested : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
      (m.τ.hasBorrows = Bool.true ∧ m.τ.flatMut = Bool.true ∧
        m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false))
    (hnot_inner : ∀ ρ' ∈ outerRegionsOfInner ps retTy r, ρ' ≠ r)
    (hle : (outerRegionsOfInner ps retTy r).length ≤ 1) :
    llbcNestedPendingLoansListAt r ps arg_llbcs =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ) := by
  have hmut_mem_outer : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r = Bool.true → m.ρ ∈ outerRegionsOfInner ps retTy r := by
    intro m hm hn hcr
    have hne : m.ρ ≠ r := by
      rcases hmut_nested m hm with hnb | ⟨_, _, _, hno⟩
      · simp [isNestedMutSlot, hnb] at hn
      · intro heq; subst heq; rw [hno] at hcr; cases hcr
    have hmem_ll : (m.ℓ_pl, m.τ) ∈ (ps.zip arg_llbcs).flatMap (fun q => llbcLoansAt m.ρ q.1.2 q.2) := by
      rw [hmut_llbc m.ρ]
      exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩
    obtain ⟨q, hq, hqm⟩ := List.mem_flatMap.mp hmem_ll
    have hflat_m : m.τ.flatMut = Bool.true := by
      rcases hmut_nested m hm with hnb | ⟨_, hfl, _, _⟩
      · simp [isNestedMutSlot, hnb] at hn
      · exact hfl
    have hmem_col := collectNestedOuter_mem_of_llbcLoansAt hne hqm hn hcr hflat_m
    have hq1 := (List.of_mem_zip hq).1
    simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact .inl ⟨q.1, hq1, hmem_col⟩
  cases ho : outerRegionsOfInner ps retTy r with
  | nil =>
    have hnil_p : ∀ q ∈ ps.zip arg_llbcs, q.1.2.collectNestedOuterRegions r = [] := fun q hq => by
      have hq1 := (List.of_mem_zip hq).1
      cases hc : q.1.2.collectNestedOuterRegions r with
      | nil => rfl
      | cons ρ' _ =>
        have hmem_o : ρ' ∈ outerRegionsOfInner ps retTy r := by
          simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
          exact .inl ⟨q.1, hq1, by rw [hc]; exact .head _⟩
        rw [ho] at hmem_o; cases hmem_o
    have hl_nil : llbcNestedPendingLoansListAt r ps arg_llbcs = [] := by
      clear hmut_llbc hmut_nested hnot_inner hle ho hmut_mem_outer
      induction ps generalizing arg_llbcs with
      | nil => cases arg_llbcs <;> rfl
      | cons p ps ih =>
        cases arg_llbcs with
        | nil => simp at hlen
        | cons v vs =>
          simp only [llbcNestedPendingLoansListAt, List.append_eq_nil_iff]
          refine ⟨llbcNestedPendingLoansAt_eq_nil_of_collectNestedOuter_nil_ns
            (hnil_p (p, v) (by simp)), ih (Nat.succ.inj hlen) fun q hq => hnil_p q (by simp [hq])⟩
    have hr_nil : muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro m hm hpred
      simp only [Bool.and_eq_true] at hpred
      have hmem_o := hmut_mem_outer m hm hpred.1 hpred.2
      rw [ho] at hmem_o; cases hmem_o
    rw [hl_nil, hr_nil, List.map_nil]
  | cons ρ_out rest =>
    cases rest with
    | cons _ _ => rw [ho] at hle; simp at hle
    | nil =>
      have hne_ro : ρ_out ≠ r := hnot_inner ρ_out (by rw [ho]; exact .head _)
      have hsub_p : ∀ q ∈ ps.zip arg_llbcs,
          ∀ ρ' ∈ q.1.2.collectNestedOuterRegions r, ρ' = ρ_out := fun q hq ρ' hρ' => by
        have hq1 := (List.of_mem_zip hq).1
        have hmem_o : ρ' ∈ outerRegionsOfInner ps retTy r := by
          simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
          exact .inl ⟨q.1, hq1, hρ'⟩
        rw [ho, List.mem_singleton] at hmem_o; exact hmem_o
      have hl_eq : llbcNestedPendingLoansListAt r ps arg_llbcs =
          ((ps.zip arg_llbcs).flatMap fun q => llbcLoansAt ρ_out q.1.2 q.2).filter
            fun x => x.2.hasBorrows && x.2.flatMut && x.2.containsRegion r := by
        clear hmut_llbc hmut_nested hnot_inner hle ho hmut_mem_outer
        induction ps generalizing arg_llbcs with
        | nil => cases arg_llbcs <;> rfl
        | cons p ps ih =>
          cases arg_llbcs with
          | nil => simp at hlen
          | cons v vs =>
            simp only [llbcNestedPendingLoansListAt, List.zip_cons_cons, List.flatMap_cons,
              List.filter_append]
            rw [llbcNestedPendingLoansAt_eq_of_outer hne_ro (hsub_p (p, v) (by simp)),
              ih (Nat.succ.inj hlen) fun q hq => hsub_p q (by simp [hq])]
      rw [hl_eq, hmut_llbc ρ_out, List.filter_map]
      have hfilt_eq : (muts.filter fun m => m.ρ == ρ_out).filter
            (fun m => m.τ.hasBorrows && m.τ.flatMut && m.τ.containsRegion r) =
          muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro m hm
        have heq_nest : (m.τ.hasBorrows && m.τ.flatMut) = isNestedMutSlot m.τ := by
          rcases hmut_nested m hm with hnb | ⟨_, hfl, _, _⟩
          · simp [isNestedMutSlot, hnb]
          · rw [isNestedMutSlot_eq_of_flatMut hfl, hfl, Bool.and_true]
        cases hpred : isNestedMutSlot m.τ && m.τ.containsRegion r
        · rw [heq_nest]; simp [hpred]
        · simp only [Bool.and_eq_true] at hpred
          have hmem_o := hmut_mem_outer m hm hpred.1 hpred.2
          rw [ho, List.mem_singleton] at hmem_o
          simp [heq_nest, hpred.1, hpred.2, hmem_o]
      dsimp only [Function.comp_def]
      rw [hfilt_eq]

theorem llbcNestedSlotsAt_eq_nil_of_pendingLoans_nil (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, llbcNestedPendingLoansAt r τ v = [] →
      llbcNestedParamMutSlotsAt r τ v = [] ∧ llbcNestedAdtShrSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcNestedPendingLoansAt, List.append_eq_nil_iff] at h
      have h0 := llbcNestedSlotsAt_eq_nil_of_pendingLoans_nil r h.1
      have h1 := llbcNestedSlotsAt_eq_nil_of_pendingLoans_nil r h.2
      exact ⟨by simp [llbcNestedParamMutSlotsAt, h0.1, h1.1],
        by simp [llbcNestedAdtShrSlotsAt, h0.2, h1.2]⟩
    | _ => simp [llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut ℓ_pl v_in =>
      by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · simp [llbcNestedPendingLoansAt, hc] at h
      · simp [llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt, hc]
    | _ => simp [llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ | .adt _, v, _
  | .ref _ _, v, _ | .unsafeCell _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedParamMutSlotsAt, llbcNestedAdtShrSlotsAt]

private theorem edgeSliceAux_nil (edgeChildTys : AbsId → AbsId → List DataTy)
    (prodId consId : AbsId) :
    ∀ cs : List AbsId, edgeSliceAux edgeChildTys prodId consId cs [] = []
  | [] => rfl
  | c :: cs => by
    dsimp only [edgeSliceAux]
    split
    · simp
    · simpa using edgeSliceAux_nil edgeChildTys prodId consId cs

theorem extraShrEval_perm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {xs ys : List (AbsId × IProp GF)} (hperm : xs.Perm ys) :
    extraShrEval (GF := GF) xs ⊣⊢ extraShrEval ys := by
  induction hperm with
  | nil => exact .rfl
  | @cons x xs ys _ ih =>
    dsimp only [extraShrEval, List.foldr_cons]
    exact BI.sep_congr_right ih
  | @swap x y zs =>
    dsimp only [extraShrEval, List.foldr_cons]
    exact BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extraOutsEval_perm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (ctx : NestedResCtx GF) (prodId : AbsId)
    {xs ys : List (AbsId × (List DataVal → IProp GF))} (hperm : xs.Perm ys) (hvs : List DataVal) :
    extraOutsEval (GF := GF) ctx prodId xs hvs ⊣⊢ extraOutsEval ctx prodId ys hvs := by
  induction hperm with
  | nil => exact .rfl
  | @cons x xs ys _ ih =>
    dsimp only [extraOutsEval, List.foldr_cons]
    exact BI.sep_congr_right ih
  | @swap x y zs =>
    dsimp only [extraOutsEval, List.foldr_cons]
    exact BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem extraInsEval_eq_extraOutsEval_of_childTys_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId prodId : AbsId}
    (tab : List ((SlotKey × DataTy) × DataVal)) :
    ∀ {xs : List (AbsId × (List DataVal → IProp GF))},
      (∀ p ∈ xs, ctx.edgeChildTys p.1 consId = []) →
      extraInsEval (GF := GF) ctx consId xs tab ⊣⊢ extraOutsEval ctx prodId xs []
  | [], _ => .rfl
  | p :: xs, h => by
    have hnil : ctx.edgeChildTys p.1 consId = [] := h p (.head _)
    have hex : extractChildVals ctx.edgeChildTys p.1 consId tab = [] := by
      simp [extractChildVals, hnil]
    have hsl : edgeSliceOf ctx prodId p.1 [] = [] :=
      edgeSliceAux_nil ctx.edgeChildTys prodId p.1 (ctx.consumers prodId)
    dsimp only [extraInsEval, extraOutsEval, List.foldr_cons]
    rw [hex, hsl]
    exact BI.sep_congr_right (extraInsEval_eq_extraOutsEval_of_childTys_nil tab fun q hq => h q (.tail _ hq))

private theorem list_perm_filter_split {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    by_cases hx : p x = Bool.true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons x (list_perm_filter_split p xs)
    · have hxf : p x = Bool.false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x (list_perm_filter_split p xs)).trans List.perm_middle.symm

theorem extraOutsEval_partition_by_key {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type _} [BEq α] [LawfulBEq α]
    (ctx : NestedResCtx GF) (prodId : AbsId)
    (key : AbsId × (List DataVal → IProp GF) → α) :
    ∀ {ks : List α} {xs : List (AbsId × (List DataVal → IProp GF))} {hvs : List DataVal},
      ks.Nodup →
      (∀ x ∈ xs, key x ∈ ks) →
      extraOutsEval (GF := GF) ctx prodId xs hvs ⊣⊢
        [∗list] k ∈ ks, extraOutsEval ctx prodId (xs.filter fun x => key x == k) hvs
  | [], xs, _, _, hcov => by
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x _ => exact absurd (hcov x (.head _)) (by simp)
    subst hnil; exact BI.BigSepL.bigSepL_nil.symm
  | k :: ks, xs, hvs, hnd, hcov => by
    obtain ⟨hk_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hperm := list_perm_filter_split (fun x => key x == k) xs
    have hsp := (extraOutsEval_perm ctx prodId hperm hvs).trans (extraOutsEval_append ctx prodId _ _ hvs)
    have hcov_tl : ∀ x ∈ xs.filter (fun x => !(key x == k)), key x ∈ ks := by
      intro x hx
      obtain ⟨hxm, hne⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcov x hxm) with heq | hmem
      · simp [heq] at hne
      · exact hmem
    have hfilt_eq : ∀ k' ∈ ks,
        (xs.filter (fun x => !(key x == k))).filter (fun x => key x == k') =
          xs.filter (fun x => key x == k') := fun k' hk' => by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hkx : key x == k'
      · have hne' : (key x == k) = Bool.false := by
          have := beq_iff_eq.mp hkx
          exact beq_false_of_ne (fun he => hk_not (he ▸ this ▸ hk'))
        simp [hkx, hne']
      · simp [hkx]
    have hih := extraOutsEval_partition_by_key ctx prodId key (ks := ks)
      (xs := xs.filter (fun x => !(key x == k))) (hvs := hvs) hnd_tl hcov_tl
    refine hsp.trans ((BI.sep_congr_right hih).trans ?_)
    have hcongr_ks :
        ([∗list] k' ∈ ks,
          extraOutsEval ctx prodId ((xs.filter fun x => !(key x == k)).filter fun x => key x == k') hvs) ⊣⊢
        ([∗list] k' ∈ ks, extraOutsEval ctx prodId (xs.filter fun x => key x == k') hvs) := by
      clear hsp hih hperm hcov hcov_tl hnd_tl hk_not hnd
      induction ks with
      | nil => exact .rfl
      | cons k' ks' ih_ks =>
        have hk'_eq := hfilt_eq k' (.head _)
        have htl_eq := ih_ks fun q hq => hfilt_eq q (.tail _ hq)
        constructor
        · iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]
          · rw [hk'_eq]; iexact Hhd
          · iapply htl_eq.1; iexact Htl
        · iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]
          · rw [← hk'_eq]; iexact Hhd
          · iapply htl_eq.2; iexact Htl
    constructor
    · iintro ⟨Hhd, Htl⟩
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hhd]
      · iexact Hhd
      · iapply hcongr_ks.1; iexact Htl
    · iintro H
      icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iexact Hhd
      · iapply hcongr_ks.2; iexact Htl

private theorem concretePendingProjInputs_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    ∀ {ps : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      concretePendingProjInputs (GF := GF) γt resBor r ps hvs ⊢
        concretePendingProjInputs γt resBor r ps hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (ps.filterMap fun p => giveBackDataTy? [r] p.2)⌝
  | [], [] => by
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact .nil
  | [], _ :: _ => by dsimp only [concretePendingProjInputs]; iintro H; iexfalso; iexact H
  | (ℓ_pl, τ) :: rest, hvs => by
    dsimp only [concretePendingProjInputs, List.filterMap_cons]
    cases hgb : giveBackDataTy? [r] τ with
    | none =>
      dsimp only
      iintro ⟨Hhd, Htl⟩
      icases concretePendingProjInputs_extract_dataValHasTy γt resBor r $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hhd Htl']
      · isplitl [Hhd]
        · iexact Hhd
        · iexact Htl'
      · ipureintro; exact hfa
    | some dty =>
      dsimp only
      cases hvs with
      | nil => iintro H; iexfalso; iexact H
      | cons hv hvs' =>
        iintro ⟨Hhd, Htl⟩
        icases concretePendingProjInputs_extract_dataValHasTy γt resBor r $$ Htl with ⟨Htl', %hfa⟩
        dsimp only [pendingProjLoanAtom]
        icases Hhd with ⟨%v_new, %shr_new, Hrb, Hps, Hpm⟩
        have hgb_eq : giveBackDataTy [r] τ = dty := by simp [giveBackDataTy, hgb]
        ihave Hpm_c : concreteProjMut γt r [(τ, v_new)] [hv] ∗
            ⌜List.Forall₂ DataValHasTy [hv] ([(τ, v_new)].map fun p => giveBackDataTy [r] p.1)⌝ $$ [Hpm]
        · iapply concreteProjMut_extract_dataValHasTy
          dsimp only [concreteProjMut]
          isplitl [Hpm]
          · iexact Hpm
          · ipureintro; trivial
        icases Hpm_c with ⟨Hpm_c', %hfa_c⟩
        have hdef : concreteProjMut (GF := GF) γt r [(τ, v_new)] [hv] ⊢
            iprop(ProjResMut γt [r] τ v_new hv ∗ ⌜True⌝) := by
          dsimp only [concreteProjMut]; iintro H; iexact H
        icases hdef $$ Hpm_c' with ⟨Hpm', _⟩
        cases hfa_c with
        | cons hdv _ =>
          dsimp only at hdv; rw [hgb_eq] at hdv
          isplitl [Hrb Hps Hpm' Htl']
          · isplitl [Hrb Hps Hpm']
            · iexists v_new, shr_new; iframe Hrb Hps Hpm'
            · iexact Htl'
          · ipureintro; exact .cons hdv hfa

private theorem absMutLoanInputsNested_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        absMutLoanInputsNested γt L slots hvs nestedIns ∗
          ⌜List.Forall₂ DataValHasTy hvs (slots.map fun p => eraseTyData p.2)⌝
  | [], [], [] => by
    iintro H
    isplitl [H]
    · iexact H
    · ipureintro; exact .nil
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    dsimp only [absMutLoanInputsNested, List.map_cons]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => iintro H; iexfalso; iexact H
      | cons ni nis =>
        iintro ⟨⟨Hmut, Hshr, %⟨hmatch, hshr⟩⟩, Htl⟩
        icases absMutLoanInputsNested_extract_dataValHasTy γt L $$ Htl with ⟨Htl', %hfa⟩
        isplitl [Hmut Hshr Htl']
        · isplitl [Hmut Hshr]
          · iframe Hmut Hshr; ipureintro; exact ⟨hmatch, hshr⟩
          · iexact Htl'
        · ipureintro; exact .cons hmatch.valHasType hfa
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%v_in, Hmut, %hown⟩, Htl⟩
      icases absMutLoanInputsNested_extract_dataValHasTy γt L $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hmut Htl']
      · isplitl [Hmut]
        · iexists v_in
          isplitl [Hmut]
          · iexact Hmut
          · ipureintro; exact hown
        · iexact Htl'
      · ipureintro; exact .cons hown.valHasType hfa
  | [], _ :: _, _ | _ :: _, [], _ | [], [], _ :: _ => by
    dsimp only [absMutLoanInputsNested]; iintro H; iexfalso; iexact H

private theorem absMutBorrowOutputsNested_to_concrete_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} :
    ∀ {slotsExt : List (Loan × Ty)} {slotsPl : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      slotsExt.length = slotsPl.length →
      (∀ (k : Nat) (h1 : k < slotsExt.length) (h2 : k < slotsPl.length),
        (slotsExt[k]'h1).2 = (slotsPl[k]'h2).2 ∧
        L (slotsExt[k]'h1).1 = (slotsPl[k]'h2).1 ∧
        (isNestedMutSlot (slotsExt[k]'h1).2 = Bool.true →
          ∀ v shr, ctx.resBor (slotsExt[k]'h1).1 v shr ⊢
            resBor (slotsPl[k]'h2).1 v shr)) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slotsExt hvs ⊢
        concreteAbsMutOutputsNested γt resBor slotsPl hvs
  | [], [], [], _, _ | [], [], _ :: _, _, _ | _ :: _, _ :: _, [], _, _ => .rfl
  | (ℓe, τe) :: re, (ℓp, τp) :: rp, hv :: hvs, hlen, hmatch => by
    have h0 := hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hτ : τe = τp := h0.1
    subst hτ
    have htl := absMutBorrowOutputsNested_to_concrete_ns
      (γt := γt) (hvs := hvs) (Nat.succ.inj hlen)
      (fun k hk1 hk2 => hmatch (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
    dsimp only [absMutBorrowOutputsNested, concreteAbsMutOutputsNested]
    have h0_eq : L ℓe = ℓp := h0.2.1
    by_cases hn : isNestedMutSlot τe = Bool.true
    · simp only [hn, ↓reduceIte]
      have h0_rb : ∀ v shr, ctx.resBor ℓe v shr ⊢ resBor ℓp v shr := h0.2.2 hn
      iintro ⟨⟨%v_n, %shr_n, Hmut, Hshr, Hrb, %hc⟩, Htl⟩
      isplitl [Hmut Hshr Hrb]
      · iexists v_n, shr_n
        isplitl [Hmut]
        · rw [← h0_eq]; iexact Hmut
        · isplitl [Hshr]
          · iexact Hshr
          · isplitl [Hrb]
            · iapply h0_rb; iexact Hrb
            · ipureintro; exact hc
      · iapply htl; iexact Htl
    · have hnf : isNestedMutSlot τe = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%v_o, Hmut, %hown⟩, Htl⟩
      isplitl [Hmut]
      · iexists v_o
        isplitl [Hmut]
        · rw [← h0_eq]; iexact Hmut
        · ipureintro; exact hown
      · iapply htl; iexact Htl
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen
private theorem absMutBorrowOutputs_to_remLinksRes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {r : RegionVar} :
    ∀ {ls_mut : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx
          (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) hvs ⊢
        remLinksRes γt L S_sym r ls_mut hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.filterMap_nil, absMutBorrowOutputsNested, remLinksRes]
    iintro H; iexfalso; iexact H
  | l :: ls, hvs, hmut => by
    obtain ⟨ℓ, τ, rfl, hnb⟩ := hmut l (.head _)
    have hnf : isNestedMutSlot τ = Bool.false := by
      cases τ <;> simp [isNestedMutSlot] at ⊢ hnb; all_goals simp_all
    cases hvs with
    | nil =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested, remLinksRes, InternalLink.dataTy]
      iintro H; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested, remLinksRes,
        InternalLink.dataTy, remLinkAtom]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iexact Hhd
      · iapply (absMutBorrowOutputs_to_remLinksRes fun q hq => hmut q (.tail _ hq))
        iexact Htl

private theorem absProjOutputs_to_remLinksRes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_sym : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) hvs ∗
        absProjShrOutputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) ⊢
        remLinksRes γt L S_sym r ls_sym hvs
  | [], [], _, _ => by
    dsimp only [List.filterMap_nil, absProjMutOutputs, absProjShrOutputs, remLinksRes]
    iintro ⟨_, _⟩; ipureintro; trivial
  | [], _ :: _, _, _ => by
    dsimp only [List.filterMap_nil, absProjMutOutputs]
    iintro ⟨H, _⟩; iexfalso; iexact H
  | l :: ls, hvs, hsym, hvalid => by
    obtain ⟨σ, τ, rfl⟩ := hsym l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    cases hvs with
    | nil =>
      dsimp only [List.filterMap_cons, absProjMutOutputs]
      rw [hdty]
      iintro ⟨H, _⟩; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, absProjMutOutputs, absProjShrOutputs,
        remLinksRes, InternalLink.dataTy, remLinkAtom]
      rw [hdty]
      iintro ⟨⟨Hpm, Hpm_tl⟩, ⟨Hps, Hps_tl⟩⟩
      isplitl [Hpm Hps]
      · isplitl [Hpm]
        · iexact Hpm
        · iexact Hps
      · iapply (absProjOutputs_to_remLinksRes
          (fun q hq => hsym q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)))
        isplitl [Hpm_tl]
        · iexact Hpm_tl
        · iexact Hps_tl

private theorem remLinksRes_to_absMutLoanInputsNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_mut : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) →
      remLinksRes (GF := GF) γt L S_sym r ls_mut hvs ⊢
        absMutLoanInputsNested γt L
          (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) hvs []
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.filterMap_nil, absMutLoanInputsNested, remLinksRes]
    iintro H; iexfalso; iexact H
  | l :: ls, [], hmut => by
    obtain ⟨ℓ, τ, rfl, _⟩ := hmut l (.head _)
    dsimp only [remLinksRes, InternalLink.dataTy]
    iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs', hmut => by
    obtain ⟨ℓ, τ, rfl, hnb⟩ := hmut l (.head _)
    have hnf : isNestedMutSlot τ = Bool.false := by
      cases τ <;> simp [isNestedMutSlot] at ⊢ hnb; all_goals simp_all
    dsimp only [List.filterMap_cons, remLinksRes, InternalLink.dataTy, remLinkAtom,
      absMutLoanInputsNested]
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iexact Hhd
    · iapply (remLinksRes_to_absMutLoanInputsNested fun q hq => hmut q (.tail _ hq))
      iexact Htl

private theorem remLinksRes_to_absProjInputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls_sym : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true) →
      remLinksRes (GF := GF) γt L S_sym r ls_sym hvs ⊢
        absProjMutInputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none) hvs ∗
        absProjShrInputs γt S_sym
          (ls_sym.filterMap fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none)
  | [], [], _, _ => by
    dsimp only [List.filterMap_nil, absProjMutInputs, absProjShrInputs, remLinksRes]
    iintro _; isplitl [] <;> (ipureintro; trivial)
  | [], _ :: _, _, _ => by
    dsimp only [remLinksRes]; iintro H; iexfalso; iexact H
  | l :: ls, hvs, hsym, hvalid => by
    obtain ⟨σ, τ, rfl⟩ := hsym l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    cases hvs with
    | nil =>
      dsimp only [remLinksRes, InternalLink.dataTy]; rw [hdty]
      iintro H; iexfalso; iexact H
    | cons hv hvs' =>
      dsimp only [List.filterMap_cons, remLinksRes, InternalLink.dataTy, remLinkAtom,
        absProjMutInputs, absProjShrInputs]
      rw [hdty]
      iintro ⟨⟨Hpm, Hps⟩, Htl⟩
      icases remLinksRes_to_absProjInputs
        (fun q hq => hsym q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)) $$ Htl with ⟨Hpm_tl, Hps_tl⟩
      isplitl [Hpm Hpm_tl]
      · isplitl [Hpm]
        · iexact Hpm
        · iexact Hpm_tl
      · isplitl [Hps]
        · iexact Hps
        · iexact Hps_tl

private theorem concretePendingProjInputs_to_absPendingProjInputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List InitMutLeaf} {hvs : List DataVal},
      (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx.resBor m.ℓ_ext v shr) →
      concretePendingProjInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) hvs ⊢
        absPendingProjInputs γt ctx (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r]) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by
    dsimp only [List.map, concretePendingProjInputs, absPendingProjInputs]
    iintro H; iexfalso; iexact H
  | m :: ms, hvs, hrb => by
    dsimp only [List.map, concretePendingProjInputs, absPendingProjInputs]
    cases hgb : giveBackDataTy? [r] m.τ with
    | none =>
      dsimp only [pendingProjLoanShrAtom, mkConcreteResCtx]
      iintro ⟨⟨%v_n, %shr_n, Hrb, Hps⟩, Htl⟩
      isplitl [Hrb Hps]
      · iexists v_n, shr_n
        isplitl [Hrb]
        · iapply (hrb m (.head _)); iexact Hrb
        · iexact Hps
      · iapply (concretePendingProjInputs_to_absPendingProjInputs fun q hq => hrb q (.tail _ hq))
        iexact Htl
    | some _ =>
      cases hvs with
      | nil => iintro H; iexfalso; iexact H
      | cons hv hvs' =>
        dsimp only [pendingProjLoanAtom, mkConcreteResCtx]
        iintro ⟨⟨%v_n, %shr_n, Hrb, Hps, Hpm⟩, Htl⟩
        isplitl [Hrb Hps Hpm]
        · iexists v_n, shr_n
          isplitl [Hrb]
          · iapply (hrb m (.head _)); iexact Hrb
          · isplitl [Hps]
            · iexact Hps
            · iexact Hpm
        · iapply (concretePendingProjInputs_to_absPendingProjInputs fun q hq => hrb q (.tail _ hq))
          iexact Htl

private theorem absChildOutInputs_eq_bigSepL_of_childTys_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {pids : List AbsId},
      (∀ pid ∈ pids, ctx.edgeChildTys pid consId = []) →
      ([∗list] pid ∈ pids, ctx.remAbs pid consId []) ⊢ absChildOutInputs ctx consId pids []
  | [], _ => by dsimp only [absChildOutInputs]; iintro _; ipureintro; trivial
  | pid :: pids, hnil => by
    have h0 := hnil pid (.head _)
    dsimp only [absChildOutInputs]
    rw [h0, List.length_nil, List.take_zero, List.drop_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iexact Hhd
    · iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil fun q hq => hnil q (.tail _ hq))
      iexact Htl

private theorem absChildOutShrInputs_iff_bigSepL {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {pids : List AbsId},
      absChildOutShrInputs ctx consId pids ⊣⊢ [∗list] pid ∈ pids, ctx.remAbsShr pid consId
  | [] => by dsimp only [absChildOutShrInputs]; exact BI.BigSepL.bigSepL_nil.symm
  | pid :: pids => by
    dsimp only [absChildOutShrInputs]
    refine .trans ?_ BI.BigSepL.bigSepL_cons.symm
    exact BI.sep_congr .rfl absChildOutShrInputs_iff_bigSepL

private theorem concretePendingProjShrInputs_to_absPendingProjShrInputs {hlc : HasLC}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {ctx : NestedResCtx GF}
    (hresBor : ∀ ℓ v shr, resBor ℓ v shr ⊢ ctx.resBor ℓ v shr)
    {r : RegionVar} :
    ∀ {ps : List (LLBC.Loan × LLBCSharp.Ty)},
      concretePendingProjShrInputs (GF := GF) γt resBor r ps ⊢
        absPendingProjShrInputs γt ctx (ps.map fun p => .pendingProjLoans p.1 p.2 [r])
  | [] => .rfl
  | (ℓ, τ) :: ps => by
    dsimp only [List.map, concretePendingProjShrInputs, absPendingProjShrInputs]
    refine BI.sep_mono ?_ (concretePendingProjShrInputs_to_absPendingProjShrInputs hresBor)
    dsimp only [pendingProjLoanShrAtom, mkConcreteResCtx]
    iintro ⟨%v_new, %shr_new, Hbor, Hshr⟩
    iexists v_new, shr_new
    isplitl [Hbor]
    · iapply hresBor $$ Hbor
    · iexact Hshr

private theorem absPendingProjShrOutputs_to_concretePendingProjShrOutputs {hlc : HasLC}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF} {ctx : NestedResCtx GF}
    (hresLoan : ∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ ctx.resLoan ℓ v shr hv)
    {r : RegionVar} :
    ∀ {ps : List (LLBC.Loan × LLBCSharp.Ty)},
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps.map fun p => .pendingProjBorrows p.1 p.2 [r]) ⊢
        concretePendingProjShrOutputs γt M resLoan r ps
  | [] => .rfl
  | (ℓ, τ) :: ps => by
    dsimp only [List.map, absPendingProjShrOutputs, concretePendingProjShrOutputs]
    refine BI.sep_mono ?_ (absPendingProjShrOutputs_to_concretePendingProjShrOutputs hresLoan)
    dsimp only [pendingProjBorrowShrAtom, mkConcreteResCtx]
    iintro H %v_gb %shr_gb %hv_gb Hres
    ihave Hres' := hresLoan ℓ v_gb shr_gb hv_gb $$ Hres
    iapply H $$ %v_gb %shr_gb %hv_gb Hres'

private theorem absProjMutInputs_nil_of_projBorrows_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, ∃ σ τ R, p = .projBorrows σ τ R) →
      absProjMutInputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    obtain ⟨σ, τ, R, rfl⟩ := hp p (.head _)
    exact absProjMutInputs_nil_of_projBorrows_ns (ps := ps) fun q hq => hp q (List.mem_cons_of_mem _ hq)

theorem pipe_entry_to_ConcreteAbsInterpPipeG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {id_p : AbsId}
    {links_r ls_mut ls_sym : List InternalLink}
    {A_ext_pipe_r : List AbsProj}
    {outerWaits : List AbsId}
    {pipeEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts : List InitMutLeaf}
    {pendingLoansIn : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)}
    {pipeInTys : List DataTy}
    {remTysLen : Nat}
    (hne_r : r ≠ staticRegion)
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
    (hlinksValid : ∀ l ∈ links_r, (l.dataTy r).isSome = Bool.true)
    (hlinkTys : (links_r.filterMap (InternalLink.dataTy r)).length = remTysLen)
    (hpipe_ext : A_ext_pipe_r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => .pendingProjLoans m.ℓ_ext m.τ [r])
    (hpending_eq : pendingLoansIn = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => (m.ℓ_pl, m.τ))
    (hpending_tys : (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2) = pipeInTys)
    (hresBor_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr)
    (houter_nil : ∀ p ∈ outerParents, p.2 = 0)
    (hrem_def : ∀ hvs, remAbs r hvs =
      iprop(remLinksRes (GF := GF) γt L S_sym r links_r hvs ∗
        absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (hremShr_def : remAbsShr r =
      iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
        extraShrEval (edgesExtraShrOuts edges id_p)))
    (hchild_nil : ∀ cid ∈ outerWaits, ctx₁.edgeChildTys cid id_p = [])
    (hpipe_child_nil : ctx₁.childTys id_p = [])
    (hchild_extract :
      ([∗list] p ∈ outerParents, outerChildEdge p.1 r []) ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
        extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [])
    (hchild_shr_extract :
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
        extraShrEval (edgesExtraShrIns edges id_p))
    (noPureShr : Bool := Bool.false) :
    let pipe_r : RegionAbs :=
      { absId := id_p, regions := [r], vals := links_r.flatMap InternalLink.pipeVals,
        projs := A_ext_pipe_r ++ links_r.flatMap (InternalLink.pipeProjs r), waitsOn := outerWaits,
        edgeOutTys := pipeEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty pipe_r
        (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
        (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
        ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge
          remAbsShr outerChildEdgeShr r
          pendingLoansIn outerParents [] remTysLen (normalizeBackIn pipeInTys v_back)
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro pipe_r
  have hmut_valid : ∀ l ∈ ls_mut, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_left _ hl)
  have hsym_valid : ∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_right _ hl)
  have hpipe_vals : pipe_r.vals = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (Val.borrowMut ℓ (.ignored τ))
      | _ => none) := by
    dsimp only [pipe_r]; rw [hlinks_eq, List.flatMap_append]
    have h1 : (ls_sym.flatMap InternalLink.pipeVals) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; rfl
    rw [h1, List.append_nil]
    clear h1 hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeVals, List.filterMap_cons, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hbor_tys : regionAbsBorrowMutTys pipe_r = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (ℓ, τ)
      | _ => none) := by
    rw [regionAbsBorrowMutTys, hpipe_vals]
    clear hpipe_vals hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeBorrowMutTys, Val.ty, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_projs : links_r.flatMap (InternalLink.pipeProjs r) =
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_mut.flatMap (InternalLink.pipeProjs r) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by
        obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl
    rw [h1, List.nil_append]
    clear h1 hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeProjs, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hpipe_projs : pipe_r.projs = A_ext_pipe_r ++
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    dsimp only [pipe_r]; rw [hsym_projs]
  have hno_loan_mut : regionAbsLoanMutTys pipe_r = [] := by
    dsimp only [regionAbsLoanMutTys]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [activeLoanMutTys, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hloansMutI_nil : pipe_r.loansMutI = [] := by
    dsimp only [RegionAbs.loansMutI]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutI, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hloansMutData_nil : pipe_r.vals.flatMap Val.activeLoansMutData = [] := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut hloansMutI_nil
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutData, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hnumLoans : pipe_r.numLoansMut = 0 := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]; rw [hloansMutI_nil]; rfl
  have hprojLoans_nil : pipe_r.projLoansData = [] := by
    rw [RegionAbs.projLoansData, hpipe_projs, List.filterMap_append]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projLoansSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projLoansSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap AbsProj.projLoansSlotData? = [] := by
      clear h1 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h1, h2, List.append_nil]
  have hchildOut_nil : pipe_r.childOutSlotData ctx₁.edgeChildTys = [] := by
    dsimp only [RegionAbs.childOutSlotData, pipe_r]
    rw [List.flatMap_eq_nil_iff]
    intro cid hcid
    simp [hchild_nil cid hcid]
  have hpendIn_len : pipe_r.pendingProjLoansData.length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    rw [RegionAbs.pendingProjLoansData, hpipe_projs, List.filterMap_append]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjLoansSlotData? = [] := by
      clear hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h2, List.append_nil, hpipe_ext, hpending_eq]
    clear h2 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
    induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      cases giveBackDataTy? [r] m.τ
      · exact ih
      · dsimp only [List.length_cons]; exact congrArg Nat.succ ih
  have hallIn_len : (pipe_r.allInSlotData ctx₁.edgeChildTys).length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      hloansMutData_nil, hprojLoans_nil, hchildOut_nil, hpendIn_len]
    simp
  have hmut_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_tys_len : (ls_sym.filterMap (InternalLink.dataTy r)).length = ls_sym.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp [InternalLink.dataTy, hdty, ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hnumBor_eq : pipe_r.numBorrowsMut = ls_mut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutI, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hborrowsMutData_len : (pipe_r.vals.flatMap Val.activeBorrowsMutData).length = ls_mut.length := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutData, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hprojBor_len : pipe_r.projBorrowsData.length = ls_sym.length := by
    rw [RegionAbs.projBorrowsData, hpipe_projs, List.filterMap_append]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projBorrowsSlotData?]
    rw [h1, List.nil_append]
    clear h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hmut_tys_len hsym_tys_len
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, hdty, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq)))
  have hpendBor_nil : pipe_r.pendingProjBorrowsData = [] := by
    rw [RegionAbs.pendingProjBorrowsData, hpipe_projs, List.filterMap_append]
    have h1 : A_ext_pipe_r.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.pendingProjBorrowsSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjBorrowsSlotData? = [] := by
      clear h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hprojBor_len hmut_tys_len hsym_tys_len
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h1, h2, List.append_nil]
  have hallOut_len : pipe_r.allOutSlotData.length = remTysLen := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      hpendBor_nil, List.length_nil, Nat.add_zero, hborrowsMutData_len, hprojBor_len,
      ← hmut_tys_len, ← hsym_tys_len, ← List.length_append, ← List.filterMap_append, ← hlinks_eq, hlinkTys]
  have hnChild_zero : (outerParents.map Prod.snd).sum = 0 :=
    list_sum_eq_zero_iff.mpr fun n hn => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn; exact houter_nil p hp
  have hno_pend_shr : absProjShrInputs (GF := GF) γt S_sym pipe_r.projs = iprop(emp) := by
    rw [hpipe_projs]
    have h2 : ∀ ps, absProjShrInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ ps) =
        absProjShrInputs γt S_sym ps := fun ps => by
      rw [hpipe_ext]
      induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
      | nil => rfl
      | cons m ms ih => simp [absProjShrInputs, ih]
    rw [h2]
    exact absProjShrInputs_nil_of_projBorrows_ns _ fun p hp => by
      obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
      obtain ⟨σ, τ, rfl⟩ := hsym_l l hl
      cases hlm; exact ⟨σ, τ, rfl⟩
  have hshr_emp : (emp : IProp GF) ⊢ shrTokBag γt L S FracMap.empty [] := by
    iintro _; dsimp only [shrTokBag]; ipureintro; trivial
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, _, _, hex_in⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hinterp⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  dsimp only [ConcreteAbsInterpPipeG]
  isplit
  · icases BI.and_elim_l $$ Hinterp with Hshr_pure
    iintro %hpure Hpend_shr Hchild_shr
    have ⟨_, hpure_m⟩ := (Bool.and_eq_true _ _).mp hpure
    have hnp_f : noPureShr = Bool.false := by cases noPureShr <;> simp_all
    have hpend_shr_in' : concretePendingProjShrInputs γt resBor r pendingLoansIn ⊢
        absPendingProjShrInputs γt ctx₁ pipe_r.projs := by
      rw [hpipe_projs]
      have hskip_shr_b : ∀ ps, (∀ p ∈ ps, ∃ σ τ, p = .projBorrows σ τ [r]) →
          absPendingProjShrInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ ps) =
            absPendingProjShrInputs γt ctx₁ A_ext_pipe_r := fun ps hps => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil =>
          induction ps with
          | nil => rfl
          | cons p ps ihp =>
            obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
            exact ihp (fun q hq => hps q (.tail _ hq))
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjShrInputs, ihm]
      rw [hskip_shr_b _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      suffices h : ∀ ms : List InitMutLeaf,
          (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr) →
          concretePendingProjShrInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) ⊢
            absPendingProjShrInputs γt ctx₁ (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r]) by
        exact h _ fun m hm =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hresBor_eq m hm'.1 hba.1 hba.2
      intro ms hms
      induction ms with
      | nil => exact .rfl
      | cons m ms ihm =>
        simp only [List.map_cons, concretePendingProjShrInputs, absPendingProjShrInputs]
        refine BI.sep_mono ?_ (ihm fun q hq => hms q (.tail _ hq))
        dsimp only [pendingProjLoanShrAtom, mkConcreteResCtx]
        iintro ⟨%v_new, %shr_new, Hbor, Hshr⟩
        iexists v_new, shr_new
        isplitl [Hbor]
        · iapply (hms m (.head _) v_new shr_new) $$ Hbor
        · iexact Hshr
    ihave Hpend_shr_abs : absPendingProjShrInputs γt ctx₁ pipe_r.projs $$ [Hpend_shr]
    · iapply hpend_shr_in'; iexact Hpend_shr
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗ extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL.mpr; iexact Hrem_waits_shr
    let emp_ls : List Loan := []
    imod Hshr_pure $$ %⟨hpure_m, hnp_f⟩ %emp_ls %⟨.nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
        [] Hraw Hpsh [] Hpend_shr_abs Hch_shr_abs Hex_shr_in with
        ⟨%ls_out, %_, _Hshr_out, _Hpso, _Hpend_out, Hrem_shr_out, Hextra_shr_out⟩
    · iapply hshr_emp; ipureintro; trivial
    · rw [hno_pend_shr]; ipureintro; trivial
    · imodintro
      isplitl []
      · dsimp only [concretePendingProjShrOutputs]; ipureintro; trivial
      · rw [hremShr_def]
        isplitl [Hrem_shr_out]
        · iexact Hrem_shr_out
        · iexact Hextra_shr_out
  · icases BI.and_elim_r $$ Hinterp with Hrun
    iintro %pipeIns %Φ_panic %Ψ %hlen_p Hwp Hpend Hchild Hchild_shr
    have hlen_p' : pipeIns.length = (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
      rw [hlen_p, hnChild_zero, Nat.add_zero]
    have htake_p : pipeIns.take (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length = pipeIns :=
      List.take_of_length_le (Nat.le_of_eq hlen_p')
    have hdrop_p : pipeIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length = [] :=
      List.drop_of_length_le (Nat.le_of_eq hlen_p')
    irevert Hpend Hchild
    rw [htake_p, hdrop_p]
    iintro Hpend Hchild
    icases concretePendingProjInputs_extract_dataValHasTy γt resBor r $$ Hpend with ⟨Hpend', %hfa_in⟩
    rw [hpending_tys] at hfa_in
    irevert Hwp
    rw [normalizeBackIn_of_forall2 v_back hfa_in]
    iintro Hwp
    have hchild_edges_eq : ∀ {l : List (RegionVar × Nat)},
        (∀ p ∈ l, p.2 = 0) →
        concreteChildEdgesIn outerChildEdge r l [] ⊢ [∗list] p ∈ l, outerChildEdge p.1 r [] := by
      intro l hl
      induction l with
      | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons p ps ih =>
        have hp0 := hl p (.head _)
        dsimp only [concreteChildEdgesIn]
        rw [hp0, List.take_zero, List.drop_zero]
        simp only [Nat.zero_le, ↓reduceIte]
        iintro ⟨Hhd, Htl⟩
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hhd]
        · iexact Hhd
        · iapply (ih fun q hq => hl q (.tail _ hq)); iexact Htl
    ihave ⟨Hrem_waits, Hex_in_out⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
          extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] $$ [Hchild]
    · iapply hchild_extract
      iapply (hchild_edges_eq houter_nil)
      iexact Hchild
    ihave Hch_abs : absChildOutInputs ctx₁ pipe_r.absId pipe_r.waitsOn
        (pipeIns.drop (pipe_r.numInSlots + pipe_r.pendingProjLoansData.length)) $$ [Hrem_waits]
    · have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, Nat.zero_add, hpendIn_len, hdrop_p]
      iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil hchild_nil)
      iexact Hrem_waits
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
          extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL.mpr; iexact Hrem_waits_shr
    ihave Hex_in : extraInsEval ctx₁ id_p (edgesExtraIns edges id_p)
        (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip pipeIns) $$ [Hex_in_out]
    · iapply (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp =>
        hchild_nil p.1 (hex_in p hp)).mpr
      iexact Hex_in_out
    have hpend_in' : concretePendingProjInputs γt resBor r pendingLoansIn pipeIns ⊢
        absPendingProjInputs γt ctx₁ pipe_r.projs
          ((pipeIns.drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) := by
      have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, List.drop_zero, hpendIn_len, List.take_of_length_le (Nat.le_of_eq hlen_p')]
      rw [hpipe_projs]
      have hskip_b : ∀ ps, (∀ p ∈ ps, ∃ σ τ, p = .projBorrows σ τ [r]) →
          ∀ vs, absPendingProjInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ ps) vs =
            absPendingProjInputs γt ctx₁ A_ext_pipe_r vs := fun ps hps vs => by
        rw [hpipe_ext]
        clear hnumIn
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) generalizing vs with
        | nil =>
          induction ps generalizing vs with
          | nil => rfl
          | cons p ps ihp =>
            obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
            exact ihp (fun q hq => hps q (.tail _ hq)) vs
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjInputs]
          cases giveBackDataTy? [r] m.τ <;> dsimp only
          · rw [ihm]
          · cases vs with
            | nil => rfl
            | cons v vs' => dsimp only; rw [ihm vs']
      rw [hskip_b _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      exact concretePendingProjInputs_to_absPendingProjInputs fun m hm v shr =>
        have hm' := List.mem_filter.mp hm
        have hba := (Bool.and_eq_true _ _).mp hm'.2
        hresBor_eq m hm'.1 hba.1 hba.2 v shr
    ihave Hpend_abs : absPendingProjInputs γt ctx₁ pipe_r.projs
        ((pipeIns.drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) $$ [Hpend']
    · iapply hpend_in'; iexact Hpend'
    have hmut_nil : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys pipe_r)
        (pipeIns.take pipe_r.numLoansMut) [] = iprop(emp) := by
      rw [hno_loan_mut, hnumLoans, List.take_zero]; rfl
    have hpmut_nil : absProjMutInputs (GF := GF) γt S_sym pipe_r.projs
        ((pipeIns.drop pipe_r.numLoansMut).take pipe_r.projLoansData.length) = iprop(emp) := by
      rw [hprojLoans_nil, List.length_nil, List.take_zero]
      rw [hpipe_projs]
      have h1 : ∀ ps, absProjMutInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ ps) [] =
          absProjMutInputs γt S_sym ps [] := fun ps => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutInputs, ih]
      rw [h1]
      exact absProjMutInputs_nil_of_projBorrows_ns fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩
    let emp_nis : List (LLBC.Val × ShrList) := []
    let emp_ls : List Loan := []
    imod Hrun $$ %pipeIns %emp_nis %Φ_panic %Ψ %emp_ls
      %⟨hlen_p'.trans hallIn_len.symm, .nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
      Hwp [] [] Hpend_abs Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in [] Hraw Hpsh [] with
      ⟨%pipeOuts, %ls_out, %⟨hallOut_eq, _, _⟩, HΨ_out, Hbm, Hpout, _Hpend_out, _Hres_out,
        Hrem_out, Hrem_shr_out, _Hshr_out, Hpso, Hextra_out, Hextra_shr_out⟩
    · rw [hmut_nil]; ipureintro; trivial
    · rw [hpmut_nil]; ipureintro; trivial
    · iapply hshr_emp; ipureintro; trivial
    · rw [hno_pend_shr]; ipureintro; trivial
    · have hlen_out : pipeOuts.length = 0 + remTysLen := by
        rw [hallOut_eq, hpipe_child_nil, List.length_nil, Nat.add_zero, hallOut_len, Nat.zero_add]
      have htake_all : pipeOuts.take pipe_r.allOutSlotData.length = pipeOuts :=
        List.take_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have hdrop_all : pipeOuts.drop pipe_r.allOutSlotData.length = [] :=
        List.drop_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have hnumOut : pipe_r.numOutSlots = ls_mut.length + ls_sym.length := by
        rw [RegionAbs.numOutSlots_eq, hnumBor_eq]
        change ls_mut.length + pipe_r.projBorrowsData.length = _
        rw [hprojBor_len]
      have htake_nout : pipeOuts.take pipe_r.numOutSlots = pipeOuts :=
        List.take_of_length_le (by
          rw [hlen_out, Nat.zero_add, hnumOut, ← hmut_tys_len, ← hsym_tys_len, ← List.length_append,
            ← List.filterMap_append, ← hlinks_eq, hlinkTys]
          omega)
      irevert Hbm Hpout Hrem_out Hextra_out
      rw [htake_all, hdrop_all, htake_nout]
      iintro Hbm Hpout Hrem_out Hextra_out
      have hp_take : (pipeOuts.take pipe_r.numBorrowsMut) =
          pipeOuts.take (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [hnumBor_eq, hmut_tys_len]
      have hp_drop : (pipeOuts.drop pipe_r.numBorrowsMut) =
          pipeOuts.drop (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [hnumBor_eq, hmut_tys_len]
      irevert Hbm Hpout
      rw [hp_take, hp_drop]
      iintro Hbm Hpout
      ihave Hrem_mut : remLinksRes γt L S_sym r ls_mut
          (pipeOuts.take (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hbm]
      · irevert Hbm; rw [hbor_tys]; iintro Hbm
        iapply (absMutBorrowOutputs_to_remLinksRes hmut_l)
        iexact Hbm
      have hskip_pout : ∀ ps, absProjMutOutputs (GF := GF) γt S_sym (A_ext_pipe_r ++ ps)
            (pipeOuts.drop (ls_mut.filterMap (InternalLink.dataTy r)).length) =
          absProjMutOutputs γt S_sym ps
            (pipeOuts.drop (ls_mut.filterMap (InternalLink.dataTy r)).length) := fun ps => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutOutputs, ih]
      have hskip_pshr : ∀ ps, absProjShrOutputs (GF := GF) γt S_sym (A_ext_pipe_r ++ ps) =
          absProjShrOutputs γt S_sym ps := fun ps => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrOutputs, ih]
      irevert Hpout Hpso
      rw [hpipe_projs, hskip_pout, hskip_pshr]
      iintro Hpout Hpso
      ihave Hrem_sym : remLinksRes γt L S_sym r ls_sym
          (pipeOuts.drop (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hpout Hpso]
      · iapply (absProjOutputs_to_remLinksRes hsym_l hsym_valid)
        isplitl [Hpout]
        · iexact Hpout
        · iexact Hpso
      have hle_mut : (ls_mut.filterMap (InternalLink.dataTy r)).length ≤ pipeOuts.length := by
        rw [hlen_out, Nat.zero_add, ← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append]
        exact Nat.le_add_right _ _
      ihave Hrem_all : remLinksRes γt L S_sym r links_r pipeOuts $$ [Hrem_mut Hrem_sym]
      · rw [hlinks_eq]
        iapply (remLinksRes_append γt L S_sym r hmut_valid hle_mut).mpr
        isplitl [Hrem_mut]
        · iexact Hrem_mut
        · iexact Hrem_sym
      imodintro
      iexists pipeOuts
      isplitl []
      · ipureintro; exact hlen_out
      isplitl [HΨ_out]
      · iexact HΨ_out
      isplitl []
      · dsimp only [List.filterMap, List.length, List.take, concretePendingProjOutputs]
        ipureintro; trivial
      · isplitl [Hrem_all Hrem_out Hextra_out]
        · dsimp only [List.filterMap, List.length, List.drop]
          rw [hrem_def pipeOuts]
          isplitl [Hrem_all]
          · iexact Hrem_all
          · isplitl [Hrem_out]
            · iexact Hrem_out
            · iexact Hextra_out
        · rw [hremShr_def]
          isplitl [Hrem_shr_out]
          · iexact Hrem_shr_out
          · iexact Hextra_shr_out

private theorem absProjMutInputs_middle_projBorrows_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar} :
    ∀ (ps₁ ps₂ ps₃ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ, p = .projBorrows σ τ [r]) →
      absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ (ps₂ ++ ps₃)) vs =
        absProjMutInputs γt S_sym (ps₁ ++ ps₃) vs
  | [], ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, rfl⟩ := hps₂ p (.head _)
      exact ih (fun q hq => hps₂ q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs]
      cases giveBackDataTy? R τ
      · exact absProjMutInputs_middle_projBorrows_ns ps₁ ps₂ ps₃ vs hps₂
      · cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only
          rw [absProjMutInputs_middle_projBorrows_ns ps₁ ps₂ ps₃ vs' hps₂]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutInputs_middle_projBorrows_ns ps₁ ps₂ ps₃ vs hps₂

private theorem absProjMutInputs_split_projLoans_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (n : Nat) (hvs : List DataVal),
      (∀ p ∈ ps₁, ∃ σ τ R, p = .projLoans σ τ R) →
      (ps₁.filterMap AbsProj.projLoansSlotData?).length = n →
      n ≤ hvs.length →
      absProjMutInputs (GF := GF) γt S_sym ps₁ (hvs.take n) ∗
          absProjMutInputs γt S_sym ps₂ (hvs.drop n) ⊢
        absProjMutInputs γt S_sym (ps₁ ++ ps₂) hvs
  | [], ps₂, n, hvs, _, hn, _ => by
    dsimp only [List.filterMap, List.length] at hn
    subst hn
    dsimp only [List.take_zero, List.drop_zero, List.nil_append, absProjMutInputs]
    exact BI.emp_sep.1
  | p :: ps₁, ps₂, n, hvs, hp₁, hn, hle => by
    obtain ⟨σ, τ, R, rfl⟩ := hp₁ p (.head _)
    have hp₁' : ∀ q ∈ ps₁, ∃ σ τ R, q = .projLoans σ τ R := fun q hq => hp₁ q (List.mem_cons_of_mem _ hq)
    dsimp only [List.filterMap, AbsProj.projLoansSlotData?, List.cons_append, absProjMutInputs] at hn ⊢
    cases hgb : giveBackDataTy? R τ with
    | none =>
      rw [hgb] at hn
      dsimp only at hn ⊢
      exact absProjMutInputs_split_projLoans_ns ps₁ ps₂ n hvs hp₁' hn hle
    | some dty =>
      rw [hgb] at hn
      simp only [Option.map_some, List.length_cons] at hn
      subst hn
      cases hvs with
      | nil => simp at hle
      | cons hv hvs' =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        exact BI.sep_assoc.1.trans (BI.sep_mono .rfl (absProjMutInputs_split_projLoans_ns ps₁ ps₂ _ hvs' hp₁' rfl (Nat.le_of_succ_le_succ hle)))

private theorem absProjMutOutputs_append_projLoans_right_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ R, p = .projLoans σ τ R) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutOutputs γt S_sym ps₁ vs
  | [], ps₂, vs, hps₂ => by
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, R, rfl⟩ := hps₂ p (.head _)
      exact ih (fun q hq => hps₂ q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs]
      cases giveBackDataTy? R τ
      · exact absProjMutOutputs_append_projLoans_right_ns ps₁ ps₂ vs hps₂
      · cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only
          rw [absProjMutOutputs_append_projLoans_right_ns ps₁ ps₂ vs' hps₂]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutOutputs_append_projLoans_right_ns ps₁ ps₂ vs hps₂

private theorem absMutLoanInputsNested_append_noNested_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ (s₁ s₂ : List (Loan × Ty)) (hvs : List DataVal),
      (∀ p ∈ s₁, isNestedMutSlot p.2 = Bool.false) →
      (∀ p ∈ s₂, isNestedMutSlot p.2 = Bool.false) →
      s₁.length ≤ hvs.length →
      absMutLoanInputsNested (GF := GF) γt L s₁ (hvs.take s₁.length) [] ∗
          absMutLoanInputsNested γt L s₂ (hvs.drop s₁.length) [] ⊢
        absMutLoanInputsNested γt L (s₁ ++ s₂) hvs []
  | [], s₂, hvs, _, _, _ => by
    dsimp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append, absMutLoanInputsNested]
    exact BI.emp_sep.1
  | (ℓ, τ) :: s₁, s₂, hvs, h₁, h₂, hle => by
    cases hvs with
    | nil => simp at hle
    | cons hv hvs' =>
      have hn : isNestedMutSlot τ = Bool.false := h₁ (ℓ, τ) (.head _)
      dsimp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
        absMutLoanInputsNested]
      rw [hn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_assoc.1.trans (BI.sep_mono .rfl (absMutLoanInputsNested_append_noNested_ns s₁ s₂ hvs'
        (fun q hq => h₁ q (List.mem_cons_of_mem _ hq)) h₂ (Nat.le_of_succ_le_succ hle)))

private theorem absMutLoanInputsNested_id_map_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ (s : List (Loan × Ty)) (hvs : List DataVal) (nestedIns : List (LLBC.Val × ShrList)),
      absMutLoanInputsNested (GF := GF) γt id (s.map fun p => (L p.1, p.2)) hvs nestedIns ⊢
        absMutLoanInputsNested γt L s hvs nestedIns
  | [], [], ns => by
    simp only [List.map_nil]; cases ns <;> simp only [absMutLoanInputsNested] <;> (istart; iintro H; iexact H)
  | [], _ :: _, _ => by
    simp only [List.map_nil, absMutLoanInputsNested]; istart; iintro H; iexact H
  | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    simp only [List.map_cons, absMutLoanInputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => exact .rfl
      | cons p ns =>
        dsimp only
        exact BI.sep_mono .rfl (absMutLoanInputsNested_id_map_ns rest hvs ns)
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_mono .rfl (absMutLoanInputsNested_id_map_ns rest hvs nestedIns)

private theorem absNestedLoanResiduals_to_concrete_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv, ctx.resLoan p.1 v shr hv ⊢ resLoan (L p.1) v shr hv) →
      absNestedLoanResiduals ctx slots hvs nestedIns ⊢
        absNestedLoanResiduals (mkConcreteResCtx resBor resLoan) (slots.map fun p => (L p.1, p.2)) hvs nestedIns
  | [], [], ns, _ => by
    simp only [List.map_nil]; cases ns <;> simp only [absNestedLoanResiduals] <;> (istart; iintro H; iexact H)
  | [], _ :: _, _, _ => by
    simp only [List.map_nil, absNestedLoanResiduals]; istart; iintro H; iexact H
  | _ :: _, [], _, _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns, hrl => by
    have hrl' : ∀ p ∈ rest, isNestedMutSlot p.2 = Bool.true → ∀ v shr hv, ctx.resLoan p.1 v shr hv ⊢ resLoan (L p.1) v shr hv :=
      fun p hp => hrl p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => exact .rfl
      | cons p ns =>
        dsimp only [mkConcreteResCtx]
        exact BI.sep_mono (hrl (ℓ, τ) (.head _) hn p.1 p.2 hv)
          (absNestedLoanResiduals_to_concrete_ns hrl')
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_to_concrete_ns hrl'

private theorem absMutBorrowOutputsNested_to_concrete_nested_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → ∀ v shr, ctx.resBor p.1 v shr ⊢ resBor (L p.1) v shr) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs ⊢
        concreteAbsMutOutputsNested γt resBor (slots.map fun p => (L p.1, p.2)) hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | _ :: _, [], _ => by simp only [List.map_cons]; exact .rfl
  | (ℓ, τ) :: rest, hv :: hvs, hrb => by
    have hrb' : ∀ p ∈ rest, isNestedMutSlot p.2 = Bool.true → ∀ v shr, ctx.resBor p.1 v shr ⊢ resBor (L p.1) v shr :=
      fun p hp => hrb p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, absMutBorrowOutputsNested, concreteAbsMutOutputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, Hrb_in, %Hp⟩
        iexists v_new, shr_new
        iframe Hpt Hbag
        isplitl [Hrb_in]
        · iapply (hrb (ℓ, τ) (.head _) hn); iexact Hrb_in
        · ipureintro; exact Hp
      · iapply (absMutBorrowOutputsNested_to_concrete_nested_ns hrb')
        iexact Htl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_mono .rfl (absMutBorrowOutputsNested_to_concrete_nested_ns hrb')

theorem retShrFold_mem_ns : ∀ {shrs : List RetShrLeaf} {ℓ : Loan},
    (retShrFold shrs ℓ).isSome = Bool.true → ℓ ∈ shrs.map RetShrLeaf.ℓ_ret
  | [], ℓ, h => by simp [retShrFold, FracMap.empty] at h
  | e :: es, ℓ, h => by
    dsimp only [retShrFold] at h
    by_cases heq : e.ℓ_ret = ℓ
    · subst heq; exact .head _
    · apply List.mem_cons_of_mem
      apply retShrFold_mem_ns
      change ((FracMap.single e.ℓ_ret e.q.toShrFrac).add (retShrFold es) ℓ).isSome = Bool.true at h
      have hs : FracMap.single e.ℓ_ret e.q.toShrFrac ℓ = none := by
        simp [FracMap.single, beq_iff_eq, Ne.symm heq]
      dsimp only [FracMap.add] at h
      rw [hs] at h
      cases h2 : retShrFold es ℓ <;> simp_all [optQpAdd]

private theorem flatMap_activeLoansMutData_length (vs : List Val) :
    (vs.flatMap Val.activeLoansMutData).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeLoansMutData_length, ih]

private theorem flatMap_activeBorrowsMutData_length (vs : List Val) :
    (vs.flatMap Val.activeBorrowsMutData).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeBorrowsMutData_length, ih]

private theorem flatMap_activeLoanMutTys_length (vs : List Val) :
    (vs.flatMap activeLoanMutTys).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeLoanMutTys_length_ns, ih]

private theorem flatMap_activeBorrowMutTys_length (vs : List Val) :
    (vs.flatMap activeBorrowMutTys).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeBorrowMutTys_length_ns, ih]

private theorem shr_pool_in_split_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req : FracMap} {r : RegionVar}
    (hne_r : r ≠ staticRegion)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((f_pool_r.add (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ)) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S f_pool_r ls_all ∗
        rawShrTokBag γt (shrs_ret_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag γt L S q_req ls_all ∗
        shrTokBag γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all := by
  intro shrs_ret_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ret
  iintro ⟨Hpool, Hraw⟩
  ihave Hret_bag : shrTokBag γt L S (retShrFold shrs_ret_r) (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hraw]
  · iapply (rawShrTokBag_to_shrTokBag_ns (fun e he => hLS_ret e (List.mem_filter.mp he).1) hnd_ret_r)
    iexact Hraw
  ihave Hret_all : shrTokBag γt L S (retShrFold shrs_ret_r) ls_all $$ [Hret_bag]
  · dsimp only [ls_all, regionPoolInLs]
    iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := retShrFold shrs_ret_r)
        (fun ℓ hℓ => List.mem_append_left _ hℓ) hnd_ret_r hnd_all
        (fun ℓ _ hnin => by
          cases h : retShrFold shrs_ret_r ℓ with
          | none => rfl
          | some q =>
            exfalso; apply hnin
            exact retShrFold_mem_ns (by rw [h]; rfl))).mp
    iexact Hret_bag
  ihave Hcomb : shrTokBag γt L S (f_pool_r.add (retShrFold shrs_ret_r)) ls_all $$ [Hpool Hret_all]
  · iapply (shrTokBag_add γt L S f_pool_r (retShrFold shrs_ret_r) ls_all).mpr
    isplitl [Hpool]
    · iexact Hpool
    · iexact Hret_all
  icases (shrTokBag_split_le γt L S hreq_le ls_all).mp $$ Hcomb with ⟨Hreq, Hrem⟩
  isplitl [Hreq]
  · iexact Hreq
  · iexact Hrem

private theorem shr_pool_out_collect_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req f_out : FracMap} {r : RegionVar} {ls_out : List Loan}
    (hne_r : r ≠ staticRegion)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hls_out : ls_out.Nodup)
    (hcov_out : ∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (f_pool_r e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let paramShrs_r := paramShrs_flat.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all ∗
        shrTokBag γt L S f_out ls_out ⊢
      rawShrTokBag γt (paramShrs_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  intro shrs_ret_r paramShrs_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r
  have hnd_ext_r : (paramShrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ext
  let ls_comb := mergeNodupLs ls_all ls_out
  have hnd_comb : ls_comb.Nodup := mergeNodupLs_nodup hls_out
  let f_rem : FracMap := fun ℓ => if ℓ ∈ ls_all then ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ℓ else none
  iintro ⟨Hrem, Hout⟩
  ihave Hrem_f : shrTokBag γt L S f_rem ls_all $$ [Hrem]
  · rw [shrTokBag_congr_ns (L := L) (S := S) (g := f_rem) (fun ℓ hℓ => by simp [f_rem, hℓ])]
    iexact Hrem
  ihave Hrem_c : shrTokBag γt L S f_rem ls_comb $$ [Hrem_f]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs (xs := ls_all) (ys := ls_out)).mpr (.inl hℓ))
        hnd_all hnd_comb (fun ℓ _ hnin => by simp [f_rem, hnin])).mp
    iexact Hrem_f
  ihave Hout_c : shrTokBag γt L S f_out ls_comb $$ [Hout]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs (xs := ls_all) (ys := ls_out)).mpr (.inr hℓ))
        hls_out hnd_comb (fun ℓ _ hnin => by
          cases h : f_out ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (hcov_out ℓ (by simp [h])))).mp
    iexact Hout
  ihave Hmerged : shrTokBag γt L S (f_rem.add f_out) ls_comb $$ [Hrem_c Hout_c]
  · iapply (shrTokBag_add γt L S f_rem f_out ls_comb).mpr
    isplitl [Hrem_c]
    · iexact Hrem_c
    · iexact Hout_c
  have hle_ext : ∀ ℓ, optQpLe (shrExtFullFold paramShrs_r ℓ) ((f_rem.add f_out) ℓ) := by
    intro ℓ
    cases h : shrExtFullFold paramShrs_r ℓ with
    | none => exact optQpLe_none _
    | some q =>
      have hmem_m : ℓ ∈ paramShrs_r.map InitShrLeaf.ℓ_ext :=
        shrExtFullFold_mem_ns (by rw [h]; rfl)
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hmem_m
      have he_flat := (List.mem_filter.mp he_mem).1
      have he_rho : e.ρ = r := beq_iff_eq.mp (List.mem_filter.mp he_mem).2
      have hq_eq : shrExtFullFold paramShrs_r e.ℓ_ext = some e.q.toShrFrac :=
        shrExtFullFold_apply_uniq_ns hnd_ext_r e he_mem (he_rho.symm ▸ hne_r)
      rw [h] at hq_eq
      have hmem_all : e.ℓ_ext ∈ ls_all :=
        List.mem_append_right _ hmem_m
      have hret_none : retShrFold shrs_ret_r e.ℓ_ext = none := by
        cases hrt : retShrFold shrs_ret_r e.ℓ_ext with
        | none => rfl
        | some q' =>
          exfalso
          have hm := retShrFold_mem_ns (by rw [hrt]; rfl)
          obtain ⟨er, her, heq⟩ := List.mem_map.mp hm
          exact hdisj_ri er (List.mem_filter.mp her).1 e he_flat (he_rho.symm ▸ hne_r) heq
      have hrem_eq : f_rem e.ℓ_ext = f_pool_r e.ℓ_ext := by
        dsimp only [f_rem, FracMap.sub]
        simp only [hmem_all, ↓reduceIte, hreq_disj_ext e he_flat he_rho, FracMap.add, hret_none]
        have hadd0 : optQpAdd (f_pool_r e.ℓ_ext) none = f_pool_r e.ℓ_ext := by
          cases f_pool_r e.ℓ_ext <;> rfl
        rw [hadd0, optQpSub_none_right]
      dsimp only [FracMap.add]
      rw [hrem_eq, hout_sum e he_flat he_rho, ← hq_eq]
      exact optQpLe_refl _
  icases (shrTokBag_split_le γt L S hle_ext ls_comb).mp $$ Hmerged with ⟨Hext_c, _⟩
  ihave Hext : shrTokBag γt L S (shrExtFullFold paramShrs_r) (paramShrs_r.map InitShrLeaf.ℓ_ext) $$ [Hext_c]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := shrExtFullFold paramShrs_r)
        (fun ℓ hℓ => (mem_mergeNodupLs (xs := ls_all) (ys := ls_out)).mpr (.inl (List.mem_append_right _ hℓ)))
        hnd_ext_r hnd_comb (fun ℓ _ hnin => by
          cases h : shrExtFullFold paramShrs_r ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (shrExtFullFold_mem_ns (by rw [h]; rfl)))).mpr
    iexact Hext_c
  have hns_param_r : ∀ e ∈ paramShrs_r, e.ρ ≠ staticRegion :=
    fun e he => (beq_iff_eq.mp (List.mem_filter.mp he).2).symm ▸ hne_r
  iapply (shrTokBag_to_rawShrTokBag_ns hns_param_r
    (fun e he => hLS_ext e (List.mem_filter.mp he).1 (hns_param_r e he)) hnd_ext_r)
  iexact Hext

theorem absProjShrOutputs_append_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (ps₀ ps₁ : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrOutputs γt S_sym ps₀ ∗ absProjShrOutputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [List.cons_append, absProjShrOutputs]
      exact (BI.sep_congr .rfl ih).trans BI.sep_assoc.symm
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ih

theorem main_entry_to_ConcreteAbsInterpMainNestedG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {id_m id_p : AbsId}
    {links_r ls_mut ls_sym : List InternalLink}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {mainEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {muts : List InitMutLeaf} {paramShrs_flat : List InitShrLeaf} {symBs : List InitSymBLeaf}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {fracsAbsReq : AbsId → FracMap}
    {q_req f_out f_pool : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {remTysLen : Nat}
    (hne_r : r ≠ staticRegion)
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
    (hlinksValid : ∀ l ∈ links_r, (l.dataTy r).isSome = Bool.true)
    (hlinkTys : (links_r.filterMap (InternalLink.dataTy r)).length = remTysLen)
    (hmain_child_nil : ctx₁.childTys id_m = [])
    (hpipe_edge_nil : ctx₁.edgeChildTys id_p id_m = [])
    (hrem_def : ∀ hvs, remAbs r hvs =
      iprop(remLinksRes (GF := GF) γt L S_sym r links_r hvs ∗ ctx₁.remAbs id_p id_m [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (hremShr_def : remAbsShr r =
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p)))
    (hex_in_main : ∀ p ∈ edgesExtraIns edges id_m, p.1 = id_p)
    (hex_out_pipe_to_main :
      extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] ⊢
        extraOutsEval ctx₁ id_m (edgesExtraIns edges id_m) [])
    (hex_shr_pipe_to_main :
      extraShrEval (edgesExtraShrOuts edges id_p) ⊢
        extraShrEval (edgesExtraShrIns edges id_m))
    (_hex_out_main : edgesExtraOuts edges id_m = [])
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hmut_ret_noBor : ∀ m ∈ muts_ret, m.τ.hasBorrows = Bool.false)
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl)
    (hmut_ext_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hpmut_in : ∀ hvs : List DataVal, hvs.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn hvs ⊢ absProjMutInputs γt S_sym A_out_ret_projs hvs)
    (hpshr_in : rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r projShrIn ⊢ absProjShrInputs γt S_sym A_out_ret_projs)
    (hpmut_out : ∀ hvs : List DataVal, hvs.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs hvs ⊢ concreteProjMut γt r projMutOut hvs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗ concreteProjShr γt r projShrOut)
    (hshr_perm_in : (shrTokAt r shrRets).Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)))
    (hshr_perm_out : (shrTokAt r shrArgs).Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)))
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hdisj_A_shr : ∀ w ∈ A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
      ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false)
    (hcls_cov : ∀ w ∈ A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (hlinks_align : projMutIn = [] ∨ ls_mut = [])
    (hlinks_sym_pure : ls_sym = [] ∨ LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false)
    (noPureShr : Bool := Bool.false) :
    let main_r : RegionAbs :=
      { absId := id_m, regions := [r],
        vals := A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals,
        projs := A_out_ret_projs ++ A_ext_projs ++ links_r.flatMap (InternalLink.mainProjs r),
        waitsOn := [id_p], edgeOutTys := mainEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
          borrowsOut projMutOut projShrOut
          (shrTokAt r shrRets) (shrTokAt r shrArgs) v_back
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro main_r
  have hmut_valid : ∀ l ∈ ls_mut, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_left _ hl)
  have hsym_valid : ∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_right _ hl)
  have hlinks_vals : links_r.flatMap InternalLink.mainVals =
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (Val.loanMut ℓ τ) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_sym.flatMap InternalLink.mainVals = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl⟩ := hsym_l l hl; rfl
    rw [h1, List.append_nil]
    clear h1 hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.mainVals, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hlinks_projs : links_r.flatMap (InternalLink.mainProjs r) =
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_mut.flatMap (InternalLink.mainProjs r) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl
    rw [h1, List.nil_append]
    clear h1 hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.mainProjs, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hlinks_loan_tys : (links_r.flatMap InternalLink.mainVals).flatMap activeLoanMutTys =
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) := by
    rw [hlinks_vals]
    clear hlinks_vals hlinks_projs hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeLoanMutTys, List.singleton_append]
      rw [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hlinks_bor_nil : ∀ w ∈ links_r.flatMap InternalLink.mainVals, activeBorrowMutTys w = [] := by
    intro w hw; rw [hlinks_vals] at hw
    obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hw
    obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l hl
    cases hlm; rfl
  have hregionLoanMut : regionAbsLoanMutTys main_r =
      (muts_ret.filter (·.ρ == r)).map (fun m => (m.ℓ_ret, m.τ)) ++
      ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) := by
    dsimp only [regionAbsLoanMutTys, main_r]
    rw [List.flatMap_append, List.flatMap_append, hA_mut_out, hlinks_loan_tys]
    have h2 : A_ext_vals.flatMap activeLoanMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hA_ext_noLoan
    rw [h2, List.append_nil]
  have hregionBorrowMut : regionAbsBorrowMutTys main_r =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, main_r]
    rw [List.flatMap_append, List.flatMap_append]
    have h1 : A_out_ret_vals.flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hA_out_noBor
    have h3 : (links_r.flatMap InternalLink.mainVals).flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr hlinks_bor_nil
    rw [h1, List.nil_append, h3, List.append_nil, hA_mut_ext]
  have hmut_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hlinks_vals hlinks_projs hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_tys_len : (ls_sym.filterMap (InternalLink.dataTy r)).length = ls_sym.length := by
    clear hlinks_vals hlinks_projs hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp [InternalLink.dataTy, hdty, ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hrem_tys_eq : remTysLen = ls_mut.length + ls_sym.length := by
    rw [← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append, hmut_tys_len, hsym_tys_len]
  have hls_mut_raw_len : (ls_mut.filterMap (fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none)).length = ls_mut.length := by
    clear hlinks_vals hlinks_projs hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hsym_tys_len hrem_tys_eq hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hnumLoans : main_r.numLoansMut = loansIn.length + ls_mut.length := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
    rw [← flatMap_activeLoanMutTys_length]
    change (regionAbsLoanMutTys main_r).length = _
    rw [hregionLoanMut, List.length_append, hls_mut_raw_len, hloans_mut, List.length_map, List.length_map]
  have hnumBorrows : main_r.numBorrowsMut = borrowsOut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [← flatMap_activeBorrowMutTys_length]
    change (regionAbsBorrowMutTys main_r).length = _
    rw [hregionBorrowMut, hbor_mut, List.length_map, List.length_map]
  have hls_sym_projs_len : ((links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projLoansSlotData?).length = ls_sym.length := by
    rw [hlinks_projs]
    clear hlinks_vals hlinks_projs hlinks_loan_tys hlinks_bor_nil hregionLoanMut hregionBorrowMut hmut_tys_len hsym_tys_len hrem_tys_eq hls_mut_raw_len hnumLoans hnumBorrows hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys hlinks_align hlinks_sym_pure
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hdty, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq)))
  have hprojLoans_len : main_r.projLoansData.length = projMutIn.length + ls_sym.length := by
    dsimp only [RegionAbs.projLoansData, main_r]
    rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hret_proj_len]
    have h2 : A_ext_projs.filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    rw [h2, List.length_nil, Nat.add_zero, hls_sym_projs_len]
  have hprojBor_len : main_r.projBorrowsData.length = projMutOut.length := by
    dsimp only [RegionAbs.projBorrowsData, main_r]
    rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hext_proj_len]
    have h1 : A_out_ret_projs.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h3, List.length_nil, Nat.zero_add, Nat.add_zero]
  have hpendLoans_nil : main_r.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData, main_r]
    rw [List.filterMap_append, List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjLoansSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h2, h3]; rfl
  have hpendBor_nil : main_r.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData, main_r]
    rw [List.filterMap_append, List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    have h3 : (links_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [hlinks_projs]
      exact List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := hsym_l l hl; cases hlm; rfl
    rw [h1, h2, h3]; rfl
  have hchildOut_nil : main_r.childOutSlotData ctx₁.edgeChildTys = [] := by
    dsimp only [RegionAbs.childOutSlotData, main_r]
    simp [hpipe_edge_nil]
  have hallIn_len : (main_r.allInSlotData ctx₁.edgeChildTys).length = loansIn.length + projMutIn.length + remTysLen := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      flatMap_activeLoansMutData_length, hpendLoans_nil, hchildOut_nil]
    change main_r.numLoansMut + main_r.projLoansData.length + 0 + 0 = _
    rw [hnumLoans, hprojLoans_len, hrem_tys_eq]; omega
  have hallOut_len : main_r.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      flatMap_activeBorrowsMutData_length, hpendBor_nil, List.length_nil, Nat.add_zero]
    change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  have hnumIn : main_r.numInSlots = loansIn.length + projMutIn.length + remTysLen := by
    rw [RegionAbs.numInSlots_eq]
    change main_r.numLoansMut + main_r.projLoansData.length = _
    rw [hnumLoans, hprojLoans_len, hrem_tys_eq]; omega
  have hnumOut : main_r.numOutSlots = borrowsOut.length + projMutOut.length := by
    rw [RegionAbs.numOutSlots_eq]
    change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  iintro ⟨Hentry, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_ns $$ Hentry with ⟨Hentry, %hdom_req⟩
  have hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none := fun e he her => by
    cases hq : q_req e.ℓ_ext with
    | none => rfl
    | some q =>
      exfalso
      have hcon := hdom_req e.ℓ_ext (by simp [hq])
      dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
      rw [hdisj_A_shr w hw e he her] at hcw; cases hcw
  irevert Hentry
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, hdom_out, _hct_table, _⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hinterp⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  dsimp only [ConcreteAbsInterpMainNestedG]
  isplit
  · icases BI.and_elim_l $$ Hinterp with Hshr_pure
    iintro %hpure Hraw_in Hpshr_in Hrem_shr
    have ⟨_, hpure_m⟩ := (Bool.and_eq_true _ _).mp hpure
    have hnp_f : noPureShr = Bool.false := by cases noPureShr <;> simp_all
    rcases hlinks_sym_pure with hsym_nil | hpure_false
    · have hmain_projs_eq : main_r.projs = A_out_ret_projs ++ A_ext_projs := by
        dsimp only [main_r]
        rw [hlinks_projs, hsym_nil]; simp
      icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
      icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
      ihave ⟨Hreq, Hrem_shr_pool⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
          shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
            (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
      · iapply (shr_pool_in_split_ns hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
        isplitl [Hpool]
        · iexact Hpool
        · iexact Hraw_ret
      ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
      · iapply hpshr_in
        isplitl [Hraw_sym]
        · iexact Hraw_sym
        · iexact Hpshr_in
      ihave Hpshr_abs : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret]
      · rw [hmain_projs_eq]
        iapply (absProjShrInputs_append A_out_ret_projs A_ext_projs).mpr
        isplitl [Hpshr_abs_ret]
        · iexact Hpshr_abs_ret
        · rw [absProjShrInputs_nil_of_projBorrows_ns A_ext_projs hprojs_ext_only]
          ipureintro; trivial
      have hpshr_pend : absPendingProjShrInputs (GF := GF) γt ctx₁ main_r.projs = iprop(emp) := by
        rw [hmain_projs_eq]
        exact absPendingProjShrInputs_nil_ns (r := r) _ (fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩)
      irevert Hrem_shr; rw [hremShr_def]; iintro ⟨Hrem_shr_pipe, Hextra_shr_pipe⟩
      ihave Hch_shr_abs : absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn $$ [Hrem_shr_pipe]
      · dsimp only [main_r, absChildOutShrInputs]
        isplitl [Hrem_shr_pipe]
        · iexact Hrem_shr_pipe
        · ipureintro; trivial
      ihave Hex_shr_in : extraShrEval (edgesExtraShrIns edges id_m) $$ [Hextra_shr_pipe]
      · iapply hex_shr_pipe_to_main; iexact Hextra_shr_pipe
      imod Hshr_pure $$ %⟨hpure_m, hnp_f⟩ %(regionPoolInLs shrs_ret paramShrs_flat r)
        %⟨regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r, fun ℓ hq => by
          have hcon := hdom_req ℓ hq
          dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
          exact hcls_cov w hw ℓ hcw⟩
        Hreq Hraw Hpsh Hpshr_abs [] Hch_shr_abs Hex_shr_in with
        ⟨%ls_out, %⟨hls_out, hcov_out⟩, Hshr_out, Hpso, _Hpend_out, _Hrem_shr_out, _Hextra_shr_out⟩
      · rw [hpshr_pend]; ipureintro; trivial
      · ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr_pool Hshr_out]
        · iapply (shr_pool_out_collect_ns hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
          isplitl [Hrem_shr_pool]
          · iexact Hrem_shr_pool
          · iexact Hshr_out
        ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
        · irevert Hpso; rw [hmain_projs_eq]; iintro Hpso
          icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs A_ext_projs).mp $$ Hpso with ⟨_, Hext⟩
          iexact Hext
        ihave Hpshr_out : rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗ concreteProjShr γt r projShrOut $$ [Hpso_ext]
        · iapply hpshr_out; iexact Hpso_ext
        icases Hpshr_out with ⟨Hraw_sym_out, Hpshr_out'⟩
        imodintro
        isplitl [Hraw_param Hraw_sym_out]
        · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
          iapply (rawShrTokBag_append _ _).mpr
          isplitl [Hraw_param]
          · iexact Hraw_param
          · iexact Hraw_sym_out
        · iexact Hpshr_out'
    · rw [hpure_false] at hpure_m; cases hpure_m
  · icases BI.and_elim_r $$ Hinterp with Hfull
    iintro %mainIns %Φ_panic %Ψ %hlen_in Hwp Hloans_in Hpmut_in Hrem Hrem_shr Hraw_in Hpshr_in
    irevert Hrem_shr; rw [hremShr_def]; iintro ⟨Hrem_shr_pipe, Hextra_shr_pipe⟩
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn $$ [Hrem_shr_pipe]
    · dsimp only [main_r, absChildOutShrInputs]
      isplitl [Hrem_shr_pipe]
      · iexact Hrem_shr_pipe
      · ipureintro; trivial
    ihave Hex_shr_in : extraShrEval (edgesExtraShrIns edges id_m) $$ [Hextra_shr_pipe]
    · iapply hex_shr_pipe_to_main; iexact Hextra_shr_pipe
    let loans_hv := mainIns.take loansIn.length
    let pmut_hv := (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length
    let rem_all := mainIns.drop (loansIn.length + projMutIn.length)
    let rem_mut := rem_all.take ls_mut.length
    let rem_sym := rem_all.drop ls_mut.length
    have hrem_len : rem_all.length = ls_mut.length + ls_sym.length := by
      dsimp only [rem_all]; rw [List.length_drop, hlen_in, hrem_tys_eq]; omega
    have htake_loans : mainIns.take main_r.numLoansMut = loans_hv ++ rem_mut := by
      rw [hnumLoans]
      rcases hlinks_align with hp_nil | hm_nil
      · have h0 : projMutIn.length = 0 := by rw [hp_nil]; rfl
        dsimp only [loans_hv, rem_mut, rem_all]
        rw [h0, Nat.add_zero]
        exact List.take_add (i := loansIn.length) (j := ls_mut.length)
      · have h0 : ls_mut.length = 0 := by rw [hm_nil]; rfl
        dsimp only [loans_hv, rem_mut]
        rw [h0, Nat.add_zero, List.take_zero, List.append_nil]
    have hdrop_proj : (mainIns.drop main_r.numLoansMut).take main_r.projLoansData.length = pmut_hv ++ rem_sym := by
      rw [hnumLoans, hprojLoans_len]
      rcases hlinks_align with hp_nil | hm_nil
      · have h0 : projMutIn.length = 0 := by rw [hp_nil]; rfl
        dsimp only [pmut_hv, rem_sym, rem_all]
        rw [h0, Nat.add_zero, Nat.zero_add]
        have hpm_nil : (mainIns.take loansIn.length).drop loansIn.length = [] :=
          List.drop_of_length_le (List.length_take_le _ _)
        rw [hpm_nil, List.nil_append, List.drop_drop, Nat.add_comm]
        exact List.take_of_length_le (by rw [List.length_drop, hlen_in, h0, hrem_tys_eq]; omega)
      · have h0 : ls_mut.length = 0 := by rw [hm_nil]; rfl
        dsimp only [pmut_hv, rem_sym, rem_all]
        rw [h0, Nat.add_zero, List.drop_zero]
        have hlen_d : (mainIns.drop loansIn.length).length = projMutIn.length + ls_sym.length := by
          rw [List.length_drop, hlen_in, hrem_tys_eq, h0, Nat.zero_add]; omega
        rw [List.take_of_length_le (Nat.le_of_eq hlen_d)]
        have hpm_eq : (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length =
            (mainIns.drop loansIn.length).take projMutIn.length := by
          rw [List.drop_take]; congr 1; omega
        have hrem_eq : mainIns.drop (loansIn.length + projMutIn.length) =
            (mainIns.drop loansIn.length).drop projMutIn.length := by
          rw [List.drop_drop, Nat.add_comm]
        rw [hpm_eq, hrem_eq, List.take_append_drop]
    have hrem_mut_len : rem_mut.length = (ls_mut.filterMap (InternalLink.dataTy r)).length := by
      dsimp only [rem_mut]
      rw [List.length_take_of_le (by rw [hrem_len]; exact Nat.le_add_right _ _), hmut_tys_len]
    have hrem_mut_eq : rem_mut.length = ls_mut.length := by
      dsimp only [rem_mut]
      exact List.length_take_of_le (by rw [hrem_len]; exact Nat.le_add_right _ _)
    have hrem_sym_eq : rem_sym.length = ls_sym.length := by
      dsimp only [rem_sym]
      rw [List.length_drop, hrem_len]; omega
    irevert Hrem; rw [hrem_def rem_all]; iintro ⟨Hrem_links, Hrem_pipe, Hextra_pipe⟩
    ihave Hrem_links' : remLinksRes γt L S_sym r ls_mut rem_mut ∗ remLinksRes γt L S_sym r ls_sym rem_sym $$ [Hrem_links]
    · irevert Hrem_links; rw [hlinks_eq]; iintro Hrem_links
      have htake_m : rem_all.take (ls_mut.filterMap (InternalLink.dataTy r)).length = rem_mut := by
        rw [hmut_tys_len]
      have hdrop_m : rem_all.drop (ls_mut.filterMap (InternalLink.dataTy r)).length = rem_sym := by
        rw [hmut_tys_len]
      rw [← htake_m, ← hdrop_m]
      iapply (remLinksRes_append γt L S_sym r (ls₁ := ls_sym) (hvs := rem_all) hmut_valid
        (by rw [hmut_tys_len, hrem_len]; exact Nat.le_add_right _ _)).mp
      iexact Hrem_links
    icases Hrem_links' with ⟨Hrem_mut_res, Hrem_sym_res⟩
    ihave Hrem_mut_in : absMutLoanInputsNested γt L
        (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) rem_mut [] $$ [Hrem_mut_res]
    · iapply (remLinksRes_to_absMutLoanInputsNested hmut_l)
      iexact Hrem_mut_res
    icases remLinksRes_to_absProjInputs hsym_l hsym_valid $$ Hrem_sym_res with ⟨Hrem_sym_pmut, Hrem_sym_pshr⟩
    ihave Hloans_ret_in : absMutLoanInputsNested γt L
        ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)) loans_hv [] $$ [Hloans_in]
    · rw [absMutLoanInputs_eq_nested_of_noNested (fun p hp => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          simp [isNestedMutSlot, hmut_ret_noBor m (List.mem_filter.mp hm).1])]
      have hmap_l : (muts_ret.filter (·.ρ == r)).map (fun m => (L m.ℓ_ret, m.τ)) =
          ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).map (fun p => (L p.1, p.2)) := by
        rw [List.map_map]; rfl
      dsimp only [loans_hv]
      irevert Hloans_in; rw [hloans_mut, hmap_l]; iintro Hloans_in
      iapply (absMutLoanInputs_id_map_ns γt L _ _)
      iexact Hloans_in
    ihave Hloans_all : absMutLoanInputsNested γt L (regionAbsLoanMutTys main_r)
        (mainIns.take main_r.numLoansMut) [] $$ [Hloans_ret_in Hrem_mut_in]
    · rw [hregionLoanMut, htake_loans]
      have hlen_loans_eq : ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = loans_hv.length := by
        dsimp only [loans_hv]
        rw [List.length_take_of_le (by rw [hlen_in, hloans_mut, List.length_map]; omega),
          hloans_mut, List.length_map, List.length_map]
      have htake_l : (loans_hv ++ rem_mut).take ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = loans_hv := by
        rw [hlen_loans_eq, List.take_left]
      have hdrop_l : (loans_hv ++ rem_mut).drop ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = rem_mut := by
        rw [hlen_loans_eq, List.drop_left]
      iapply (absMutLoanInputsNested_append_noNested_ns
        ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
        (ls_mut.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none)
        (loans_hv ++ rem_mut)
        (fun p hp => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          have hb := hmut_ret_noBor m (List.mem_filter.mp hm).1
          simp [isNestedMutSlot, hb])
        (fun p hp => by
          obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
          obtain ⟨ℓ, τ, rfl, hb⟩ := hmut_l l hl
          cases hlm; simp [isNestedMutSlot, hb])
        (by rw [hlen_loans_eq, List.length_append]; exact Nat.le_add_right _ _))
      rw [htake_l, hdrop_l]
      isplitl [Hloans_ret_in]
      · iexact Hloans_ret_in
      · iexact Hrem_mut_in
    ihave Hpmut_ret_in : absProjMutInputs γt S_sym A_out_ret_projs pmut_hv $$ [Hpmut_in]
    · iapply hpmut_in
      · dsimp only [pmut_hv]
        rw [List.length_drop, List.length_take_of_le (by rw [hlen_in]; omega)]
        omega
      · iexact Hpmut_in
    ihave Hpmut_all : absProjMutInputs γt S_sym main_r.projs
        ((mainIns.drop main_r.numLoansMut).take main_r.projLoansData.length) $$ [Hpmut_ret_in Hrem_sym_pmut]
    · rw [hdrop_proj]
      dsimp only [main_r]
      rw [List.append_assoc, absProjMutInputs_middle_projBorrows_ns A_out_ret_projs A_ext_projs _ _ hprojs_ext_only,
        hlinks_projs]
      have hlen_pmut : pmut_hv.length = projMutIn.length := by
        dsimp only [pmut_hv]
        rw [List.length_drop, List.length_take_of_le (by rw [hlen_in]; omega)]; omega
      have htake_pm : (pmut_hv ++ rem_sym).take (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = pmut_hv := by
        rw [hret_proj_len, ← hlen_pmut, List.take_left]
      have hdrop_pm : (pmut_hv ++ rem_sym).drop (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = rem_sym := by
        rw [hret_proj_len, ← hlen_pmut, List.drop_left]
      iapply (absProjMutInputs_split_projLoans_ns A_out_ret_projs _ (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length
        (pmut_hv ++ rem_sym) (fun p hp => by obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p hp; exact ⟨σ, τ, [r], rfl⟩)
        rfl (by rw [hret_proj_len, ← hlen_pmut, List.length_append]; exact Nat.le_add_right _ _))
      rw [htake_pm, hdrop_pm]
      isplitl [Hpmut_ret_in]
      · iexact Hpmut_ret_in
      · iexact Hrem_sym_pmut
    ihave Hpend_all : absPendingProjInputs γt ctx₁ main_r.projs
        ((mainIns.drop main_r.numInSlots).take main_r.pendingProjLoansData.length) $$ []
    · rw [hpendLoans_nil, List.length_nil, List.take_zero]
      rw [absPendingProjInputs_nil_ns (r := r) main_r.projs [] (fun p hp => by
        dsimp only [main_r] at hp
        rcases List.mem_append.mp hp with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
          · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩
        · rw [hlinks_projs] at h3
          obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h3
          obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, Or.inl rfl⟩)]
      dsimp only [List.isEmpty]; simp only [↓reduceIte]; ipureintro; trivial
    ihave Hch_abs : absChildOutInputs ctx₁ main_r.absId main_r.waitsOn
        (mainIns.drop (main_r.numInSlots + main_r.pendingProjLoansData.length)) $$ [Hrem_pipe]
    · rw [hpendLoans_nil, List.length_nil, Nat.add_zero, List.drop_of_length_le (by rw [hlen_in, hnumIn]; exact Nat.le_refl _)]
      iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil fun cid hcid => by
        dsimp only [main_r] at hcid; cases List.mem_singleton.mp hcid; exact hpipe_edge_nil)
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hrem_pipe]
      · iexact Hrem_pipe
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    ihave Hex_in : extraInsEval ctx₁ id_m (edgesExtraIns edges id_m)
        (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip mainIns) $$ [Hextra_pipe]
    · iapply (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp => by
        rw [hex_in_main p hp]; exact hpipe_edge_nil).mpr
      iapply hex_out_pipe_to_main
      iexact Hextra_pipe
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
    icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
    ihave ⟨Hreq, Hrem_shr⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
    · iapply (shr_pool_in_split_ns hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
      isplitl [Hpool]
      · iexact Hpool
      · iexact Hraw_ret
    ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
    · iapply hpshr_in
      isplitl [Hraw_sym]
      · iexact Hraw_sym
      · iexact Hpshr_in
    ihave Hpshr_all : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret Hrem_sym_pshr]
    · dsimp only [main_r]
      rw [List.append_assoc]
      iapply (absProjShrInputs_append A_out_ret_projs _).mpr
      isplitl [Hpshr_abs_ret]
      · iexact Hpshr_abs_ret
      · iapply (absProjShrInputs_append A_ext_projs _).mpr
        isplitl []
        · rw [absProjShrInputs_nil_of_projBorrows_ns A_ext_projs hprojs_ext_only]; ipureintro; trivial
        · rw [hlinks_projs]; iexact Hrem_sym_pshr
    let emp_nis : List (LLBC.Val × ShrList) := []
    imod Hfull $$ %mainIns %emp_nis %Φ_panic %Ψ
      %(regionPoolInLs shrs_ret paramShrs_flat r)
      %⟨hlen_in.trans hallIn_len.symm, regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r,
        fun ℓ hq => by
          have hcon := hdom_req ℓ hq
          dsimp only [RegionAbs.containsLoanShr, main_r] at hcon
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
          exact hcls_cov w hw ℓ hcw⟩
      Hwp Hloans_all Hpmut_all Hpend_all Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in Hreq Hraw Hpsh Hpshr_all with
      ⟨%mainOuts, %ls_out, %⟨hallOut_eq, hls_out, hcov_out⟩, HΨ_out, Hbm, Hpout, _Hpend_out, _Hres_out,
        _Hrem_out, _Hrem_shr_out, Hshr_out, Hpso, _Hextra_out, _Hextra_shr_out⟩
    have hlen_out : mainOuts.length = borrowsOut.length + projMutOut.length := by
      rw [hallOut_eq, hmain_child_nil, List.length_nil, Nat.add_zero, hallOut_len]
    have htake_all : mainOuts.take main_r.allOutSlotData.length = mainOuts :=
      List.take_of_length_le (by rw [hallOut_eq, hmain_child_nil]; simp)
    have htake_nout : mainOuts.take main_r.numOutSlots = mainOuts :=
      List.take_of_length_le (by rw [hlen_out, hnumOut]; exact Nat.le_refl _)
    irevert Hbm Hpout
    rw [htake_all, htake_nout, hnumBorrows]
    iintro Hbm Hpout
    ihave Hbm_c : concreteAbsMutOutputs γt borrowsOut
        (mainOuts.take borrowsOut.length) $$ [Hbm]
    · rw [concreteAbsMutOutputs_eq_absMutBorrowOutputs_ns, hbor_mut]
      irevert Hbm
      rw [absMutBorrowOutputsNested_eq_stage1a (fun p hp => by
        rw [hregionBorrowMut] at hp
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        simp [isNestedMutSlot, hmut_ext_noBor m (List.mem_filter.mp hm).1]), hregionBorrowMut]
      iintro Hbm
      iapply (absMutBorrowOutputs_map_eq_ns fun m hm => by
        obtain ⟨hm_m, hm_r⟩ := List.mem_filter.mp hm
        have hr_eq : m.ρ = r := beq_iff_eq.mp hm_r
        exact hL_mut m hm_m (hr_eq ▸ hne_r))
      iexact Hbm
    ihave Hpout_c : concreteProjMut γt r projMutOut (mainOuts.drop borrowsOut.length) $$ [Hpout]
    · iapply hpmut_out
      · rw [List.length_drop, hlen_out]; omega
      · irevert Hpout
        dsimp only [main_r]
        rw [List.append_assoc,
          absProjMutOutputs_append_projLoans_ns A_out_ret_projs _ _ hprojs_ret_only,
          absProjMutOutputs_append_projLoans_right_ns A_ext_projs _ _ (fun p hp => by
            rw [hlinks_projs] at hp
            obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
            obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩)]
        iintro Hpout
        iexact Hpout
    ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr Hshr_out]
    · iapply (shr_pool_out_collect_ns hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
      isplitl [Hrem_shr]
      · iexact Hrem_shr
      · iexact Hshr_out
    ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
    · irevert Hpso; dsimp only [main_r]; rw [List.append_assoc]; iintro Hpso
      icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs _).mp $$ Hpso with ⟨_, Hext_l⟩
      icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_ext_projs _).mp $$ Hext_l with ⟨Hext, _⟩
      iexact Hext
    icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
    imodintro
    iexists mainOuts
    isplitl []
    · ipureintro; simpa using hlen_out
    isplitl [HΨ_out]
    · iexact HΨ_out
    isplitl [Hbm_c]
    · iexact Hbm_c
    isplitl [Hpout_c]
    · iexact Hpout_c
    isplitl [Hraw_param Hraw_sym_out]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append (γt := γt) _ _).mpr
      isplitl [Hraw_param]
      · iexact Hraw_param
      · iexact Hraw_sym_out
    · iexact Hpshr_out'

theorem outer_entry_to_ConcreteAbsInterpOuterNestedG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {id_m : AbsId} {waitingInners : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {outerEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {muts : List InitMutLeaf} {paramShrs_flat : List InitShrLeaf} {symBs : List InitSymBLeaf}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {fracsAbsReq : AbsId → FracMap}
    {q_req f_out f_pool : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    (hne_r : r ≠ staticRegion)
    (houter_child_nil : ctx₁.childTys id_m = [])
    (hex_in_outer : edgesExtraIns edges id_m = [])
    (hchild_pack :
      absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
        extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
      [∗list] ρ_in ∈ waitingInners, outerChildEdge r ρ_in [])
    (hchild_shr_pack :
      absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
        extraShrEval (edgesExtraShrOuts edges id_m) ⊢
      [∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in)
    (hresBor_out : ∀ m ∈ muts, m.ρ = r → isNestedMutSlot m.τ = Bool.true →
      ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr)
    (hresLoan_out : ∀ m ∈ muts_ret, m.ρ = r → isNestedMutSlot m.τ = Bool.true →
      ∀ v shr hv, ctx₁.resLoan m.ℓ_ret v shr hv ⊢ resLoan (L m.ℓ_ret) v shr hv)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hpmut_in : ∀ hvs : List DataVal, hvs.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn hvs ⊢ absProjMutInputs γt S_sym A_out_ret_projs hvs)
    (hpshr_in : rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r projShrIn ⊢ absProjShrInputs γt S_sym A_out_ret_projs)
    (hpmut_out : ∀ hvs : List DataVal, hvs.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs hvs ⊢ concreteProjMut γt r projMutOut hvs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗ concreteProjShr γt r projShrOut)
    (hshr_perm_in : (shrTokAt r shrRets).Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)))
    (hshr_perm_out : (shrTokAt r shrArgs).Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)))
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hdisj_A_shr : ∀ w ∈ A_out_ret_vals ++ A_ext_vals,
      ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false)
    (hcls_cov : ∀ w ∈ A_out_ret_vals ++ A_ext_vals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (noPureShr : Bool := Bool.false) :
    let outer_r : RegionAbs :=
      { absId := id_m, regions := [r],
        vals := A_out_ret_vals ++ A_ext_vals,
        projs := A_out_ret_projs ++ A_ext_projs,
        waitsOn := [], edgeOutTys := outerEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out outer_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
          loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
          (shrTokAt r shrRets) (shrTokAt r shrArgs) 0 v_back
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro outer_r
  have hregionLoanMut : regionAbsLoanMutTys outer_r =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ) := by
    dsimp only [regionAbsLoanMutTys, outer_r]
    rw [List.flatMap_append, hA_mut_out]
    have h2 : A_ext_vals.flatMap activeLoanMutTys = [] := List.flatMap_eq_nil_iff.mpr hA_ext_noLoan
    rw [h2, List.append_nil]
  have hregionBorrowMut : regionAbsBorrowMutTys outer_r =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, outer_r]
    rw [List.flatMap_append]
    have h1 : A_out_ret_vals.flatMap activeBorrowMutTys = [] := List.flatMap_eq_nil_iff.mpr hA_out_noBor
    rw [h1, List.nil_append, hA_mut_ext]
  have hnumLoans : outer_r.numLoansMut = loansIn.length := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
    rw [← flatMap_activeLoanMutTys_length]
    change (regionAbsLoanMutTys outer_r).length = _
    rw [hregionLoanMut, hloans_mut, List.length_map, List.length_map]
  have hnumBorrows : outer_r.numBorrowsMut = borrowsOut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [← flatMap_activeBorrowMutTys_length]
    change (regionAbsBorrowMutTys outer_r).length = _
    rw [hregionBorrowMut, hbor_mut, List.length_map, List.length_map]
  have hprojLoans_len : outer_r.projLoansData.length = projMutIn.length := by
    dsimp only [RegionAbs.projLoansData, outer_r]
    rw [List.filterMap_append, List.length_append, hret_proj_len]
    have h2 : A_ext_projs.filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    rw [h2, List.length_nil, Nat.add_zero]
  have hprojBor_len : outer_r.projBorrowsData.length = projMutOut.length := by
    dsimp only [RegionAbs.projBorrowsData, outer_r]
    rw [List.filterMap_append, List.length_append, hext_proj_len]
    have h1 : A_out_ret_projs.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    rw [h1, List.length_nil, Nat.zero_add]
  have hpendLoans_nil : outer_r.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData, outer_r]
    rw [List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    rw [h1, h2]; rfl
  have hpendBor_nil : outer_r.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData, outer_r]
    rw [List.filterMap_append]
    have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
    have h2 : A_ext_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
    rw [h1, h2]; rfl
  have hchildOut_nil : outer_r.childOutSlotData ctx₁.edgeChildTys = [] := rfl
  have hallIn_len : (outer_r.allInSlotData ctx₁.edgeChildTys).length = loansIn.length + projMutIn.length := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      flatMap_activeLoansMutData_length, hpendLoans_nil, hchildOut_nil]
    change outer_r.numLoansMut + outer_r.projLoansData.length + 0 + 0 = _
    rw [hnumLoans, hprojLoans_len]; omega
  have hallOut_len : outer_r.allOutSlotData.length = borrowsOut.length + projMutOut.length := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      flatMap_activeBorrowsMutData_length, hpendBor_nil, List.length_nil, Nat.add_zero]
    change outer_r.numBorrowsMut + outer_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  have hnumIn : outer_r.numInSlots = loansIn.length + projMutIn.length := by
    rw [RegionAbs.numInSlots_eq]
    change outer_r.numLoansMut + outer_r.projLoansData.length = _
    rw [hnumLoans, hprojLoans_len]
  have hnumOut : outer_r.numOutSlots = borrowsOut.length + projMutOut.length := by
    rw [RegionAbs.numOutSlots_eq]
    change outer_r.numBorrowsMut + outer_r.projBorrowsData.length = _
    rw [hnumBorrows, hprojBor_len]
  iintro ⟨Hentry, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_ns $$ Hentry with ⟨Hentry, %hdom_req⟩
  have hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none := fun e he her => by
    cases hq : q_req e.ℓ_ext with
    | none => rfl
    | some q =>
      exfalso
      have hcon := hdom_req e.ℓ_ext (by simp [hq])
      dsimp only [RegionAbs.containsLoanShr, outer_r] at hcon
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
      rw [hdisj_A_shr w hw e he her] at hcw; cases hcw
  irevert Hentry
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, _hdom_out, _hct_table, _⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hinterp⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  have hex_shr_in_outer : edgesExtraShrIns edges id_m = [] := by
    dsimp only [edgesExtraIns] at hex_in_outer
    dsimp only [edgesExtraShrIns]
    rw [List.map_eq_nil_iff] at hex_in_outer ⊢
    exact hex_in_outer
  dsimp only [ConcreteAbsInterpOuterNestedG]
  isplit
  · icases BI.and_elim_l $$ Hinterp with Hshr_pure
    iintro %hpure Hraw_in Hpshr_in
    have ⟨_, hpure_m⟩ := (Bool.and_eq_true _ _).mp hpure
    have hnp_f : noPureShr = Bool.false := by cases noPureShr <;> simp_all
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
    icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
    ihave ⟨Hreq, Hrem_shr⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
    · iapply (shr_pool_in_split_ns hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
      isplitl [Hpool]
      · iexact Hpool
      · iexact Hraw_ret
    ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
    · iapply hpshr_in
      isplitl [Hraw_sym]
      · iexact Hraw_sym
      · iexact Hpshr_in
    ihave Hpshr_abs : absProjShrInputs γt S_sym outer_r.projs $$ [Hpshr_abs_ret]
    · dsimp only [outer_r]
      iapply (absProjShrInputs_append A_out_ret_projs A_ext_projs).mpr
      isplitl [Hpshr_abs_ret]
      · iexact Hpshr_abs_ret
      · rw [absProjShrInputs_nil_of_projBorrows_ns A_ext_projs hprojs_ext_only]
        ipureintro; trivial
    have hpshr_pend : absPendingProjShrInputs (GF := GF) γt ctx₁ outer_r.projs = iprop(emp) := by
      dsimp only [outer_r]
      exact absPendingProjShrInputs_nil_ns (r := r) _ (fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩)
    have hpshr_ch : absChildOutShrInputs (GF := GF) ctx₁ outer_r.absId outer_r.waitsOn = iprop(emp) := rfl
    imod Hshr_pure $$ %⟨hpure_m, hnp_f⟩ %(regionPoolInLs shrs_ret paramShrs_flat r)
      %⟨regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r, fun ℓ hq => by
        have hcon := hdom_req ℓ hq
        dsimp only [RegionAbs.containsLoanShr, outer_r] at hcon
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
        exact hcls_cov w hw ℓ hcw⟩
      Hreq Hraw Hpsh Hpshr_abs [] [] [] with
      ⟨%ls_out, %⟨hls_out, hcov_out⟩, Hshr_out, Hpso, _Hpend_out, Hrem_shr_out, Hextra_shr_out⟩
    · rw [hpshr_pend]; ipureintro; trivial
    · rw [hpshr_ch]; ipureintro; trivial
    · rw [hex_shr_in_outer]; dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    ihave Hedges_shr_out : ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) $$ [Hrem_shr_out Hextra_shr_out]
    · iapply hchild_shr_pack
      isplitl [Hrem_shr_out]
      · iexact Hrem_shr_out
      · iexact Hextra_shr_out
    ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr Hshr_out]
    · iapply (shr_pool_out_collect_ns hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
      isplitl [Hrem_shr]
      · iexact Hrem_shr
      · iexact Hshr_out
    ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
    · irevert Hpso; dsimp only [outer_r]; iintro Hpso
      icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs A_ext_projs).mp $$ Hpso with ⟨_, Hext⟩
      iexact Hext
    icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
    imodintro
    isplitl [Hraw_param Hraw_sym_out]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append _ _).mpr
      isplitl [Hraw_param]
      · iexact Hraw_param
      · iexact Hraw_sym_out
    isplitl [Hpshr_out']
    · iexact Hpshr_out'
    · iexact Hedges_shr_out
  · icases BI.and_elim_r $$ Hinterp with Hfull
    iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen_in Hwp Hloans_in Hpmut_in Hraw_in Hpshr_in
    ihave Hloans_abs : absMutLoanInputsNested γt L (regionAbsLoanMutTys outer_r)
        (loanHVs.take outer_r.numLoansMut) nestedIns $$ [Hloans_in]
    · rw [hregionLoanMut, hnumLoans]
      have hmap_l : (muts_ret.filter (·.ρ == r)).map (fun m => (L m.ℓ_ret, m.τ)) =
          ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).map (fun p => (L p.1, p.2)) := by
        rw [List.map_map]; rfl
      irevert Hloans_in; rw [hloans_mut, hmap_l]; iintro Hloans_in
      iapply (absMutLoanInputsNested_id_map_ns _ _ nestedIns)
      iexact Hloans_in
    ihave Hpmut_abs : absProjMutInputs γt S_sym outer_r.projs
        ((loanHVs.drop outer_r.numLoansMut).take outer_r.projLoansData.length) $$ [Hpmut_in]
    · dsimp only [outer_r]
      rw [absProjMutInputs_append_projBorrows_ns A_out_ret_projs A_ext_projs _ hprojs_ext_only,
        hnumLoans, hprojLoans_len, List.take_of_length_le (by rw [List.length_drop, hlen_in]; omega)]
      iapply hpmut_in
      · rw [List.length_drop, hlen_in]; omega
      · iexact Hpmut_in
    ihave Hpend_all : absPendingProjInputs γt ctx₁ outer_r.projs
        ((loanHVs.drop outer_r.numInSlots).take outer_r.pendingProjLoansData.length) $$ []
    · rw [hpendLoans_nil, List.length_nil, List.take_zero]
      rw [absPendingProjInputs_nil_ns (r := r) outer_r.projs [] (fun p hp => by
        dsimp only [outer_r] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, Or.inl rfl⟩
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, Or.inr rfl⟩)]
      dsimp only [List.isEmpty]; simp only [↓reduceIte]; ipureintro; trivial
    ihave Hch_abs : absChildOutInputs ctx₁ outer_r.absId outer_r.waitsOn
        (loanHVs.drop (outer_r.numInSlots + outer_r.pendingProjLoansData.length)) $$ []
    · rw [hpendLoans_nil, List.length_nil, Nat.add_zero, List.drop_of_length_le (by rw [hlen_in, hnumIn]; exact Nat.le_refl _)]
      dsimp only [outer_r, absChildOutInputs]
      ipureintro; trivial
    ihave Hex_in : extraInsEval ctx₁ id_m (edgesExtraIns edges id_m)
        (appliedTable ++ (outer_r.allInSlotData ctx₁.edgeChildTys).zip loanHVs) $$ []
    · rw [hex_in_outer]; dsimp only [extraInsEval, List.foldr]; ipureintro; trivial
    icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
    icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
    ihave ⟨Hreq, Hrem_shr⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
    · iapply (shr_pool_in_split_ns hne_r hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
      isplitl [Hpool]
      · iexact Hpool
      · iexact Hraw_ret
    ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
    · iapply hpshr_in
      isplitl [Hraw_sym]
      · iexact Hraw_sym
      · iexact Hpshr_in
    ihave Hpshr_abs : absProjShrInputs γt S_sym outer_r.projs $$ [Hpshr_abs_ret]
    · dsimp only [outer_r]
      iapply (absProjShrInputs_append A_out_ret_projs A_ext_projs).mpr
      isplitl [Hpshr_abs_ret]
      · iexact Hpshr_abs_ret
      · rw [absProjShrInputs_nil_of_projBorrows_ns A_ext_projs hprojs_ext_only]
        ipureintro; trivial
    imod Hfull $$ %loanHVs %nestedIns %Φ_panic %Ψ
      %(regionPoolInLs shrs_ret paramShrs_flat r)
      %⟨hlen_in.trans hallIn_len.symm, regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r hne_r,
        fun ℓ hq => by
          have hcon := hdom_req ℓ hq
          dsimp only [RegionAbs.containsLoanShr, outer_r] at hcon
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
          exact hcls_cov w hw ℓ hcw⟩
      Hwp Hloans_abs Hpmut_abs Hpend_all Hch_abs [] Hpm Hres Hex_in [] Hreq Hraw Hpsh Hpshr_abs with
      ⟨%retAllHVs, %ls_out, %⟨hallOut_eq, hls_out, hcov_out⟩, HΨ_out, Hbm, Hpout, _Hpend_out, Hres_out,
        Hrem_out, Hrem_shr_out, Hshr_out, Hpso, Hextra_out, Hextra_shr_out⟩
    · dsimp only [outer_r, absChildOutShrInputs]; ipureintro; trivial
    · rw [hex_shr_in_outer]; dsimp only [extraShrEval, List.foldr]; ipureintro; trivial
    · have hlen_out : retAllHVs.length = borrowsOut.length + projMutOut.length + 0 := by
        rw [hallOut_eq, houter_child_nil, List.length_nil, Nat.add_zero, hallOut_len, Nat.add_zero]
      have htake_all : retAllHVs.take outer_r.allOutSlotData.length = retAllHVs :=
        List.take_of_length_le (by rw [hallOut_eq, houter_child_nil]; simp)
      have hdrop_all : retAllHVs.drop outer_r.allOutSlotData.length = [] :=
        List.drop_of_length_le (by rw [hallOut_eq, houter_child_nil]; simp)
      have htake_nout : retAllHVs.take outer_r.numOutSlots = retAllHVs :=
        List.take_of_length_le (by rw [hlen_out, Nat.add_zero, hnumOut]; exact Nat.le_refl _)
      have htake_sum : retAllHVs.take (borrowsOut.length + projMutOut.length) = retAllHVs :=
        List.take_of_length_le (by rw [hlen_out, Nat.add_zero]; exact Nat.le_refl _)
      have hdrop_sum : retAllHVs.drop (borrowsOut.length + projMutOut.length) = [] :=
        List.drop_of_length_le (by rw [hlen_out, Nat.add_zero]; exact Nat.le_refl _)
      irevert Hbm Hpout Hrem_out Hextra_out
      rw [htake_all, hdrop_all, htake_nout, hnumBorrows]
      iintro Hbm Hpout Hrem_out Hextra_out
      ihave Hbm_c : concreteAbsMutOutputsNested γt resBor borrowsOut
          (retAllHVs.take borrowsOut.length) $$ [Hbm]
      · irevert Hbm; rw [hregionBorrowMut, hbor_mut]; iintro Hbm
        have hmap_eq : (muts.filter (·.ρ == r)).map (fun m => (L m.ℓ_ext, m.τ)) =
            (muts.filter (·.ρ == r)).map (fun m => (m.ℓ_pl, m.τ)) := by
          refine List.map_congr_left fun m hm => ?_
          rw [hL_mut m (List.mem_filter.mp hm).1 ((beq_iff_eq.mp (List.mem_filter.mp hm).2).symm ▸ hne_r)]
        have hmap_eq' : ((muts.filter (·.ρ == r)).map (fun m => (m.ℓ_ext, m.τ))).map (fun p => (L p.1, p.2)) =
            (muts.filter (·.ρ == r)).map (fun m => (m.ℓ_pl, m.τ)) := by
          rw [List.map_map]; exact hmap_eq
        rw [← hmap_eq']
        iapply (absMutBorrowOutputsNested_to_concrete_nested_ns fun p hp hn v shr => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          have hm' := List.mem_filter.mp hm
          rw [hL_mut m hm'.1 ((beq_iff_eq.mp hm'.2).symm ▸ hne_r)]
          exact hresBor_out m hm'.1 (beq_iff_eq.mp hm'.2) hn v shr)
        iexact Hbm
      ihave Hpout_c : concreteProjMut γt r projMutOut (retAllHVs.drop borrowsOut.length) $$ [Hpout]
      · iapply hpmut_out
        · rw [List.length_drop, hlen_out, Nat.add_zero]; omega
        · irevert Hpout; dsimp only [outer_r]
          rw [absProjMutOutputs_append_projLoans_ns A_out_ret_projs A_ext_projs _ hprojs_ret_only]
          iintro Hpout; iexact Hpout
      ihave Hres_c : absNestedLoanResiduals (mkConcreteResCtx resBor resLoan) loansIn
          (loanHVs.take loansIn.length) nestedIns $$ [Hres_out]
      · irevert Hres_out; rw [hregionLoanMut, hnumLoans]; iintro Hres_out
        have hmap_l : (muts_ret.filter (·.ρ == r)).map (fun m => (L m.ℓ_ret, m.τ)) =
            ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).map (fun p => (L p.1, p.2)) := by
          rw [List.map_map]; rfl
        rw [hloans_mut, hmap_l]
        iapply (absNestedLoanResiduals_to_concrete_ns fun p hp hn v shr hv => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          have hm' := List.mem_filter.mp hm
          exact hresLoan_out m hm'.1 (beq_iff_eq.mp hm'.2) hn v shr hv)
        iexact Hres_out
      ihave Hedges_out : ([∗list] ρ_in ∈ waitingInners, outerChildEdge r ρ_in []) $$ [Hrem_out Hextra_out]
      · iapply hchild_pack
        isplitl [Hrem_out]
        · iexact Hrem_out
        · iexact Hextra_out
      ihave Hedges_shr_out : ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) $$ [Hrem_shr_out Hextra_shr_out]
      · iapply hchild_shr_pack
        isplitl [Hrem_shr_out]
        · iexact Hrem_shr_out
        · iexact Hextra_shr_out
      ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr Hshr_out]
      · iapply (shr_pool_out_collect_ns hne_r hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out hreq_disj_ext hout_sum)
        isplitl [Hrem_shr]
        · iexact Hrem_shr
        · iexact Hshr_out
      ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
      · irevert Hpso; dsimp only [outer_r]; iintro Hpso
        icases (absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) A_out_ret_projs A_ext_projs).mp $$ Hpso with ⟨_, Hext⟩
        iexact Hext
      icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
      imodintro
      iexists retAllHVs
      isplitl []
      · ipureintro; exact hlen_out
      isplitl [HΨ_out]; · iexact HΨ_out
      rw [htake_sum, hdrop_sum]
      isplitl [Hbm_c]; · iexact Hbm_c
      isplitl [Hpout_c]; · iexact Hpout_c
      isplitl [Hres_c]; · iexact Hres_c
      isplitl [Hedges_out]; · iexact Hedges_out
      isplitl [Hedges_shr_out]; · iexact Hedges_shr_out
      isplitl [Hraw_param Hraw_sym_out]
      · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
        iapply (rawShrTokBag_append _ _).mpr
        isplitl [Hraw_param]
        · iexact Hraw_param
        · iexact Hraw_sym_out
      · iexact Hpshr_out'

end Stage1bExitNested

end LeanDev.LLBCSharp.IrisWP
