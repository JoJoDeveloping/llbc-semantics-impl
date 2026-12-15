import LeanDev.LLBCSharp.IrisWP.ReorgSoundSplitPendingMulti
import LeanDev.LLBCSharp.IrisWP.ReorgDagWFBridge
import LeanDev.LLBCSharp.IrisWP.ReorgNestedWFBridge2

/-!
# Stage 2b DAG `splitPendingMutBorrowMulti` Soundness — Final Assembly (`ReorgSoundSplitPendingMultiFinal`)

Companion module to `ReorgSoundSplitPendingMulti` providing:
- `wpWithFail_applyReorgSplitPendingMultiITree`
- `splitPendingMulti_noDupPipeProj_of_projWF`
- `reorg_splitPendingMutBorrowMulti_sound` (over `NestedReorgBaseWF`,
  `OwnStateNestedBaseFrameAt`, and `UniversalNestedCtxWF`)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section SplitPendingMultiFinalSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Pure, ITree, & Structural Helpers -/

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hole_absRoot_of_insideAbs' {h : Hole} (hia : h.insideAbs = Bool.true) :
    ∃ absId idx, h.root = .abs absId idx := by
  induction h with
  | id _ => cases hia
  | abs absId idx => exact ⟨absId, idx, rfl⟩
  | step _ _ ih => exact ih hia

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedCountSym_eq' (σ : SymId) (v : Val) :
    nestedCountSym σ v = v.countSym σ := by
  induction v with
  | sym _ _ | symB _ _ | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [nestedCountSym, Val.countSym] using ih
  | pair _ _ ih₀ ih₁ => simp [nestedCountSym, Val.countSym, ih₀, ih₁]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedCountLoanMut_eq' (ℓ : Loan) (v : Val) :
    nestedCountLoanMut ℓ v = v.countLoanMut ℓ := by
  induction v with
  | loanMut _ _ | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [nestedCountLoanMut, Val.countLoanMut] using ih
  | pair _ _ ih₀ ih₁ => simp [nestedCountLoanMut, Val.countLoanMut, ih₀, ih₁]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem atMostOneOf_congr' {f g : Val → Nat} {Ω : State}
    (hfg : ∀ v, f v = g v) (h : AtMostOneOf g Ω) : AtMostOneOf f Ω := by
  have hlist : ∀ vs : List Val, listSumCnt f vs = listSumCnt g vs := fun vs => by
    unfold listSumCnt; induction vs with | nil => rfl | cons v vs ih => simp [hfg v, ih]
  have habs : ∀ rs : List RegionAbs, absSumCnt f rs = absSumCnt g rs := fun rs => by
    unfold absSumCnt; induction rs with
    | nil => rfl
    | cons a rs ih => simp only [List.map_cons, List.sum_cons]; rw [hlist a.vals, ih]
  refine ⟨fun id v hg => by simpa [hfg v] using h.1 id v hg,
    fun id₁ id₂ v₁ v₂ hne h₁ h₂ hc => by
      simpa [hfg v₂] using h.2.1 id₁ id₂ v₁ v₂ hne h₁ h₂ (by simpa [hfg v₁] using hc),
    by simpa [habs Ω.abs] using h.2.2.1, ?_⟩
  rintro ⟨⟨id, v, hg, hc⟩, ha⟩
  exact h.2.2.2 ⟨⟨id, v, hg, by simpa [hfg v] using hc⟩, by simpa [habs Ω.abs] using ha⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedAbsBorrowMutPayloadOK_eq' (v : Val) :
    nestedAbsBorrowMutPayloadOK v = absBorrowMutPayloadOK v := by
  induction v <;> simp [nestedAbsBorrowMutPayloadOK, absBorrowMutPayloadOK, *]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absValNoNestedRef_eq_nested' (v : Val) :
    nestedAbsValNoNestedRef v = absValNoNestedRef v := by
  induction v <;> simp [nestedAbsValNoNestedRef, absValNoNestedRef, nestedAbsBorrowMutPayloadOK_eq', *]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_split_getElem' {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x : α}, xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by simp at h; subst h; rfl
  | y :: _, _ + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (y :: ·) (list_split_getElem' h)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_set_split_getElem' {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x y : α}, xs[idx]? = some x →
      xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, _ => by rfl
  | z :: _, _ + 1, _, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (z :: ·) (list_set_split_getElem' h)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findAbs?_eq_some_of_mem_nodup' :
    ∀ {xs : List RegionAbs} {C : RegionAbs},
      (xs.map RegionAbs.absId).Nodup → C ∈ xs → xs.find? (fun B => B.absId == C.absId) = some C
  | [], _, _, h => by cases h
  | X :: _, _, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : (X.absId == _ : Bool) = Bool.false :=
        beq_false_of_ne (fun he => hnd.1 (he ▸ List.mem_map_of_mem htl))
      rw [hne]; exact findAbs?_eq_some_of_mem_nodup' hnd.2 htl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findAbs?_mem_nodup' {xs : List RegionAbs} {aid : AbsId} {A : RegionAbs}
    (hnd : (xs.map RegionAbs.absId).Nodup) (hA : A ∈ xs) (hid : A.absId = aid) :
    xs.find? (fun B => B.absId == aid) = some A := by
  subst hid; exact findAbs?_eq_some_of_mem_nodup' hnd hA

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalValData_congr_findSharedLoanVal?_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : DataEnv}
    (hfind : ∀ ℓ', Ω₂.findSharedLoanVal? ℓ' = Ω₁.findSharedLoanVal? ℓ')
    (hsym : ∀ σ, ρ₂.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    ∀ {w : Val} {hv? : Option DataVal}, EvalValData Ω₁ ρ₁ w hv? → EvalValData Ω₂ ρ₂ w hv? := by
  intro w hv? hew
  induction hew with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | symB σ τ => rw [← hsym σ]; exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ ((hfind _).trans hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ ((hfind _).trans hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem loansMutData_eq_map'' (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_append, ih]; congr 1
    induction v <;> simp_all [Val.activeLoansMutData, activeLoanMutTys, List.map_append]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_lookup_cnt_le'' {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm_le : ∀ ℓ a, cnt a ≤ cnt (.borrowMut ℓ a))
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {v u : Val} {vh : ValHole}, v.lookup vh = some u → cnt u ≤ cnt v := by
  intro v u vh hvl
  induction vh generalizing v u with
  | here => simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact Nat.le_refl _
  | step vh s ih =>
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      have ih_mid := ih hmid
      cases s <;> cases mid <;> simp only [Val.lookup, hmid, Option.some.injEq] at hvl <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a τ_m; rcases hvl with rfl; have := hleft a τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have := hright b τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; exact Nat.le_trans (hbm_le ℓ_m a) ih_mid
      · rename_i ℓ_m a; rcases hvl with rfl; have := hls ℓ_m a; omega

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valHole_additive_gen'' {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm : ∀ ℓ a b, cnt (.borrowMut ℓ a) + cnt b = cnt (.borrowMut ℓ b) + cnt a)
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' → cnt v' + cnt u = cnt v + cnt w := by
  intro vh; induction vh with
  | here =>
    intro v u w v' hvl hvu
    simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
    simp only [Val.update, Option.some.injEq] at hvu; subst hvu; omega
  | step vh s ih =>
    intro v u w v' hvl hvu
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      cases s <;> cases mid <;> simp only [Val.lookup, Val.update, hmid, Option.some.injEq] at hvl hvu <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair w b; omega
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair a w; omega
      · rename_i a τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hleft a τ_m; have h2 := hleft w τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hright b τ_m; have h2 := hright w τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hbm ℓ_m a w; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hls ℓ_m a; have h2 := hls ℓ_m w; omega

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSumCnt_mem_le'' {cnt : Val → Nat} {xs : List RegionAbs} {A : RegionAbs} (hA : A ∈ xs) :
    (A.vals.map cnt).sum ≤ absSumCnt cnt xs := by
  change listSumCnt cnt A.vals ≤ absSumCnt cnt xs
  induction xs with
  | nil => cases hA
  | cons _ _ ih =>
    dsimp only [absSumCnt] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · omega
    · have := ih htl; omega

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem countLoanMut_le_nestedCountLoanMut' (ℓ : Loan) :
    ∀ v : Val, v.countLoanMut ℓ ≤ nestedCountLoanMut ℓ v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _ | .ignored _
  | .borrowShr _ _ | .borrowRes _ _ => by simp [Val.countLoanMut, nestedCountLoanMut]
  | .loanMut _ _ => by simp only [Val.countLoanMut, nestedCountLoanMut]; split <;> exact Nat.le_refl _
  | .borrowMut _ w | .left w _ | .right w _ | .loanShr _ w => by
    simp only [Val.countLoanMut, nestedCountLoanMut]; exact countLoanMut_le_nestedCountLoanMut' ℓ w
  | .pair v₀ v₁ => by
    simp only [Val.countLoanMut, nestedCountLoanMut]
    exact Nat.add_le_add (countLoanMut_le_nestedCountLoanMut' ℓ v₀) (countLoanMut_le_nestedCountLoanMut' ℓ v₁)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem holeToITreeState_borrowMut_keep' {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {ℓ : Loan} {v : Val} {f_v fl_v : FracMap}
    {v_in_llbc : LLBC.Val} {hv_root hv_v : DataVal}
    {f_v_itree : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hr : h.root = .id id) (hbor : Ω.lookup h = some (.borrowMut ℓ v))
    (htr : holeToITreeState Ω h = some f_v_itree)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk_hv : dataValLookup? hv_root (holeToValHole h) = some hv_v) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym ⊢
      ⌜f_v_itree ρ = LeanDev.ITree.ITree.ret hv_v⌝ ∗
      OwnValLoanFrac (GF := GF) γt L S ρ.vars f_v fl_v v v_in_llbc hv_v S_sym := by
  have hprev : evalHolePrevData? ρ.vars h = some hv_v := (evalHolePrevData?_eq_dataValLookup? hr hρ).trans hlk_hv
  have hmap : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ v) := by simp [hbor, Val.stripLoans]
  cases v with
  | sym σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%hσ, %hp, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr ((readHoleStateData?_borrowMut_sym hmap).trans hσ)
    · ipureintro; exact ⟨hσ, hp, hsz, hf, hfl⟩
  | symB σ τ =>
    dsimp only [OwnValLoanFrac]
    iintro ⟨%shrOrig, %hσ, %hs, %hm, %htok, %hsz, %hf, %hfl⟩
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hσ)
    · iexists shrOrig; ipureintro; exact ⟨hσ, hs, hm, htok, hsz, hf, hfl⟩
  | _ =>
    iintro Hvf
    isplitl []
    · ipureintro; exact holeToITreeState_eq_ret htr (by simp only [readHoleStateData?, hmap]; exact hprev)
    · iexact Hvf

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownIdEntry_mk_some_loc'' {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : Val}
    {v_llbc : LLBC.Val} {hv : DataVal} {loc : LLBC.Iris.RtLoc}
    (hloc : some loc = idRtLoc? uMap bMap id)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  cases id with
  | var x =>
    dsimp only [idRtLoc?] at hloc
    cases hb : bMap x with
    | none => simp [hb] at hloc
    | some bi =>
      simp [hb] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iintro Hpt Hvf; iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hvf
  | unnamed u =>
    dsimp only [idRtLoc?] at hloc
    cases hu : uMap u with
    | none => simp [hu] at hloc
    | some u_pl =>
      simp [hu] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnAnonEntry, LLBC.Iris.pointsToAnon]
      rw [hu]; dsimp only
      iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

private theorem ownAbsEntryNested_getBack_some' {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      ⌜(ρ.getBack A.absId).isSome = Bool.true⌝ ∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []
    · ipureintro; simp [hv_back]
    · isplitl []; · iexact Hag
      iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
      isplitl []; · ipureintro; exact ⟨hv_back, hq_req, happlied_no, hexIn_mem⟩
      iframe Hraw Hpsh Hpmh Hres Hinterp
  · iintro ⟨#Hag, %v_back, %hv_back, %hrest⟩
    isplitl []
    · ipureintro; simp [hv_back]
    · iframe Hag; iexists v_back; ipureintro; exact ⟨hv_back, hrest⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoanShr_update_self_eq'' {u u₀ w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some u₀) (hupd : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsLoanShr ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ ℓ', u'.containsLoanShr ℓ' = u.containsLoanShr ℓ' := by
  induction u generalizing vh u' with
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      · obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₀ hlook h0 ℓ']
      · obtain ⟨_, h1, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih₁ hlook h1 ℓ']
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simpa [Val.containsLoanShr] using ih hlook h0 ℓ'
  | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hlook hupd <;> try contradiction
      obtain ⟨_, h0, rfl⟩ := hupd; intro ℓ'; simp [Val.containsLoanShr, ih hlook h0 ℓ']
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd; cases hlook; subst hupd
      intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsBorrowShrRes_update_self_eq' {u u₀ w u' : Val} {vh : ValHole}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsBorrowShrRes ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false) :
    ∀ ℓ', u'.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, ih hvl ha ℓ']
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, iha hvl ha ℓ']
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ'; simp [Val.containsBorrowShrRes, ihb hvl hb ℓ']

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsBorrowShrRes_of_lookup_multi {u u₀ : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : u.lookup vh = some u₀) (hc : u₀.containsBorrowShrRes ℓ' = Bool.true) :
    u.containsBorrowShrRes ℓ' = Bool.true := by
  induction u generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsBorrowShrRes, iha hvl]
      · simp [Val.containsBorrowShrRes, ihb hvl]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsBorrowShrRes_of_val_lookup_update_false_multi {u u₀ w u' : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hno : u₀.containsBorrowShrRes ℓ' = Bool.false)
    (hc : u.containsBorrowShrRes ℓ' = Bool.true) :
    u'.containsBorrowShrRes ℓ' = Bool.true := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hno] at hc; cases hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hno] at hc; cases hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [Val.containsBorrowShrRes] using ih hvl ha (by simpa [Val.containsBorrowShrRes] using hc)
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hno] at hc; cases hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        rcases hc with hca | hcb
        · exact .inl (iha hvl ha hca)
        · exact .inr hcb
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc ⊢
        rcases hc with hca | hcb
        · exact .inl hca
        · exact .inr (ihb hvl hb hcb)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsLoanMut_of_lookup' {v u : Val} {vh : ValHole} {ℓ' : Loan}
    (hvl : v.lookup vh = some u) (hc : u.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsLoanMut] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsLoanMut, iha hvl]
      · simp [Val.containsLoanMut, ihb hvl]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsLoanMut_of_val_update'' {v w v' : Val} {vh : ValHole} {ℓ' : Loan}
    (hvu : v.update vh w = some v') (hc : v'.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true ∨ w.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> cases hvu
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      cases ha : a.update vh' w <;> simp [ha] at hvu
      subst hvu; simpa [Val.containsLoanMut] using ih ha hc
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      · cases ha : a.update vh' w <;> simp [ha] at hvu; subst hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · rcases iha ha hc with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · exact .inl (.inr hc)
      · cases hb : b.update vh' w <;> simp [hb] at hvu; subst hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (.inl hc)
        · rcases ihb hb hc with h1 | h2; exact .inl (.inr h1); exact .inr h2

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSym_of_lookup' {v u : Val} {vh : ValHole} {σ : SymId}
    (hvl : v.lookup vh = some u) (hc : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      simpa [Val.containsSym] using ih hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · simp [Val.containsSym, iha hvl]
      · simp [Val.containsSym, ihb hvl]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSym_of_update' {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hvu : v.update vh w = some v') (hc : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> cases hvu
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      cases ha : a.update vh' w <;> simp [ha] at hvu
      subst hvu; simpa [Val.containsSym] using ih ha hc
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inr hc
    · cases δ <;> simp only [Val.update_prepend] at hvu <;> try contradiction
      · cases ha : a.update vh' w <;> simp [ha] at hvu; subst hvu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · rcases iha ha hc with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · exact .inl (.inr hc)
      · cases hb : b.update vh' w <;> simp [hb] at hvu; subst hvu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (.inl hc)
        · rcases ihb hb hc with h1 | h2; exact .inl (.inr h1); exact .inr h2

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valAllSymBs_update_loanMut' {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v') :
    (valAllSymBs v').Perm (valAllSymBs w ++ valAllSymBs v) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; simp [valAllSymBs]
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ w₀ ih | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [valAllSymBs] using ih hvl ha
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simpa [valAllSymBs, List.append_assoc] using (ih₀ hvl ha).append_right (valAllSymBs v₁)
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu
        have hperm := (ih₁ hvl hb).append_left (valAllSymBs v₀)
        simp only [valAllSymBs]
        exact hperm.trans (by
          rw [← List.append_assoc]
          exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc]))

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem stateValSymBs_update_env_diff'' {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false_local hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs w) :=
    valAllSymBs_update_perm hvl hvu
  dsimp only [stateValSymBs, State.set]
  have hcount : ∀ σ,
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).count σ =
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).count σ := by
    intro σ
    have hc := List.perm_iff_count.mp hv_perm σ
    simp only [List.count_append] at hc ⊢; omega
  have h1 : (stateEnvSymBs (Iris.Std.insert Ω.env id v_r') ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u) :=
    (stateEnvSymBs_insert_delete.append_right _).append_right _
  have h2 : (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    List.perm_iff_count.mpr hcount
  have h3 : (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).Perm
      (stateEnvSymBs Ω.env ++ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    ((stateEnvSymBs_delete hget).symm.append_right _).append_right _
  exact (h1.trans h2).trans h3

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valHasSymBTy_of_mem_pipeProjs_dag {R R_all : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTyDag R v τ).2.2 →
      valHasSymBTy σ τ_s v := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro τ σ τ_s _ hp; cases τ <;> simp [splitPendingByTyDag] at hp
  | borrowShr _ _ =>
    intro τ σ τ_s _ hp; cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag] at hp; split at hp <;> simp at hp
    | _ => simp [splitPendingByTyDag] at hp
  | loanMut _ _ =>
    intro τ σ τ_s _ hp; cases τ with
    | refMut _ _ => dsimp only [splitPendingByTyDag] at hp; split at hp <;> simp at hp
    | _ => simp [splitPendingByTyDag] at hp
  | symB σ' τ' =>
    intro τ σ τ_s hsplit hp
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTyDag] at hp; split at hp <;> simp at hp
    obtain ⟨rfl, rfl, _⟩ := hp; exact ⟨rfl, rfl⟩
  | left w _ ih | right w _ ih =>
    intro τ σ τ_s hsplit hp; cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTyDag] at hp; exact ih hsplit.2 hp
    | _ => simp [splitPendingByTyDag] at hp
  | borrowMut _ w ih =>
    intro τ σ τ_s hsplit hp; cases τ with
    | refMut _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [splitPendingByTyDag] at hp; split at hp
      · exact ih hsplit.2 hp
      · exact ih hsplit.2 hp
    | _ => simp [splitPendingByTyDag] at hp
  | pair a b iha ihb =>
    intro τ σ τ_s hsplit hp; cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTyDag, List.mem_append] at hp
      rcases hp with hp | hp; exact .inl (iha hsplit.1 hp); exact .inr (ihb hsplit.2 hp)
    | _ => simp [splitPendingByTyDag] at hp

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsLoan_splitPendingByTyDag_multi {targets : List SplitPendingTarget} :
    ∀ {v : Val} {τ : Ty} {ℓ' : Loan},
      SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v τ = Bool.true →
      v.containsLoan ℓ' = Bool.true →
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v τ).1.containsLoan ℓ' = Bool.true ∨
        ∃ t ∈ targets, ∃ w ∈ (splitPendingByTyDag t.R_reg v τ).2.1, w.containsLoan ℓ' = Bool.true := by
  intro v τ ℓ' hsplit hcl
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hsplit <;> simp [Val.containsLoan] at hcl
  | rawPtr _ _ _ | sym _ _ | symB _ _ => simp [Val.containsLoan] at hcl
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [Val.containsLoan, beq_iff_eq] at hcl
      subst hcl
      obtain ⟨t, ht, hρ⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hsplit.1.1.1.1)
      refine .inr ⟨t, ht, .borrowShr ℓ' τ_v, ?_, by simp [Val.containsLoan]⟩
      dsimp only [splitPendingByTyDag]; rw [List.contains_iff_mem.mpr hρ]; simp
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | loanMut _ τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    cases τ_r <;> (dsimp only [splitPendingByTyDag]; try split) <;> exact .inl hcl
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      have hmemAll := hsplit.1.1.1
      simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
      rcases hcl with rfl | hwc
      · obtain ⟨t, ht, hρ⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hmemAll)
        refine .inr ⟨t, ht, .borrowMut ℓ' (.ignored τ'), ?_, by simp [Val.containsLoan]⟩
        dsimp only [splitPendingByTyDag]; rw [List.contains_iff_mem.mpr hρ]; simp
      · rcases ih hsplit.2 hwc with h1 | ⟨t, ht, u, hu, hcu⟩
        · exact .inl (by dsimp only [splitPendingByTyDag]; rw [hmemAll]; simp [h1])
        · refine .inr ⟨t, ht, u, ?_, hcu⟩
          dsimp only [splitPendingByTyDag]; split <;> simp [hu]
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      rcases ih hsplit.2 (by simpa [Val.containsLoan] using hcl) with h1 | ⟨t, ht, u, hu, hcu⟩
      · exact .inl (by simpa [splitPendingByTyDag, Val.containsLoan] using h1)
      · exact .inr ⟨t, ht, u, by simpa [splitPendingByTyDag] using hu, hcu⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [Val.containsLoan, Bool.or_eq_true] at hcl
      rcases hcl with hc0 | hc1
      · rcases ih₀ hsplit.1 hc0 with h1 | ⟨t, ht, u, hu, hcu⟩
        · exact .inl (by simp [splitPendingByTyDag, Val.containsLoan, h1])
        · exact .inr ⟨t, ht, u, by simp [splitPendingByTyDag, hu], hcu⟩
      · rcases ih₁ hsplit.2 hc1 with h1 | ⟨t, ht, u, hu, hcu⟩
        · exact .inl (by simp [splitPendingByTyDag, Val.containsLoan, h1])
        · exact .inr ⟨t, ht, u, by simp [splitPendingByTyDag, hu], hcu⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIdsDag_mem_pipeProjs_exists {targets : List SplitPendingTarget} :
    ∀ {v : Val} {τ : Ty} {k : Loan},
      k ∈ outerNestedLoanIdsDag (targets.flatMap SplitPendingTarget.R_reg) v τ →
      ∃ t ∈ targets, ∃ τ', AbsProj.pendingProjBorrows k τ' t.R_reg ∈ (splitPendingByTyDag t.R_reg v τ).2.2 := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | symB _ _ | ignored _ =>
    intro τ _ hk; cases τ <;> simp [outerNestedLoanIdsDag] at hk
  | loanMut ℓ_r τ_r =>
    intro τ k hk
    cases τ with
    | refMut ρ' _ =>
      dsimp only [outerNestedLoanIdsDag] at hk
      split at hk
      · rename_i hcond
        simp only [List.mem_singleton] at hk; subst hk
        have hconAll := (Bool.and_eq_true _ _).mp hcond |>.2
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hconAll
        obtain ⟨ρ₁, hρ₁, hcr⟩ := hconAll
        obtain ⟨t, ht, hρt⟩ := List.mem_flatMap.mp hρ₁
        have hconT : τ_r.containsAnyRegion t.R_reg = Bool.true :=
          List.any_eq_true.mpr ⟨ρ₁, hρt, hcr⟩
        exact ⟨t, ht, τ_r, by simp [splitPendingByTyDag, hconT]⟩
      · cases hk
    | _ => simp [outerNestedLoanIdsDag] at hk
  | borrowMut _ w ih =>
    intro τ k hk
    cases τ with
    | refMut _ τ' =>
      dsimp only [outerNestedLoanIdsDag] at hk
      split at hk
      · obtain ⟨t, ht, τ_k, hmem⟩ := ih hk
        refine ⟨t, ht, τ_k, ?_⟩
        dsimp only [splitPendingByTyDag]; split <;> simp [hmem]
      · cases hk
    | _ => simp [outerNestedLoanIdsDag] at hk
  | left w _ ih | right w _ ih =>
    intro τ k hk; cases τ with
    | sum _ _ =>
      obtain ⟨t, ht, τ_k, hmem⟩ := ih hk
      exact ⟨t, ht, τ_k, by simpa [splitPendingByTyDag] using hmem⟩
    | _ => simp [outerNestedLoanIdsDag] at hk
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ k hk; cases τ with
    | pair _ _ =>
      simp only [outerNestedLoanIdsDag, List.mem_append] at hk
      rcases hk with h0 | h1
      · obtain ⟨t, ht, τ_k, hmem⟩ := ih₀ h0
        exact ⟨t, ht, τ_k, by simp [splitPendingByTyDag, hmem]⟩
      · obtain ⟨t, ht, τ_k, hmem⟩ := ih₁ h1
        exact ⟨t, ht, τ_k, by simp [splitPendingByTyDag, hmem]⟩
    | _ => simp [outerNestedLoanIdsDag] at hk

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPendingByTyDag_mem_projBorrows_containsSymB (R : List RegionVar) :
    ∀ {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty} {R' : List RegionVar},
      AbsProj.projBorrows σ τ_s R' ∈ (splitPendingByTyDag R v τ).2.2 →
      valContainsSymB σ v = Bool.true ∧ R' = R
  | .lit _, _, _, _, _, h | .rawPtr _ _ _, _, _, _, _, h | .bot _, _, _, _, _, h
  | .sym _ _, _, _, _, _, h | .borrowRes _ _, _, _, _, _, h
  | .loanShr _ _, _, _, _, _, h | .ignored _, _, _, _, _, h => by
    cases ‹Ty› <;> simp [splitPendingByTyDag] at h
  | .borrowShr _ _, τ, _, _, _, h => by
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag] at h; split at h <;> simp at h
    | _ => simp [splitPendingByTyDag] at h
  | .loanMut _ _, τ, _, _, _, h => by
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTyDag] at h; split at h <;> simp at h
    | _ => simp [splitPendingByTyDag] at h
  | .symB σ' _, _, σ, _, _, h => by
    dsimp only [splitPendingByTyDag] at h; split at h <;> simp at h
    rcases h with ⟨rfl, _, rfl⟩; simp [valContainsSymB]
  | .left w _, τ, _, _, _, h | .right w _, τ, _, _, _, h => by
    cases τ with
    | sum _ _ => exact splitPendingByTyDag_mem_projBorrows_containsSymB R (v := w) h
    | _ => simp [splitPendingByTyDag] at h
  | .borrowMut _ w, τ, _, _, _, h => by
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at h; split at h
      · exact splitPendingByTyDag_mem_projBorrows_containsSymB R (v := w) (τ := τ') h
      · exact splitPendingByTyDag_mem_projBorrows_containsSymB R (v := w) (τ := τ') h
    | _ => simp [splitPendingByTyDag] at h
  | .pair v₀ v₁, τ, _, _, _, h => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, List.mem_append] at h
      rcases h with h₀ | h₁
      · obtain ⟨hc, hr⟩ := splitPendingByTyDag_mem_projBorrows_containsSymB R (v := v₀) (τ := τ₀) h₀
        exact ⟨by simp [valContainsSymB, hc], hr⟩
      · obtain ⟨hc, hr⟩ := splitPendingByTyDag_mem_projBorrows_containsSymB R (v := v₁) (τ := τ₁) h₁
        exact ⟨by simp [valContainsSymB, hc], hr⟩
    | _ => simp [splitPendingByTyDag] at h

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem stateContainsSymB_of_lookup_dag {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymB σ u = Bool.true) :
    (∃ id v, Ω id = some v ∧ valContainsSymB σ v = Bool.true) ∨
    (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymB σ v = Bool.true) := by
  induction h generalizing u with
  | id x => exact .inl ⟨x, u, hlook, hc⟩
  | abs aid idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? aid with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp [valContainsSymB, hc])

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Fresh `.projBorrows σ τ R_sub` outputs produced by `splitPendingByTyDag R_sub` cannot collide
    with existing `projBorrowsData` slots in `A_pipe`, because `σ` already lies in `stateValSymBs Ω`. -/
theorem splitPendingMulti_noDupPipeProj_of_projWF {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {pipeId : AbsId} {A_pipe : RegionAbs} {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {R_all R_sub : List RegionVar}
    (hproj : StateProjWF Ω)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag R_all v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTyDag R_sub v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst := by
  intro σ τ R hmem hslot
  obtain ⟨hcb, rfl⟩ := splitPendingByTyDag_mem_projBorrows_containsSymB R_sub hmem
  have hsb : σ ∈ stateValSymBs Ω := mem_stateValSymBs_iff.mpr (stateContainsSymB_of_lookup_dag hbor hcb)
  obtain ⟨⟨k, dty⟩, hk, hkey⟩ := List.mem_map.mp hslot
  obtain ⟨p, hp, hpk⟩ := List.mem_filterMap.mp hk
  cases p with
  | projBorrows σ' τ' R'' =>
    simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hpk
    obtain ⟨_, _, heq_kd⟩ := hpk
    injection heq_kd with hk_eq _
    rw [← hk_eq] at hkey
    dsimp only at hkey
    injection hkey with hσ hR
    subst hσ; subst hR
    have hmap : Ω₂.abs.map (fun B => (B.absId, B.projs)) = Ω.abs.map (fun B => (B.absId, B.projs)) := by
      have h1 : ∀ {Ωa Ωb : State} {h' : Hole} {w' : Val}, Ωa.update h' w' = some Ωb →
          Ωb.abs.map (fun B => (B.absId, B.projs)) = Ωa.abs.map (fun B => (B.absId, B.projs)) := by
        intro Ωa Ωb h' w' hu
        induction h' generalizing w' with
        | id x => simp only [State.update] at hu; cases hu; rfl
        | abs aid idx =>
          simp only [State.update] at hu
          cases hf : Ωa.findAbs? aid with
          | none => simp [hf] at hu
          | some A =>
            simp only [hf] at hu; split at hu <;> try contradiction
            cases hu; simp [State.updateAbsVals]; intro B _; split <;> simp
        | step _ δ ih =>
          cases δ <;> (simp only [State.update] at hu; split at hu <;> first | exact ih hu | cases hu)
      rw [h1 hupd₂, h1 hupd₁]
    have hpair : (A_pipe.absId, A_pipe.projs) ∈ Ω.abs.map (fun B => (B.absId, B.projs)) := by
      rw [← hmap]; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hpipe)
    obtain ⟨A_pipe₀, hA_pipe₀, hpair_eq⟩ := List.mem_map.mp hpair
    injection hpair_eq with _ hprojs_eq
    exact hproj.noProjBorrowsInValSymBs A_pipe₀ hA_pipe₀ σ' τ' R'' (hprojs_eq ▸ hp) hsb
  | _ => simp [AbsProj.projBorrowsSlotData?] at hpk

/-! ### ITree Continuation Unfolding for `applyReorgSplitPendingMultiITree` -/

/-- Single pipe `BackClosure` transformer matching `applyReorgSplitPendingMultiITree`. -/
def splitPendingPipeBack {E : LeanDev.ITree.Effect} (ℓ : Loan) (τ_in : Ty) (v_gb : Val)
    (A_pipe : RegionAbs) (t : SplitPendingTarget) (backPipe : BackClosure E) : BackClosure E :=
  fun pipeInVals =>
    let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
    let A_pipe' : RegionAbs :=
      { A_pipe with vals := A_pipe.vals ++ pipe_vals, projs := t.pre_p ++ t.suf_p ++ pipe_projs }
    LeanDev.ITree.ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
      let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
      let dv_pending := match giveBackDataTyDag? t.R_reg τ_in with
        | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
        | none => .lit .unit
      let extraOut := pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
      .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
        pipeOutVals.drop A_pipe.allOutSlotData.length)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldlM_pipeBacks_eq {E : LeanDev.ITree.Effect} {Ω₂ : State} {ℓ : Loan}
    {τ_in : Ty} {v_gb : Val} :
    ∀ {ts : List SplitPendingTarget} {ρ₀ : SemEnv E},
      (ts.map SplitPendingTarget.pipeId).Nodup →
      (∀ t ∈ ts, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ (ρ₀.getBack t.pipeId).isSome = Bool.true) →
      ∃ ρ_pipes : SemEnv E,
        ts.foldlM (fun ρ_acc t =>
          match Ω₂.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
          | some A_pipe, some backPipe =>
            let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
            let A_pipe' : RegionAbs :=
              { A_pipe with vals := A_pipe.vals ++ pipe_vals, projs := t.pre_p ++ t.suf_p ++ pipe_projs }
            let backPipe' : BackClosure E := fun pipeInVals =>
              LeanDev.ITree.ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                let dv_pending := match giveBackDataTyDag? t.R_reg τ_in with
                  | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
                  | none => .lit .unit
                let extraOut := pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
                .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                  pipeOutVals.drop A_pipe.allOutSlotData.length)
            some (ρ_acc.setBack t.pipeId backPipe')
          | _, _ => none) ρ₀ = some ρ_pipes ∧
        ρ_pipes.vars = ρ₀.vars ∧
        (∀ aid, (∀ t ∈ ts, t.pipeId ≠ aid) → ρ_pipes.getBack aid = ρ₀.getBack aid) ∧
        (∀ t ∈ ts, ∀ A_pipe oldBack, Ω₂.findAbs? t.pipeId = some A_pipe →
          ρ₀.getBack t.pipeId = some oldBack →
          ρ_pipes.getBack t.pipeId = some (splitPendingPipeBack ℓ τ_in v_gb A_pipe t oldBack))
  | [], ρ₀, _, _ =>
    ⟨ρ₀, rfl, rfl, fun _ _ => rfl, fun _ hm => by cases hm⟩
  | t :: ts, ρ₀, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A_pipe₀, hfind₀, hsome₀⟩ := hmem t (.head _)
    obtain ⟨oldBack₀, hback₀⟩ := Option.isSome_iff_exists.mp hsome₀
    let ρ₁ := ρ₀.setBack t.pipeId (splitPendingPipeBack ℓ τ_in v_gb A_pipe₀ t oldBack₀)
    have hmem' : ∀ t' ∈ ts, ∃ A_p, Ω₂.findAbs? t'.pipeId = some A_p ∧ (ρ₁.getBack t'.pipeId).isSome = Bool.true := by
      intro t' ht'
      obtain ⟨A_p, hfp, hsp⟩ := hmem t' (.tail _ ht')
      have hne : t'.pipeId ≠ t.pipeId := fun he => hnd.1 (he ▸ List.mem_map_of_mem ht')
      refine ⟨A_p, hfp, ?_⟩
      simpa [ρ₁, SemEnv.getBack_setBack, hne] using hsp
    obtain ⟨ρ_pipes, hfold, hvars, hother, hhit⟩ := foldlM_pipeBacks_eq (ts := ts) (ρ₀ := ρ₁) hnd.2 hmem'
    refine ⟨ρ_pipes, ?_, hvars.trans rfl, ?_, ?_⟩
    · rw [List.foldlM_cons, hfind₀, hback₀]
      exact hfold
    · intro aid haid
      rw [hother aid fun t' ht' => haid t' (.tail _ ht')]
      simp [ρ₁, SemEnv.getBack_setBack, (haid t (.head _)).symm]
    · intro t' ht' A_p oldB hfp hbp
      rcases List.mem_cons.mp ht' with rfl | ht'_tl
      · have hnot : ∀ u ∈ ts, u.pipeId ≠ t'.pipeId := fun u hu he => hnd.1 (he ▸ List.mem_map_of_mem hu)
        rw [hother t'.pipeId hnot]
        rw [hfind₀] at hfp; cases hfp
        rw [hback₀] at hbp; cases hbp
        simp [ρ₁, SemEnv.getBack_setBack]
      · have hne : t'.pipeId ≠ t.pipeId := fun he => hnd.1 (he ▸ List.mem_map_of_mem ht'_tl)
        exact hhit t' ht'_tl A_p oldB hfp (by simp [ρ₁, SemEnv.getBack_setBack, hne, hbp])

theorem wpWithFail_applyReorgSplitPendingMultiITree {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : LeanDev.ITree.Effect} {R_eff : Type}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF E) (M : CoPset) (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {absId : AbsId}
    {A_outer A_outer' : RegionAbs}
    {ℓ ℓ_b : Loan} {τ_in : Ty} {v_gb : Val} {targets : List SplitPendingTarget}
    (k : ContITree E R_eff) (ρ : SemEnv E)
    {m_v : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal} {dv_v : DataVal}
    {backOuter : BackClosure E} {ρ_pipes : SemEnv E}
    (hf : holeToITreeState Ω h_borrow = some m_v)
    (hfρ : m_v ρ = LeanDev.ITree.ITree.ret dv_v)
    (hroot : ∃ idx, h_loan.root = .abs absId idx)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ_b v_gb))
    (houter : Ω.findAbs? absId = some A_outer)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (houter' : Ω₂.findAbs? absId = some A_outer')
    (hback_outer : ρ.getBack absId = some backOuter)
    (hpipes_fold : targets.foldlM (fun ρ_acc t =>
      match Ω₂.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
      | some A_pipe, some backPipe =>
        let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
        let A_pipe' : RegionAbs :=
          { A_pipe with vals := A_pipe.vals ++ pipe_vals, projs := t.pre_p ++ t.suf_p ++ pipe_projs }
        let backPipe' : BackClosure E := fun pipeInVals =>
          LeanDev.ITree.ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
            let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
            let dv_pending := match giveBackDataTyDag? t.R_reg τ_in with
              | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
              | none => .lit .unit
            let extraOut := pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
            .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
              pipeOutVals.drop A_pipe.allOutSlotData.length)
        some (ρ_acc.setBack t.pipeId backPipe')
      | _, _ => none) ρ = some ρ_pipes)
    (Φ : R_eff → IProp GF) :
    let edgeChildTys := Ω.edgeChildTysOf
    let v_outer := (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1
    let backOuter' : BackClosure E := fun remVals =>
      let remTable := (A_outer'.allInSlotData edgeChildTys).zip remVals
      let dv_loan := outerMergeLoansVal remTable v_outer dv_v
      let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
      let fullArgs := (A_outer.allInSlotData edgeChildTys).map (lookupSlotDataVal fullTable)
      backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData edgeChildTys).length)
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
        (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k ρ) Φ =
      LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (k (ρ_pipes.setBack absId backOuter')) Φ := by
  intro edgeChildTys v_outer backOuter'
  obtain ⟨idx, hr⟩ := hroot
  unfold applyReorgSplitPendingMultiITree
  rw [hf, hr, hbor]; dsimp only
  rw [houter, hupd₁]; dsimp only
  rw [hupd₂]; dsimp only
  rw [houter']; dsimp only
  rw [hback_outer]; erw [hpipes_fold]; dsimp only
  rw [hfρ, LeanDev.ITree.bind_ret]

/-! ### Multi-Target `HandoffEdge` & `OwnAbsListNested` Helpers -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgesExtraOuts_append_targets (edges : List (HandoffEdge GF))
    (absId : AbsId) (targets : List SplitPendingTarget) (P : List DataVal → IProp GF)
    (aid : AbsId) :
    edgesExtraOuts (edges ++ targets.map fun t => ⟨absId, t.pipeId, P, iprop(emp)⟩) aid =
      edgesExtraOuts edges aid ++
        if aid == absId then targets.map (fun t => (t.pipeId, P)) else [] := by
  dsimp only [edgesExtraOuts]
  rw [List.filter_append, List.map_append]; congr 1
  induction targets with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.filter_cons]
    by_cases he : absId = aid
    · subst he; simp [ih]
    · have hbf : (absId == aid) = false := beq_false_of_ne he
      have hbf' : (aid == absId) = false := beq_false_of_ne (Ne.symm he)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbf'] at ih ⊢
      exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgesExtraShrOuts_append_targets (edges : List (HandoffEdge GF))
    (absId : AbsId) (targets : List SplitPendingTarget) (P : List DataVal → IProp GF)
    (aid : AbsId) :
    edgesExtraShrOuts (edges ++ targets.map fun t => ⟨absId, t.pipeId, P, iprop(emp)⟩) aid =
      edgesExtraShrOuts edges aid ++
        if aid == absId then targets.map (fun t => (t.pipeId, (iprop(emp) : IProp GF))) else [] := by
  dsimp only [edgesExtraShrOuts]
  rw [List.filter_append, List.map_append]; congr 1
  induction targets with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.filter_cons]
    by_cases he : absId = aid
    · subst he; simp [ih]
    · have hbf : (absId == aid) = false := beq_false_of_ne he
      have hbf' : (aid == absId) = false := beq_false_of_ne (Ne.symm he)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbf'] at ih ⊢
      exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgesExtraIns_append_targets (edges : List (HandoffEdge GF))
    (absId : AbsId) (targets : List SplitPendingTarget) (P : List DataVal → IProp GF)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup) (aid : AbsId) :
    edgesExtraIns (edges ++ targets.map fun t => ⟨absId, t.pipeId, P, iprop(emp)⟩) aid =
      edgesExtraIns edges aid ++
        if (targets.find? fun t => t.pipeId == aid).isSome then [(absId, P)] else [] := by
  dsimp only [edgesExtraIns]
  rw [List.filter_append, List.map_append]; congr 1
  induction targets with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.filter_cons, List.find?_cons]
    by_cases he : t.pipeId = aid
    · subst he
      have hnil : (ts.map (fun t' => (⟨absId, t'.pipeId, P, iprop(emp)⟩ : HandoffEdge GF))).filter
          (fun e => e.consId == t.pipeId) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he'
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp he'
        have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem ht')
        simp [beq_false_of_ne hne]
      simp [hnil]
    · have hbf : (t.pipeId == aid) = false := beq_false_of_ne he
      simp [hbf, ih hnd.2]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgesExtraShrIns_append_targets (edges : List (HandoffEdge GF))
    (absId : AbsId) (targets : List SplitPendingTarget) (P : List DataVal → IProp GF)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup) (aid : AbsId) :
    edgesExtraShrIns (edges ++ targets.map fun t => ⟨absId, t.pipeId, P, iprop(emp)⟩) aid =
      edgesExtraShrIns edges aid ++
        if (targets.find? fun t => t.pipeId == aid).isSome then [(absId, (iprop(emp) : IProp GF))] else [] := by
  dsimp only [edgesExtraShrIns]
  rw [List.filter_append, List.map_append]; congr 1
  induction targets with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.filter_cons, List.find?_cons]
    by_cases he : t.pipeId = aid
    · subst he
      have hnil : (ts.map (fun t' => (⟨absId, t'.pipeId, P, iprop(emp)⟩ : HandoffEdge GF))).filter
          (fun e => e.consId == t.pipeId) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he'
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp he'
        have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem ht')
        simp [beq_false_of_ne hne]
      simp [hnil]
    · have hbf : (t.pipeId == aid) = false := beq_false_of_ne he
      simp [hbf, ih hnd.2]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldAbsFrac_add_single {xs : List RegionAbs} {fracs : AbsId → FracMap}
    {aid : AbsId} {Δ : FracMap}
    (hnd : (xs.map RegionAbs.absId).Nodup)
    (hmem : aid ∈ xs.map RegionAbs.absId) :
    foldAbsFrac xs (fun a => if a == aid then FracMap.add (fracs a) Δ else fracs a) =
      FracMap.add (foldAbsFrac xs fracs) Δ := by
  induction xs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.mem_cons] at hmem
    simp only [foldAbsFrac_cons]
    rcases hmem with rfl | htl
    · have hrest : foldAbsFrac Bs (fun a => if a == B.absId then FracMap.add (fracs a) Δ else fracs a) =
          foldAbsFrac Bs fracs := by
        refine foldAbsFrac_congr fun C hC => ?_
        have hne : C.absId ≠ B.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hC)
        simp [beq_false_of_ne hne]
      simp only [beq_self_eq_true, ↓reduceIte, hrest]
      rw [FracMap.add_assoc, FracMap.add_comm Δ, ← FracMap.add_assoc]
    · have hne : B.absId ≠ aid := fun he => hnd.1 (he ▸ htl)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 htl, FracMap.add_assoc]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldAbsFrac_add_targets {xs : List RegionAbs} {targets : List SplitPendingTarget}
    {fracsOut : AbsId → FracMap} {bs : List (RegionVar × Loan × PosFrac)}
    (hnd_xs : (xs.map RegionAbs.absId).Nodup)
    (hnd_t : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hsub_t : ∀ t ∈ targets, t.pipeId ∈ xs.map RegionAbs.absId) :
    foldAbsFrac xs (fun aid =>
      match targets.find? (fun t => t.pipeId == aid) with
      | some t => FracMap.add (fracsOut aid) (borLeavesFrac t.R_reg bs)
      | none => fracsOut aid) =
    FracMap.add (foldAbsFrac xs fracsOut)
      (targets.foldr (fun t acc => FracMap.add (borLeavesFrac t.R_reg bs) acc) FracMap.empty) := by
  induction targets with
  | nil => simp [FracMap.add_empty]
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnd_t
    let f_ts : AbsId → FracMap := fun aid =>
      match ts.find? (fun t' => t'.pipeId == aid) with
      | some t' => FracMap.add (fracsOut aid) (borLeavesFrac t'.R_reg bs)
      | none => fracsOut aid
    have hfun : (fun aid =>
        match (t :: ts).find? (fun t' => t'.pipeId == aid) with
        | some t' => FracMap.add (fracsOut aid) (borLeavesFrac t'.R_reg bs)
        | none => fracsOut aid) =
        (fun aid => if aid == t.pipeId then FracMap.add (f_ts aid) (borLeavesFrac t.R_reg bs) else f_ts aid) := by
      funext aid
      dsimp only [f_ts]
      rw [List.find?_cons]
      by_cases h : t.pipeId = aid
      · subst h
        have hnone : ts.find? (fun t' => t'.pipeId == t.pipeId) = none := by
          rw [List.find?_eq_none]; intro t' ht' he
          exact hnd_t.1 ((beq_iff_eq.mp he) ▸ List.mem_map_of_mem ht')
        simp [hnone]
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rw [hfun, foldAbsFrac_add_single hnd_xs (hsub_t t (.head _)),
        ih hnd_t.2 (fun t' ht' => hsub_t t' (.tail _ ht'))]
    simp only [List.foldr_cons]
    rw [FracMap.add_assoc, FracMap.add_comm _ (borLeavesFrac t.R_reg bs)]

/-! ## Section 2: Main Multi-Inner / Depth-≥-3 `splitPendingMutBorrowMulti` Soundness -/

/-- Soundness of `ReorgITreeM.splitPendingMutBorrowMulti` over `NestedReorgBaseWF`,
    `OwnStateNestedBaseFrameAt`, and `UniversalNestedCtxWF`. -/
theorem reorg_splitPendingMutBorrowMulti_sound {R : Type} {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget} {k : ContITree Eff R}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hia_loan : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hsplitOK : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p
        | none => B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ t ∈ targets, ∃ ℓ' τ' R',
              AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
    (htargetNoOverlap : ∀ t ∈ targets, SplitPendingTargetNoOverlap t.R_reg v_gb τ_in = Bool.true)
    (hnoPendNestedBor : ∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in,
      ∀ B ∈ Ω₂.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjLoans = Bool.true ∧ p.containsLoan ℓ_m = Bool.true))
    (hwf : NestedReorgBaseWF Ω ρ) (hctxWF : UniversalNestedCtxWF ctx) :
    let Ω_fin := updateAbsListMulti Ω₂ targets v_gb τ_in;
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF Ω_fin ρ' ∧ UniversalNestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx' Ω_fin ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  intro Ω_fin
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  let v_outer := (splitPendingByTyDag R_all v_gb τ_in).1
  obtain ⟨absId, idx, hroot⟩ := hole_absRoot_of_insideAbs' hia_loan
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hia_loan; cases hia_loan
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have hns_bor : h_borrow.insideSharedValue = Bool.false :=
    insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hns_bor
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b, hΩ₁_eq⟩ :=
    id_lookup_update_of_insideAbs_false_local hnotInAbs hbor hupd₁
  obtain ⟨absId₀, idx₀, A_outer, v_rl, v_rl', hr_l, hfind_A₁, hidx, hvl_l, hvu_l, hΩ₂_eq⟩ :=
    abs_lookup_update_of_insideAbs_true_local hia_loan hlook₁ hupd₂
  rw [hroot] at hr_l; cases hr_l
  have hfind_outer : Ω.findAbs? absId = some A_outer := by
    rw [hΩ₁_eq] at hfind_A₁; simpa [State.set, State.findAbs?] using hfind_A₁
  have hA_outer_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfind_outer
  have hA_outer_id : A_outer.absId = absId := by
    simpa [State.findAbs?] using List.find?_some hfind_outer
  let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
  have hfind_outer' : Ω₂.findAbs? absId = some A_outer' := by
    rw [hΩ₂_eq, hΩ₁_eq]
    dsimp only [State.updateAbsVals, State.set, State.findAbs?] at hfind_outer ⊢
    have hgo : ∀ xs : List RegionAbs, xs.find? (fun A => A.absId == absId) = some A_outer →
        (xs.map fun A => if A.absId == absId then
          { A with vals := A_outer.vals.set idx v_rl' } else A).find? (fun A => A.absId == absId) = some A_outer' := by
      intro xs hx; induction xs with
      | nil => cases hx
      | cons B Bs ih =>
        rw [List.find?_cons] at hx; rw [List.map_cons, List.find?_cons]
        by_cases hB : B.absId = absId
        · have hB' : (B.absId == absId) = true := beq_iff_eq.mpr hB
          simp only [hB', ↓reduceIte] at hx ⊢; cases hx; simp [A_outer', hA_outer_id]
        · have hB' : (B.absId == absId) = false := beq_false_of_ne hB
          simp only [hB', Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact ih hx
    exact hgo Ω.abs hfind_outer
  have habs₁ : Ω₁.abs = Ω.abs := by rw [hΩ₁_eq]; rfl
  have hpipes_Ω : ∀ t ∈ targets, ∃ A_pipe,
      Ω.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      A_pipe ∈ Ω.abs ∧
      A_pipe.absId = t.pipeId ∧
      t.pipeId ≠ absId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      absId ∈ A_pipe.waitsOn := by
    intro t ht
    obtain ⟨A_pipe, hfp₂, _, hprojs, hwaits⟩ := hpipes t ht
    have hAp_id : A_pipe.absId = t.pipeId := by simpa [State.findAbs?] using List.find?_some hfp₂
    have hwaits' : absId ∈ A_pipe.waitsOn := by
      rw [hroot] at hwaits; exact List.contains_iff_mem.mp hwaits
    have hne : t.pipeId ≠ absId := fun he => by
      subst he
      rw [hΩ₂_eq, hΩ₁_eq] at hfp₂
      have hAp_mem₂ := List.mem_of_find?_eq_some hfp₂
      dsimp only [State.updateAbsVals, State.set] at hAp_mem₂
      obtain ⟨B, hBm, hBe⟩ := List.mem_map.mp hAp_mem₂
      by_cases hB : B.absId = t.pipeId
      · simp only [beq_iff_eq.mpr hB, ↓reduceIte] at hBe
        have hBe_w : A_pipe.waitsOn = B.waitsOn := by rw [← hBe]
        have hBe_id : A_pipe.absId = B.absId := by rw [← hBe]
        exact hwf.waitsOnWF.irrefl B hBm (by rw [← hBe_id, hAp_id, ← hBe_w]; exact hwaits')
      · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte] at hBe
        subst hBe; exact hB hAp_id
    have hfp₀ : Ω.findAbs? t.pipeId = some A_pipe := by
      rw [hΩ₂_eq, hΩ₁_eq] at hfp₂
      dsimp only [State.findAbs?, State.updateAbsVals, State.set] at hfp₂ ⊢
      have hgo : ∀ xs : List RegionAbs,
          (xs.map fun A => if A.absId == absId then
            { A with vals := A_outer.vals.set idx v_rl' } else A).find? (fun A => A.absId == t.pipeId) = some A_pipe →
          xs.find? (fun A => A.absId == t.pipeId) = some A_pipe := by
        intro xs hx; induction xs with
        | nil => cases hx
        | cons B Bs ih =>
          rw [List.map_cons, List.find?_cons] at hx; rw [List.find?_cons]
          by_cases hB : B.absId = absId
          · have hB' : (B.absId == absId) = true := beq_iff_eq.mpr hB
            have hneP : ((if (B.absId == absId) = true then { B with vals := A_outer.vals.set idx v_rl' } else B).absId == t.pipeId) = false := by
              simp [hB, beq_false_of_ne hne.symm]
            rw [hneP] at hx; rw [beq_false_of_ne (hB ▸ hne.symm)]; exact ih hx
          · have hB' : (B.absId == absId) = false := beq_false_of_ne hB
            simp only [hB', Bool.false_eq_true, ↓reduceIte] at hx
            cases hp : (B.absId == t.pipeId) with
            | true => rw [hp] at hx; exact hx
            | false => rw [hp] at hx; exact ih hx
      exact hgo Ω.abs hfp₂
    exact ⟨A_pipe, hfp₀, hfp₂, List.mem_of_find?_eq_some hfp₀, hAp_id, hne, hprojs, hwaits'⟩
  have hbase_fin_ρ := splitPendingMutBorrowMulti_preserves_nestedReorgBaseWF (m := .llbcSharp) (k := k)
    hwf htargets_ne htargets_nd htargets_disj hloan hia_loan hbor hnotInBor hnotInAbs hborTy hvalid
    hupd₁ hupd₂ hpipes huniqLoan hsplitOK hnoOtherPend htargetNoOverlap hnoPendNestedBor
  have hnoDupPipeProj : ∀ t ∈ targets, ∀ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe →
      ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 →
        (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst :=
    fun t _ A_pipe hfp σ τ R hmem =>
      splitPendingMulti_noDupPipeProj_of_projWF hwf.projWF hbor hupd₁ hupd₂ hfp σ τ R hmem
  obtain ⟨m_v, hf_v⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hbor
  let absUpdateFn : RegionAbs → RegionAbs := fun B =>
    if B.absId == absId then A_outer'
    else match targets.find? (fun t => t.pipeId == B.absId) with
      | some t =>
        let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
        { B with
          vals := B.vals ++ pipe_vals,
          projs := t.pre_p ++ t.suf_p ++ pipe_projs,
          noPureShr := B.noPureShr || !noShrPipeSymB t.R_reg v_gb }
      | none => B
  iintro Hframe Hwp
  irevert Hframe; dsimp only [OwnStateNestedBaseFrameAt]
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateNested.iff_open.mp $$ Hst with ⟨%edges, Hst_open⟩
  irevert Hst_open; dsimp only [OwnStateNestedOpen]
  iintro ⟨%⟨⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res, hshr_env,
      hshr_abs, hq, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩,
     Henv, Habs, Hpool, Hsb⟩
  have hedges_wf : HandoffEdgesWF Ω edges := handoffEdgesRetiredWF_none_iff.mp hedges
  have hΩ_fin_abs_eq : Ω_fin.abs = Ω.abs.map absUpdateFn := by
    dsimp only [Ω_fin, updateAbsListMulti]; rw [hΩ₂_eq, hΩ₁_eq]
    dsimp only [State.updateAbsVals, State.set]; rw [List.map_map]
    apply List.map_congr_left; intro B hB
    dsimp only [Function.comp_def, absUpdateFn]
    by_cases h1 : B.absId = absId
    · have hfind_none : targets.find? (fun t => t.pipeId == absId) = none := by
        rw [List.find?_eq_none]; intro t ht he
        obtain ⟨_, _, _, _, _, hne, _, _⟩ := hpipes_Ω t ht
        exact hne (beq_iff_eq.mp he)
      have hB_eq := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
      rw [hB_eq]; simp [hA_outer_id, hfind_none, A_outer']
    · have hb1 : (B.absId == absId) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]; rfl
  have hA_outer'_mem : A_outer' ∈ Ω_fin.abs := by
    rw [hΩ_fin_abs_eq]
    exact List.mem_map.mpr ⟨A_outer, hA_outer_mem, by simp [absUpdateFn, hA_outer_id]⟩
  have hAbs_cases : ∀ B' ∈ Ω_fin.abs, ∃ B₀ ∈ Ω.abs, B'.absId = B₀.absId ∧ B' = absUpdateFn B₀ := by
    intro B' hB'; rw [hΩ_fin_abs_eq] at hB'
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB'
    refine ⟨B₀, hB₀, ?_, rfl⟩
    dsimp only [absUpdateFn]; split
    · rename_i he; rw [hA_outer_id, (beq_iff_eq.mp he).symm]
    · split <;> rfl
  have hchild_outer_waits : ∀ c ∈ A_outer.waitsOn, Ω.edgeChildTysOf c A_outer.absId = ctx.edgeChildTys c A_outer.absId := by
    intro c hc
    obtain ⟨C, hC_mem, hC_id⟩ := hwf.waitsOnWF.targets_exist A_outer hA_outer_mem c hc
    have hfind_c : Ω.findAbs? c = some C := findAbs?_mem_nodup' habs_nodup hC_mem hC_id
    dsimp only [State.edgeChildTysOf]; rw [hfind_c]
    exact ((hdag C hC_mem).2.2.1 A_outer.absId).symm.trans (congrArg (fun p => ctx.edgeChildTys p A_outer.absId) hC_id)
  have hchild_outer_eq : A_outer.allInSlotData Ω.edgeChildTysOf = A_outer.allInSlotData ctx.edgeChildTys ∧
      A_outer'.allInSlotData Ω.edgeChildTysOf = A_outer'.allInSlotData ctx.edgeChildTys := by
    have hfm : ∀ {α β : Type} {l : List α} {f g : α → List β}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
      intro α β l f g h; induction l with | nil => rfl | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]
    have hco : A_outer.childOutSlotData Ω.edgeChildTysOf = A_outer.childOutSlotData ctx.edgeChildTys := by
      dsimp only [RegionAbs.childOutSlotData]; exact hfm fun c hc => by rw [hchild_outer_waits c hc]
    exact ⟨by dsimp only [RegionAbs.allInSlotData]; rw [hco],
           by dsimp only [RegionAbs.allInSlotData]; exact congrArg _ hco⟩
  have hnd_in_outer : (A_outer.allInSlotData ctx.edgeChildTys).Nodup :=
    allInSlotData_nodup ctx.edgeChildTys (hwf.projWF.inSlotNodup A_outer hA_outer_mem)
      (hwf.pendingProjSlotWF.inSlotNodup A_outer hA_outer_mem) (hwf.waitsOnWF.nodup A_outer hA_outer_mem)
  have hnd_in_outer' : (A_outer'.allInSlotData ctx.edgeChildTys).Nodup :=
    allInSlotData_nodup ctx.edgeChildTys (hbase_fin_ρ.projWF.inSlotNodup A_outer' hA_outer'_mem)
      (hbase_fin_ρ.pendingProjSlotWF.inSlotNodup A_outer' hA_outer'_mem) (hbase_fin_ρ.waitsOnWF.nodup A_outer' hA_outer'_mem)
  have hno_ℓ' : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ A_outer'.allInSlotData ctx.edgeChildTys := by
    intro hm_ℓ
    dsimp only [RegionAbs.allInSlotData] at hm_ℓ
    rcases List.mem_append.mp hm_ℓ with hm1 | hm2
    · rcases List.mem_append.mp hm1 with hm_in | hm_pl
      · dsimp only [RegionAbs.inSlotData] at hm_in
        rcases List.mem_append.mp hm_in with hm_l | hm_p
        · rw [loansMutData_eq_map'' A_outer'] at hm_l
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm_l
          have hp1 : p.1 = ℓ := SlotKey.loan.inj (Prod.mk.inj hpe).1
          have hle_rl : 1 ≤ nestedCountLoanMut ℓ v_rl := by
            have h1 := val_lookup_cnt_le'' (cnt := nestedCountLoanMut ℓ)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_l
            simpa [nestedCountLoanMut] using h1
          have hle_gb_rb : nestedCountLoanMut ℓ v_gb ≤ nestedCountLoanMut ℓ v_rb := by
            have h1 := val_lookup_cnt_le'' (cnt := nestedCountLoanMut ℓ)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
            simpa [nestedCountLoanMut] using h1
          have hle_outer_gb : nestedCountLoanMut ℓ v_outer ≤ nestedCountLoanMut ℓ v_gb :=
            (splitPendingByTyDag_counts hsplitOK).2.1 ℓ
          have hadd := valHole_additive_gen'' (cnt := nestedCountLoanMut ℓ)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) hvl_l hvu_l
          have hamo_l := atMostOneOf_congr' (nestedCountLoanMut_eq' ℓ) (atMostOneLoanMut_iff.mp (hwf.wf.uniqueLoanMut ℓ))
          have hsum_wf := hamo_l.2.2.1
          have hdisj_l := hamo_l.2.2.2
          have hle_abs : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum ≤ absSumCnt (nestedCountLoanMut ℓ) Ω.abs :=
            absSumCnt_mem_le'' hA_outer_mem
          have hsplit_sum : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum =
              ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl +
              ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
            conv => lhs; rw [list_split_getElem' hidx]
            simp [List.map_append, List.sum_append, Nat.add_assoc]
          have hset_sum : (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum =
              ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl' +
              ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
            dsimp only [A_outer']; rw [list_set_split_getElem' hidx]; simp [List.map_append, List.sum_append, Nat.add_assoc]
          have hrb0 : nestedCountLoanMut ℓ v_rb = 0 := by
            by_cases hrb : nestedCountLoanMut ℓ v_rb = 0
            · exact hrb
            · exfalso; exact hdisj_l ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
          have houter0 : nestedCountLoanMut ℓ v_outer = 0 := by omega
          have hcnt0 : (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum = 0 := by
            have h0 : nestedCountLoanMut ℓ (.loanMut ℓ τ_in) = 1 := by simp [nestedCountLoanMut]
            rw [h0, houter0] at hadd; have h1 : nestedCountLoanMut ℓ v_rl' = 0 := by omega
            rw [hset_sum, h1]; omega
          obtain ⟨p', hp', hpe'⟩ := List.mem_map.mp hp
          have hp'1 : p'.1 = ℓ := (Prod.mk.inj hpe').1.trans hp1
          obtain ⟨u, hu, hup⟩ := List.mem_flatMap.mp hp'
          have hu_pos : 1 ≤ nestedCountLoanMut ℓ u := by
            clear hcnt0 hle_rl hle_gb_rb hle_outer_gb hadd hamo_l hsum_wf hdisj_l hle_abs hsplit_sum hset_sum hrb0 houter0 hu
            induction u with
            | loanMut ℓ' _ =>
              simp only [activeLoanMutTys, List.mem_singleton] at hup
              subst hup; dsimp only at hp'1; simp [nestedCountLoanMut, hp'1]
            | pair a b iha ihb =>
              simp only [activeLoanMutTys, List.mem_append] at hup
              simp only [nestedCountLoanMut]
              rcases hup with ha | hb
              · have := iha ha; omega
              · have := ihb hb; omega
            | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
              simp only [activeLoanMutTys] at hup; exact ih hup
            | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
            | sym _ _ | symB _ _ | ignored _ => simp [activeLoanMutTys] at hup
          have hu_le : nestedCountLoanMut ℓ u ≤ (A_outer'.vals.map (nestedCountLoanMut ℓ)).sum := by
            clear hup hcnt0
            have hgo : ∀ xs : List Val, u ∈ xs → nestedCountLoanMut ℓ u ≤ (xs.map (nestedCountLoanMut ℓ)).sum := by
              intro xs hmem; induction xs with
              | nil => cases hmem
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hmem with rfl | htl
                · omega
                · have := ih htl; omega
            exact hgo A_outer'.vals hu
          omega
        · obtain ⟨q, _, hqe⟩ := List.mem_filterMap.mp hm_p
          cases q <;> simp [AbsProj.projLoansSlotData?] at hqe
      · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey hm_pl; cases hEq
    · obtain ⟨_, _, hEq⟩ := mem_childOutSlotData_slotKey hm2; cases hEq
  have hamo_lm_all : ∀ ℓ', AtMostOneOf (nestedCountLoanMut ℓ') Ω := fun ℓ' =>
    atMostOneOf_congr' (nestedCountLoanMut_eq' ℓ') (atMostOneLoanMut_iff.mp (hwf.wf.uniqueLoanMut ℓ'))
  have hamo_bm_all : ∀ ℓ', AtMostOneOf (Val.countBorrowMut ℓ') Ω := fun ℓ' =>
    atMostOneBorrowMut_iff.mp (hwf.wf.uniqueBorrowMut ℓ')
  have hamo_sym_all : ∀ σ, AtMostOneOf (nestedCountSym σ) Ω := fun σ =>
    atMostOneOf_congr' (nestedCountSym_eq' σ) (atMostOneSym_iff.mp (hwf.wf.uniqueSym σ))
  have hno_ℓ_gb : v_gb.countLoanMut ℓ = 0 := by
    have hamo_ℓ := hamo_lm_all ℓ
    have hle_rl : 1 ≤ nestedCountLoanMut ℓ v_rl := by
      have h1 := val_lookup_cnt_le'' (cnt := nestedCountLoanMut ℓ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_l
      simpa [nestedCountLoanMut] using h1
    have hle_abs : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum ≤ absSumCnt (nestedCountLoanMut ℓ) Ω.abs :=
      absSumCnt_mem_le'' hA_outer_mem
    have hsplit_sum : (A_outer.vals.map (nestedCountLoanMut ℓ)).sum =
        ((A_outer.vals.take idx).map (nestedCountLoanMut ℓ)).sum + nestedCountLoanMut ℓ v_rl +
        ((A_outer.vals.drop (idx + 1)).map (nestedCountLoanMut ℓ)).sum := by
      conv => lhs; rw [list_split_getElem' hidx]
      simp [List.map_append, List.sum_append, Nat.add_assoc]
    have hrb0 : nestedCountLoanMut ℓ v_rb = 0 := by
      by_cases hrb : nestedCountLoanMut ℓ v_rb = 0
      · exact hrb
      · exfalso; exact hamo_ℓ.2.2.2 ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
    have hle_gb_rb : nestedCountLoanMut ℓ v_gb ≤ nestedCountLoanMut ℓ v_rb := by
      have h1 := val_lookup_cnt_le'' (cnt := nestedCountLoanMut ℓ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
      simpa [nestedCountLoanMut] using h1
    have hle_c := countLoanMut_le_nestedCountLoanMut' ℓ v_gb
    omega
  have huniq_l_gb : ∀ ℓ_r, v_gb.countLoanMut ℓ_r ≤ 1 := fun ℓ_r =>
    Nat.le_trans (countLoanMut_le_nestedCountLoanMut' ℓ_r v_gb) (Nat.le_trans (by
      have := val_lookup_cnt_le'' (cnt := nestedCountLoanMut ℓ_r)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
      simpa [nestedCountLoanMut] using this) ((hamo_lm_all ℓ_r).1 id_b v_rb hget_b))
  have huniq_b_gb : ∀ ℓ_b, v_gb.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b =>
    Nat.le_trans (by
      have := val_lookup_cnt_le'' (cnt := Val.countBorrowMut ℓ_b)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by dsimp only [Val.countBorrowMut]; omega) (fun _ _ => rfl) hvl_b
      simp only [Val.countBorrowMut] at this; omega) ((hamo_bm_all ℓ_b).1 id_b v_rb hget_b)
  have huniq_s_gb : ∀ σ, nestedCountSym σ v_gb ≤ 1 := fun σ =>
    Nat.le_trans (by
      have := val_lookup_cnt_le'' (cnt := nestedCountSym σ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
      simp only [nestedCountSym] at this; exact this) ((hamo_sym_all σ).1 id_b v_rb hget_b)
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest⟩
  icases OwnIdEntry.symB_shrSpineOK $$ Hid_b with ⟨%hok_rb, Hid_b⟩
  icases OwnIdEntry.open_raw $$ Hid_b with ⟨%v_b_llbc, %hv_rb, %loc_b?, ⟨%hloc_b, _, %hρ_b, %hno_b⟩, Hpt_b, Hvf_b, _⟩
  cases loc_b? with
  | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b rfl) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  | some loc_b =>
    ihave Hpt_b₀ : (loc_b ↦llbc[γt] v_b_llbc) $$ [Hpt_b]
    · dsimp only [optPointsToLoc]; iexact Hpt_b
    have hρ_rb : ρ.vars.lookup? (identKey id_b) = some hv_rb := by
      refine hρ_b ?_
      cases hv_eq : v_rb <;> simp [Val.isBot]
      rcases Hole.ValHole.cases_head (holeToValHole h_borrow) with he | ⟨δ, _, he⟩ <;> rw [hv_eq, he] at hvl_b
      · cases hvl_b
      · rw [Val.lookup_prepend] at hvl_b; cases δ <;> cases hvl_b
    icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
      ⟨%u_b_llbc, %dv_v, %f_bor, %f_ctx_b, %fl_bor, %fl_ctx_b, ⟨%hll_b, %hhv_b, %hf_b, %hfl_b⟩, Hvf_bor, Hclose_vf_b⟩
    ihave Hvf_bor_u : (∃ v_tpl, ⌜u_b_llbc = .borrowMut (L ℓ) v_tpl⌝ ∗
        OwnValLoanFrac γt L S ρ.vars f_bor fl_bor v_gb v_tpl dv_v S_sym) $$ [Hvf_bor]
    · dsimp only [OwnValLoanFrac]; iexact Hvf_bor
    icases Hvf_bor_u with ⟨%v_tpl, %hu_b_eq, Hvf_v⟩; subst hu_b_eq
    icases holeToITreeState_borrowMut_keep' hr_b hbor hf_v hρ_rb hhv_b $$ Hvf_v with ⟨%hfv_ret, Hvf_v⟩
    have hsb_perm₁ : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb).Perm (stateValSymBs Ω) := by
      have h1 := stateValSymBs_update_env_diff'' hnotInAbs hbor hupd₁
      rw [hΩ₁_eq] at h1; simpa [valAllSymBs] using h1
    have hsb_perm_fin : (stateValSymBs Ω_fin).Perm (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer) := by
      have hvals_perm : (A_outer'.vals.flatMap valAllSymBs).Perm (valAllSymBs v_outer ++ A_outer.vals.flatMap valAllSymBs) := by
        have h1 := list_split_getElem' hidx
        have h2 := list_set_split_getElem' hidx (y := v_rl')
        dsimp only [A_outer']; rw [h2]; conv => rhs; rw [h1]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hperm_v := valAllSymBs_update_loanMut' hvl_l hvu_l
        have h1' := (hperm_v.append_left ((A_outer.vals.take idx).flatMap valAllSymBs)).append_right
          ((A_outer.vals.drop (idx + 1)).flatMap valAllSymBs)
        refine h1'.trans (List.perm_iff_count.mpr fun σ => by
          dsimp only [v_outer, R_all]; simp only [List.count_append]; omega)
      have hΩ₂_perm : (stateValSymBs Ω₂).Perm (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer) := by
        rw [hΩ₂_eq, hΩ₁_eq]
        dsimp only [stateValSymBs, State.updateAbsVals, State.set]
        rw [List.append_assoc]; refine List.Perm.append_left _ ?_
        have hflat_eq : ∀ xs : List RegionAbs, (xs.map RegionAbs.absId).Nodup → A_outer ∈ xs →
            ((xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B).flatMap
              (fun B => B.vals.flatMap valAllSymBs)).Perm
            (xs.flatMap (fun B => B.vals.flatMap valAllSymBs) ++ valAllSymBs v_outer) := by
          intro xs hnd hm; induction xs with
          | nil => cases hm
          | cons X xs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hm with rfl | hxm
            · simp only [hA_outer_id, beq_self_eq_true, ↓reduceIte, List.map_cons, List.flatMap_cons]
              have hrest_eq : (xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B) = xs := by
                refine (List.map_congr_left fun B hB => ?_).trans (List.map_id _)
                have hne : B.absId ≠ absId := fun he => hnd.1 (by rw [hA_outer_id, ← he]; exact List.mem_map_of_mem hB)
                simp [beq_false_of_ne hne]
              rw [hrest_eq]
              exact (hvals_perm.append_right _).trans (List.perm_iff_count.mpr fun σ => by simp only [List.count_append]; omega)
            · have hne : X.absId ≠ absId := fun he => hnd.1 (by rw [he, ← hA_outer_id]; exact List.mem_map_of_mem hxm)
              simp only [List.map_cons, List.flatMap_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              simpa [List.append_assoc] using (ih hnd.2 hxm).append_left _
        exact hflat_eq Ω.abs habs_nodup hA_outer_mem
      have hΩfin_eq : stateValSymBs Ω_fin = stateValSymBs Ω₂ := by
        have hfm_congr : ∀ {α β : Type} (l : List α) (f g : α → List β), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
          intro α β l f g h; induction l with | nil => rfl | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]
        dsimp only [Ω_fin, updateAbsListMulti, stateValSymBs]; congr 1; rw [List.flatMap_map]
        refine hfm_congr _ _ _ fun B _ => ?_
        cases hf : targets.find? (fun t => t.pipeId == B.absId) with
        | none => rfl
        | some t =>
          have ht := List.mem_of_find?_eq_some hf
          have hsubR : ∀ ρ ∈ t.R_reg, ρ ∈ R_all := fun ρ hρ => List.mem_flatMap.mpr ⟨t, ht, hρ⟩
          have hpipeV_sb : ((splitPendingByTyDag t.R_reg v_gb τ_in).2.1.flatMap valAllSymBs) = [] := by
            rw [List.flatMap_eq_nil_iff]; intro w hw
            obtain ⟨_, _, _, hsb_nil, _⟩ :=
              (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 w hw
            exact hsb_nil
          simp [List.flatMap_append, hpipeV_sb]
      rw [hΩfin_eq]; exact hΩ₂_perm
    have hsb_nd_fin : (stateValSymBs Ω_fin).Nodup := by
      have hnd_split : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb).Nodup :=
        hsb_perm₁.nodup_iff.mpr hsb_nd
      have hsub : (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_outer).Sublist
          (stateValSymBs (Ω.set id_b v_rb₁) ++ valAllSymBs v_gb) :=
        (List.Sublist.refl _).append (valAllSymBs_splitPendingDag_sublist hsplitOK)
      exact hsb_perm_fin.nodup_iff.mpr (hsub.nodup hnd_split)
    have hsb_dom_fin : ∀ σ ∈ stateValSymBs Ω_fin, (S_sym σ).isSome = Bool.true := fun σ hm =>
      hsb_dom σ (hsb_perm₁.subset ((List.Sublist.refl _ |>.append (valAllSymBs_splitPendingDag_sublist hsplitOK)).subset (hsb_perm_fin.subset hm)))
    have hshr_prem : ∀ ℓ_s, v_gb.containsBorrowShrRes ℓ_s = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v_gb.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
          S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars w_shr u_pl hv_s S_sym := by
      intro ℓ_s hc
      have hc_rb : v_rb.containsBorrowShrRes ℓ_s = Bool.true :=
        val_containsBorrowShrRes_of_lookup_multi hvl_b (by simpa [Val.containsBorrowShrRes] using hc)
      have hcl_shr : Ω.containsLoanShr ℓ_s := hwf.envBorrowsHaveLoan id_b v_rb ℓ_s hget_b hc_rb
      obtain ⟨w_shr, hfind_w⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ_s) hcl_shr
      obtain ⟨u_pl, hv_s, hS_l, hno_pl, hmatch_w⟩ := hval ℓ_s w_shr hfind_w
      obtain ⟨τ_ref, hz_loan, hz_bor⟩ := hwf.wf.sharedLoansTyped ℓ_s
      have hfind_spec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ_s)).mp hfind_w
      have hfs_lookup : ∀ {z w : Val}, z.findSharedLoan? ℓ_s = some w →
          ∃ vh, z.lookup vh = some (.loanShr ℓ_s w) := by
        intro z; induction z with
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
        | sym _ _ | symB _ _ | ignored _ => intro w h; cases h
        | left a _ ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .left vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | right a _ ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .right vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | borrowMut _ a ih =>
          intro w h; obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .borrowMut vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | pair a b iha ihb =>
          intro w h; simp only [Val.findSharedLoan?] at h
          cases ha : a.findSharedLoan? ℓ_s with
          | some wa =>
            rw [ha] at h; cases h
            obtain ⟨vh, hlk⟩ := iha ha
            exact ⟨Hole.ValHole.prepend .fst vh, by rw [Val.lookup_prepend]; exact hlk⟩
          | none =>
            rw [ha] at h
            obtain ⟨vh, hlk⟩ := ihb h
            exact ⟨Hole.ValHole.prepend .snd vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | loanShr ℓ' a ih =>
          intro w h; dsimp only [Val.findSharedLoan?] at h
          by_cases he : ℓ' = ℓ_s
          · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨.here, rfl⟩
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨vh, hlk⟩ := ih h
            exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; exact hlk⟩
      have habs_append : ∀ (h : Hole) (vh : ValHole), (h.append vh).absId? = h.absId? := by
        intro h vh; induction vh with
        | here => rfl
        | step vh' _ ih => exact ih
      have hloan_hole : ∃ h_s, h_s.UniqueAbsIn Ω ∧ Ω.lookup h_s = some (.loanShr ℓ_s w_shr) := by
        rcases hfind_spec with ⟨id_s, z_s, hid_s, hz_s⟩ | ⟨B, hB, z_s, hz_mem, hz_s⟩
        · obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
          refine ⟨(Hole.ofRoot (.id id_s)).append vh_s, ?_, ?_⟩
          · simp [Hole.UniqueAbsIn, habs_append, Hole.ofRoot, Hole.absId?]
          · rw [State.lookup_append (by simpa [Hole.ofRoot, State.lookup] using hid_s)]; exact hlk_s
        · obtain ⟨idx_B, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hz_mem
          obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
          have hfindB : Ω.findAbs? B.absId = some B := findAbs?_mem_nodup' habs_nodup hB rfl
          refine ⟨(Hole.abs B.absId idx_B).append vh_s, ?_, ?_⟩
          · have huniq_B := (by simpa [State.AllUniqueAbs] using habs_nodup : Ω.AllUniqueAbs).uniqueAbsAt B.absId
            simpa [Hole.UniqueAbsIn, habs_append, Hole.absId?] using huniq_B
          · rw [State.lookup_append]; · exact hlk_s
            · simp [State.lookup, hfindB, hidx_lt]
      obtain ⟨h_s, huniq_s, hlk_s⟩ := hloan_hole
      have heq_w : EqUpToRegions w_shr.ty τ_ref :=
        eqUpToRegions_of_isZeroOf_badLoanShrTy hz_loan huniq_s hlk_s
      have hclean := lookup_badLoanShrClean_zero hwf.loanShrClean hlk_s huniq_s
      simp only [Val.badLoanShrClean] at hclean
      have hcan_w : w_shr.canTakeImmBor = Bool.true :=
        Val.badInShared_eq_zero_iff_canTakeImmBor.mp (Nat.eq_zero_of_add_eq_zero_right hclean)
      have hbad_zero : v_gb.badBorrowShrResTy ℓ_s τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ_s τ_ref)
            hbor (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
            (by simpa [Val.badBorrowShrResTy] using Nat.one_le_iff_ne_zero.mpr hnz) hz_bor
      exact ⟨w_shr, τ_ref, u_pl, hv_s, hcan_w, heq_w, hbad_zero, hS_l, hno_pl, hmatch_w⟩
    icases (symRawShrBagOf_perm hsb_perm₁.symm).mp $$ Hsb with Hsb_mid
    icases (symRawShrBagOf_append (stateValSymBs (Ω.set id_b v_rb₁)) (valAllSymBs v_gb)).mp $$ Hsb_mid with ⟨Hsb1, Hsb_gb⟩
    icases (ownValLoanFrac_splitPending_match_dag hsplitOK hshr_prem) $$ Hvf_v Hsb_gb with
      ⟨%shr_full, %bs, ⟨%hf_bor_eq, %hfl_bor_emp, %hm_gb⟩, Hsb_out, Hshr_ℓ⟩
    ihave Hsb' : symRawShrBagOf γt S_sym (stateValSymBs Ω_fin) $$ [Hsb1 Hsb_out]
    · iapply (symRawShrBagOf_perm hsb_perm_fin).mpr
      iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb1 Hsb_out
    have hfl_b_ctx : loanFracsEnv id_b = FracMap.empty.add fl_ctx_b := by rw [hfl_b, hfl_bor_emp]
    ihave Hbot := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars)
      (.refMut 0 v_gb.ty) dv_v
    icases Hclose_vf_b $$ %(.bot (.refMut 0 v_gb.ty)) %(.bot (toLLBCTy (.refMut 0 v_gb.ty))) %dv_v
        %FracMap.empty %FracMap.empty %v_rb₁ %hvu_b Hbot with
      ⟨%v_b_llbc', %hv_rb', ⟨%hvu_b_llbc, %hvu_b_hv⟩, Hvf_b'⟩
    have hhv_rb'_eq : hv_rb' = hv_rb := by
      rw [dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhv_b] at hvu_b_hv; cases hvu_b_hv; rfl
    subst hv_rb'
    have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
      rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hns_bor
    have hsz_bot : (toLLBCTy (.refMut 0 v_gb.ty)).sizeof = 1 := by rw [sizeof_toLLBCTy]; rfl
    ihave Hmove : LLBC.Iris.LUpd γt M iprop((loc_b ↦llbc[γt] v_b_llbc') ∗ ((L ℓ) ↦mut[γt] v_tpl)) $$ [Hpt_b₀]
    · iapply (LLBC.Iris.reorg_detachMutBorrow hll_b hvu_b_llbc hsz_bot hns_b) $$ Hpt_b₀
    imod Hmove with ⟨Hpt_b', Hmut_ℓ⟩
    -- Extract `getBack` for all abstractions before focusing `A_outer` and rest:
    ihave ⟨%hall_backs, Habs⟩ :
        (⌜∀ A ∈ Ω.abs, (ρ.getBack A.absId).isSome = Bool.true⌝ ∗
          OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs
            (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)) $$ [Habs]
    · have hgo : ∀ xs : List RegionAbs,
          ([∗list] A ∈ xs, OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ⊢
          ⌜∀ A ∈ xs, (ρ.getBack A.absId).isSome = Bool.true⌝ ∗
          ([∗list] A ∈ xs, OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) := by
        intro xs; induction xs with
        | nil =>
          dsimp only [bigSepL]; iintro H
          isplitl []; · ipureintro; intro _ h; cases h
          · iexact H
        | cons X xs ih =>
          iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨HX, Hxs⟩
          icases ownAbsEntryNested_getBack_some' $$ HX with ⟨%hX, HX⟩
          icases ih $$ Hxs with ⟨%hxs, Hxs⟩
          isplitl []
          · ipureintro; intro A hA; rcases List.mem_cons.mp hA with rfl | htl; exact hX; exact hxs A htl
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe HX Hxs
      dsimp only [OwnAbsListNested] at *; iapply hgo; iexact Habs
    have hback_outer_some : (ρ.getBack absId).isSome = Bool.true := hA_outer_id ▸ hall_backs A_outer hA_outer_mem
    obtain ⟨backOuter, hback_outer⟩ := Option.isSome_iff_exists.mp hback_outer_some
    have hfold_hyp : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ (ρ.getBack t.pipeId).isSome = Bool.true := by
      intro t ht
      obtain ⟨A_pipe, _, hfp₂, hAp_mem, hAp_id, _, _, _⟩ := hpipes_Ω t ht
      exact ⟨A_pipe, hfp₂, hAp_id ▸ hall_backs A_pipe hAp_mem⟩
    obtain ⟨ρ_pipes, hpipes_fold, hvars_pipes, hother_pipes, hhit_pipes⟩ :=
      foldlM_pipeBacks_eq (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) htargets_nd hfold_hyp
    let backOuter' : BackClosure Eff := fun remVals =>
      let remTable := (A_outer'.allInSlotData Ω.edgeChildTysOf).zip remVals
      let dv_loan := outerMergeLoansVal remTable v_outer dv_v
      let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
      backOuter ((A_outer.allInSlotData Ω.edgeChildTysOf).map (lookupSlotDataVal fullTable) ++
        remVals.drop (A_outer'.allInSlotData Ω.edgeChildTysOf).length)
    let ρ' := ρ_pipes.setBack absId backOuter'
    have hwp_eq : LeanDev.ITree.Iris.wpMWithFail M Φ_fail
          (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k ρ) Φ =
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      exact wpWithFail_applyReorgSplitPendingMultiITree LeanDev.ITree.Iris.HasMagicSpecs.mspecs M Φ_fail
        k ρ hf_v hfv_ret ⟨idx, hroot⟩ hbor hfind_outer hupd₁ hupd₂ hfind_outer' hback_outer hpipes_fold Φ
    have hvars_ρ : ∀ x, ρ'.vars.lookup? x = ρ.vars.lookup? x := fun _ => by
      dsimp only [ρ', SemEnv.setBack]; rw [hvars_pipes]
    let loanKeys := outerNestedLoanIdsDag R_all v_gb τ_in
    let borKeys := nestedBorrowMutIds v_gb τ_in
    have hnd_keys : loanKeys.Nodup := outerNestedLoanIdsDag_nodup huniq_l_gb
    ihave Halloc : LLBC.Iris.LUpd (GF := GF) γt M (iprop(∃ γOf : Loan → GName,
        [∗list] ℓ₁ ∈ loanKeys, Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val))) $$ []
    · iapply (LLBC.Iris.LUpd_bupd (P := iprop(emp)) (by
        iintro Hth _
        imod (allocSplitLoanGhostMapsMulti hnd_keys) with ⟨%γOf, Hauths⟩
        imodintro
        isplitl [Hth]; · iexact Hth
        · iexists γOf; iexact Hauths))
      ipureintro; trivial
    imod Halloc with ⟨%γOf, Hauths⟩
    let ctx' := splitLoanMultiCtx ctx loanKeys borKeys γOf
    have hno_l_all : ∀ B ∈ Ω.abs, ∀ p ∈ regionAbsLoanMutTys B, isNestedMutSlot p.2 = Bool.true → p.1 ∉ loanKeys := by
      intro B hB p hp _ hmem_k
      have hc_gb : 1 ≤ v_gb.countLoanMut p.1 := outerNestedLoanIdsDag_mem_count_pos hmem_k
      have hc_rb : 1 ≤ nestedCountLoanMut p.1 v_rb := by
        have h1 := val_lookup_cnt_le'' (cnt := nestedCountLoanMut p.1)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
        have h2 := countLoanMut_le_nestedCountLoanMut' p.1 v_gb
        simp only [nestedCountLoanMut] at h1; omega
      have hzero_abs : absSumCnt (nestedCountLoanMut p.1) Ω.abs = 0 := by
        by_cases h0 : absSumCnt (nestedCountLoanMut p.1) Ω.abs = 0
        · exact h0
        · exfalso; exact (hamo_lm_all p.1).2.2.2 ⟨⟨id_b, v_rb, hget_b, hc_rb⟩, by omega⟩
      have hle_B : (B.vals.map (nestedCountLoanMut p.1)).sum ≤ absSumCnt (nestedCountLoanMut p.1) Ω.abs :=
        absSumCnt_mem_le'' hB
      have hB_pos : 1 ≤ (B.vals.map (nestedCountLoanMut p.1)).sum := by
        obtain ⟨u, hu, hup⟩ := List.mem_flatMap.mp hp
        have hu_pos : 1 ≤ nestedCountLoanMut p.1 u := by
          clear hzero_abs hle_B hc_gb hc_rb hmem_k hu
          revert hup; induction u with
          | loanMut _ _ => intro hup; simp only [activeLoanMutTys, List.mem_singleton] at hup; subst hup; simp [nestedCountLoanMut]
          | pair _ _ iha ihb =>
            intro hup; simp only [activeLoanMutTys, List.mem_append] at hup; simp only [nestedCountLoanMut]
            rcases hup with ha | hb
            · exact Nat.le_trans (iha ha) (Nat.le_add_right _ _)
            · exact Nat.le_trans (ihb hb) (Nat.le_add_left _ _)
          | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
            intro hup; simp only [activeLoanMutTys] at hup; exact ih hup
          | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
          | sym _ _ | symB _ _ | ignored _ => intro hup; simp [activeLoanMutTys] at hup
        have hle_u : nestedCountLoanMut p.1 u ≤ (B.vals.map (nestedCountLoanMut p.1)).sum := by
          clear hzero_abs hle_B hup hu_pos; generalize B.vals = vs at hu ⊢
          induction vs with
          | nil => cases hu
          | cons _ _ ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hu with rfl | htl
            · exact Nat.le_add_right _ _
            · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
        omega
      omega
    have hno_b_all : ∀ B ∈ Ω.abs, ∀ p ∈ regionAbsBorrowMutTys B, isNestedMutSlot p.2 = Bool.true → p.1 ∉ borKeys := by
      intro B hB p hp _ hmem_k
      have hc_gb : 1 ≤ v_gb.countBorrowMut p.1 := nestedBorrowMutIds_mem_count_pos hmem_k
      have hc_rb : 1 ≤ v_rb.countBorrowMut p.1 := by
        have h1 := val_lookup_cnt_le'' (cnt := Val.countBorrowMut p.1)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => by dsimp only [Val.countBorrowMut]; omega) (fun _ _ => rfl) hvl_b
        simp only [Val.countBorrowMut] at h1; omega
      have hzero_abs : absSumCnt (Val.countBorrowMut p.1) Ω.abs = 0 := by
        by_cases h0 : absSumCnt (Val.countBorrowMut p.1) Ω.abs = 0
        · exact h0
        · exfalso; exact (hamo_bm_all p.1).2.2.2 ⟨⟨id_b, v_rb, hget_b, hc_rb⟩, by omega⟩
      have hle_B : (B.vals.map (Val.countBorrowMut p.1)).sum ≤ absSumCnt (Val.countBorrowMut p.1) Ω.abs :=
        absSumCnt_mem_le'' hB
      have hB_pos : 1 ≤ (B.vals.map (Val.countBorrowMut p.1)).sum := by
        obtain ⟨u, hu, hup⟩ := List.mem_flatMap.mp hp
        have hu_pos : 1 ≤ u.countBorrowMut p.1 := by
          clear hzero_abs hle_B hc_gb hc_rb hmem_k hu
          revert hup; induction u with
          | borrowMut _ w _ =>
            intro hup; simp only [activeBorrowMutTys, List.mem_singleton] at hup
            subst hup; simp [Val.countBorrowMut]
          | pair _ _ iha ihb =>
            intro hup; simp only [activeBorrowMutTys, List.mem_append] at hup; simp only [Val.countBorrowMut]
            rcases hup with ha | hb
            · exact Nat.le_trans (iha ha) (Nat.le_add_right _ _)
            · exact Nat.le_trans (ihb hb) (Nat.le_add_left _ _)
          | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
            intro hup; simp only [activeBorrowMutTys] at hup; exact ih hup
          | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
          | sym _ _ | symB _ _ | ignored _ => intro hup; simp [activeBorrowMutTys] at hup
        have hle_u : u.countBorrowMut p.1 ≤ (B.vals.map (Val.countBorrowMut p.1)).sum := by
          clear hzero_abs hle_B hup hu_pos; generalize B.vals = vs at hu ⊢
          induction vs with
          | nil => cases hu
          | cons _ _ ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hu with rfl | htl
            · exact Nat.le_add_right _ _
            · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
        omega
      omega
    have hprojs_Ω₂ : ∀ B ∈ Ω.abs, ∃ B₂ ∈ Ω₂.abs, B₂.absId = B.absId ∧ B₂.projs = B.projs := by
      intro B hB; rw [hΩ₂_eq, hΩ₁_eq]; dsimp only [State.updateAbsVals, State.set]
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩ <;> split <;> rfl
    have hno_pl_all : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPendingProjLoans = Bool.true →
        ∀ k ∈ borKeys, p.containsLoan k = Bool.false := by
      intro B hB p hp hpl k hk
      obtain ⟨B₂, hB₂, _, hpr₂⟩ := hprojs_Ω₂ B hB
      by_cases hcl : p.containsLoan k = Bool.true
      · exfalso; exact hnoPendNestedBor k hk B₂ hB₂ p (hpr₂ ▸ hp) ⟨hpl, hcl⟩
      · exact Bool.eq_false_iff.mpr hcl
    have hno_pb_all : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPendingProjBorrows = Bool.true →
        ∀ k ∈ loanKeys, p.containsLoan k = Bool.false := by
      intro B hB p hp hpb k hk
      obtain ⟨t, ht, τ_k, hmem_t⟩ := outerNestedLoanIdsDag_mem_pipeProjs_exists hk
      obtain ⟨B₂, hB₂, hid₂, hpr₂⟩ := hprojs_Ω₂ B hB
      have hk_ne_ℓ : k ≠ ℓ := fun he => by
        subst he; have hc := outerNestedLoanIdsDag_mem_count_pos hk; omega
      by_cases hcl : p.containsLoan k = Bool.true
      · exfalso
        cases hf : targets.find? (fun t' => t'.pipeId == B₂.absId) with
        | none =>
          have hnop := hnoOtherPend B₂ hB₂ p
          rw [hf] at hnop
          exact hnop (hpr₂ ▸ hp) ⟨hpb, .inr ⟨t, ht, k, τ_k, t.R_reg, hmem_t, hcl⟩⟩
        | some t₀ =>
          have ht₀ := List.mem_of_find?_eq_some hf
          have heq_id : t₀.pipeId = B.absId :=
            hid₂ ▸ beq_iff_eq.mp (@List.find?_some _ (fun t' => t'.pipeId == B₂.absId) t₀ targets hf)
          obtain ⟨A_p₀, _, _, hAp₀_mem, hAp₀_id, _, hAp₀_projs, _⟩ := hpipes_Ω t₀ ht₀
          have hB_eq := abs_eq_of_nodup habs_nodup hB hAp₀_mem (heq_id.symm.trans hAp₀_id.symm)
          have hp_mem : p ∈ t₀.pre_p ++ [.pendingProjBorrows ℓ τ_in t₀.R_reg] ++ t₀.suf_p := by
            rw [← hAp₀_projs, ← hB_eq]; exact hp
          rw [List.append_assoc] at hp_mem
          simp only [List.mem_append, List.mem_singleton] at hp_mem
          rcases hp_mem with hpre | (rfl | hsuf)
          · have hnop := hnoOtherPend B₂ hB₂ p; rw [hf] at hnop
            exact hnop (List.mem_append_left _ hpre) ⟨hpb, .inr ⟨t, ht, k, τ_k, t.R_reg, hmem_t, hcl⟩⟩
          · simp [AbsProj.containsLoan, hk_ne_ℓ] at hcl
          · have hnop := hnoOtherPend B₂ hB₂ p; rw [hf] at hnop
            exact hnop (List.mem_append_right _ hsuf) ⟨hpb, .inr ⟨t, ht, k, τ_k, t.R_reg, hmem_t, hcl⟩⟩
      · exact Bool.eq_false_iff.mpr hcl
    -- Transfer `OwnAbsListNested` from `ctx` to `ctx'`:
    ihave Habs_tr : OwnAbsListNested γt M L S S_sym ρ ctx' fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
    · iapply (OwnAbsListNested.splitLoanMultiCtx_transfer hno_l_all hno_b_all hno_pl_all hno_pb_all) $$ Habs
    -- Focus `A_outer` once from `Ω.abs`:
    icases OwnAbsListNested.focus_abs_n habs_nodup hA_outer_mem $$ Habs_tr with ⟨HA_outer, Habs_rest⟩
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatchDag R_all L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanValsDag R_all v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx'.resLoan ℓ v_full shr_full dv_loan)
    let newEdges : List (HandoffEdge GF) := targets.map fun t => ⟨absId, t.pipeId, P, iprop(emp)⟩
    let edges' := edges ++ newEdges
    let fracsEnv' : Ident → FracMap := fun id' => if id' == id_b then f_ctx_b else fracsEnv id'
    let fracsOut' : AbsId → FracMap := fun aid =>
      match targets.find? (fun t => t.pipeId == aid) with
      | some t => FracMap.add (fracsOut aid) (borLeavesFrac t.R_reg bs)
      | none => fracsOut aid
    have hback_outer' : ∃ oldB, ρ.getBack A_outer.absId = some oldB ∧
        ρ'.getBack A_outer.absId = some (fun remVals =>
          let remTable := (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals
          let dv_loan := outerMergeLoansVal remTable v_outer dv_v
          let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
          oldB ((A_outer.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal fullTable) ++
            remVals.drop (A_outer'.allInSlotData ctx.edgeChildTys).length)) := by
      refine ⟨backOuter, hA_outer_id ▸ hback_outer, ?_⟩
      rw [hA_outer_id]; simp [ρ', SemEnv.getBack_setBack, backOuter', hchild_outer_eq.1, hchild_outer_eq.2]
    have hnest_ok_outer : nestedAbsValNoNestedRef v_rl = Bool.true := by
      rw [absValNoNestedRef_eq_nested']; exact hwf.absNoNestedRef A_outer hA_outer_mem v_rl (List.mem_of_getElem? hidx)
    ihave HA_outer' := splitPendingOuterMulti htargets_ne hsplitOK hborTy hm_gb hidx hvl_l hvu_l
      hnest_ok_outer hnd_in_outer hnd_in_outer' hno_ℓ' hctxWF (fun _ h => h) hback_outer' $$ HA_outer Hmut_ℓ Hshr_ℓ Hauths
    ihave HA_outer'' : OwnAbsEntryNested γt M L S S_sym ρ' ctx' (fracsReq A_outer.absId) (fracsOut' A_outer.absId)
        A_outer' (edgesExtraOuts edges' A_outer.absId) (edgesExtraIns edges' A_outer.absId)
        (edgesExtraShrOuts edges' A_outer.absId) (edgesExtraShrIns edges' A_outer.absId) $$ [HA_outer']
    · have hfind_none : targets.find? (fun t => t.pipeId == A_outer.absId) = none := by
        rw [List.find?_eq_none]; intro t ht he
        obtain ⟨_, _, _, _, _, hne, _, _⟩ := hpipes_Ω t ht; exact hne (hA_outer_id ▸ beq_iff_eq.mp he)
      have hfo_outer : fracsOut' A_outer.absId = fracsOut A_outer.absId := by
        dsimp only [fracsOut']; rw [hfind_none]
      have heo : edgesExtraOuts edges' A_outer.absId = edgesExtraOuts edges A_outer.absId ++ targets.map (fun t => (t.pipeId, P)) := by
        simpa [edges', newEdges, hA_outer_id] using edgesExtraOuts_append_targets edges absId targets P A_outer.absId
      have hei : edgesExtraIns edges' A_outer.absId = edgesExtraIns edges A_outer.absId := by
        simpa [edges', newEdges, hfind_none] using edgesExtraIns_append_targets edges absId targets P htargets_nd A_outer.absId
      have heso : edgesExtraShrOuts edges' A_outer.absId = edgesExtraShrOuts edges A_outer.absId ++ targets.map (fun t => (t.pipeId, (iprop(emp) : IProp GF))) := by
        simpa [edges', newEdges, hA_outer_id] using edgesExtraShrOuts_append_targets edges absId targets P A_outer.absId
      have hesi : edgesExtraShrIns edges' A_outer.absId = edgesExtraShrIns edges A_outer.absId := by
        simpa [edges', newEdges, hfind_none] using edgesExtraShrIns_append_targets edges absId targets P htargets_nd A_outer.absId
      rw [hfo_outer, heo, hei, heso, hesi]; iexact HA_outer'
    -- Update all remaining abstractions `(Ω.abs.filter fun B => B.absId != A_outer.absId)` in one `bigSepL` pass:
    let rest := Ω.abs.filter fun B => B.absId != A_outer.absId
    ihave Habs_rest' : OwnAbsListNested γt M L S S_sym ρ' ctx' fracsReq fracsOut' (rest.map absUpdateFn)
        (edgesExtraOuts edges') (edgesExtraIns edges')
        (edgesExtraShrOuts edges') (edgesExtraShrIns edges') $$ [Habs_rest]
    · dsimp only [OwnAbsListNested]
      rw [BI.BigSepL.bigSepL_map]
      iapply (BI.BigSepL.bigSepL_mono (l := rest) fun {_ B} hlk => ?_) $$ Habs_rest
      have hB_filt := List.mem_filter.mp (List.mem_of_getElem? hlk)
      have hB_mem : B ∈ Ω.abs := hB_filt.1
      have hB_ne_abs : B.absId ≠ absId := hA_outer_id ▸ bne_iff_ne.mp hB_filt.2
      have hb_abs : (B.absId == absId) = false := beq_false_of_ne hB_ne_abs
      have heo_B : edgesExtraOuts edges' B.absId = edgesExtraOuts edges B.absId := by
        simpa [edges', newEdges, hB_ne_abs] using
          edgesExtraOuts_append_targets edges absId targets P B.absId
      have heso_B : edgesExtraShrOuts edges' B.absId = edgesExtraShrOuts edges B.absId := by
        simpa [edges', newEdges, hB_ne_abs] using
          edgesExtraShrOuts_append_targets edges absId targets P B.absId
      cases hf : targets.find? (fun t => t.pipeId == B.absId) with
      | none =>
        have hnot_t : ∀ t ∈ targets, t.pipeId ≠ B.absId := fun t ht he => by
          have := List.find?_eq_none.mp hf t ht; simp [he] at this
        have hB'_eq : absUpdateFn B = B := by dsimp only [absUpdateFn]; simp [hb_abs, hf]
        have hfo_B : fracsOut' B.absId = fracsOut B.absId := by dsimp only [fracsOut']; rw [hf]
        have hback_B : ρ'.getBack B.absId = ρ.getBack B.absId := by
          simp [ρ', SemEnv.getBack_setBack, hB_ne_abs, hother_pipes B.absId hnot_t]
        have hei_B : edgesExtraIns edges' B.absId = edgesExtraIns edges B.absId := by
          simpa [edges', newEdges, hf] using edgesExtraIns_append_targets edges absId targets P htargets_nd B.absId
        have hesi_B : edgesExtraShrIns edges' B.absId = edgesExtraShrIns edges B.absId := by
          simpa [edges', newEdges, hf] using edgesExtraShrIns_append_targets edges absId targets P htargets_nd B.absId
        rw [hB'_eq, hfo_B, heo_B, hei_B, heso_B, hesi_B]
        exact OwnAbsEntryNested.congr_env (ρ' := ρ') hback_B
      | some t =>
        have ht := List.mem_of_find?_eq_some hf
        have htid : t.pipeId = B.absId := beq_iff_eq.mp (List.find?_some (p := fun (t : SplitPendingTarget) => t.pipeId == B.absId) hf)
        obtain ⟨A_pipe, hfp₀, hfp₂, hAp_mem, hAp_id, hne_t, hpending, hwaits_t⟩ := hpipes_Ω t ht
        have hB_eq_pipe : B = A_pipe := abs_eq_of_nodup habs_nodup hB_mem hAp_mem (htid.symm.trans hAp_id.symm)
        subst B
        let pipe_vals := (splitPendingByTyDag t.R_reg v_gb τ_in).2.1
        let pipe_projs := (splitPendingByTyDag t.R_reg v_gb τ_in).2.2
        let A_pipe' : RegionAbs := {
          A_pipe with
          vals := A_pipe.vals ++ pipe_vals,
          projs := t.pre_p ++ t.suf_p ++ pipe_projs,
          noPureShr := A_pipe.noPureShr || !noShrPipeSymB t.R_reg v_gb }
        have hB'_eq : absUpdateFn A_pipe = A_pipe' := by
          dsimp only [absUpdateFn]; simp [hb_abs, hf, A_pipe', pipe_vals, pipe_projs]
        have hA_pipe'_id : A_pipe'.absId = A_pipe.absId := rfl
        have hA_pipe'_mem : A_pipe' ∈ Ω_fin.abs := by
          rw [hΩ_fin_abs_eq]; exact List.mem_map.mpr ⟨A_pipe, hAp_mem, hB'_eq⟩
        have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
        have hnd_in_pipe : (A_pipe.allInSlotData ctx.edgeChildTys).Nodup :=
          allInSlotData_nodup ctx.edgeChildTys (hwf.projWF.inSlotNodup A_pipe hAp_mem)
            (hwf.pendingProjSlotWF.inSlotNodup A_pipe hAp_mem) (hwf.waitsOnWF.nodup A_pipe hAp_mem)
        have hnd_out_pipe : A_pipe.allOutSlotData.Nodup :=
          allOutSlotData_nodup (hwf.projWF.outSlotNodup A_pipe hAp_mem) (hwf.pendingProjSlotWF.outSlotNodup A_pipe hAp_mem)
        have hnd_out_pipe' : A_pipe'.allOutSlotData.Nodup :=
          allOutSlotData_nodup (hbase_fin_ρ.projWF.outSlotNodup A_pipe' hA_pipe'_mem)
            (hbase_fin_ρ.pendingProjSlotWF.outSlotNodup A_pipe' hA_pipe'_mem)
        have huniq_b_disj : ∀ ℓ_b, (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum + v_gb.countBorrowMut ℓ_b ≤ 1 := by
          intro ℓ_b
          have hamo_b := hamo_bm_all ℓ_b
          have hrb_le := hamo_b.1 id_b v_rb hget_b
          have hle_gb : v_gb.countBorrowMut ℓ_b ≤ v_rb.countBorrowMut ℓ_b := by
            have := val_lookup_cnt_le'' (cnt := Val.countBorrowMut ℓ_b)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => by dsimp only [Val.countBorrowMut]; omega) (fun _ _ => rfl) hvl_b
            simp only [Val.countBorrowMut] at this; omega
          have hle_abs : (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum ≤ absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs :=
            absSumCnt_mem_le'' hAp_mem
          have hsum := hamo_b.2.2.1; have hdisj_b := hamo_b.2.2.2
          by_cases h0 : v_gb.countBorrowMut ℓ_b = 0
          · omega
          · have h0abs : absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs = 0 := by
              by_cases h0a : absSumCnt (Val.countBorrowMut ℓ_b) Ω.abs = 0
              · exact h0a
              · exfalso; exact hdisj_b ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
            omega
        have hnoOtherPend_pipe : ∀ p ∈ t.pre_p ++ t.suf_p,
            ¬ (p.isPendingProjBorrows = Bool.true ∧
               ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ pipe_projs ∧
                 p.containsLoan ℓ' = Bool.true) := by
          intro p hp ⟨hpb, ℓ', τ', R', hmem_p, hcl⟩
          have hAp_mem₂ : A_pipe ∈ Ω₂.abs := List.mem_of_find?_eq_some hfp₂
          have hnop := hnoOtherPend A_pipe hAp_mem₂ p
          rw [hf] at hnop
          exact hnop hp ⟨hpb, .inr ⟨t, ht, ℓ', τ', R', hmem_p, hcl⟩⟩
        have hback_pipe_some : (ρ.getBack A_pipe.absId).isSome = Bool.true := hall_backs A_pipe hAp_mem
        obtain ⟨backPipe, hback_pipe⟩ := Option.isSome_iff_exists.mp hback_pipe_some
        have hback_pipe' : ∃ oldBack, ρ.getBack A_pipe.absId = some oldBack ∧
            ρ'.getBack A_pipe.absId = some (fun pipeInVals =>
              LeanDev.ITree.ITree.bind (oldBack pipeInVals) fun pipeOutVals =>
                let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                let dv_pending := match giveBackDataTyDag? t.R_reg τ_in with
                  | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
                  | none => .lit .unit
                let extraOut := pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
                .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                  pipeOutVals.drop A_pipe.allOutSlotData.length)) := by
          refine ⟨backPipe, hback_pipe, ?_⟩
          rw [hAp_id] at hback_pipe ⊢
          have hhit' := hhit_pipes t ht A_pipe backPipe hfp₂ hback_pipe
          simp only [ρ', SemEnv.getBack_setBack, hne_t, ↓reduceIte, hhit']
          rfl
        have hei_B : edgesExtraIns edges' A_pipe.absId = edgesExtraIns edges A_pipe.absId ++ [(absId, P)] := by
          simpa [edges', newEdges, hf] using edgesExtraIns_append_targets edges absId targets P htargets_nd A_pipe.absId
        have hesi_B : edgesExtraShrIns edges' A_pipe.absId = edgesExtraShrIns edges A_pipe.absId ++ [(absId, (iprop(emp) : IProp GF))] := by
          simpa [edges', newEdges, hf] using edgesExtraShrIns_append_targets edges absId targets P htargets_nd A_pipe.absId
        have hfo_pipe : fracsOut' A_pipe.absId = FracMap.add (fracsOut A_pipe.absId) (borLeavesFrac t.R_reg bs) := by
          dsimp only [fracsOut']; rw [hf]
        rw [hB'_eq, hA_pipe'_id, hfo_pipe, heo_B, hei_B, heso_B, hesi_B]
        exact BI.wand_entails (splitPendingPipeMulti (γOf := γOf) hsubR hpending hsplitOK
          (htargetNoOverlap t ht) hm_gb hctxWF (fun _ h => h) (fun _ h => h)
          (hnoDupPipeProj t ht A_pipe hfp₂) hnoOtherPend_pipe huniq_b_gb huniq_s_gb huniq_l_gb
          hno_ℓ_gb huniq_b_disj hnd_in_pipe hnd_out_pipe hnd_out_pipe' hwaits_t hback_pipe')
    have hnodup_fin : (Ω_fin.abs.map RegionAbs.absId).Nodup := hbase_fin_ρ.wf.allUniqueAbs
    have hfilt_fin : Ω_fin.abs.filter (fun B => B.absId != A_outer'.absId) = rest.map absUpdateFn := by
      rw [hΩ_fin_abs_eq, List.filter_map]
      dsimp only [rest]
      refine congrArg (List.map absUpdateFn) (List.filter_congr fun B _ => ?_)
      dsimp only [Function.comp_def, absUpdateFn, A_outer']
      by_cases h1 : B.absId = absId
      · simp [h1, hA_outer_id]
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases targets.find? (fun t => t.pipeId == B.absId) <;> simp [hA_outer_id]
    ihave Habs' : OwnAbsListNested γt M L S S_sym ρ' ctx' fracsReq fracsOut' Ω_fin.abs
        (edgesExtraOuts edges') (edgesExtraIns edges')
        (edgesExtraShrOuts edges') (edgesExtraShrIns edges') $$ [HA_outer'' Habs_rest']
    · iapply (OwnAbsListNested.focus_abs_n hnodup_fin hA_outer'_mem).2
      rw [hfilt_fin, hA_outer_id]
      iframe HA_outer'' Habs_rest'
    have hvars_ρ' : ρ'.vars = ρ.vars := hvars_pipes
    ihave Hvf_b'' : OwnValLoanFrac γt L S ρ'.vars (fracsEnv' id_b) (loanFracsEnv id_b)
        v_rb₁ v_b_llbc' hv_rb S_sym $$ [Hvf_b']
    · have hfe_b : fracsEnv' id_b = FracMap.empty.add f_ctx_b := by
        dsimp only [fracsEnv']; simp [FracMap.empty_add]
      rw [hvars_ρ', hfe_b, hfl_b_ctx]; iexact Hvf_b'
    have hρ_rb' : ρ'.vars.lookup? (identKey id_b) = some hv_rb := by rw [hvars_ρ]; exact hρ_rb
    ihave Hid_b' : OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv id_b v_rb₁ $$ [Hpt_b' Hvf_b'']
    · iapply (ownIdEntry_mk_some_loc'' hloc_b (fun _ => hρ_rb')) $$ Hpt_b' Hvf_b''
    have hrest_mono : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv k w) ⊢
        ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) := by
      refine BI.BigSepM.bigSepM_mono (M := StateF) fun {k w} hget => ?_
      have hne_k : k ≠ id_b := fun he => by
        subst he
        rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := StateF) (m := Ω.env) rfl] at hget
        cases hget
      have hfk : fracsEnv' k = fracsEnv k := by dsimp only [fracsEnv']; simp [beq_false_of_ne hne_k]
      rw [hvars_ρ']
      cases k with
      | var x => dsimp only [OwnIdEntry, OwnVarEntry]; rw [hfk]
      | unnamed u => dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hfk]
    ihave Hrest' : ([∗map] k ↦ w ∈ Iris.Std.delete Ω.env id_b,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hrest]
    · iapply hrest_mono; iexact Hrest
    have hΩ_fin_env_eq : Ω_fin.env = (Ω.set id_b v_rb₁).env := by
      dsimp only [Ω_fin, updateAbsListMulti]; rw [hΩ₂_eq, hΩ₁_eq]; rfl
    ihave Henv' : ([∗map] k ↦ w ∈ Ω_fin.env,
        OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv' loanFracsEnv k w) $$ [Hid_b' Hrest']
    · rw [hΩ_fin_env_eq]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2; iframe Hid_b' Hrest'
    -- Pure `OwnStateNested` invariants for `Ω_fin`:
    obtain ⟨_, hno_ls_outer, hno_br_outer, _, _⟩ := splitPendingByTyDag_outer_props hsplitOK
    have hno_ls_gb' : ∀ ℓ', v_gb.containsLoanShr ℓ' = Bool.false := SplitPendingArgOKDag.no_loanShr hsplitOK
    have hls_b_eq : ∀ ℓ', v_rb₁.containsLoanShr ℓ' = v_rb.containsLoanShr ℓ' :=
      val_containsLoanShr_update_self_eq'' hvl_b hvu_b (fun ℓ' => by simp [Val.containsLoanShr, hno_ls_gb' ℓ'])
        (fun _ => by simp [Val.containsLoanShr])
    have hls_rl_eq : ∀ ℓ', v_rl'.containsLoanShr ℓ' = v_rl.containsLoanShr ℓ' :=
      val_containsLoanShr_update_self_eq'' hvl_l hvu_l (fun _ => by simp [Val.containsLoanShr]) hno_ls_outer
    have hbr_rl_eq : ∀ ℓ', v_rl'.containsBorrowShrRes ℓ' = v_rl.containsBorrowShrRes ℓ' :=
      val_containsBorrowShrRes_update_self_eq' hvl_l hvu_l (fun _ => by simp [Val.containsBorrowShrRes]) hno_br_outer
    have hls_absUpdate : ∀ B₀ ∈ Ω.abs, ∀ ℓ', (absUpdateFn B₀).containsLoanShr ℓ' = B₀.containsLoanShr ℓ' := by
      intro B₀ hB₀ ℓ'
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem (h1.trans hA_outer_id.symm)
        rw [hBA, hA_outer_id]; simp only [beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoanShr, A_outer']
        rw [list_set_split_getElem' hidx]; conv => rhs; rw [list_split_getElem' hidx]
        simp [List.any_append, hls_rl_eq ℓ']
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
        | none => rfl
        | some t =>
          have ht := List.mem_of_find?_eq_some hf
          have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
          have hpa : (splitPendingByTyDag t.R_reg v_gb τ_in).2.1.any (fun v => v.containsLoanShr ℓ') = Bool.false := by
            rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h; obtain ⟨w, hw, hc⟩ := h
            obtain ⟨_, hls, _, _, _⟩ :=
              (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 w hw
            have hls' := congrFun hls ℓ'; rw [hls'] at hc; cases hc
          simp [RegionAbs.containsLoanShr, List.any_append, hpa]
    have hbr_absUpdate_fwd : ∀ B₀ ∈ Ω.abs, ∀ ℓ',
        B₀.containsBorrowShrRes ℓ' = Bool.true → (absUpdateFn B₀).containsBorrowShrRes ℓ' = Bool.true := by
      intro B₀ hB₀ ℓ' hcb
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem (h1.trans hA_outer_id.symm)
        rw [hBA] at hcb; rw [hBA, hA_outer_id]; simp only [beq_self_eq_true, ↓reduceIte, RegionAbs.containsBorrowShrRes, A_outer']
        rw [list_set_split_getElem' hidx]
        dsimp only [RegionAbs.containsBorrowShrRes] at hcb; rw [list_split_getElem' hidx] at hcb
        simpa [List.any_append, hbr_rl_eq ℓ'] using hcb
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
        | none => exact hcb
        | some t =>
          dsimp only [RegionAbs.containsBorrowShrRes] at hcb ⊢
          rw [List.any_append, hcb, Bool.true_or]
    have hcls_iff : ∀ ℓ', Ω_fin.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := fun ℓ' => by
      constructor
      · rintro (⟨id', u', hg', hcs⟩ | ⟨B', hB', hcs⟩)
        · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'; rw [hls_b_eq] at hcs; exact .inl ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcs⟩
        · obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B' hB'
          rw [hls_absUpdate B₀ hB₀] at hcs; exact .inr ⟨B₀, hB₀, hcs⟩
      · rintro (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
        · by_cases hid : id' = id_b
          · subst hid; rw [hget_b] at hg; cases hg
            exact .inl ⟨id', v_rb₁, by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact State.set_self ..,
              (hls_b_eq ℓ').symm ▸ hcs⟩
          · exact .inl ⟨id', u', by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact (State.set_ne _ _ hid).trans hg, hcs⟩
        · refine .inr ⟨absUpdateFn B, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hB, ?_⟩
          rw [hls_absUpdate B hB]; exact hcs
    have hbr_fwd : ∀ ℓ', Ω.containsBorrowShrRes ℓ' → Ω_fin.containsBorrowShrRes ℓ' := by
      rintro ℓ' (⟨id', u', hg, hcb⟩ | ⟨B, hB, hcb⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          by_cases hgb : v_gb.containsBorrowShrRes ℓ' = Bool.true
          · obtain ⟨t, ht, htop_any⟩ := splitPendingByTyDag_containsBorrowShrRes_exists hsplitOK hgb
            obtain ⟨w, hw, htop⟩ := List.any_eq_true.mp htop_any
            have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
            have hcw : w.containsBorrowShrRes ℓ' = Bool.true := by
              rcases ((splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 w hw).1 with
                ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩
              · simp [Val.containsTopBorrowShrRes] at htop
              · simp only [Val.containsTopBorrowShrRes, Val.containsBorrowShrRes, beq_iff_eq] at htop ⊢
                exact htop.symm
            obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, hne_t, _, _⟩ := hpipes_Ω t ht
            have hf_find : targets.find? (fun t' => t'.pipeId == A_pipe.absId) = some t := by
              rw [hAp_id]
              have hgo : ∀ xs : List SplitPendingTarget, (xs.map SplitPendingTarget.pipeId).Nodup → t ∈ xs →
                  xs.find? (fun t' => t'.pipeId == t.pipeId) = some t := by
                intro xs hnd hm; induction xs with
                | nil => cases hm
                | cons x xs ih =>
                  rw [List.map_cons, List.nodup_cons] at hnd; rw [List.find?_cons]
                  rcases List.mem_cons.mp hm with rfl | htl; · simp
                  · have hne : x.pipeId ≠ t.pipeId := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
                    simp [beq_false_of_ne hne, ih hnd.2 htl]
              exact hgo targets htargets_nd ht
            refine .inr ⟨absUpdateFn A_pipe, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hAp_mem, ?_⟩
            dsimp only [RegionAbs.containsBorrowShrRes, absUpdateFn]
            rw [List.any_eq_true]
            refine ⟨w, ?_, hcw⟩
            simp [beq_false_of_ne (hAp_id ▸ hne_t), hf_find, hw]
          · exact .inl ⟨id', v_rb₁, by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact State.set_self ..,
              containsBorrowShrRes_of_val_lookup_update_false_multi hvl_b hvu_b
                (by simp [Val.containsBorrowShrRes, Bool.eq_false_iff.mpr hgb]) hcb⟩
        · exact .inl ⟨id', u', by dsimp only [State.get?]; rw [hΩ_fin_env_eq]; exact (State.set_ne _ _ hid).trans hg, hcb⟩
      · exact .inr ⟨absUpdateFn B, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hB, hbr_absUpdate_fwd B hB ℓ' hcb⟩
    have hfold_env' : foldEnvFrac Ω_fin.env fracsEnv' =
        FracMap.add f_ctx_b (foldEnvFrac (Iris.Std.delete Ω.env id_b) fracsEnv) := by
      rw [hΩ_fin_env_eq]; dsimp only [State.set]
      exact foldEnvFrac_set_of_some (w := v_rb₁) fracsEnv f_ctx_b hget_b
    have hfold_l_env : foldEnvFrac Ω_fin.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
      have hfeq : (fun id' => if (id' == id_b) = Bool.true then loanFracsEnv id_b else loanFracsEnv id') = loanFracsEnv :=
        funext fun id' => by by_cases h : id' = id_b <;> simp [h]
      have hstep := foldEnvFrac_set_of_some (w := v_rb₁) loanFracsEnv (loanFracsEnv id_b) hget_b
      rw [hfeq] at hstep; rw [hΩ_fin_env_eq]; dsimp only [State.set]; rw [hstep, ← foldEnvFrac_delete loanFracsEnv hget_b]
    have hfold_abs_id : Ω_fin.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
      rw [hΩ_fin_abs_eq, List.map_map]; apply List.map_congr_left; intro B _
      dsimp only [Function.comp_def, absUpdateFn]
      by_cases h1 : B.absId = absId
      · simp [h1, hA_outer_id, A_outer']
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    have hsub_t_abs : ∀ t ∈ targets, t.pipeId ∈ Ω.abs.map RegionAbs.absId := fun t ht => by
      obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, _, _⟩ := hpipes_Ω t ht
      exact hAp_id ▸ List.mem_map_of_mem hAp_mem
    have hfold_abs' : foldAbsFrac Ω_fin.abs fracsOut' =
        FracMap.add (foldAbsFrac Ω.abs fracsOut) f_bor := by
      rw [foldAbsFrac_congr_absId hfold_abs_id (fun _ _ => rfl)]
      rw [foldAbsFrac_add_targets habs_nodup htargets_nd hsub_t_abs,
          borLeavesFrac_targets_foldr htargets_disj bs, ← hf_bor_eq]
    have hfold_total : FracMap.add (foldEnvFrac Ω_fin.env fracsEnv') (foldAbsFrac Ω_fin.abs fracsOut') =
        FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut) := by
      rw [hfold_env', hfold_abs', foldEnvFrac_delete fracsEnv hget_b, hf_b]
      rw [FracMap.add_comm (foldAbsFrac Ω.abs fracsOut) f_bor,
          ← FracMap.add_assoc (FracMap.add f_ctx_b _) f_bor _,
          FracMap.add_comm (FracMap.add f_ctx_b _) f_bor,
          ← FracMap.add_assoc f_bor f_ctx_b _]
    have hfind_shr : ∀ ℓ', Ω_fin.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := fun ℓ' => by
      have hall₁ : (Ω.set id_b v_rb₁).AllUniqueAbs := by
        unfold State.AllUniqueAbs; rw [← hΩ₁_eq, State.abs_map_absId_update hupd₁]; exact habs_nodup
      have hu₁ : (Ω.set id_b v_rb₁).UniqueLoanShr := fun ℓ'' => by
        rw [← hΩ₁_eq]
        exact (hwf.uniqueLoanShr ℓ'').of_hole_update_le (valHoleAdditive_countLoanShr ℓ'') hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (Nat.zero_le _)
      have hz₁ : (Ω.set id_b v_rb₁).LoanShrClean := by
        rw [← hΩ₁_eq]
        exact isZeroOf_badLoanShrClean_of_update_le hwf.loanShrClean hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (Or.inl hns_bor) (Nat.zero_le _)
      have hf₁ : (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := by
        rw [← hΩ₁_eq]
        exact update_preserves_findSharedLoanVal?_of_find_eq habs_nodup hwf.uniqueLoanShr hns_bor hbor hupd₁ (Nat.zero_le _)
          (by dsimp only [Val.findSharedLoan?]
              exact (Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_gb' ℓ'))).symm)
      have hns_loan := insideSharedValue_false_of_lookup_badInShared_pos (hΩ₁_eq ▸ hz₁) hlook₁ (huniqLoan.of_update hupd₁) (by simp [Val.badInShared])
      have hf₂ : Ω₂.findSharedLoanVal? ℓ' = (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ' := by
        rw [← hΩ₁_eq]
        exact update_preserves_findSharedLoanVal?_of_find_eq (hΩ₁_eq ▸ hall₁) (hΩ₁_eq ▸ hu₁) hns_loan hlook₁ hupd₂
          (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_outer ℓ')]; exact Nat.zero_le _)
          (by rw [Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_ls_outer ℓ')),
              Val.findSharedLoan?_eq_none_iff.mpr rfl])
      have hf₃ : Ω_fin.findSharedLoanVal? ℓ' = Ω₂.findSharedLoanVal? ℓ' := by
        dsimp only [Ω_fin, updateAbsListMulti, State.findSharedLoanVal?]
        have hgo : ∀ xs : List RegionAbs,
            (xs.map fun A => (match targets.find? (fun t => t.pipeId == A.absId) with
              | some t =>
                { A with vals := A.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1,
                         projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2,
                         noPureShr := A.noPureShr || !noShrPipeSymB t.R_reg v_gb }
              | none => A)).findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) =
            xs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ')) := by
          intro xs; induction xs with
          | nil => rfl
          | cons B Bs ih =>
            rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ih]; congr 1
            cases hf : targets.find? (fun t => t.pipeId == B.absId) with
            | none => rfl
            | some t =>
              have ht := List.mem_of_find?_eq_some hf
              have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
              have hnone : ((splitPendingByTyDag t.R_reg v_gb τ_in).2.1.findSome? (Val.findSharedLoan? ℓ')) = none := by
                rw [List.findSome?_eq_none_iff]; intro w hw
                obtain ⟨_, hls, _, _, _⟩ :=
                  (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 w hw
                exact Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false (congrFun hls ℓ'))
              simp [List.findSome?_append, hnone]
        exact congrArg (fun z => _ <|> z) (hgo _)
      exact hf₃.trans (hf₂.trans hf₁)
    have hproj_dom' : ∀ B ∈ Ω_fin.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro B hB p hp hnp
      obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B hB
      dsimp only [absUpdateFn] at hp; by_cases h1 : B₀.absId = absId
      · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hp; exact hproj_dom A_outer hA_outer_mem p hp hnp
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hp
        cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
        | none => simp only [hf] at hp; exact hproj_dom B₀ hB₀ p hp hnp
        | some t =>
          have ht := List.mem_of_find?_eq_some hf
          have htid : t.pipeId = B₀.absId := beq_iff_eq.mp (List.find?_some (p := fun (t : SplitPendingTarget) => t.pipeId == B₀.absId) hf)
          obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, hpending, _⟩ := hpipes_Ω t ht
          have hB_eq := abs_eq_of_nodup habs_nodup hB₀ hAp_mem (htid.symm.trans hAp_id.symm)
          simp only [hf, List.mem_append] at hp
          rcases hp with (hp | hp) | hp
          · exact hproj_dom A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hnp
          · exact hproj_dom A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hnp
          · have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
            rcases (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).2 p hp with
              ⟨σ, τ_s, rfl, _, _, _⟩ | ⟨_, _, rfl, _⟩
            · have hσ_gb : valHasSymBTy σ τ_s v_gb := valHasSymBTy_of_mem_pipeProjs_dag hsplitOK hp
              have hσ_rb : valHasSymBTy σ τ_s v_rb := valHasSymBTy_of_lookup hvl_b (by simpa [valHasSymBTy] using hσ_gb)
              exact hok_rb σ τ_s hσ_rb
            · cases hnp
    have hL_ext' : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
        Ω_fin.containsLoan ℓ' ∧ ¬ Ω_fin.containsLoanShr ℓ' ∧ ¬ Ω_fin.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl := by
      intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hns, hnm, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hnm (by
        rw [heq]
        have hcm_rl := containsLoanMut_of_lookup' (ℓ' := ℓ) hvl_l (by simp [Val.containsLoanMut])
        exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hcm_rl⟩⟩)
      refine ⟨?_, fun hc => hns ((hcls_iff ℓ').mp hc), fun hc => hnm ?_, hLeq⟩
      · by_cases hgb_cl : v_gb.containsLoan ℓ' = Bool.true
        · rcases containsLoan_splitPendingByTyDag_multi (targets := targets) hsplitOK hgb_cl with ho_cl | ⟨t, ht, w, hw, hw_cl⟩
          · have hrl'_cl : v_rl'.containsLoan ℓ' = Bool.true := Val.containsLoan_of_lookup (Val.lookup_of_update hvu_l) ho_cl
            refine .inr ⟨A_outer', hA_outer'_mem, ?_⟩
            dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan]
            rw [Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v_rl', by dsimp only [A_outer']; rw [list_set_split_getElem' hidx]; simp, hrl'_cl⟩
          · obtain ⟨A_pipe, _, hfp₂, hAp_mem, hAp_id, hne_t, _, _⟩ := hpipes_Ω t ht
            let A_pipe' : RegionAbs := absUpdateFn A_pipe
            have hf_find : targets.find? (fun t' => t'.pipeId == A_pipe.absId) = some t := by
              rw [hAp_id]
              have hgo : ∀ xs : List SplitPendingTarget, (xs.map SplitPendingTarget.pipeId).Nodup → t ∈ xs →
                  xs.find? (fun t' => t'.pipeId == t.pipeId) = some t := by
                intro xs hnd hm; induction xs with
                | nil => cases hm
                | cons x xs ih =>
                  rw [List.map_cons, List.nodup_cons] at hnd; rw [List.find?_cons]
                  rcases List.mem_cons.mp hm with rfl | htl; · simp
                  · have hne : x.pipeId ≠ t.pipeId := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
                    simp [beq_false_of_ne hne, ih hnd.2 htl]
              exact hgo targets htargets_nd ht
            have hAp'_mem : A_pipe' ∈ Ω_fin.abs := by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hAp_mem
            refine .inr ⟨A_pipe', hAp'_mem, ?_⟩
            dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, A_pipe', absUpdateFn]
            rw [Bool.or_eq_true, List.any_eq_true]
            refine .inl ⟨w, ?_, hw_cl⟩
            simp [beq_false_of_ne (hAp_id ▸ hne_t), hf_find, hw]
        · have hgb_cl_f : v_gb.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hgb_cl
          have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₁).containsLoan ℓ' := by
            rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
            · by_cases hid : id' = id_b
              · subst hid; rw [hget_b] at hg; cases hg
                exact .inl ⟨id', v_rb₁, State.set_self ..,
                  containsLoan_of_val_lookup_update_false hvl_b hvu_b (by simp [Val.containsLoan, hne_ℓ, hgb_cl_f]) hc⟩
              · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
            · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
          rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
          · exact .inl ⟨id', u', by dsimp only [State.get?] at *; rw [hΩ_fin_env_eq]; exact hg, hc⟩
          · refine .inr ⟨absUpdateFn B, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hB, ?_⟩
            dsimp only [absUpdateFn]; by_cases h1 : B.absId = absId
            · have hBA := abs_eq_of_nodup habs_nodup hB hA_outer_mem (h1.trans hA_outer_id.symm)
              rw [hBA, hA_outer_id]; simp only [beq_self_eq_true, ↓reduceIte]
              rw [hBA] at hc
              simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
                Bool.or_eq_true, List.any_eq_true] at hc ⊢
              rcases hc with ⟨z, hz, hcz⟩ | hkp
              · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
                refine .inl ?_
                by_cases hj : j = idx
                · subst hj
                  have hzr : z = v_rl := by
                    have h₁ : A_outer.vals[j]? = some z := by rw [List.getElem?_eq_getElem hj_lt, hj_eq]
                    rw [hidx] at h₁; exact (Option.some.inj h₁).symm
                  subst hzr
                  exact ⟨v_rl', List.mem_iff_getElem.mpr ⟨j, by simpa [A_outer'] using hj_lt, by simp [A_outer']⟩,
                    containsLoan_of_val_lookup_update_false hvl_l hvu_l (by simp [Val.containsLoan, hne_ℓ]) hcz⟩
                · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa [A_outer'] using hj_lt,
                    by simp [A_outer', List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩
              · exact .inr hkp
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
              cases hf : targets.find? (fun t => t.pipeId == B.absId) with
              | none => exact hc
              | some t =>
                have ht := List.mem_of_find?_eq_some hf
                have htid : t.pipeId = B.absId := beq_iff_eq.mp (List.find?_some (p := fun (t : SplitPendingTarget) => t.pipeId == B.absId) hf)
                obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, hpending, _⟩ := hpipes_Ω t ht
                have hBA := abs_eq_of_nodup habs_nodup hB hAp_mem (htid.symm.trans hAp_id.symm)
                rw [hBA] at hc ⊢
                simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
                  Bool.or_eq_true, List.any_eq_true] at hc ⊢
                rcases hc with ⟨z, hz, hcz⟩ | ⟨p, hp, hcp⟩
                · exact .inl ⟨z, List.mem_append_left _ hz, hcz⟩
                · refine .inr ⟨p, ?_, hcp⟩
                  rw [hpending, List.append_assoc] at hp
                  rcases List.mem_append.mp hp with hp | hp
                  · exact List.mem_append_left _ (List.mem_append_left _ hp)
                  · rcases List.mem_append.mp hp with hp | hp
                    · simp only [List.mem_singleton] at hp; subst hp
                      simp [AbsProj.containsLoan, hne_ℓ] at hcp
                    · exact List.mem_append_left _ (List.mem_append_right _ hp)
      · rcases hc with ⟨id', u', hg', hcm⟩ | ⟨B', hB', hcm⟩
        · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'
            rcases containsLoanMut_of_val_update'' hvu_b hcm with hrb | hbot
            · exact .inl ⟨id', v_rb, hget_b, hrb⟩
            · simp [Val.containsLoanMut] at hbot
          · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcm⟩
        · obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B' hB'
          dsimp only [absUpdateFn] at hcm; by_cases h1 : B₀.absId = absId
          · simp only [beq_iff_eq.mpr h1, ↓reduceIte, RegionAbs.containsLoanMut, A_outer'] at hcm
            rw [List.any_eq_true] at hcm; obtain ⟨z, hz, hzc⟩ := hcm
            rw [list_set_split_getElem' hidx] at hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with (hz | rfl) | hz
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem' hidx ▸ by simp [hz], hzc⟩⟩
            · rcases containsLoanMut_of_val_update'' hvu_l hzc with hrl | hout
              · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hrl⟩⟩
              · have hgb_cm : v_gb.containsLoanMut ℓ' = Bool.true := containsLoanMut_splitPendingByTyDag_fst hout
                exact .inl ⟨id_b, v_rb, hget_b, containsLoanMut_of_lookup' hvl_b (by simpa [Val.containsLoanMut] using hgb_cm)⟩
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem' hidx ▸ by simp [hz], hzc⟩⟩
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hcm
            cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
            | none => simp only [hf] at hcm; exact .inr ⟨B₀, hB₀, hcm⟩
            | some t =>
              have ht := List.mem_of_find?_eq_some hf
              have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
              simp only [hf, RegionAbs.containsLoanMut, List.any_eq_true, List.mem_append] at hcm
              obtain ⟨z, hz | hz, hzc⟩ := hcm
              · exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨z, hz, hzc⟩⟩
              · obtain ⟨_, _, hclm, _, _⟩ :=
                  (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 z hz
                rw [congrFun hclm ℓ'] at hzc; cases hzc
    have hcontains_vals_sym : ∀ σ, Ω_fin.containsValsSym σ → Ω.containsValsSym σ := by
      intro σ hc
      rcases hc with ⟨id', u', hg', hcs⟩ | ⟨B', hB', hcs⟩
      · dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
        by_cases hid : id' = id_b
        · subst hid; rw [State.set_self] at hg'; cases hg'
          rcases valContainsSym_of_update' hvu_b hcs with hrb | hbot
          · exact .inl ⟨id', v_rb, hget_b, hrb⟩
          · simp [Val.containsSym] at hbot
        · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', u', hg', hcs⟩
      · obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B' hB'
        dsimp only [absUpdateFn] at hcs; by_cases h1 : B₀.absId = absId
        · simp only [beq_iff_eq.mpr h1, ↓reduceIte, RegionAbs.containsValsSym, A_outer'] at hcs
          rw [List.any_eq_true] at hcs; obtain ⟨z, hz, hzc⟩ := hcs
          rw [list_set_split_getElem' hidx] at hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hz | rfl) | hz
          · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem' hidx ▸ by simp [hz], hzc⟩⟩
          · rcases valContainsSym_of_update' hvu_l hzc with hrl | hout
            · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨v_rl, List.mem_of_getElem? hidx, hrl⟩⟩
            · have hgb_s : v_gb.containsSym σ = Bool.true := valContainsSym_splitPendingDag_fst hout
              exact .inl ⟨id_b, v_rb, hget_b, valContainsSym_of_lookup' hvl_b (by simpa [Val.containsSym] using hgb_s)⟩
          · exact .inr ⟨A_outer, hA_outer_mem, List.any_eq_true.mpr ⟨z, list_split_getElem' hidx ▸ by simp [hz], hzc⟩⟩
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hcs
          cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
          | none => simp only [hf] at hcs; exact .inr ⟨B₀, hB₀, hcs⟩
          | some t =>
            have ht := List.mem_of_find?_eq_some hf
            have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
            simp only [hf, RegionAbs.containsValsSym, List.any_eq_true, List.mem_append] at hcs
            obtain ⟨z, hz | hz, hzc⟩ := hcs
            · exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨z, hz, hzc⟩⟩
            · rcases ((splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).1 z hz).1 with
                ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsSym] at hzc
    have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_fin := by
      intro σ sr hS_eq
      obtain ⟨⟨A_s, hAs, τ_s, R_s, hpb_s⟩, hpl_s, hnv_s, hS_σ⟩ := hExt σ sr hS_eq
      refine ⟨?_, ?_, fun hc => hnv_s (hcontains_vals_sym σ hc), hS_σ⟩
      · refine ⟨absUpdateFn A_s, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hAs, τ_s, R_s, ?_⟩
        dsimp only [absUpdateFn]; by_cases h1 : A_s.absId = absId
        · have hBA := abs_eq_of_nodup habs_nodup hAs hA_outer_mem (h1.trans hA_outer_id.symm)
          subst hBA; simp only [hA_outer_id, beq_self_eq_true, ↓reduceIte, A_outer']; exact hpb_s
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
          cases hf : targets.find? (fun t => t.pipeId == A_s.absId) with
          | none => exact hpb_s
          | some t =>
            have ht := List.mem_of_find?_eq_some hf
            have htid : t.pipeId = A_s.absId := beq_iff_eq.mp (List.find?_some (p := fun (t : SplitPendingTarget) => t.pipeId == A_s.absId) hf)
            obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, hpending, _⟩ := hpipes_Ω t ht
            have hBA := abs_eq_of_nodup habs_nodup hAs hAp_mem (htid.symm.trans hAp_id.symm)
            rw [hBA, hpending, List.append_assoc] at hpb_s
            simp only [List.mem_append, List.mem_singleton] at hpb_s
            rcases hpb_s with hpre | (hEq | hsuf)
            · simp [hpre]
            · cases hEq
            · simp [hsuf]
      · intro B hB p hp hpl
        obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B hB
        dsimp only [absUpdateFn] at hp; by_cases h1 : B₀.absId = absId
        · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hp; exact hpl_s A_outer hA_outer_mem p hp hpl
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hp
          cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
          | none => simp only [hf] at hp; exact hpl_s B₀ hB₀ p hp hpl
          | some t =>
            have ht := List.mem_of_find?_eq_some hf
            have htid : t.pipeId = B₀.absId := beq_iff_eq.mp (List.find?_some (p := fun (t : SplitPendingTarget) => t.pipeId == B₀.absId) hf)
            obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, hpending, _⟩ := hpipes_Ω t ht
            have hBA := abs_eq_of_nodup habs_nodup hB₀ hAp_mem (htid.symm.trans hAp_id.symm)
            simp only [hf, List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · exact hpl_s A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hpl
            · exact hpl_s A_pipe hAp_mem p (by rw [hpending]; simp [hp]) hpl
            · have hsubR : ∀ ρ₀ ∈ t.R_reg, ρ₀ ∈ R_all := fun ρ₀ hρ₀ => List.mem_flatMap.mpr ⟨t, ht, hρ₀⟩
              rcases (splitPendingByTyDag_sub_props hsubR hsplitOK (htargetNoOverlap t ht)).2 p hp with
                ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases hpl
    have habsUpdate_id : ∀ B₀ : RegionAbs, (absUpdateFn B₀).absId = B₀.absId := fun B₀ => by
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · simp [h1, A_outer', hA_outer_id]
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases targets.find? (fun t => t.pipeId == B₀.absId) <;> rfl
    have habsUpdate_waitsOn : ∀ B₀ ∈ Ω.abs, (absUpdateFn B₀).waitsOn = B₀.waitsOn := fun B₀ hB₀ => by
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem (h1.trans hA_outer_id.symm)
        cases hBA
        have h_if : (A_outer.absId == absId) = true := beq_iff_eq.mpr hA_outer_id
        simp only [h_if, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases targets.find? (fun t => t.pipeId == B₀.absId) <;> rfl
    have habsUpdate_edgeOutTys : ∀ B₀ ∈ Ω.abs, ∀ cid,
        (absUpdateFn B₀).edgeOutTysFor cid = B₀.edgeOutTysFor cid := fun B₀ hB₀ cid => by
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem (h1.trans hA_outer_id.symm)
        cases hBA
        have h_if : (A_outer.absId == absId) = true := beq_iff_eq.mpr hA_outer_id
        simp only [h_if, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases targets.find? (fun t => t.pipeId == B₀.absId) <;> rfl
    have habsUpdate_consumers : ∀ B₀ ∈ Ω.abs, (absUpdateFn B₀).consumers = B₀.consumers := fun B₀ hB₀ => by
      dsimp only [absUpdateFn]; by_cases h1 : B₀.absId = absId
      · have hBA := abs_eq_of_nodup habs_nodup hB₀ hA_outer_mem (h1.trans hA_outer_id.symm)
        cases hBA
        have h_if : (A_outer.absId == absId) = true := beq_iff_eq.mpr hA_outer_id
        simp only [h_if, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        cases targets.find? (fun t => t.pipeId == B₀.absId) <;> rfl
    have hedges' : HandoffEdgesWF Ω_fin edges' := by
      intro e he
      simp only [edges', newEdges, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨t, ht, rfl⟩
      · obtain ⟨⟨P₀, hP₀, hP₀_id⟩, ⟨C₀, hC₀, hC₀_id, hC₀_w⟩⟩ := hedges_wf e he
        refine ⟨⟨absUpdateFn P₀, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hP₀,
            (habsUpdate_id P₀).trans hP₀_id⟩,
          ⟨absUpdateFn C₀, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hC₀,
            (habsUpdate_id C₀).trans hC₀_id, by rw [habsUpdate_waitsOn C₀ hC₀]; exact hC₀_w⟩⟩
      · obtain ⟨A_pipe, _, _, hAp_mem, hAp_id, _, _, hwaits_t⟩ := hpipes_Ω t ht
        refine ⟨⟨A_outer', hA_outer'_mem, hA_outer_id⟩,
          ⟨absUpdateFn A_pipe, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hAp_mem,
            (habsUpdate_id A_pipe).trans hAp_id, by rw [habsUpdate_waitsOn A_pipe hAp_mem]; exact hwaits_t⟩⟩
    have hdag' : ∀ P ∈ Ω_fin.abs,
        (ctx'.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx'.consumers P.absId ↔
          ∃ C ∈ Ω_fin.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx'.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx'.consumers P.absId = P.consumers := by
      intro P hP
      obtain ⟨P₀, hP₀, hPid, rfl⟩ := hAbs_cases P hP
      obtain ⟨hnd_c, hmem_c, hed_c, hcon_c⟩ := hdag P₀ hP₀
      have hctx'_c : ctx'.consumers = ctx.consumers := rfl
      have hctx'_e : ctx'.edgeChildTys = ctx.edgeChildTys := rfl
      rw [hctx'_c, hctx'_e, hPid]
      refine ⟨hnd_c, ?_, fun cid => by rw [habsUpdate_edgeOutTys P₀ hP₀ cid]; exact hed_c cid,
        by rw [habsUpdate_consumers P₀ hP₀]; exact hcon_c⟩
      intro cid
      constructor
      · intro hcid
        obtain ⟨C₀, hC₀, rfl, hcw⟩ := (hmem_c cid).mp hcid
        exact ⟨absUpdateFn C₀, by rw [hΩ_fin_abs_eq]; exact List.mem_map_of_mem hC₀,
          habsUpdate_id C₀, by rw [habsUpdate_waitsOn C₀ hC₀]; exact hcw⟩
      · rintro ⟨C, hC, rfl, hcw⟩
        obtain ⟨C₀, hC₀, hCid, rfl⟩ := hAbs_cases C hC
        have hC_w : P₀.absId ∈ C₀.waitsOn := by rw [← habsUpdate_waitsOn C₀ hC₀]; exact hcw
        rw [hCid]
        exact (hmem_c C₀.absId).mpr ⟨C₀, hC₀, rfl, hC_w⟩
    have hbase_fin : NestedReorgBaseWF Ω_fin ρ' :=
      { hbase_fin_ρ with symWT := fun σ τ hc => by simpa [SemEnv.getVar, hvars_ρ'] using hbase_fin_ρ.symWT σ τ hc }
    rw [hwp_eq]; iapply LLBC.Iris.LUpd_intro
    iexists ρ', ctx'; isplitl []; · ipureintro; exact ⟨hbase_fin, universalNestedCtxWF_splitLoanMultiCtx hctxWF⟩
    isplitr [Hwp]
    · iexists L, S, S_sym, uMap, fracsEnv', loanFracsEnv, fracsReq, fracsOut', f_pool, ls_pool
      isplitl []; · ipureintro; exact hExt'
      iapply OwnStateNested.iff_open.mpr
      iexists edges'
      dsimp only [OwnStateNestedOpen]
      isplitl []
      · ipureintro
        refine ⟨⟨hnodup_fin, hsb_nd_fin, hsb_dom_fin, hproj_dom', hls_nodup, hpool_mem,
          fun ℓ' hc => hpool_res ℓ' ((hcls_iff ℓ').mp hc), ?_, ?_, ?_, ?_, ?_, ?_, hL_ext', hS_ext,
          hdag'⟩,
          handoffEdgesRetiredWF_none_iff.mpr hedges'⟩
        · intro ℓ' ⟨id', u', hg', hcs⟩; rw [hfold_total, hfold_l_env]
          dsimp only [State.get?] at hg'; rw [hΩ_fin_env_eq] at hg'; change (Ω.set id_b v_rb₁).get? id' = some u' at hg'
          by_cases hid : id' = id_b
          · subst hid; rw [State.set_self] at hg'; cases hg'; rw [hls_b_eq] at hcs; exact hshr_env ℓ' ⟨id', v_rb, hget_b, hcs⟩
          · rw [State.set_ne _ _ hid] at hg'; exact hshr_env ℓ' ⟨id', u', hg', hcs⟩
        · intro ℓ' B hB hcs; rw [hfold_total]
          obtain ⟨B₀, hB₀, _, rfl⟩ := hAbs_cases B hB
          rw [habsUpdate_id B₀]
          rw [hls_absUpdate B₀ hB₀] at hcs; exact hshr_abs ℓ' B₀ hB₀ hcs
        · intro ℓ' q hqf
          obtain ⟨hbr_q, hnoc, hft⟩ := hq ℓ' q hqf
          exact ⟨hbr_fwd ℓ' hbr_q, fun hc' => hnoc ((hcls_iff ℓ').mp hc'), by rw [hfold_total]; exact hft⟩
        · intro ℓ' hs; rw [hfold_total] at hs; exact hS ℓ' hs
        · intro ℓ' v_shr hf'; rw [hfind_shr] at hf'
          obtain ⟨u_pl, hv_s, hSℓ, hno_ls, hvm⟩ := hval ℓ' v_shr hf'
          exact ⟨u_pl, hv_s, hSℓ, hno_ls, ValMatchesLLBCShr.congr_env (fun _ _ => by rw [hvars_ρ']) hvm⟩
        · intro ℓ' u_pl hv_s hq' hS'
          obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq' hS'
          exact ⟨w, (hfind_shr ℓ').symm ▸ hfw, evalValData_congr_findSharedLoanVal?_sym
            (fun ℓ'' => hfind_shr ℓ'') (fun _ => by rw [hvars_ρ']) hew⟩
      · iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

end SplitPendingMultiFinalSoundness

end LeanDev.LLBCSharp.IrisWP
