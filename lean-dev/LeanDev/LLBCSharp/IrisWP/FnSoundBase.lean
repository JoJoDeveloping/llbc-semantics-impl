import LeanDev.LLBCSharp.IrisWP.StateRelComplete
import LeanDev.LLBCSharp.IrisWP.StmtSound
import LeanDev.LLBCSharp.IrisWP.FnSoundFinalProj

/-!
# Stage 1a Entry & Exit Soundness Helpers (`FnSoundBase`)

Companion module split from `FnSound.lean` breaking the `FnSound` ↔ `FnSoundNested` cycle:
1. Entry maps, initial `OwnAbsList`, and `OwnStateFrameAt` (`initSym_entry_sound`).
2. Exit extraction (`finalSym_exit_to_funSpecPost`) and `HasMagicSpecs` congruence helpers.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ### Section 2B: Entry Maps, Initial `OwnAbsList`, and `OwnStateFrameAt` -/

private theorem projOutput_valLiveAgree_expandShrLoans {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_param A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_sym : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ σ τ', w = .sym σ τ' ∨ w = .symB σ τ') :
    ValLiveAgreeData (v_param.expandShrLoans As) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (ih₀ hm₀) (ih₁ hm₁)
  | @shared _ τ₀ _ ℓ₀ _ _ _ _ _ =>
    dsimp only [Val.expandShrLoans]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => exact .borrowShr ℓ₀ τ₀ hv
    | some w =>
      rcases hshr_sym ℓ₀ w hfs with ⟨σ', τ', rfl | rfl⟩
      · exact .sym σ' τ' hv
      · exact .symB σ' τ' hv
  | «mut» _ _ _ => exact .borrowMut _ (.sym _ _ hv)
  | symProj _ _ _ _ _ => exact .symB _ _ hv

private theorem projOutput_mem_allRegions {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A) {r : RegionVar} {w : Val}
    (hw : w ∈ (A r).1) : r ∈ τ.allRegions := by
  induction h with
  | symbolic _ _ => cases hw
  | «mut» _ _ _ | shared _ _ _ _ _ =>
    dsimp only at hw; split at hw
    · rename_i heq; rw [beq_iff_eq.mp heq]; exact .head _
    · cases hw
  | @symProj τ₀ _ _ _ _ _ _ =>
    dsimp only at hw; by_cases hcr : τ₀.containsRegion r <;> simp [hcr] at hw
  | pair _ _ _ ih₀ ih₁ =>
    exact List.mem_append.mpr ((List.mem_append.mp hw).imp ih₀ ih₁)

private theorem projOutputList_mem_allRegions {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A) {r : RegionVar} {w : Val}
    (hw : w ∈ (A r).1) : ∃ τ ∈ τs, r ∈ τ.allRegions := by
  induction h with
  | nil => cases hw
  | cons h₀ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ⟨_, .head _, projOutput_mem_allRegions h₀ hw₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hw₁; exact ⟨τ, .tail _ hτ, hr⟩

def shrOutFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es => FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)

def shrExtFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es => FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)

def initLoanExt (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : Option LLBC.Loan :=
  match muts.find? (fun m => m.ℓ_ext == ℓ) with
  | some m => some m.ℓ_pl
  | none => (shrs.find? (fun e => e.ℓ_ext == ℓ)).map InitShrLeaf.ℓ_pl

def initLoanMap (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : LLBC.Loan :=
  match initLoanExt muts shrs ℓ with
  | some ℓ_pl => ℓ_pl
  | none =>
    match muts.find? (fun m => m.ℓ_out == ℓ) with
    | some m => m.ℓ_pl
    | none =>
      match shrs.find? (fun e => e.ℓ_out == ℓ) with
      | some e => e.ℓ_pl
      | none => 0

def initShrExt (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × DataVal) :=
  (shrs.find? (fun e => e.ℓ_ext == ℓ)).map fun e => (e.u_pl, e.hv)

def initShrCtx (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × DataVal) :=
  match initShrExt shrs ℓ with
  | some p => some p
  | none => (shrs.find? (fun e => e.ℓ_out == ℓ)).map fun e => (e.u_pl, e.hv)

private theorem shrOutFullFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutFullFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    simp only [shrOutFullFold, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

private theorem shrExtFullFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) (ℓ : Loan) :
    shrExtFullFold es ℓ = ((es.find? (fun e => e.ℓ_ext == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    simp only [shrExtFullFold, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
    by_cases h : e.ℓ_ext == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_ext == e.ℓ_ext) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_ext := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

private theorem shrOutHalfFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutHalfFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.half.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrOutHalfFold (e :: es) ℓ =
        optQpAdd (FracMap.single e.ℓ_out e.q.half.toShrFrac ℓ) (shrOutHalfFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      rw [ih hnd_es]; simp [hne, h, optQpAdd]

private theorem InitParamsBundle.maps_agree {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) :
    (∀ m ∈ muts,
      initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten m.ℓ_out = none) ∧
    (∀ e ∈ paramShrs.flatten,
      initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten e.ℓ_out = none ∧
      initShrCtx paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      initShrCtx paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) ∧
      initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) ∧
      initShrExt paramShrs.flatten e.ℓ_out = none) := by
  have hm_out : ∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he_out : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_out e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ),
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoan]⟩⟩
  have hm_ext : ∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have he_ext : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_ext e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
  have hno_ext_of_out : ∀ {ℓ}, AbsMap.containsLoan A_out ℓ →
      muts.find? (fun m => m.ℓ_ext == ℓ) = none ∧ paramShrs.flatten.find? (fun e => e.ℓ_ext == ℓ) = none :=
    fun {ℓ} hout =>
      ⟨List.find?_eq_none.mpr fun m hm hc => hdisjExt _ (hm_ext m hm) ((beq_iff_eq.mp hc) ▸ hout),
       List.find?_eq_none.mpr fun e he hc => hdisjExt _ (he_ext e he) ((beq_iff_eq.mp hc) ▸ hout)⟩
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (hm_out m hm)
    have hle_out : initLoanExt muts paramShrs.flatten m.ℓ_out = none := by simp [initLoanExt, hm_ne, hs_ne]
    have hle_ext : initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := by
      simp [initLoanExt, list_find?_unique_key InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm]
    have hm_find := list_find?_unique_key InitMutLeaf.ℓ_out hb.muts_out_nodup hm
    exact ⟨by simp [initLoanMap, hle_out, hm_find], by simp [initLoanMap, hle_ext], hle_ext, hle_out⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (he_out e he)
    have hle_out : initLoanExt muts paramShrs.flatten e.ℓ_out = none := by simp [initLoanExt, hm_ne, hs_ne]
    have hm_ext_none : muts.find? (fun m => m.ℓ_ext == e.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hm_out_none : muts.find? (fun m => m.ℓ_out == e.ℓ_out) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.out_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hse_find := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
    have hso_find := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
    have hle_ext : initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl := by
      simp [initLoanExt, hm_ext_none, hse_find]
    have hse_ext : initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := by simp [initShrExt, hse_find]
    have hse_out : initShrExt paramShrs.flatten e.ℓ_out = none := by simp [initShrExt, hs_ne]
    exact ⟨by simp [initLoanMap, hle_out, hm_out_none, hso_find],
      by simp [initLoanMap, hle_ext], hle_ext, hle_out,
      by simp [initShrCtx, hse_out, hso_find],
      by simp [initShrCtx, hse_ext], hse_ext, hse_out⟩

private theorem shrTokBag_out_to_ext {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {es : List InitShrLeaf}
    (hnd_out : (es.map InitShrLeaf.ℓ_out).Nodup)
    (hnd_ext : (es.map InitShrLeaf.ℓ_ext).Nodup)
    (hLS : ∀ e ∈ es, L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    {ls_in : List Loan} (hnd_in : ls_in.Nodup)
    (hcov_in : ∀ ℓ, (shrOutFullFold es ℓ).isSome = Bool.true → ℓ ∈ ls_in) :
    shrTokBag (GF := GF) γt L S (shrOutFullFold es) ls_in ⊢
      shrTokBag γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
  have hfind_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hrel : shrTokBag (GF := GF) γt L S (shrOutFullFold es) ls_in ⊢
      shrTokBag γt L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
    (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrOutFullFold es) hnd_in hnd_out hcov_in fun ℓ hs => by
      rw [shrOutFullFold_apply hnd_out] at hs
      cases hf : es.find? (fun e => e.ℓ_out == ℓ) with
      | none => simp [hf] at hs
      | some e =>
        obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
        exact heq ▸ List.mem_map_of_mem hm).1
  refine hrel.trans ?_
  clear hrel ls_in hnd_in hcov_in
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    obtain ⟨hno_o, hnd_o⟩ := List.nodup_cons.mp hnd_out
    obtain ⟨hno_e, hnd_e⟩ := List.nodup_cons.mp hnd_ext
    simp only [shrOutFullFold, shrExtFullFold, List.map_cons]
    have h1 := (shrTokBag_add (GF := GF) γt L S (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)).mp
    have h2 := (shrTokBag_add (GF := GF) γt L S (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)
      (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext)).mpr
    have hrest_o : shrTokBag (GF := GF) γt L S (shrOutFullFold es) (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) ⊢
        shrTokBag γt L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
      (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrOutFullFold es) hnd_out hnd_o
        (fun ℓ hs => by
          rw [shrOutFullFold_apply hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
            exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hm))
        (fun ℓ hs => by
          rw [shrOutFullFold_apply hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
            exact heq ▸ List.mem_map_of_mem hm)).1
    have hrest_e : shrTokBag (GF := GF) γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        shrTokBag (GF := GF) γt L S (shrExtFullFold es) (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext) :=
      (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrExtFullFold es) hnd_e hnd_ext
        (fun ℓ hs => by
          rw [shrExtFullFold_apply hnd_e] at hs
          cases hf : es.find? (fun e' => e'.ℓ_ext == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
            exact heq ▸ List.mem_map_of_mem hm)
        (fun ℓ hs => by
          rw [shrExtFullFold_apply hnd_e] at hs
          cases hf : es.find? (fun e' => e'.ℓ_ext == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
            exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hm))).1
    iintro H
    icases h1 $$ H with ⟨Hhead, Htail⟩
    icases (shrTokBag_single (γt := γt) (List.mem_cons_self) hnd_out).mp $$ Hhead with Htok
    iapply h2
    isplitl [Htok]
    · iapply (shrTokBag_single (γt := γt) (List.mem_cons_self) hnd_ext).mpr
      obtain ⟨hLe, hSe⟩ := hLS e (.head _)
      dsimp only [optShrTok]
      icases Htok with ⟨%a_pl, %u_pl, %hv_s, %hS_eq, Hshr, Haddr⟩
      iexists a_pl, u_pl, hv_s
      rw [← hLe, ← hSe]; isplitl []; · ipureintro; exact hS_eq
      iframe Hshr Haddr
    · iapply hrest_e
      iapply (ih hnd_o hnd_e (fun e' he' => hLS e' (.tail _ he')))
      iapply hrest_o $$ Htail

private theorem absMutLoanInputs_to_borrowOutputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ms : List InitMutLeaf}
    (hL : ∀ m ∈ ms, L m.ℓ_out = L m.ℓ_ext) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt L (ms.map fun m => (m.ℓ_out, m.τ)) hvs ⊢
      absMutBorrowOutputs γt L (ms.map fun m => (m.ℓ_ext, m.τ)) hvs := by
  induction ms generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons m ms ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs =>
      simp only [List.map_cons, absMutLoanInputs, absMutBorrowOutputs]
      rw [hL m (.head _)]
      exact BI.sep_mono .rfl (ih (fun m' hm' => hL m' (.tail _ hm')) hvs)

private theorem absProjMutInputs_to_outputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {bs : List InitSymBLeaf} {hvs : List DataVal},
      (∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) →
      absProjMutInputs (GF := GF) γt S_sym (bs.map fun b => .projLoans b.σ b.τ [r]) hvs ⊢
        absProjMutOutputs γt S_sym (bs.map fun b => .projBorrows b.σ_ext b.τ [r]) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => BI.false_elim
  | b :: bs, hvs, h => by
    have ih := fun hvs' => absProjMutInputs_to_outputs (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
      (r := r) (bs := bs) (hvs := hvs') fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    simp only [List.map_cons, absProjMutInputs, absProjMutOutputs]
    cases hgb : giveBackDataTy? [r] b.τ with
    | none => exact ih hvs
    | some _ =>
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        simp only [projMutAtom, h b List.mem_cons_self]
        exact BI.sep_mono .rfl (ih hvs')

private theorem absProjShrInputs_to_outputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {bs : List InitSymBLeaf},
      (∀ b ∈ bs, S_sym b.σ = S_sym b.σ_ext) →
      absProjShrInputs (GF := GF) γt S_sym (bs.map fun b => .projLoans b.σ b.τ [r]) ⊢
        absProjShrOutputs γt S_sym (bs.map fun b => .projBorrows b.σ_ext b.τ [r])
  | [], _ => .rfl
  | b :: bs, h => by
    have ih := absProjShrInputs_to_outputs (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
      (r := r) (bs := bs) fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    simp only [List.map_cons, absProjShrInputs, absProjShrOutputs, projShrAtom]
    rw [h b List.mem_cons_self]
    exact BI.sep_mono .rfl ih

private theorem initAbsEntry_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {S_sym : SymCtx}
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {ρ : SemEnv Eff} {id_r : AbsId} {r : RegionVar}
    (hback : ρ.getBack id_r = some (fun vals => .ret vals)) :
    ⊢@{IProp GF} OwnAbsEntry (Eff := Eff) γt E
      (initLoanMap muts paramShrs.flatten) (initShrCtx paramShrs.flatten) S_sym ρ
      (shrOutFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      (shrExtFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      (RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] []) := by
  let shrs := paramShrs.flatten
  let shrs_r := shrs.filter (fun e => e.ρ == r)
  let L := initLoanMap muts shrs
  let S := initShrCtx shrs
  let A_r : RegionAbs := RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] []
  change ⊢ OwnAbsEntry γt E L S S_sym ρ (shrOutFullFold shrs_r) (shrExtFullFold shrs_r) A_r
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree hdisjExt
  have hnd_out_r : (shrs_r.map InitShrLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_out (List.filter_sublist)).nodup hb.shrs_out_nodup
  have hnd_ext_r : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext (List.filter_sublist)).nodup hb.shrs_ext_nodup
  have hmut_in : regionAbsLoanMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys, A_r]
    rw [List.flatMap_append, hb.mut_out r]
    have hempty : (A_ext r).1.flatMap activeLoanMutTys = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
      rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hempty, List.nil_append]
  have hmut_out : regionAbsBorrowMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, A_r]
    rw [List.flatMap_append, hb.mut_ext r]
    have hempty : (A_out r).1.flatMap activeBorrowMutTys = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
      rcases (hb.out_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeBorrowMutTys]
      · rfl
    rw [hempty, List.append_nil]
  have hnum_in_mut : A_r.numLoansMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)).length := by
    rw [← regionAbsLoanMutTys_length A_r, hmut_in]
  have hnum_out_mut : A_r.numBorrowsMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)).length := by
    rw [← regionAbsBorrowMutTys_length A_r, hmut_out]
  let bs_r := symBs.filter fun b => b.isOwned && b.τ.containsRegion r
  have hex_no_pl : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [hb.ext_projs_eq r, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hou_no_pb : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] := by
    rw [hb.out_projs_eq r, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hlen_p : ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
      ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [hb.out_projs_eq r, hb.ext_projs_eq r]
    have go_len : ∀ bs : List InitSymBLeaf,
        ((bs.map fun b => AbsProj.projLoans b.σ b.τ [r]).filterMap AbsProj.projLoansSlotData?).length =
        ((bs.map fun b => AbsProj.projBorrows b.σ_ext b.τ [r]).filterMap AbsProj.projBorrowsSlotData?).length := by
      intro bs; induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?, AbsProj.projBorrowsSlotData?]
        cases giveBackDataTy? [r] b.τ with
        | none => exact ih
        | some _ => simp only [Option.map_some, List.length_cons, ih]
    exact go_len _
  have hnum_eq : A_r.numInSlots = A_r.numOutSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numOutSlots_eq, hnum_in_mut, hnum_out_mut]
    dsimp only [A_r]
    rw [List.filterMap_append, hex_no_pl, List.nil_append,
      List.filterMap_append, hou_no_pb, List.append_nil, hlen_p]
    simp
  dsimp only [OwnAbsEntry]
  isplitl []
  · iapply TriplesAddrAgree.of_noNested
    intro w hw
    rcases List.mem_append.mp hw with hw_e | hw_o
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    · rcases (hb.out_mem r w).mp hw_o with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valNoNestedLoanShr, valHasNoLoanShr]
      · rfl
  iexists (fun vals => .ret vals), [], iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ hs => ?_⟩
    rw [shrOutFullFold_apply hnd_out_r] at hs
    cases hf : shrs_r.find? (fun e => e.ℓ_out == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq : e.ℓ_out = ℓ := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_out == ℓ) hf)
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      exact List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ),
        List.mem_append_right _ ((hb.out_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
        by cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr, he_eq]⟩
  isplitl []
  · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbs]
  isplitl []
  · ipureintro; intro ℓ
    rw [shrExtFullFold_apply hnd_ext_r]
    cases hf : shrs_r.find? (fun e => e.ℓ_ext == ℓ) with
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      have hc : A_r.containsBorrowShrRes ℓ = Bool.true :=
        List.any_eq_true.mpr ⟨.borrowShr e.ℓ_ext e.τ,
          List.mem_append_left _ ((hb.ext_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
          by simp [Val.containsBorrowShrRes, he_eq]⟩
      simp [hc]
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq]
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨e, he_s, hr_e, rfl⟩ | ⟨m, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc
          have hm_r : e ∈ shrs_r := List.mem_filter.mpr ⟨he_s, beq_iff_eq.mpr hr_e⟩
          have hnone := List.find?_eq_none.mp hf e hm_r
          simp [hwc] at hnone
        · simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsBorrowShrRes] at hwc
        · simp [Val.containsBorrowShrRes] at hwc
  have hcov_ext : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup ∧
      ∀ ℓ, (shrExtFullFold shrs_r ℓ).isSome = Bool.true → ℓ ∈ shrs_r.map InitShrLeaf.ℓ_ext := by
    refine ⟨hnd_ext_r, fun ℓ hs => ?_⟩
    rw [shrExtFullFold_apply hnd_ext_r] at hs
    cases hf : shrs_r.find? (fun e => e.ℓ_ext == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      exact he_eq ▸ List.mem_map_of_mem hm
  have hS_r : ∀ b ∈ bs_r, S_sym b.σ = S_sym b.σ_ext := fun b hb_m =>
    hS_eq b (List.mem_filter.mp hb_m).1 (Bool.and_eq_true_iff.mp (List.mem_filter.mp hb_m).2).1
  isplit
  · iintro _ %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr _ _ Hpsi
    imodintro
    iexists (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact hcov_ext
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext hnd_out_r hnd_ext_r (fun e he => by
        have he' := (List.mem_filter.mp he).1
        exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
          (hmap_s e he').2.2.2.2.1.trans (hmap_s e he').2.2.2.2.2.1.symm⟩) hnd_in hcov_in) $$ Hshr
    · irevert Hpsi; dsimp only [A_r]; iintro Hpsi
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp $$ Hpsi with ⟨_, Hpsi_out⟩
      iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
      isplitl [Hpsi_out]
      · irevert Hpsi_out; rw [hb.out_projs_eq r]; iintro Hpsi_out
        rw [hb.ext_projs_eq r]
        iapply absProjShrInputs_to_outputs hS_r $$ Hpsi_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym) fun σ τ R hm => by
          rw [hb.out_projs_eq r] at hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen_lvs, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut _ Hshr _ _ Hpsi
    irevert Hwp
    simp only [LeanDev.ITree.Iris.wpMWith, LeanDev.ITree.Iris.wpWith_ret]
    iintro Hwp
    imod Hwp with HΨ
    imodintro
    iexists loanHVs, (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []
    · ipureintro; exact ⟨hlen_lvs.trans hnum_eq, hcov_ext⟩
    iframe HΨ
    have htake_eq : loanHVs.take A_r.numBorrowsMut = loanHVs.take A_r.numLoansMut := by
      rw [hnum_out_mut, hnum_in_mut, List.length_map, List.length_map]
    have hdrop_eq : loanHVs.drop A_r.numBorrowsMut = loanHVs.drop A_r.numLoansMut := by
      rw [hnum_out_mut, hnum_in_mut, List.length_map, List.length_map]
    isplitl [Hmut]
    · rw [htake_eq]
      have hno_kp : ∀ (ℓ : Loan) (ps : List AbsProj),
          (∀ x ∈ ps, ¬ ∃ a b c, x = .keyPres a b c) → absProjKeyPresFor? ℓ ps = none := by
        intro ℓ ps hps; induction ps with
        | nil => rfl
        | cons x xs ih =>
          cases x with
          | keyPres a b c => exact absurd ⟨a, b, c, rfl⟩ (hps _ (.head _))
          | _ => exact ih fun y hy => hps y (.tail _ hy)
      rw [absMutBorrowOutputsWithKP_eq_of_noKeyPres (fun p _ => by
        dsimp only [A_r]
        refine hno_kp p.1 ((A_ext r).2 ++ (A_out r).2) fun x hx ⟨a, b, c, hxeq⟩ => ?_
        rcases List.mem_append.mp hx with hxe | hxo
        · rw [hb.ext_projs_eq r] at hxe; obtain ⟨_, _, hq⟩ := List.mem_map.mp hxe; cases hq.trans hxeq
        · rw [hb.out_projs_eq r] at hxo; obtain ⟨_, _, hq⟩ := List.mem_map.mp hxo; cases hq.trans hxeq)]
      irevert Hmut; rw [hmut_in, hmut_out]; iintro Hmut
      iapply (absMutLoanInputs_to_borrowOutputs fun m hm => by
        have hm' := (List.mem_filter.mp hm).1
        exact (hmap_m m hm').1.trans (hmap_m m hm').2.1.symm) $$ Hmut
    isplitl [Hpmut]
    · rw [hdrop_eq]
      have hlen0_in : (loanHVs.drop A_r.numLoansMut |>.take 0).length =
          ((A_ext r).2.filterMap AbsProj.projLoansSlotData?).length := by simp [hex_no_pl]
      have hdrop_len : (loanHVs.drop A_r.numLoansMut).length =
          ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [List.length_drop, hlen_lvs, RegionAbs.numInSlots_eq]
        dsimp only [A_r]; rw [List.filterMap_append, hex_no_pl, List.nil_append, hlen_p]
        omega
      have hpmut_split : absProjMutInputs (GF := GF) γt S_sym ((A_ext r).2 ++ (A_out r).2)
          (loanHVs.drop A_r.numLoansMut) ⊢
          absProjMutInputs γt S_sym (A_out r).2 (loanHVs.drop A_r.numLoansMut) := by
        conv => lhs; arg 4; rw [← List.take_append_drop 0 (loanHVs.drop A_r.numLoansMut)]
        refine (absProjMutInputs_append (GF := GF) hlen0_in).mp.trans ?_
        rw [List.drop_zero]; iintro ⟨_, H⟩; iexact H
      have hlen_t_out : ((loanHVs.drop A_r.numLoansMut).take
            ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length).length =
          ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [List.length_take, hdrop_len, Nat.min_self]
      have hpmut_join : absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 (loanHVs.drop A_r.numLoansMut) ∗
          absProjMutOutputs γt S_sym (A_out r).2 [] ⊢
          absProjMutOutputs γt S_sym ((A_ext r).2 ++ (A_out r).2) (loanHVs.drop A_r.numLoansMut) := by
        conv => rhs; arg 4; rw [← List.take_append_drop ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length
          (loanHVs.drop A_r.numLoansMut)]
        rw [List.take_of_length_le (Nat.le_of_eq hdrop_len),
          List.drop_of_length_le (Nat.le_of_eq hdrop_len)]
        exact (absProjMutOutputs_append (GF := GF) (by simpa [List.take_of_length_le (Nat.le_of_eq hdrop_len)] using hlen_t_out)).mpr
      irevert Hpmut; dsimp only [A_r]; iintro Hpmut
      icases hpmut_split $$ Hpmut with Hpmut_out
      iapply hpmut_join
      isplitl [Hpmut_out]
      · irevert Hpmut_out; rw [hb.out_projs_eq r]; iintro Hpmut_out
        rw [hb.ext_projs_eq r]
        iapply absProjMutInputs_to_outputs hS_r $$ Hpmut_out
      · have hemp_pm : ∀ (ps : List AbsProj), (∀ p ∈ ps, p.projBorrowsSlotData?.isSome = Bool.false) →
            (emp : IProp GF) ⊢ absProjMutOutputs γt S_sym ps [] := by
          intro ps hps; induction ps with
          | nil => exact .rfl
          | cons p ps ih =>
            have hp0 := hps p List.mem_cons_self
            have ih' := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
            cases p with
            | projBorrows σ τ R =>
              dsimp only [AbsProj.projBorrowsSlotData?] at hp0
              cases hgb : giveBackDataTy? R τ
              · dsimp only [absProjMutOutputs]; rw [hgb]; exact ih'
              · rw [hgb] at hp0; cases hp0
            | projLoans _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        iapply (hemp_pm (A_out r).2 fun p hp => by
          rw [hb.out_projs_eq r] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        ipureintro; trivial
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext hnd_out_r hnd_ext_r (fun e he => by
        have he' := (List.mem_filter.mp he).1
        exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
          (hmap_s e he').2.2.2.2.1.trans (hmap_s e he').2.2.2.2.2.1.symm⟩) hnd_in hcov_in) $$ Hshr
    · irevert Hpsi; dsimp only [A_r]; iintro Hpsi
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp $$ Hpsi with ⟨_, Hpsi_out⟩
      iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
      isplitl [Hpsi_out]
      · irevert Hpsi_out; rw [hb.out_projs_eq r]; iintro Hpsi_out
        rw [hb.ext_projs_eq r]
        iapply absProjShrInputs_to_outputs hS_r $$ Hpsi_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows (γt := γt) (S_sym := S_sym) fun σ τ R hm => by
          rw [hb.out_projs_eq r] at hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h)
        ipureintro; trivial

def initRegionOf (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : Option RegionVar :=
  ((absIds.zip regions).find? (fun p => p.1 == id)).map Prod.snd

def initFracsReq (shrs : List InitShrLeaf) (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : FracMap :=
  match initRegionOf absIds regions id with
  | some r => shrOutFullFold (shrs.filter (fun e => e.ρ == r))
  | none => FracMap.empty

def initFracsOut (shrs : List InitShrLeaf) (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : FracMap :=
  match initRegionOf absIds regions id with
  | some r => shrExtFullFold (shrs.filter (fun e => e.ρ == r))
  | none => FracMap.empty

private theorem initRegionOf_mem {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd : absIds.Nodup)
    {id : AbsId} {r : RegionVar} (hm : (id, r) ∈ absIds.zip regions) :
    initRegionOf absIds regions id = some r := by
  have hfst : ((absIds.zip regions).map Prod.fst).Nodup := by
    have : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
      intro xs ys hl; induction xs generalizing ys with
      | nil => simp
      | cons x xs ih =>
        cases ys with
        | nil => simp at hl
        | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x :: ·) (ih (Nat.succ.inj hl))
    rw [this hlen]; exact hnd
  unfold initRegionOf
  rw [list_find?_unique_key Prod.fst hfst hm]; rfl

private theorem initAbsList_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {S_sym : SymCtx}
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hregs : ∀ e ∈ paramShrs.flatten, e.ρ ∈ regions)
    {ρ : SemEnv Eff}
    (hbacks : ∀ id ∈ absIds, ρ.getBack id = some (fun vals => .ret vals)) :
    let shrs := paramShrs.flatten
    let A_in := (absIds.zip regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] []
    (foldAbsFrac A_in (initFracsOut shrs absIds regions) = shrExtFullFold shrs) ∧
    (⊢@{IProp GF} OwnAbsList (Eff := Eff) γt E (initLoanMap muts shrs) (initShrCtx shrs) S_sym ρ
      (initFracsReq shrs absIds regions) (initFracsOut shrs absIds regions) A_in) := by
  intro shrs A_in
  refine ⟨?_, ?_⟩
  · funext ℓ
    have hfold_eq : foldAbsFrac A_in (initFracsOut shrs absIds regions) ℓ =
        (regions.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
          FracMap.empty) ℓ := by
      have go : ∀ (ps : List (AbsId × RegionVar)),
          (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2) →
          foldAbsFrac (ps.map fun (id, r) =>
              RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [])
            (initFracsOut shrs absIds regions) =
          (ps.map Prod.snd).foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
            FracMap.empty := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨id, r⟩
          simp only [List.map_cons, foldAbsFrac_cons, List.foldr_cons]
          have hr : initFracsOut shrs absIds regions id = shrExtFullFold (shrs.filter (fun e => e.ρ == r)) := by
            simp [initFracsOut, hps (id, r) (.head _)]
          rw [hr, ih (fun q hq => hps q (.tail _ hq))]
      have hsnd : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => cases ys <;> simp at hl ⊢
        | cons x xs ih =>
          cases ys with
          | nil => simp at hl
          | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
      rw [go (absIds.zip regions) (fun ⟨id, r⟩ hm => initRegionOf_mem hlen hnd_abs hm), hsnd hlen]
    rw [hfold_eq, shrExtFullFold_apply hb.shrs_ext_nodup]
    have hfilt_nd : ∀ r, ((shrs.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext).Nodup :=
      fun r => (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
    have hz_list : ∀ {rs : List RegionVar},
        (∀ r ∈ rs, (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none) →
        (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ = none := by
      intro rs hall; induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.foldr_cons, FracMap.add_apply, shrExtFullFold_apply (hfilt_nd r),
          hall r (.head _), ih (fun r' hr' => hall r' (.tail _ hr')), optQpAdd, Option.map_none]
    cases hf : shrs.find? (fun e => e.ℓ_ext == ℓ) with
    | none =>
      exact hz_list fun r _ =>
        List.find?_eq_none.mpr fun e he hc => List.find?_eq_none.mp hf e (List.mem_filter.mp he).1 hc
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      have hne_none : ∀ {r : RegionVar}, e.ρ ≠ r →
          (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none := fun {r} hne =>
        List.find?_eq_none.mpr fun x hx hc => by
          obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hx_m
          rw [beq_iff_eq.mp hc, hf] at h1
          exact hne ((Option.some.inj h1.symm) ▸ beq_iff_eq.mp hx_r)
      have go_some : ∀ {rs : List RegionVar}, rs.Nodup → e.ρ ∈ rs →
          (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ =
            some e.q.toShrFrac := by
        intro rs hnd_r hm_r; induction rs with
        | nil => cases hm_r
        | cons r rs ih =>
          obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_r
          simp only [List.foldr_cons, FracMap.add_apply, shrExtFullFold_apply (hfilt_nd r)]
          rcases List.mem_cons.mp hm_r with rfl | htl
          · have he_r : e ∈ shrs.filter (fun x => x.ρ == e.ρ) := List.mem_filter.mpr ⟨he_mem, beq_self_eq_true _⟩
            have hf_r : (shrs.filter (fun x => x.ρ == e.ρ)).find? (fun x => x.ℓ_ext == ℓ) = some e := by
              subst he_eq; exact list_find?_unique_key InitShrLeaf.ℓ_ext (hfilt_nd e.ρ) he_r
            rw [hf_r, hz_list (fun r' hr' => hne_none fun h => hr_not (by rw [h]; exact hr'))]
            simp [optQpAdd]
          · rw [hne_none (fun h => hr_not (by rw [← h]; exact htl)), ih hnd_rs htl]; simp [optQpAdd]
      exact go_some hnd_reg (hregs e he_mem)
  · unfold OwnAbsList
    have go : ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2 ∧
          ρ.getBack p.1 = some (fun vals => .ret vals)) →
        ⊢@{IProp GF} [∗list] A ∈ ps.map (fun (id, r) =>
              RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] []),
          OwnAbsEntry (Eff := Eff) γt E (initLoanMap muts shrs) (initShrCtx shrs) S_sym ρ
            (initFracsReq shrs absIds regions A.absId) (initFracsOut shrs absIds regions A.absId) A := by
      intro ps hps; induction ps with
      | nil => dsimp only [List.map]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons p ps ih =>
        rcases p with ⟨id, r⟩
        obtain ⟨hr_eq, hb_eq⟩ := hps (id, r) (.head _)
        dsimp only [List.map]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl []
        · simp only [initFracsReq, initFracsOut, hr_eq]
          iapply initAbsEntry_own hb hdisjExt hS_eq hb_eq
        · iapply ih fun q hq => hps q (.tail _ hq)
    exact go (absIds.zip regions) fun ⟨id, r⟩ hm =>
      ⟨initRegionOf_mem hlen hnd_abs hm, hbacks id (List.of_mem_zip hm).1⟩

private theorem register_param_blocks {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {E : CoPset}
    {paramBlocks : List PL.BlockId} {arg_pls : List PL.PLVal}
    {arg_llbcs : List LLBC.Val}
    (hb_len : paramBlocks.length = arg_pls.length)
    (hl_len : arg_llbcs.length = arg_pls.length) :
    ⊢@{IProp GF}
      PL.Iris.ownBlocks (paramBlocks.zip arg_pls) -∗
      ([∗list] p ∈ arg_pls.zip arg_llbcs,
        ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
      LLBC.Iris.LUpd γt E ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var[γt] q.2)) := by
  induction arg_pls generalizing paramBlocks arg_llbcs with
  | nil =>
    cases paramBlocks <;> simp at hb_len
    cases arg_llbcs <;> simp at hl_len
    iintro _ _; iapply LLBC.Iris.LUpd_intro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons vs pls ih =>
    cases paramBlocks with | nil => simp at hb_len | cons bi bs =>
    cases arg_llbcs with | nil => simp at hl_len | cons v ls =>
    simp only [List.zip_cons_cons, PL.Iris.ownBlocks_cons]
    iintro ⟨Hsz, Hsl, Hbs⟩ ⟨⟨%hisLLBC, Hown⟩, Hrest⟩
    imod (LLBC.Iris.llbcThread_register_block_from_ownVal hisLLBC) $$ Hown Hsz Hsl with Hvar
    imod (ih (Nat.succ.inj hb_len) (Nat.succ.inj hl_len)) $$ Hbs Hrest with Hvars
    iapply LLBC.Iris.LUpd_intro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    toLLBCTy (toSymbolicTy t) = t := by
  induction t <;> simp_all [toSymbolicTy, toLLBCTy]

private theorem register_bot_blocks {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {E : CoPset}
    {localBlocks' : List PL.BlockId} {locals : List (LLBC.Var × LLBC.Ty)}
    (hlen : localBlocks'.length = locals.length) :
    ⊢@{IProp GF}
      PL.Iris.ownBlocks (localBlocks'.zip (locals.map fun p => List.replicate p.2.sizeof .bot)) -∗
      LLBC.Iris.LUpd γt E
        ([∗list] q ∈ locals.zip localBlocks', (q.2 ↦var[γt] .bot (toLLBCTy (toSymbolicTy q.1.2)))) := by
  induction locals generalizing localBlocks' with
  | nil =>
    cases localBlocks' <;> simp at hlen
    iintro _; iapply LLBC.Iris.LUpd_intro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons p ls ih =>
    cases localBlocks' with | nil => simp at hlen | cons bi bs =>
    simp only [List.map_cons, List.zip_cons_cons, PL.Iris.ownBlocks_cons, List.length_replicate]
    rw [← toLLBCTy_toSymbolicTy_eq p.2]
    iintro ⟨Hsz, Hsl, Hbs⟩
    imod (LLBC.Iris.llbcThread_register_block_bot (τ := toLLBCTy (toSymbolicTy p.2))) $$
      Hsz Hsl with Hvar
    imod (ih (Nat.succ.inj hlen)) $$ Hbs with Hvars
    iapply LLBC.Iris.LUpd_intro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

def bindBMap (bMap : Var → Option PL.BlockId) : List (Var × PL.BlockId) → (Var → Option PL.BlockId)
  | [] => bMap
  | (x, bi) :: rest => bindBMap (fun x' => if x' == x then some bi else bMap x') rest

private theorem ownStateWith_register_bot_list {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {locals : List (Var × Ty)} {bs : List PL.BlockId}
    (hlen : bs.length = locals.length)
    (hnd : (locals.map Prod.fst).Nodup)
    (hnone : ∀ p ∈ locals, Ω (.var p.1) = none)
    (hu : Ω.UniqueLoanShr) :
    ∃ fracsEnv' loanFracsEnv',
      ⊢@{IProp GF} OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        ([∗list] q ∈ locals.zip bs, (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) -∗
        OwnStateWith γt E L S S_sym uMap (bindBMap bMap ((locals.map Prod.fst).zip bs))
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.bindBotVars locals) ρ := by
  induction locals generalizing bMap fracsEnv loanFracsEnv Ω bs with
  | nil =>
    cases bs <;> simp at hlen
    exact ⟨fracsEnv, loanFracsEnv, by
      simp only [List.map_nil, List.zip_nil_left, bindBMap, State.bindBotVars]
      iintro H _; iexact H⟩
  | cons p ls ih =>
    cases bs with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_ls⟩ := List.nodup_cons.mp hnd
    have hnone_ls : ∀ q ∈ ls, (Ω.set (.var x) (.bot τ)) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have hu' : (Ω.set (.var x) (.bot τ)).UniqueLoanShr := fun ℓ => (hu ℓ).of_set_zero_general _ rfl
    obtain ⟨fe'', lfe'', Hstep⟩ := ih (bMap := fun x' => if x' == x then some bi else bMap x')
      (fracsEnv := fun id' => if id' == .var x then FracMap.empty else fracsEnv id')
      (loanFracsEnv := fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      (Nat.succ.inj hlen) hnd_ls hnone_ls hu'
    refine ⟨fe'', lfe'', ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, bindBMap, State.bindBotVars]
    iintro Hst Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hbi, Hbs⟩
    ihave Hst₁ := OwnStateWith.register_block_bot τ (hnone (x, τ) (.head _)) hu $$ Hst Hbi
    iapply Hstep $$ Hst₁ Hbs

private theorem shrPool_from_list {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) :
    ([∗list] e ∈ es, optShrTok (GF := GF) γt L S e.ℓ_out (some e.q.half.toShrFrac)) ⊢
      shrTokBag γt L S (shrOutHalfFold es) (es.map InitShrLeaf.ℓ_out) := by
  induction es with
  | nil =>
    dsimp only [shrOutHalfFold, List.map, shrTokBag]
    iintro _; ipureintro; trivial
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrOutHalfFold (e :: es) =
        FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrOutHalfFold es) := rfl
    rw [hcons, List.map_cons]
    have hrest : shrTokBag (GF := GF) γt L S (shrOutHalfFold es) (es.map InitShrLeaf.ℓ_out) ⊢
        shrTokBag γt L S (shrOutHalfFold es) (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) :=
      (shrTokBag_relist (γt := γt) (L := L) (S := S) (f := shrOutHalfFold es) hnd_es hnd
        (fun ℓ hs => by
          rw [shrOutHalfFold_apply hnd_es] at hs
          cases hf : es.find? (fun x => x.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some x =>
            have hx_eq := beq_iff_eq.mp (List.find?_some (p := fun y : InitShrLeaf => y.ℓ_out == ℓ) hf)
            exact hx_eq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
        (fun ℓ hs => by
          rw [shrOutHalfFold_apply hnd_es] at hs
          cases hf : es.find? (fun x => x.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some x =>
            have hx_eq := beq_iff_eq.mp (List.find?_some (p := fun y : InitShrLeaf => y.ℓ_out == ℓ) hf)
            exact List.mem_cons_of_mem _ (hx_eq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)))).1
    iintro Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhead, Htail⟩
    iapply (shrTokBag_add γt L S (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrOutHalfFold es)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)).mpr
    isplitl [Hhead]
    · iapply (shrTokBag_single (γt := γt) List.mem_cons_self hnd).mpr; iexact Hhead
    · iapply hrest; iapply (ih hnd_es) $$ Htail

private theorem foldEnvFrac_set_of_none_aux {Ω : State} (fracs : Ident → FracMap)
    {id : Ident} {v : Val} (f_new : FracMap) (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id v).env (fun id' => if id' == id then f_new else fracs id') =
      FracMap.add f_new (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
  dsimp only [State.set]
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun heq => by rw [heq, hnone'] at hg; cases hg
  simp [hne]

private theorem bindVars_ownIdEntries {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv : Ident → FracMap} {Ω : State}
    {xs : List Var} {bs : List PL.BlockId} {paramShrs : List (List InitShrLeaf)}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    (hnd : xs.Nodup) (hb_len : bs.length = xs.length) (hs_len : paramShrs.length = xs.length)
    (hv_len : paramVals.length = xs.length) (hl_len : arg_llbcs.length = xs.length)
    (hh_len : arg_hvs.length = xs.length)
    (hnone : ∀ x ∈ xs, Ω (.var x) = none)
    (hρ : List.Forall₂ (fun x hv => ρ.lookup? (.prog x) = some hv) xs arg_hvs) :
    ∃ fracsEnv',
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env fracsEnv' =
        FracMap.add (shrOutHalfFold paramShrs.flatten) (foldEnvFrac Ω.env fracsEnv) ∧
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env (fun _ => FracMap.empty) =
        foldEnvFrac Ω.env (fun _ => FracMap.empty) ∧
      (⊢@{IProp GF}
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ uMap bMap fracsEnv (fun _ => FracMap.empty) id v) -∗
        ([∗list] q ∈ bs.zip arg_llbcs, (q.1 ↦var[γt] q.2)) -∗
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
          OwnValLoanFrac γt L S ρ (shrOutHalfFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym) -∗
        ([∗map] id ↦ v ∈ (Ω.bindVars (xs.zip paramVals)).env,
          OwnIdEntry γt L S S_sym ρ uMap (bindBMap bMap (xs.zip bs)) fracsEnv' (fun _ => FracMap.empty) id v)) := by
  induction xs generalizing bMap fracsEnv Ω bs paramShrs paramVals arg_llbcs arg_hvs with
  | nil =>
    cases paramShrs <;> simp at hs_len
    refine ⟨fracsEnv, ?_, rfl, ?_⟩
    · simp only [List.zip_nil_left, State.bindVars, List.flatten_nil]
      change _ = FracMap.add FracMap.empty _; rw [FracMap.empty_add]
    · simp only [List.zip_nil_left, State.bindVars, bindBMap]
      iintro Henv _ _; iexact Henv
  | cons x xs ih =>
    cases bs with | nil => simp at hb_len | cons bi bs =>
    cases paramShrs with | nil => simp at hs_len | cons sh₀ shs =>
    cases paramVals with | nil => simp at hv_len | cons v₀ vs =>
    cases arg_llbcs with | nil => simp at hl_len | cons vl₀ vls =>
    cases arg_hvs with | nil => simp at hh_len | cons hv₀ hvs =>
    cases hρ with | cons hρ₀ hρ_tl =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    let bMap₁ := fun x' => if x' == x then some bi else bMap x'
    let fe₁ := fun id' => if id' == Ident.var x then shrOutHalfFold sh₀ else fracsEnv id'
    have hx_none := hnone x (.head _)
    have hnone_xs : ∀ y ∈ xs, (Ω.set (.var x) v₀) (.var y) = none := fun y hy => by
      have hne : Ident.var y ≠ Ident.var x := fun h => hx_not ((by injection h : y = x) ▸ hy)
      rw [State.set_ne _ _ hne]; exact hnone y (.tail _ hy)
    obtain ⟨fe', hfe', hfle', Hstep⟩ := ih (bMap := bMap₁) (fracsEnv := fe₁) (Ω := Ω.set (.var x) v₀)
      hnd_xs (Nat.succ.inj hb_len) (Nat.succ.inj hs_len) (Nat.succ.inj hv_len)
      (Nat.succ.inj hl_len) (Nat.succ.inj hh_len) hnone_xs hρ_tl
    refine ⟨fe', ?_, ?_, ?_⟩
    · simp only [List.zip_cons_cons, State.bindVars, List.flatten_cons]
      rw [hfe', foldEnvFrac_set_of_none_aux fracsEnv (shrOutHalfFold sh₀) hx_none,
        shrOutHalfFold_append, ← FracMap.add_assoc,
        FracMap.add_comm (shrOutHalfFold shs.flatten) (shrOutHalfFold sh₀), FracMap.add_assoc]
    · simp only [List.zip_cons_cons, State.bindVars]
      rw [hfle']
      have := foldEnvFrac_set_of_none_aux (v := v₀) (fun _ => FracMap.empty) FracMap.empty hx_none
      simp only [ite_self] at this
      rw [this, FracMap.empty_add]
    · simp only [List.zip_cons_cons, State.bindVars, bindBMap]
      iintro Henv Hbvs Hlfs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hbvs with ⟨Hbi, Hbvs_tl⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hlfs with ⟨Hlf₀, Hlfs_tl⟩
      ihave Henv₁ : ([∗map] id ↦ v ∈ (Ω.set (.var x) v₀).env,
          OwnIdEntry γt L S S_sym ρ uMap bMap₁ fe₁ (fun _ => FracMap.empty) id v) $$ [Henv Hbi Hlf₀]
      · dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert (M := StateF) hx_none).2
        isplitl [Hbi Hlf₀]
        · dsimp only [OwnIdEntry]; unfold OwnVarEntry
          simp only [bMap₁, fe₁, beq_self_eq_true, ↓reduceIte]
          iexists bi, vl₀, hv₀
          isplitl []; · ipureintro; exact ⟨rfl, fun _ => hρ₀⟩
          iframe Hbi Hlf₀
        · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hg' => by
            have hg'_s : Ω id' = some u' := hg'
            have hne : id' ≠ .var x := fun heq => by rw [heq, hx_none] at hg'_s; cases hg'_s
            exact (OwnIdEntry.congr_bMap fun x' heq => by
              subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [bMap₁, hne_x]).trans
              (OwnIdEntry.congr_frac (by simp [fe₁, hne]) rfl)) $$ Henv
      iapply Hstep $$ Henv₁ Hbvs_tl Hlfs_tl

private theorem bindBMap_append (bMap : Var → Option PL.BlockId) (ps₁ ps₂ : List (Var × PL.BlockId)) :
    bindBMap bMap (ps₁ ++ ps₂) = bindBMap (bindBMap bMap ps₁) ps₂ := by
  induction ps₁ generalizing bMap with
  | nil => rfl
  | cons p ps₁ ih => rcases p with ⟨x, bi⟩; exact ih _

private theorem bindBMap_not_mem (bMap : Var → Option PL.BlockId) {ps : List (Var × PL.BlockId)}
    {x : Var} (hx : x ∉ ps.map Prod.fst) :
    bindBMap bMap ps x = bMap x := by
  induction ps generalizing bMap with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨y, bi⟩
    have hne : (x == y) = Bool.false := beq_false_of_ne fun h => hx (h ▸ .head _)
    rw [bindBMap, ih _ (fun hm => hx (.tail _ hm))]
    simp [hne]

private theorem bindBMap_eq_lookupVarBlock {ps : List (Var × PL.BlockId)}
    (hnd : (ps.map Prod.fst).Nodup) (x : Var) :
    bindBMap (fun _ => none) ps x = PL.lookupVarBlock ps x := by
  have go : ∀ (bMap : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      (qs.map Prod.fst).Nodup →
      bindBMap bMap qs x = match PL.lookupVarBlock qs x with
        | some bi => some bi
        | none => bMap x := by
    intro bMap qs hnd_q; induction qs generalizing bMap with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, bi⟩
      obtain ⟨hy_not, hnd_qs⟩ := List.nodup_cons.mp hnd_q
      dsimp only [bindBMap, PL.lookupVarBlock]
      by_cases hx : x == y
      · have heq := beq_iff_eq.mp hx; subst heq
        rw [bindBMap_not_mem _ hy_not]; simp
      · rw [ih _ hnd_qs]; simp [hx]
  rw [go _ ps hnd]
  cases PL.lookupVarBlock ps x <;> rfl

private theorem initSymsEnv_vars {E : LeanDev.ITree.Effect} (pairs : List (Val × DataVal))
    (As : List RegionAbs) (ρ : SemEnv E) :
    (pairs.foldl (fun acc (vp, dvp) =>
      SemEnv.bindValSyms (vp.expandShrLoans As) dvp acc) ρ).vars =
      pairs.foldl (fun acc (vp, dvp) =>
        bindValSymsData (vp.expandShrLoans As) dvp acc) ρ.vars := by
  induction pairs generalizing ρ with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem initSym_rho0_props {Eff : LeanDev.ITree.Effect} {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val} {As : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hnd_p : (fd.params.map Prod.fst).Nodup)
    (hh_len : arg_hvs.length = fd.params.length)
    (hexp : ∀ e ∈ paramShrs.flatten,
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some (Val.mkSym e.σ e.τ)) :
    let ρ₀ : SemEnv Eff := initSymEnv fd absIds paramVals As arg_hvs
    (∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv) ∧
    (∀ id ∈ absIds, ρ₀.getBack id = some (fun vals => .ret vals)) ∧
    List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs := by
  intro ρ₀
  have hbs := hb.bind_syms As (initParamsEnv (E := Eff) (fd.params.map Prod.fst) arg_hvs).vars hexp
  refine ⟨fun s hs => ?_, fun id hid => getBack_initSymEnv_of_mem fd absIds paramVals As arg_hvs hid, ?_⟩
  · dsimp only [ρ₀, initSymEnv]
    rw [getVar_initAbsEnv]
    dsimp only [initSymsEnv, SemEnv.getVar]
    rw [initSymsEnv_vars]
    exact hbs.1 s hs
  · have go_f2 : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
        xs.length = ys.length →
        (∀ k (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]) →
        List.Forall₂ R xs ys := by
      intro α β R xs ys hlen hget
      induction xs generalizing ys with
      | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases ys with | nil => simp at hlen | cons y ys =>
          exact .cons (hget 0 (by simp) (by simp))
            (ih (Nat.succ.inj hlen) fun k hx hy => hget (k + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
    refine go_f2 (by simp [hh_len]) fun k hk₁ hk₂ => ?_
    simp only [List.length_map] at hk₁
    obtain ⟨⟨x, τ⟩, hx⟩ : ∃ p, fd.params[k]? = some p := ⟨fd.params[k], List.getElem?_eq_getElem hk₁⟩
    have ha : arg_hvs[k]? = some arg_hvs[k] := List.getElem?_eq_getElem hk₂
    simpa [List.getElem_map, Prod.fst, (List.getElem?_eq_some_iff.mp hx).2] using
      getVar_initSymEnv_prog (E := Eff) fd absIds paramVals As arg_hvs hnd_p hx ha

private theorem initSym_findSharedLoan_props {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hinit : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in))
    (hnested : fd.nestedInnerRegions = [])
    (hA_in : A_in = (absIds.zip fd.regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [])
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out)
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) :
    let Ω₀ := fd.initSymState paramVals A_in
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    (∀ e ∈ paramShrs.flatten, e.ρ ∈ fd.regions) ∧
    (∀ m ∈ muts, m.ρ ∈ fd.regions) ∧
    (∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ e ∈ paramShrs.flatten, Ω₀.findSharedLoanVal? e.ℓ_out = some (Val.mkSym e.σ e.τ)) ∧
    (∀ ℓ w, Ω₀.findSharedLoanVal? ℓ = some w →
      ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ) := by
  intro Ω₀ Ω_p
  obtain ⟨hwf₀, hu₀, _⟩ := InitSym.partialWF_and_loanShr hinit hnested
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have he_reg : ∀ e ∈ paramShrs.flatten, e.ρ ∈ fd.regions := fun e he => by
    have hw := (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hregs p hp e.ρ hr
  have hm_reg : ∀ m ∈ muts, m.ρ ∈ fd.regions := fun m hm => by
    have hw := (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hregs p hp m.ρ hr
  have hv_none : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o →
      ∀ v ∈ vs, ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro τs vs A_o hp; induction hp with
    | nil => nofun
    | cons h₀ _ _ ih =>
      intro v hv ℓ
      exact (List.mem_cons.mp hv).elim (fun h => h ▸ ProjOutput.val_findSharedLoan?_eq_none h₀ ℓ) (fun h => ih v h ℓ)
  have henv_none_of : ∀ {Ω : State} (h : ∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) (ℓ : Loan),
      Ω.findSharedLoanVal? ℓ = Ω.abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) := by
    intro Ω h ℓ
    unfold State.findSharedLoanVal?
    have hn : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none :=
      List.findSome?_eq_none_iff.mpr fun ⟨id, v⟩ hm =>
        h id v ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm) ℓ
    rw [hn]; rfl
  have hΩ₀_env : ∀ id v, Ω₀ id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro id v hg ℓ
    rcases InitSym.env_lookup_cases hinit hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
    · rfl
    · exact hv_none hparams v (List.of_mem_zip hm).2 ℓ
  have hΩp_env : ∀ id v, Ω_p id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) →
        (∀ p ∈ ps, ∀ ℓ, p.2.findSharedLoan? ℓ = none) →
        ∀ id v, (Ω.bindVars ps) id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' ℓ => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _) ℓ
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg' ℓ
    exact go (State.empty.pushAbsList A_in) _ (fun id v hg => by simp [State.pushAbsList_apply, State.empty_apply] at hg)
      (fun p hp ℓ => hv_none hparams p.2 (List.of_mem_zip hp).2 ℓ)
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : Ω₀.abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  have hA_eq_Ω₀ : ∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩ₀_env ℓ, hΩ₀_abs]
  have hΩp_eq_Ω₀ : ∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩp_env ℓ, hΩp_abs, hA_eq_Ω₀ ℓ]
  refine ⟨he_reg, hm_reg, hΩp_eq_Ω₀, hA_eq_Ω₀, fun e he => ?_, fun ℓ w hfind => ?_⟩
  · have hr_m := he_reg e he
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr_m
    have hidx_a : idx < absIds.length := hlen_abs.symm ▸ hidx
    let A_r : RegionAbs := RegionAbs.mk (absIds[idx]'hidx_a) [e.ρ]
      ((A_ext e.ρ).1 ++ (A_out e.ρ).1) ((A_ext e.ρ).2 ++ (A_out e.ρ).2) [] []
    have hA_mem : A_r ∈ Ω₀.abs := by
      rw [hΩ₀_abs, hA_in]
      have hz := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip]; omega)
      refine List.mem_map.mpr ⟨(absIds[idx]'hidx_a, e.ρ), ?_, rfl⟩
      simpa [List.getElem_zip, hr_eq] using hz
    have hw_mem : Val.loanShr e.ℓ_out (Val.mkSym e.σ e.τ) ∈ A_r.vals :=
      List.mem_append_right _ ((hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩))
    obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem hw_mem
    have hlook : Ω₀.lookup (.abs A_r.absId j) = some (.loanShr e.ℓ_out (Val.mkSym e.σ e.τ)) := by
      have hfind_abs : Ω₀.findAbs? A_r.absId = some A_r :=
        list_find?_unique_key RegionAbs.absId hwf₀.allUniqueAbs hA_mem
      simp [State.lookup, hfind_abs, hj, hw_eq]
    exact State.findSharedLoanVal?_of_lookup_loanShr (hu₀ e.ℓ_out) hlook (hwf₀.allUniqueAbs.uniqueAbsIn _)
  · rw [← hA_eq_Ω₀ ℓ] at hfind
    obtain ⟨_, A, _, hA_eq, hAf, _⟩ := List.findSome?_eq_some_iff.mp hfind
    have hAm : A ∈ A_in := by rw [hA_eq]; simp
    obtain ⟨_, z, _, hz_eq, hzf, _⟩ := List.findSome?_eq_some_iff.mp hAf
    have hzm : z ∈ A.vals := by rw [hz_eq]; simp
    rw [hA_in] at hAm
    obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
    rcases List.mem_append.mp hzm with hz_e | hz_o
    · rcases (hb.ext_mem r z).mp hz_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.findSharedLoan?] at hzf
    · rcases (hb.out_mem r z).mp hz_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hfz : (Val.mkSym e.σ e.τ).findSharedLoan? ℓ = none := by
          cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.findSharedLoan?]
        simp only [Val.findSharedLoan?, hfz] at hzf
        by_cases hl : e.ℓ_out == ℓ
        · simp only [hl, ↓reduceIte, Option.some.injEq] at hzf
          exact ⟨e, he, beq_iff_eq.mp hl, hzf.symm⟩
        · simp [hl] at hzf
      · simp [Val.findSharedLoan?] at hzf

private theorem valAllSymBs_count_le (σ : SymId) : ∀ v : Val, (valAllSymBs v).count σ ≤ v.countSym σ
  | .symB σ' _ => by
    simp only [valAllSymBs, Val.countSym, List.count_singleton]
    by_cases h : σ == σ'
    · rw [beq_iff_eq.mp h]; simp
    · have hne : σ' ≠ σ := fun heq => h (beq_iff_eq.mpr heq.symm)
      have hne' : (σ' == σ) = Bool.false := beq_false_of_ne hne
      simp [hne', h]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => by
    simp [valAllSymBs, Val.countSym]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valAllSymBs_count_le σ v
  | .pair v₀ v₁ => by
    simp only [valAllSymBs, Val.countSym, List.count_append]
    have h0 := valAllSymBs_count_le σ v₀
    have h1 := valAllSymBs_count_le σ v₁
    omega

private theorem flatMap_valAllSymBs_count_le (σ : SymId) :
    ∀ vs : List Val, (vs.flatMap valAllSymBs).count σ ≤ listSumCnt (Val.countSym σ) vs
  | [] => Nat.le_refl 0
  | v :: vs => by
    simp only [List.flatMap_cons, List.count_append, listSumCnt, List.map_cons, List.sum_cons]
    have h0 := valAllSymBs_count_le σ v
    have h1 := flatMap_valAllSymBs_count_le σ vs
    dsimp only [listSumCnt] at h1
    omega

private theorem abs_valAllSymBs_count_le (σ : SymId) :
    ∀ As : List RegionAbs, (As.flatMap fun A => A.vals.flatMap valAllSymBs).count σ ≤ absSumCnt (Val.countSym σ) As
  | [] => Nat.le_refl 0
  | A :: As => by
    simp only [List.flatMap_cons, List.count_append, absSumCnt, List.map_cons, List.sum_cons]
    have h0 := flatMap_valAllSymBs_count_le σ A.vals
    have h1 := abs_valAllSymBs_count_le σ As
    dsimp only [absSumCnt] at h1
    omega

private theorem stateEnvSymBs_bindVars_perm (Ω : State) :
    ∀ ps : List (Var × Val), (ps.map Prod.fst).Nodup → (∀ p ∈ ps, Ω (.var p.1) = none) →
      (stateEnvSymBs (Ω.bindVars ps).env).Perm ((ps.map Prod.snd).flatMap valAllSymBs ++ stateEnvSymBs Ω.env)
  | [], _, _ => .refl _
  | (x, v) :: ps, hnd, hnone => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    have hnone_ps : ∀ q ∈ ps, (Ω.set (.var x) v) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun heq => by
        injection heq with h'
        exact hx_not (List.mem_map.mpr ⟨q, hq, h'⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have h1 := stateEnvSymBs_bindVars_perm (Ω.set (.var x) v) ps hnd_ps hnone_ps
    have h2 : (stateEnvSymBs (Ω.set (.var x) v).env).Perm (valAllSymBs v ++ stateEnvSymBs Ω.env) :=
      stateEnvSymBs_insert (env := Ω.env) (id := .var x) (v := v) (hnone (x, v) (.head _))
    refine h1.trans ((List.Perm.append_left _ h2).trans ?_)
    simp only [List.map_cons, List.flatMap_cons]
    rw [List.perm_iff_count]; intro σ; simp only [List.count_append]; omega

private theorem nodup_of_count_le_one {α : Type _} [DecidableEq α] :
    ∀ {l : List α}, (∀ x, l.count x ≤ 1) → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    have hx := h x
    rw [List.count_cons_self] at hx
    have h0 : xs.count x = 0 := by omega
    rw [List.nodup_cons]
    exact ⟨List.count_eq_zero.mp h0, nodup_of_count_le_one fun y => by
      have hy := h y; rw [List.count_cons] at hy; split at hy <;> omega⟩

private theorem initSymState_eq_pushAbs_first (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    fd.initSymState paramVals A_in =
      ((((State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)) := by
  have push_set : ∀ (Ω : State) (id : Ident) (v : Val),
      (Ω.set id v).pushAbsList A_in = (Ω.pushAbsList A_in).set id v := fun _ _ _ => rfl
  have push_bv : ∀ (Ω : State) (ps : List (Var × Val)),
      (Ω.bindVars ps).pushAbsList A_in = (Ω.pushAbsList A_in).bindVars ps := by
    intro Ω ps; induction ps generalizing Ω with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨x, v⟩; exact ih (Ω.set (.var x) v)
  have push_bb : ∀ (Ω : State) (ls : List (Var × Ty)),
      (Ω.bindBotVars ls).pushAbsList A_in = (Ω.pushAbsList A_in).bindBotVars ls := by
    intro Ω ls; induction ls generalizing Ω with
    | nil => rfl
    | cons p ls ih => rcases p with ⟨x, τ⟩; exact ih (Ω.set (.var x) (.bot τ))
  dsimp only [FunDecl.initSymState]
  rw [push_set, push_bb, push_bv]

private theorem bindVars_apply_of_mem_nodup (Ω : State) :
    ∀ {ps : List (Var × Val)}, (ps.map Prod.fst).Nodup →
      ∀ p ∈ ps, (Ω.bindVars ps) (.var p.1) = some p.2
  | [], _, _, hp => nomatch hp
  | (x, v) :: ps, hnd, p, hp => by
    obtain ⟨hx_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [State.bindVars, State.bindVars_apply_of_not_mem _ _ fun r hr heq => by
        injection heq with h'; exact hx_not (h' ▸ List.mem_map_of_mem hr)]
      exact State.set_self _ _ _
    · exact bindVars_apply_of_mem_nodup (Ω.set (.var x) v) hnd_ps p htl

private theorem symRawShrBagOf_of_shared_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {σs : List SymId}, (∀ σ ∈ σs, ∃ u, S_sym σ = some (.shared u [])) →
      ⊢@{IProp GF} symRawShrBagOf γt S_sym σs
  | [], _ => .rfl
  | σ :: σs, h => by
    obtain ⟨u, hu⟩ := h σ (.head _)
    dsimp only [symRawShrBagOf]
    rw [hu]
    dsimp only [SymReal.shrOrig, symRawShrTokBag]
    iintro
    isplitl []
    · ipureintro; trivial
    · iapply symRawShrBagOf_of_shared_nil (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym)
        fun s hs => h s (.tail _ hs)

private theorem initSym_ownState_params {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : FunDecl} {absIds : List AbsId} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hinit : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in))
    (hnested : fd.nestedInnerRegions = [])
    (hA_in : A_in = (absIds.zip fd.regions).map fun (id, r) =>
      RegionAbs.mk id [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [])
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions)
    {S_sym : SymCtx}
    (hS_param : ∀ b ∈ symBs, S_sym b.σ = some b.real)
    (hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    {paramBlocks : List PL.BlockId} {ρ₀ : SemEnv Eff}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_len : arg_llbcs.length = fd.params.length)
    (hh_len : arg_hvs.length = fd.params.length)
    (hsym_ρ : ∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv)
    (hback_ρ : ∀ id ∈ absIds, ρ₀.getBack id = some (fun vals => .ret vals))
    (hpar_ρ : List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs)
    (halloc : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym' : SymCtx) (ρ : DataEnv),
      (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
      (∀ e ∈ paramShrs.flatten, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv) →
      (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
      rawShrTokBag (GF := GF) γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
          OwnValLoanFrac γt L S ρ (shrOutHalfFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2 S_sym') ∗
        ([∗list] e ∈ paramShrs.flatten, optShrTok γt L S e.ℓ_out (some e.q.half.toShrFrac)) ∗
        symRawShrBagOf γt S_sym' (paramVals.flatMap valAllSymBs)) :
    let shrs := paramShrs.flatten
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    ∃ fracsEnv_p,
      ⊢@{IProp GF}
        ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var[γt] q.2)) -∗
        rawShrTokBag γt (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
        OwnStateWith (Eff := Eff) γt E (initLoanMap muts shrs) (initShrCtx shrs) S_sym (fun _ => none)
          (bindBMap (fun _ => none) ((fd.params.map Prod.fst).zip paramBlocks))
          fracsEnv_p (fun _ => FracMap.empty)
          (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
          (shrOutHalfFold shrs) (shrExtFullFold shrs) (shrs.map InitShrLeaf.ℓ_out)
          (initLoanExt muts shrs) (initShrExt shrs) Ω_p ρ₀ := by
  intro shrs Ω_p
  obtain ⟨hwf₀, _, _⟩ := InitSym.partialWF_and_loanShr hinit hnested
  have hnd_vars := InitSym.nodup_vars hinit
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    simp only [List.nodup_cons, List.nodup_append] at hnd_vars; exact hnd_vars.2.1
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have hnd_reg := InitSym.nodup_regions hinit
  have hv_len : paramVals.length = fd.params.length := InitSym.params_length hinit
  obtain ⟨he_reg, hm_reg, hΩp_eq_Ω₀, hA_eq_Ω₀, hfind_out, hfind_inv⟩ :=
    initSym_findSharedLoan_props hinit hnested hA_in hparams hb hregs
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree (fun ℓ hc => (hdisjExt ℓ hc).2)
  have hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext := fun b hb_m hb_own =>
    (hS_param b hb_m).trans (hS_ext b hb_m hb_own).symm
  obtain ⟨hfold_out, Habs_own⟩ := initAbsList_own (GF := GF) (Eff := Eff) (γt := γt) (E := E)
    hb (fun ℓ hc => (hdisjExt ℓ hc).2) hS_eq hlen_abs hnd_abs hnd_reg he_reg hback_ρ
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : (fd.initSymState paramVals A_in).abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  obtain ⟨fe_p, hfe_p, hfle_p, Henv_own⟩ := bindVars_ownIdEntries (GF := GF) (γt := γt)
    (L := initLoanMap muts shrs) (S := initShrCtx shrs) (S_sym := S_sym) (ρ := ρ₀.vars)
    (uMap := fun _ => none) (bMap := fun _ => none) (fracsEnv := fun _ => FracMap.empty)
    (Ω := State.empty.pushAbsList A_in)
    hnd_p (by simpa using hb_len) (by simpa using hb.len_shrs)
    (by simpa using hv_len) (by simpa using hl_len) (by simpa using hh_len)
    (fun _ _ => rfl) hpar_ρ
  have hfe_empty : foldEnvFrac (State.empty.pushAbsList A_in).env (fun _ => FracMap.empty) = FracMap.empty := rfl
  rw [hfe_empty] at hfle_p; rw [hfe_empty, FracMap.add_empty] at hfe_p
  have hfind_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hΩp_env_mem : ∀ {id v}, Ω_p id = some v → v ∈ paramVals := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → v ∈ paramVals) →
        (∀ p ∈ ps, p.2 ∈ paramVals) →
        ∀ id v, (Ω.bindVars ps) id = some v → v ∈ paramVals := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _)
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg'
    intro id v hg
    exact go (State.empty.pushAbsList A_in) _
      (fun _ _ h => by simp [State.pushAbsList_apply, State.empty_apply] at h)
      (fun p hp => (List.of_mem_zip hp).2) id v hg
  have hv_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
    have go_one : ∀ {τ v A_o}, ProjOutput State.empty τ v A_o → ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
      intro τ v A_o h₀ ℓ; induction h₀ <;> simp_all [Val.containsLoanShr, Val.containsLoanMut]
    have go : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o → ∀ v ∈ vs, ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
      intro τs vs A_o hp; induction hp with
      | nil => nofun
      | cons h₀ _ _ ih =>
        intro v hv ℓ
        exact (List.mem_cons.mp hv).elim (fun h => h ▸ go_one h₀ ℓ) (fun h => ih v h ℓ)
    exact go hparams
  have hA_mem_of_reg : ∀ {r : RegionVar}, r ∈ fd.regions →
      ∃ id_r, RegionAbs.mk id_r [r] ((A_ext r).1 ++ (A_out r).1) ((A_ext r).2 ++ (A_out r).2) [] [] ∈ Ω_p.abs := by
    intro r hr
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
    have hidx_a : idx < absIds.length := hlen_abs.symm ▸ hidx
    refine ⟨absIds[idx]'hidx_a, ?_⟩
    rw [hΩp_abs, hA_in]
    have hz := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip]; omega)
    refine List.mem_map.mpr ⟨(absIds[idx]'hidx_a, r), ?_, rfl⟩
    simpa [List.getElem_zip, hr_eq] using hz
  have hft_eq : FracMap.add (shrOutHalfFold shrs)
      (FracMap.add (foldEnvFrac Ω_p.env fe_p)
        (foldAbsFrac Ω_p.abs (initFracsOut shrs absIds fd.regions))) =
      FracMap.add (shrOutHalfFold shrs) (FracMap.add (shrOutHalfFold shrs) (shrExtFullFold shrs)) := by
    rw [hfe_p, hΩp_abs, hA_in, hfold_out]
  have hps_nd : (((fd.params.map Prod.fst).zip paramVals).map Prod.fst).Nodup := by
    have : ∀ {xs : List Var} {vs : List Val}, xs.length = vs.length → (xs.zip vs).map Prod.fst = xs := by
      intro xs vs hl; induction xs generalizing vs with
      | nil => simp
      | cons x xs ih => cases vs with | nil => simp at hl | cons v vs => simp [ih (Nat.succ.inj hl)]
    rw [this (by simp [hv_len])]; exact hnd_p
  have hps_snd : (((fd.params.map Prod.fst).zip paramVals).map Prod.snd) = paramVals := by
    simpa using zip_map_snd_eq (by simp [hv_len]) id
  have hperm_env_sb : (stateEnvSymBs Ω_p.env).Perm (paramVals.flatMap valAllSymBs) := by
    have h1 := stateEnvSymBs_bindVars_perm (State.empty.pushAbsList A_in)
      ((fd.params.map Prod.fst).zip paramVals) hps_nd (fun p _ => rfl)
    have h2 : stateEnvSymBs (State.empty.pushAbsList A_in).env = [] := by rfl
    rw [h2, List.append_nil, hps_snd] at h1
    exact h1
  have hsb_nd : (stateValSymBs Ω_p).Nodup := by
    refine nodup_of_count_le_one fun σ => ?_
    dsimp only [stateValSymBs]
    rw [List.count_append, List.perm_iff_count.mp hperm_env_sb σ, hΩp_abs, ← hΩ₀_abs]
    have hps_get : ∀ p ∈ (fd.params.map Prod.fst).zip paramVals,
        (fd.initSymState paramVals A_in) (.var p.1) = some p.2 := fun p hp => by
      have hp_mem : p.1 ∈ fd.params.map Prod.fst := (List.of_mem_zip hp).1
      obtain ⟨hnd_r, _, hnd_l, hdisj_pl⟩ := by
        simpa only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] using hnd_vars
      have hne_r : Ident.var p.1 ≠ Ident.var fd.retVar := fun h => by
        injection h with h'; exact hnd_r.1 (h'.symm ▸ hp_mem)
      have hnl : ∀ q ∈ fd.locals, Ident.var q.1 ≠ Ident.var p.1 := fun q hq h => by
        injection h with h'; exact hdisj_pl p.1 hp_mem q.1 (List.mem_map_of_mem hq) h'.symm
      rw [initSymState_eq_pushAbs_first]
      rw [State.set_ne _ _ hne_r, State.bindBotVars_apply_of_not_mem _ _ fun q hq h => hnl q hq h.symm]
      exact bindVars_apply_of_mem_nodup (State.empty.pushAbsList A_in) hps_nd p hp
    have hamo := atMostOneSym_iff.mp (hwf₀.uniqueSym σ)
    rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
    have hmem_pos : ∀ {qs : List (Var × Val)},
        (∀ p ∈ qs, (fd.initSymState paramVals A_in) (.var p.1) = some p.2) →
        1 ≤ listSumCnt (Val.countSym σ) (qs.map Prod.snd) →
        ∃ r ∈ qs, (fd.initSymState paramVals A_in) (.var r.1) = some r.2 ∧ 1 ≤ r.2.countSym σ := by
      intro qs hget_qs hpos
      induction qs with
      | nil => simp [listSumCnt] at hpos
      | cons z zs ihz =>
        simp only [List.map_cons, listSumCnt, List.sum_cons] at hpos
        by_cases hz : 1 ≤ z.2.countSym σ
        · exact ⟨z, .head _, hget_qs z (.head _), hz⟩
        · obtain ⟨r, hr, hg_r, hp_r⟩ := ihz (fun a ha => hget_qs a (.tail _ ha)) (by dsimp only [listSumCnt] at *; omega)
          exact ⟨r, .tail _ hr, hg_r, hp_r⟩
    have hsum_le : ∀ {ps : List (Var × Val)},
        (ps.map Prod.fst).Nodup →
        (∀ p ∈ ps, (fd.initSymState paramVals A_in) (.var p.1) = some p.2) →
        listSumCnt (Val.countSym σ) (ps.map Prod.snd) ≤ 1 ∧
        (1 ≤ listSumCnt (Val.countSym σ) (ps.map Prod.snd) →
          ∃ id v, (fd.initSymState paramVals A_in) id = some v ∧ 1 ≤ v.countSym σ) := by
      intro ps hnd_ps hget_ps
      induction ps with
      | nil => exact ⟨Nat.zero_le _, fun h => by simp [listSumCnt] at h⟩
      | cons q qs ih =>
        obtain ⟨hq_not, hnd_qs⟩ := List.nodup_cons.mp hnd_ps
        obtain ⟨ih_le, ih_ex⟩ := ih hnd_qs fun r hr => hget_ps r (.tail _ hr)
        simp only [List.map_cons, listSumCnt, List.sum_cons]
        have hq_le := hcnt _ _ (hget_ps q (.head _))
        by_cases hq_pos : 1 ≤ q.2.countSym σ
        · have hz_qs : listSumCnt (Val.countSym σ) (qs.map Prod.snd) = 0 := by
            rcases Nat.eq_zero_or_pos (listSumCnt (Val.countSym σ) (qs.map Prod.snd)) with hz0 | hpos_q
            · exact hz0
            · obtain ⟨r, hr, hg_r, hp_r⟩ := hmem_pos (fun a ha => hget_ps a (.tail _ ha)) hpos_q
              have hne_id : Ident.var q.1 ≠ Ident.var r.1 := fun h => by
                injection h with h'; exact hq_not (h' ▸ List.mem_map_of_mem hr)
              have := hpair _ _ _ _ hne_id (hget_ps q (.head _)) hg_r hq_pos
              omega
          refine ⟨?_, fun _ => ⟨.var q.1, q.2, hget_ps q (.head _), hq_pos⟩⟩
          dsimp only [listSumCnt] at hz_qs ⊢; rw [hz_qs]; omega
        · refine ⟨?_, fun h => ih_ex ?_⟩
          · dsimp only [listSumCnt] at *; omega
          · dsimp only [listSumCnt] at *; omega
    obtain ⟨hle_p, hex_p⟩ := hsum_le hps_nd hps_get
    rw [hps_snd] at hle_p hex_p
    have hc1 := flatMap_valAllSymBs_count_le σ paramVals
    have hc2 := abs_valAllSymBs_count_le σ (fd.initSymState paramVals A_in).abs
    by_cases hp : 1 ≤ listSumCnt (Val.countSym σ) paramVals
    · obtain ⟨id, v, hg, hpos⟩ := hex_p hp
      have ha0 : absSumCnt (Val.countSym σ) (fd.initSymState paramVals A_in).abs = 0 :=
        Nat.eq_zero_of_not_pos fun ha => hcross ⟨⟨id, v, hg, hpos⟩, ha⟩
      omega
    · omega
  have hA_symB_ex : ∀ σ ∈ (A_in.flatMap fun A => A.vals.flatMap valAllSymBs),
      ∃ u, S_sym σ = some (.shared u []) := by
    intro σ hmem
    rw [hA_in, List.mem_flatMap] at hmem
    obtain ⟨A, hA_m, hσ_A⟩ := hmem
    obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA_m
    obtain ⟨w, hw, hσ_w⟩ := List.mem_flatMap.mp hσ_A
    rcases List.mem_append.mp hw with hw_e | hw_o
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valAllSymBs] at hσ_w
    · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases hbor : e.τ.hasBorrows
        · simp [Val.mkSym, hbor, valAllSymBs] at hσ_w
        · simp only [Val.mkSym, hbor, valAllSymBs] at hσ_w
          rcases List.mem_singleton.mp hσ_w with rfl
          have hm := hb.shr_match e he
          simp only [hbor, ↓reduceIte] at hm
          obtain ⟨_, _, b, hb_m, hb_σ, _, _, hb_r⟩ := hm.2.2.2.2
          exact ⟨e.u_pl, by rw [← hb_σ, hS_param b hb_m, hb_r]⟩
      · simp [valAllSymBs] at hσ_w
  have hsb_some : ∀ σ ∈ stateValSymBs Ω_p, (S_sym σ).isSome = Bool.true := by
    have mem_valAllSymBs_expand : ∀ (v : Val) (As : List RegionAbs) {σ : SymId},
        σ ∈ valAllSymBs v → σ ∈ valAllSymBs (v.expandShrLoans As) := by
      intro v As σ hs
      induction v with
      | symB σ' τ' => exact hs
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | ignored _ => cases hs
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hs
      | pair _ _ ih₀ ih₁ =>
        simp only [valAllSymBs, List.mem_append, Val.expandShrLoans] at hs ⊢
        exact hs.imp ih₀ ih₁
    intro σ hmem
    dsimp only [stateValSymBs] at hmem
    rw [List.mem_append, List.mem_flatMap] at hmem
    rcases hmem with h_env | ⟨A, hA, hσ_A⟩
    · have hσ_pv : σ ∈ paramVals.flatMap valAllSymBs := hperm_env_sb.mem_iff.mp h_env
      obtain ⟨v, hv_m, hσ_v⟩ := List.mem_flatMap.mp hσ_pv
      have hhexp : ∀ e ∈ paramShrs.flatten,
          (fd.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
            some (Val.mkSym e.σ e.τ) := fun e he => by
        rw [FunDecl.initSymState_abs, hA_eq_Ω₀ e.ℓ_out]; exact hfind_out e he
      have hσ_exp : σ ∈ paramVals.flatMap (fun v => valAllSymBs (v.expandShrLoans (fd.initSymState paramVals A_in).abs)) :=
        List.mem_flatMap.mpr ⟨v, hv_m, mem_valAllSymBs_expand v _ hσ_v⟩
      have hσ_m := (hb.valAllSymBs_perm _ hhexp).mem_iff.mp hσ_exp
      obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hσ_m
      simp [hS_param b hb_m]
    · obtain ⟨u, hu⟩ := hA_symB_ex σ (by rw [← hΩp_abs]; exact List.mem_flatMap.mpr ⟨A, hA, hσ_A⟩)
      simp [hu]
  have hprojs_some : ∀ A ∈ Ω_p.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true := by
    intro A hA p hp
    rw [hΩp_abs, hA_in] at hA
    obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
    rcases List.mem_append.mp hp with hp_e | hp_o
    · rw [hb.ext_projs_eq r] at hp_e
      obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hp_e
      have hb_f := List.mem_filter.mp hb_m
      have hb_own := (Bool.and_eq_true_iff.mp hb_f.2).1
      dsimp only [AbsProj.symId]
      rw [hS_ext b hb_f.1 hb_own]; rfl
    · rw [hb.out_projs_eq r] at hp_o
      obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hp_o
      dsimp only [AbsProj.symId]
      rw [hS_param b (List.mem_filter.mp hb_m).1]; rfl
  refine ⟨fe_p, ?_⟩
  iintro Hbvs Hraw
  icases halloc (initLoanMap muts shrs) (initShrCtx shrs) S_sym ρ₀.vars
    (fun m hm => (hmap_m m hm).1)
    (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1⟩)
    hsym_ρ hS_param $$ Hraw with ⟨Hlfs, Htoks, Hsb_env⟩
  ihave Hpool := shrPool_from_list hb.shrs_out_nodup $$ Htoks
  ihave Henv₀ : ([∗map] id ↦ v ∈ (State.empty.pushAbsList A_in).env,
      OwnIdEntry (GF := GF) γt (initLoanMap muts shrs) (initShrCtx shrs) S_sym ρ₀.vars
        (fun _ => none) (fun _ => none) (fun _ => FracMap.empty) (fun _ => FracMap.empty) id v) $$ []
  · have hemp : (State.empty.pushAbsList A_in).env = (∅ : Env) := rfl
    rw [hemp]
    iapply (BI.BigSepM.bigSepM_empty (PROP := IProp GF) (M := StateF)).mpr
    ipureintro; trivial
  ihave Henv := Henv_own $$ Henv₀ Hbvs Hlfs
  ihave Habs := Habs_own
  unfold OwnStateWith
  isplitl []
  · ipureintro
    rw [hft_eq]
    dsimp only [shrs]
    have hdisj_eo : ∀ e ∈ paramShrs.flatten, ∀ e' ∈ paramShrs.flatten, e.ℓ_ext ≠ e'.ℓ_out := fun e he e' he' h =>
      (hdisjExt e.ℓ_ext ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
        by simp [Val.containsLoan]⟩⟩).2
        (h ▸ ⟨e'.ρ, .inl ⟨.loanShr e'.ℓ_out (Val.mkSym e'.σ e'.τ), (hb.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩),
          by cases hbor : e'.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoan]⟩⟩)
    have hcls_mem : ∀ {ℓ}, Ω_p.containsLoanShr ℓ → ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ := by
      rintro ℓ (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
      · rw [(hv_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
      · rw [hΩp_abs, hA_in] at hA; obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hwc
        · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hfl : (Val.mkSym e.σ e.τ).containsLoanShr ℓ = Bool.false := by
              cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]
            simp only [Val.containsLoanShr, hfl, Bool.or_false, beq_iff_eq] at hwc
            exact ⟨e, he, hwc.symm⟩
          · simp [Val.containsLoanShr] at hwc
    have hft_out : ∀ e ∈ paramShrs.flatten,
        FracMap.add (shrOutHalfFold paramShrs.flatten)
          (FracMap.add (shrOutHalfFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)) e.ℓ_out =
          some e.q.toShrFrac := fun e he => by
      have hf_o := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
      have hf_e : paramShrs.flatten.find? (fun x => x.ℓ_ext == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun x hx hc => hdisj_eo x hx e he (beq_iff_eq.mp hc)
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup, hf_o, hf_e]
      simp [optQpAdd]
    have hft_ext : ∀ e ∈ paramShrs.flatten,
        FracMap.add (shrOutHalfFold paramShrs.flatten)
          (FracMap.add (shrOutHalfFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)) e.ℓ_ext =
          some e.q.toShrFrac := fun e he => by
      have hf_e := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
      have hf_o : paramShrs.flatten.find? (fun x => x.ℓ_out == e.ℓ_ext) = none :=
        List.find?_eq_none.mpr fun x hx hc => hdisj_eo e he x hx (beq_iff_eq.mp hc).symm
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup, hf_o, hf_e]
      simp [optQpAdd]
    refine ⟨by rw [hΩp_abs, ← hΩ₀_abs]; exact hwf₀.allUniqueAbs, hsb_nd, hsb_some, hprojs_some,
      hb.shrs_out_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ hs; rw [shrOutHalfFold_apply hb.shrs_out_nodup] at hs
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | none => rw [hf] at hs; simp at hs
      | some e => obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf; exact heq ▸ List.mem_map_of_mem hm
    · intro ℓ hcls; obtain ⟨e, he, rfl⟩ := hcls_mem hcls
      rw [shrOutHalfFold_apply hb.shrs_out_nodup, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he]
      exact optFracIsPos_some_toShrFrac e.q.half
    · rintro ℓ ⟨id, v, hg, hc⟩; rw [(hv_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
    · intro ℓ A hA hc
      obtain ⟨e, he, rfl⟩ := hcls_mem (.inr ⟨A, hA, hc⟩)
      rw [hft_out e he]
      dsimp only [initFracsReq]
      cases initRegionOf absIds fd.regions A.absId with
      | none => trivial
      | some r =>
        dsimp only
        have hnd_r : ((paramShrs.flatten.filter (fun x => x.ρ == r)).map InitShrLeaf.ℓ_out).Nodup :=
          (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
        rw [shrOutFullFold_apply hnd_r]
        cases hf : (paramShrs.flatten.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_out == e.ℓ_out) with
        | none => trivial
        | some e' =>
          obtain ⟨hm_f, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
          have he' : e' = e := by
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup (List.mem_filter.mp hm_f).1
            rw [heq, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he] at h1
            exact Option.some.inj h1.symm
          subst he'; exact optQpLe_refl _
    · intro ℓ q hqt
      rw [shrExtFullFold_apply hb.shrs_ext_nodup] at hqt
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
      | none => rw [hf] at hqt; simp at hqt
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hqt; subst hqt
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
        obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (he_reg e he)
        have hcbr : Ω_p.containsBorrowShrRes e.ℓ_ext := .inr ⟨_, hA_m, List.any_eq_true.mpr
          ⟨.borrowShr e.ℓ_ext e.τ, List.mem_append_left _ ((hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
            by simp [Val.containsBorrowShrRes]⟩⟩
        exact ⟨hcbr, fun hcls => by obtain ⟨e', he', heq⟩ := hcls_mem hcls; exact hdisj_eo e he e' he' heq.symm,
          hft_ext e he⟩
    · intro ℓ hs
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup] at hs
      cases hfo : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | some e => obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_out hfo; simp [(hmap_s e he).2.2.2.2.1]
      | none =>
        cases hfe : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
        | some e => obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hfe; simp [(hmap_s e he).2.2.2.2.2.1]
        | none => rw [hfo, hfe] at hs; simp [optQpAdd] at hs
    · intro ℓ v_shr hfv
      rw [hΩp_eq_Ω₀] at hfv
      obtain ⟨e, he, rfl, rfl⟩ := hfind_inv ℓ v_shr hfv
      obtain ⟨hflat, _, hsize, hsym_m, hmatch⟩ := hb.shr_match e he
      obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
      injection hp with h1 h2; injection h2 with h2 h3
      have hρ_s : ρ₀.vars.lookup? (.sym e.σ) = some e.hv := h1.symm ▸ h3.symm ▸ hsym_ρ s hs
      cases hbor : e.τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hmatch
        refine ⟨e.u_pl, e.hv, (hmap_s e he).2.2.2.2.1, hmatch.hasNoLoanShr, ?_⟩
        rw [Val.mkSym, hbor]
        exact ⟨hρ_s, hmatch, hsize⟩
      · simp only [hbor, ↓reduceIte] at hmatch
        obtain ⟨hsym_s, hnotop, b, hb_m, hb_σ, hb_τ, hb_hv, hb_real⟩ := hmatch
        refine ⟨e.u_pl, e.hv, (hmap_s e he).2.2.2.2.1, hsym_s.hasNoLoanShr, ?_⟩
        rw [Val.mkSym, hbor]
        refine ⟨[], hρ_s, by rw [← hb_σ, hS_param b hb_m, hb_real], hsym_s, ?_, hsize⟩
        rw [symShrLeaves_eq_nil_of_hasTopRef_false hnotop]; exact .nil
    · intro ℓ u_pl hv_s hqt hS
      rw [shrExtFullFold_apply hb.shrs_ext_nodup] at hqt
      have hfe_none : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) = none := by
        cases h : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) <;> simp_all
      dsimp only [initShrCtx, initShrExt] at hS
      rw [hfe_none] at hS; dsimp only [Option.map] at hS
      cases hfo : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | none => rw [hfo] at hS; simp at hS
      | some e =>
        rw [hfo] at hS; dsimp only [Option.map] at hS
        injection hS with hS'; injection hS' with hu_eq hhv_eq; subst hu_eq hhv_eq
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_out hfo
        obtain ⟨_, _, _, hsym_m, _⟩ := hb.shr_match e he
        obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
        injection hp with h1 h2; injection h2 with _ h3
        have hl_e : ρ₀.getVar (.sym e.σ) = some e.hv := by rw [← h1, ← h3]; exact hsym_ρ s hs
        refine ⟨Val.mkSym e.σ e.τ, (hΩp_eq_Ω₀ e.ℓ_out).trans (hfind_out e he), ?_⟩
        rw [← hl_e]
        cases hbor : e.τ.hasBorrows <;> simp only [Val.mkSym, hbor]
        · exact EvalValData.sym e.σ e.τ
        · exact EvalValData.symB e.σ e.τ
    · intro ℓ ℓ_pl hLe
      have hfind_mut : ∀ {xs : List InitMutLeaf} {ℓ' : Loan} {x : InitMutLeaf},
          xs.find? (fun m => m.ℓ_ext == ℓ') = some x → x ∈ xs ∧ x.ℓ_ext = ℓ' := by
        intro xs ℓ' x hf; induction xs with
        | nil => simp at hf
        | cons y ys ih =>
          simp only [List.find?_cons] at hf
          cases hy : y.ℓ_ext == ℓ' <;> simp only [hy] at hf
          · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
          · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
      have hno_mut : ∀ {ℓ'}, AbsMap.containsLoan A_ext ℓ' → ¬ Ω_p.containsLoanShr ℓ' ∧ ¬ Ω_p.containsLoanMut ℓ' := by
        intro ℓ' hc_e
        refine ⟨fun hcls => ?_, ?_⟩
        · obtain ⟨e', he', rfl⟩ := hcls_mem hcls
          exact (hdisjExt _ hc_e).2 ⟨e'.ρ, .inl ⟨.loanShr e'.ℓ_out (Val.mkSym e'.σ e'.τ),
            (hb.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩),
            by cases hbor : e'.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoan]⟩⟩
        · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
          · rw [(hv_no_ls v (hΩp_env_mem hg) ℓ').2] at hc; cases hc
          · rw [hΩp_abs, hA_in] at hA; obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            rcases List.mem_append.mp hw with hw_e | hw_o
            · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
                simp [Val.containsLoanMut] at hwc
            · exact (hdisjExt _ hc_e).2 ⟨r, .inl ⟨w, hw_o, Val.containsLoan_of_containsLoanMut hwc⟩⟩
      dsimp only [initLoanExt] at hLe
      cases hfm : muts.find? (fun x => x.ℓ_ext == ℓ) with
      | some m =>
        rw [hfm, Option.some.injEq] at hLe; subst hLe
        obtain ⟨hm, rfl⟩ := hfind_mut hfm
        obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (hm_reg m hm)
        have hc_e : AbsMap.containsLoan A_ext m.ℓ_ext :=
          ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ), (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
            by simp [Val.containsLoan]⟩⟩
        have hcl : Ω_p.containsLoan m.ℓ_ext := .inr ⟨_, hA_m, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
          ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
            List.mem_append_left _ ((hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)),
            by simp [Val.containsLoan]⟩))⟩
        exact ⟨hcl, (hno_mut hc_e).1, (hno_mut hc_e).2, (hmap_m m hm).2.1⟩
      | none =>
        rw [hfm] at hLe
        cases hfs : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
        | none => rw [hfs] at hLe; simp at hLe
        | some e =>
          rw [hfs, Option.map_some, Option.some.injEq] at hLe; subst hLe
          obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hfs
          obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (he_reg e he)
          have hc_e : AbsMap.containsLoan A_ext e.ℓ_ext :=
            ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
              by simp [Val.containsLoan]⟩⟩
          have hcl : Ω_p.containsLoan e.ℓ_ext := .inr ⟨_, hA_m, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
            ⟨.borrowShr e.ℓ_ext e.τ,
              List.mem_append_left _ ((hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
              by simp [Val.containsLoan]⟩))⟩
          exact ⟨hcl, (hno_mut hc_e).1, (hno_mut hc_e).2, (hmap_s e he).2.1⟩
    · intro ℓ us hSe
      dsimp only [initShrExt] at hSe
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
      | none => rw [hf] at hSe; simp at hSe
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hSe; subst hSe
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, hf]
        exact ⟨rfl, (hmap_s e he).2.2.2.2.2.1⟩
  isplitl [Henv]; · iexact Henv
  isplitl [Habs]; · rw [hΩp_abs, hA_in]; iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [stateValSymBs]
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_env]
    · iapply (symRawShrBagOf_perm hperm_env_sb).mpr; iexact Hsb_env
    · rw [hΩp_abs]
      iapply symRawShrBagOf_of_shared_nil hA_symB_ex

private theorem bMap_entry_matches_calleeEnv {fd : LLBC.FunDecl}
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hnd : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup)
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_len : localBlocks'.length = fd.locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    let fd_sym := toSymbolicFunDecl fd
    let bMap_p := bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks)
    let bMap_pl := bindBMap bMap_p ((fd_sym.locals.map Prod.fst).zip localBlocks')
    let bMap := fun x' => if x' == fd_sym.retVar then some retBlock else bMap_pl x'
    EnvMatchesBMap bMap calleeEnv := by
  intro fd_sym bMap_p bMap_pl bMap x bi hbx
  have hcomp_p : (PL.compileFunDecl fd).params = fd_sym.params.map Prod.fst := by
    simp [PL.compileFunDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hcomp_r : (PL.compileFunDecl fd).retVar = fd_sym.retVar := rfl
  have hcomp_l : (PL.compileFunDecl fd).locals.map Prod.fst = fd_sym.locals.map Prod.fst := by
    simp [PL.compileFunDecl, PL.compileVarDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hb_len' : paramBlocks.length = (fd_sym.params.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hb_len]
  have hl_len' : localBlocks'.length = (fd_sym.locals.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hl_len]
  rw [hcomp_p, hcomp_r, hcomp_l] at hnd henv
  have hnd_list : (((fd_sym.params.map Prod.fst).zip paramBlocks ++
      (fd_sym.retVar, retBlock) :: (fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst).Nodup := by
    simpa [List.map_append, hfst_zip hb_len', hfst_zip hl_len'] using hnd
  rw [henv x, ← bindBMap_eq_lookupVarBlock hnd_list x]
  rw [bindBMap_append, bindBMap]
  dsimp only [bMap, bMap_pl, bMap_p] at hbx
  have hret_not_l : fd_sym.retVar ∉ ((fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst := by
    rw [hfst_zip hl_len']
    simp only [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1
  have hcomm : ∀ (bm : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      fd_sym.retVar ∉ qs.map Prod.fst →
      bindBMap (fun y => if y == fd_sym.retVar then some retBlock else bm y) qs x =
        if x == fd_sym.retVar then some retBlock else bindBMap bm qs x := by
    intro bm qs hnot; induction qs generalizing bm with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, b⟩
      have hy_ne : y ≠ fd_sym.retVar := fun h => hnot (h ▸ .head _)
      simp only [bindBMap]
      have hfn : (fun x' => if x' == y then some b else if x' == fd_sym.retVar then some retBlock else bm x') =
          (fun x' => if x' == fd_sym.retVar then some retBlock else if x' == y then some b else bm x') := by
        funext x'
        by_cases hr : x' == fd_sym.retVar
        · have heq := beq_iff_eq.mp hr; subst heq
          have hny : (fd_sym.retVar == y) = Bool.false := beq_false_of_ne hy_ne.symm
          simp [hny]
        · simp [hr]
      rw [hfn, ih _ (fun hm => hnot (.tail _ hm))]
  rw [hcomm bMap_p _ hret_not_l, hbx]

abbrev entryBMap (fd_sym : FunDecl) (paramBlocks localBlocks' : List PL.BlockId)
    (retBlock : PL.BlockId) : Var → Option PL.BlockId :=
  fun x' => if x' == fd_sym.retVar then some retBlock
    else bindBMap (bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks))
      ((fd_sym.locals.map Prod.fst).zip localBlocks') x'

private theorem tyMatchesLLBC_dataValHasTy {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) :
    DataValHasTy hv (eraseTyData τ) := by
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hsm₀) (ih₁ hsm₁)
  | left _ _ ih => exact .inl (ih hsm)
  | right _ _ ih => exact .inr (ih hsm)
  | @adt s s_llbc _ _ _ _ heq hmv _ =>
    cases heq; exact .adt rfl hmv
  | «mut» _ hp => exact hp.valHasType
  | mutProj _ _ hs => exact hs.valHasType
  | @shr ρ τ₀ ℓ hv₀ hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases hsm with
    | cons hx _ =>
      have hxt := hx.2.2.1
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hxt
      exact hxt.valHasType
  | shrProj _ _ hty => exact hty

private theorem forall₂_dataValHasTy_of_tyMatchesLLBC
    {ps : List (Var × Ty)} {vls : List LLBC.Val} {hvs : List DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hlen_l : vls.length = ps.length) (hlen_h : hvs.length = ps.length)
    (htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vls.zip hvs))
    (hsm : ShrTokMatch xs ((ps.zip (vls.zip hvs)).flatMap fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)) :
    List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) (ps.map Prod.snd) hvs := by
  induction ps generalizing vls hvs xs with
  | nil =>
    cases hvs with | nil => exact .nil | cons _ _ => simp at hlen_h
  | cons p ps ih =>
    cases vls with | nil => simp at hlen_l | cons vl vls =>
    cases hvs with | nil => simp at hlen_h | cons hv hvs =>
    cases htm with | cons htm₀ htm₁ =>
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .cons (tyMatchesLLBC_dataValHasTy htm₀ hsm₀)
      (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm₁ hsm₁)

/-- Body-level function precondition matching `StmtSound.funSpecPre` without the outer `▷`
    on the semantic `wpMWith` (stripped by `lwp_call_invoke` in `prog_fnSpecs_sound`). -/
def funSpecPreBody {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) : IProp GF :=
  iprop(∃ (f_sem : FnSem Eff),
    ⌜fnEnv i.fnName = some f_sem ∧
      i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
      List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
      ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)⌝ ∗
    ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
      ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
    rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    LeanDev.ITree.Iris.wpMWith E i.Φ_panic (f_sem i.arg_hvs) i.Ψ_itree)

theorem initSym_entry_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {prog : Prog} {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_sem : fnEnv i.fnName = some f_sem)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {Ω₀ : State} {e_body : ContITree Eff (FnRetData Eff)}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hregs : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hsem_eq : ∀ args : EraseTuple ((toSymbolicFunDecl fd).params.map Prod.snd),
      f_sem (toDataTuple ((toSymbolicFunDecl fd).params.map Prod.snd) args) =
        initSymWrapITree (toSymbolicFunDecl fd) absIds paramVals Ω₀.abs e_body
          (toDataTuple ((toSymbolicFunDecl fd).params.map Prod.snd) args))
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = i.arg_pls.length)
    (hl_len : localBlocks'.length = (PL.compileFunDecl fd).locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreBody γt E fnEnv i -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf)) (syms : List InitSymLeaf)
            (symBs : List InitSymBLeaf)
            (A_out : RegionVar → List Val × List AbsProj) (ρ₀ : SemEnv Eff),
          ⌜InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs i.shrArgs
              muts paramShrs syms symBs ∧
            (∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) ∧
            (∀ σ, AbsMap.containsSym A_ext σ → ¬ AbsMap.containsSym A_out σ) ∧
            (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
              ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                  fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
                absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
                  concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                    fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs) ∧
            (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
              absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
                rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
                  concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
                    fun q => adtShrSlotsAt r q.1.2 q.2)) ∧
            EnvMatchesBMap (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock) calleeEnv ∧
            ReorgWF Ω₀ ρ₀⌝ ∗
          OwnStateFrameAt γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
            (shrExtFullFold paramShrs.flatten)
            (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₀ ρ₀
            (initExtSymCtx symBs) ∗
          LeanDev.ITree.Iris.wpMWith E i.Φ_panic (e_body ρ₀) i.Ψ_itree) := by
  let fd_sym := toSymbolicFunDecl fd
  let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
  obtain ⟨_, _, hnd_pl⟩ := InitSym.nodup_plCompileFunDecl hinit
  have hlen_p_sym : fd_sym.params.length = fd.params.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_l_sym : fd_sym.locals.length = fd.locals.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_pls : i.arg_pls.length = fd_sym.params.length := by
    dsimp only [fd_sym]; rw [← hi_fd]; exact i.hlen_pls
  have hb_len_f : paramBlocks.length = fd.params.length := hb_len.trans (hlen_pls.trans hlen_p_sym)
  have hl_len_f : localBlocks'.length = fd.locals.length := by
    simpa [PL.compileFunDecl] using hl_len
  have hbmap_env : EnvMatchesBMap bMap calleeEnv :=
    bMap_entry_matches_calleeEnv hnd_pl hb_len_f hl_len_f henv
  obtain ⟨hwf₀, hu₀, hclean₀⟩ := InitSym.partialWF_and_loanShr hinit hnested
  obtain ⟨henv_bor₀, hshr_bor₀⟩ := InitSym.borrowsHaveLoan hinit hregs
  cases hinit with
  | mkNested hne => exact absurd hnested hne
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself =>
    rename_i A_out A_in
    have h_init : InitSym fd_sym absIds A_ext paramVals (fd_sym.initSymState paramVals A_in) :=
      .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hnested' hself
    iintro Hpre Hret_sz Hret_sl Hblocks
    unfold funSpecPreBody
    icases Hpre with ⟨%f_sem', ⟨%hfind_sem', %hl_len, %hh_len, %htm, %hsm⟩, Hargs, Hraw, Hwp⟩
    have hfsem_eq : f_sem' = f_sem := Option.some.inj (hfind_sem'.symm.trans hfind_sem)
    irevert Hwp; rw [hfsem_eq]; iintro Hwp
    rw [hi_fd] at hl_len hh_len htm hsm
    obtain ⟨muts, paramShrs, syms, symBs, hb, hpmut_ext, hpshr_ext, halloc⟩ :=
      InitParamsBundle.exists_of_projOutputList (GF := GF) (γt := γt) hext hparams hl_len hh_len htm hsm
    have hpin₀ := InitSym.extSymCtxPin_of_mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hnested' hself hregs hb
    have hproj₀ := InitSym.stateProjWF_of_mk hlenAbs hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hnested' hself hb
    have hS_param : ∀ b ∈ symBs, initSymCtx symBs b.σ = some b.real := fun b hb_m =>
      initSymCtx_apply_param hb.symBs_nodup hb_m
    have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → initSymCtx symBs b.σ_ext = some b.real :=
      fun b hb_m hb_own =>
        (hpin₀ b.σ_ext b.real (initExtSymCtx_apply_of_mem hb.symBs_ext_nodup hb_m hb_own)).2.2.2
    obtain ⟨_, _, _, hA_eq_Ω₀, hfind_out, hfind_inv⟩ :=
      initSym_findSharedLoan_props h_init hnested' hA_in hparams hb hregs
    have hexp : ∀ e ∈ paramShrs.flatten,
        (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
          some (Val.mkSym e.σ e.τ) := fun e he => by
      rw [FunDecl.initSymState_abs, hA_eq_Ω₀ e.ℓ_out]; exact hfind_out e he
    have hnd_p : (fd_sym.params.map Prod.fst).Nodup := by
      simp only [List.nodup_cons, List.nodup_append] at hnodupVars; exact hnodupVars.2.1
    let ρ₀ : SemEnv Eff := initSymEnv fd_sym absIds paramVals (fd_sym.initSymState paramVals A_in).abs i.arg_hvs
    obtain ⟨hsym_ρ, hback_ρ, hpar_ρ⟩ := initSym_rho0_props (Eff := Eff) hb hnd_p hh_len hexp
    icases (PL.Iris.ownBlocks_append _ _).mp $$ Hblocks with ⟨Hp_blocks, Hl_blocks⟩
    imod (register_param_blocks hb_len (hl_len.trans hlen_pls.symm)) $$ Hp_blocks Hargs with Hp_vars
    have hcomp_l_eq : (PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 PL.Cell.bot) =
        fd.locals.map (fun p => List.replicate p.2.sizeof PL.Cell.bot) := by
      simp [PL.compileFunDecl, PL.compileVarDecl, List.map_map, Function.comp_def]
    irevert Hl_blocks; rw [hcomp_l_eq]; iintro Hl_blocks
    imod (register_bot_blocks hl_len_f) $$ Hl_blocks with Hl_vars
    have hret_ty_eq : toLLBCTy fd_sym.retTy = fd.retTy := toLLBCTy_toSymbolicTy_eq fd.retTy
    irevert Hret_sz Hret_sl; rw [← hret_ty_eq]; iintro Hret_sz Hret_sl
    imod (LLBC.Iris.llbcThread_register_block_bot (τ := toLLBCTy fd_sym.retTy)) $$
      Hret_sz Hret_sl with Hret_var
    obtain ⟨fe_p, Hst_p_ent⟩ := initSym_ownState_params (GF := GF) (Eff := Eff) (γt := γt) (E := E)
      h_init hnested' hA_in hparams hdisjExtParams hb hregs hS_param hS_ext
      (hb_len_f.trans hlen_p_sym.symm) hl_len hh_len hsym_ρ hback_ρ hpar_ρ halloc
    ihave Hst_p := Hst_p_ent $$ Hp_vars Hraw
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd_sym.params.map Prod.fst).zip paramVals)
    have hnd_loc : (fd_sym.locals.map Prod.fst).Nodup := by
      have h := hnodupVars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.1
    have hdisj_pl : ∀ x ∈ fd_sym.params.map Prod.fst, ∀ y ∈ fd_sym.locals.map Prod.fst, x ≠ y := by
      have h := hnodupVars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.2
    have hnone_loc : ∀ q ∈ fd_sym.locals, Ω_p (.var q.1) = none := fun q hq => by
      dsimp only [Ω_p]
      rw [State.bindVars_apply_of_not_mem _ _ (fun r hr heq => by
        injection heq with heq'
        exact hdisj_pl r.1 (List.of_mem_zip hr).1 q.1 (List.mem_map_of_mem (f := Prod.fst) hq) heq'.symm)]
      rfl
    have hu_p : Ω_p.UniqueLoanShr := fun ℓ => by
      have hv_no_ls : ∀ v ∈ paramVals, v.countLoanShr ℓ = 0 := by
        have go_one : ∀ {τ v A_o}, ProjOutput State.empty τ v A_o → v.countLoanShr ℓ = 0 := by
          intro τ v A_o h₀; induction h₀ <;> simp_all [Val.countLoanShr]
        have go_l : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o → ∀ v ∈ vs, v.countLoanShr ℓ = 0 := by
          intro τs vs A_o hp; induction hp with
          | nil => nofun
          | cons h₀ _ _ ih => intro v hv; exact (List.mem_cons.mp hv).elim (fun h => h ▸ go_one h₀) (fun h => ih v h)
        exact go_l hparams
      have hΩp_env_mem : ∀ {id v}, Ω_p id = some v → v ∈ paramVals := by
        have go : ∀ (Ω : State) (ps : List (Var × Val)),
            (∀ id v, Ω id = some v → v ∈ paramVals) →
            (∀ p ∈ ps, p.2 ∈ paramVals) →
            ∀ id v, (Ω.bindVars ps) id = some v → v ∈ paramVals := by
          intro Ω ps hΩ hps; induction ps generalizing Ω with
          | nil => exact hΩ
          | cons p ps ih =>
            rcases p with ⟨x, u⟩
            refine ih (Ω.set (.var x) u) (fun id' w' hg' => ?_) (fun q hq => hps q (.tail _ hq))
            by_cases hx : id' = .var x
            · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _)
            · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg'
        intro id v hg
        exact go (State.empty.pushAbsList A_in) _
          (fun _ _ h => by simp [State.pushAbsList_apply, State.empty_apply] at h)
          (fun p hp => (List.of_mem_zip hp).2) id v hg
      have hu_eq : ∀ {id v}, Ω_p id = some v → v.countLoanShr ℓ = 0 :=
        fun hg => hv_no_ls _ (hΩp_env_mem hg)
      have habs_le : absSumCnt (Val.countLoanShr ℓ) Ω_p.abs ≤ 1 := by
        have h : Ω_p.abs = (fd_sym.initSymState paramVals A_in).abs := by simp [Ω_p, State.pushAbsList, State.empty]
        rw [h]; exact (hu₀ ℓ).2.2.1
      exact ⟨fun id v hg => by rw [hu_eq hg]; omega, fun _ id₂ _ v₂ _ _ h₂ _ => hu_eq h₂,
        habs_le, fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hu_eq hg] at hp; omega⟩
    have hl_vars_sym : ∀ (ls : List (LLBC.Var × LLBC.Ty)) (bs : List PL.BlockId),
        ([∗list] q ∈ ls.zip bs, (q.2 ↦var[γt] .bot (toLLBCTy (toSymbolicTy q.1.2)))) ⊢@{IProp GF}
        ([∗list] q ∈ (ls.map toSymbolicVarTy).zip bs, (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) := by
      intro ls bs; induction ls generalizing bs with
      | nil => simp only [List.zip_nil_left, List.map_nil]; exact .rfl
      | cons l ls ih =>
        cases bs with
        | nil => simp only [List.zip_nil_right]; exact .rfl
        | cons b bs =>
          simp only [List.map_cons, List.zip_cons_cons, toSymbolicVarTy]
          iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨H0, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [H0]; · iexact H0
          · iapply ih bs $$ Htl
    ihave Hl_vars : ([∗list] q ∈ fd_sym.locals.zip localBlocks', (q.2 ↦var[γt] .bot (toLLBCTy q.1.2))) $$ [Hl_vars]
    · dsimp only [fd_sym, toSymbolicFunDecl]
      iapply hl_vars_sym fd.locals localBlocks' $$ Hl_vars
    obtain ⟨fe_pl, lfe_pl, Hreg_l⟩ := ownStateWith_register_bot_list (GF := GF) (Eff := Eff)
      (hl_len_f.trans hlen_l_sym.symm) hnd_loc hnone_loc hu_p
    ihave Hst_pl := Hreg_l $$ Hst_p Hl_vars
    have hnone_ret : (Ω_p.bindBotVars fd_sym.locals) (.var fd_sym.retVar) = none := by
      have hnd_r := hnodupVars; simp only [List.nodup_cons, List.mem_append, not_or] at hnd_r
      rw [State.bindBotVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
        injection heq with h'; exact hnd_r.1.2 (h' ▸ List.mem_map_of_mem (f := Prod.fst) hq))]
      dsimp only [Ω_p]
      rw [State.bindVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
        injection heq with h'; exact hnd_r.1.1 (h' ▸ (List.of_mem_zip hq).1))]
      rfl
    have hu_pl : (Ω_p.bindBotVars fd_sym.locals).UniqueLoanShr := by
      have go : ∀ (Ω : State) (ls : List (Var × Ty)), Ω.UniqueLoanShr → (Ω.bindBotVars ls).UniqueLoanShr := by
        intro Ω ls hu; induction ls generalizing Ω with
        | nil => exact hu
        | cons l ls ih => exact ih _ (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      exact go Ω_p fd_sym.locals hu_p
    ihave Hst_all := OwnStateWith.register_block_bot fd_sym.retTy hnone_ret hu_pl $$ Hst_pl Hret_var
    irevert Hst_all; rw [← initSymState_eq_pushAbs_first fd_sym paramVals A_in]; iintro Hst_all
    ihave Hfr : OwnStateFrameAt (GF := GF) (Eff := Eff) γt E bMap (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        (fd_sym.initSymState paramVals A_in) ρ₀ (initExtSymCtx symBs) $$ [Hst_all]
    · unfold OwnStateFrameAt
      iexists (initLoanMap muts paramShrs.flatten), (initShrCtx paramShrs.flatten), (initSymCtx symBs),
        (fun _ => none), _, _, (initFracsReq paramShrs.flatten absIds fd_sym.regions),
        (initFracsOut paramShrs.flatten absIds fd_sym.regions),
        (shrOutHalfFold paramShrs.flatten), (paramShrs.flatten.map InitShrLeaf.ℓ_out)
      isplitl []; · ipureintro; exact hpin₀
      · iexact Hst_all
    have habs_sym : ∀ σ τ, (∃ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∃ w ∈ A.vals,
        valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      rintro σ τ ⟨A, hA, w, hw, hwc⟩
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [valContainsSymWithTy] at hwc
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have h_eq : σ = e.σ ∧ τ = e.τ := by
            cases hbor : e.τ.hasBorrows <;>
              simp [Val.mkSym, hbor, valContainsSymWithTy] at hwc
            · exact ⟨hwc.1.symm, hwc.2.symm⟩
            · exact ⟨hwc.1.symm, hwc.2.symm⟩
          rcases h_eq with ⟨rfl, rfl⟩
          obtain ⟨_, _, _, hsym_m, hmatch⟩ := hb.shr_match e he
          obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
          injection hp with h1 h2; injection h2 with _ h3
          refine ⟨e.hv, by rw [← h1, ← h3]; exact hsym_ρ s hs, ?_⟩
          cases hbor : e.τ.hasBorrows
          · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hmatch; exact hmatch.valHasType
          · simp only [hbor, ↓reduceIte] at hmatch; exact hmatch.1.valHasType
        · simp [valContainsSymWithTy] at hwc
    have habs_nr : ∀ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∀ w ∈ A.vals,
        absValNoNestedRef w = Bool.true := by
      intro A hA w hw
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, absValNoNestedRef]
        · rfl
    have habs_np : ∀ A ∈ (fd_sym.initSymState paramVals A_in).abs,
        ∀ p ∈ A.projs, p.isPending = Bool.false := by
      intro A hA p hp
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hp with hp_e | hp_o
      · rw [hb.ext_projs_eq r] at hp_e
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_e; rfl
      · rw [hb.out_projs_eq r] at hp_o
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_o; rfl
    have habs_nw : ∀ A ∈ (fd_sym.initSymState paramVals A_in).abs, A.waitsOn = [] := by
      intro A hA
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA; rfl
    icases ReorgWF.of_frame_and_abs hwf₀ hu₀ hclean₀ (.inr henv_bor₀) hshr_bor₀ habs_sym habs_nr hproj₀ habs_np habs_nw $$
      Hfr with ⟨%hrwf₀, Hfr⟩
    have hwp_eq : f_sem i.arg_hvs = e_body ρ₀ := by
      have hhasTy := forall₂_dataValHasTy_of_tyMatchesLLBC hl_len hh_len htm hsm
      obtain ⟨args_t, hargs_t⟩ := exists_toDataTuple_of_forall2_hasTy hhasTy
      have hsem_apply := hsem_eq args_t
      rw [hargs_t] at hsem_apply
      have hshr_sym : ∀ ℓ w,
          (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) =
            some w → ∃ σ τ', w = .sym σ τ' ∨ w = .symB σ τ' := fun ℓ w hw => by
        rw [FunDecl.initSymState_abs, hA_eq_Ω₀ ℓ] at hw
        obtain ⟨e, _, _, rfl⟩ := hfind_inv ℓ w hw
        cases hbor : e.τ.hasBorrows
        · exact ⟨e.σ, e.τ, .inl (by simp [Val.mkSym, hbor])⟩
        · exact ⟨e.σ, e.τ, .inr (by simp [Val.mkSym, hbor])⟩
      have hfor_init : List.Forall₂
          (fun v_param hv => ValLiveAgreeData (v_param.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
          paramVals i.arg_hvs := by
        have go : ∀ {ps : List (Var × Ty)} {vs : List Val} {A_o : RegionVar → List Val × List AbsProj}
            {vls : List LLBC.Val} {hvs : List DataVal},
            ProjOutputList State.empty (ps.map Prod.snd) vs A_o →
            List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vls.zip hvs) →
            vls.length = ps.length → hvs.length = ps.length →
            List.Forall₂
              (fun v_param hv => ValLiveAgreeData (v_param.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
              vs hvs := by
          intro ps vs A_o vls hvs hp htm' hvl hhl
          induction ps generalizing vs A_o vls hvs with
          | nil =>
            cases hp
            cases hvs with
            | nil => exact .nil
            | cons _ _ => simp at hhl
          | cons p ps ih =>
            cases vls with | nil => simp at hvl | cons vl vls =>
            cases hvs with | nil => simp at hhl | cons hv hvs =>
            cases hp with | cons hp₀ hp₁ _ =>
            cases htm' with | cons ht₀ ht₁ =>
            exact .cons (projOutput_valLiveAgree_expandShrLoans _ hp₀ ht₀ hshr_sym)
              (ih hp₁ ht₁ (Nat.succ.inj hvl) (Nat.succ.inj hhl))
        exact go hparams htm hl_len hh_len
      rw [hsem_apply]
      exact initSymWrapITree_eq fd_sym absIds paramVals _ e_body i.arg_hvs hfor_init
    iapply LLBC.Iris.LUpd_intro
    iexists muts, paramShrs, syms, symBs, A_out, ρ₀
    isplitl []
    · ipureintro; exact ⟨hb, fun ℓ hc => (hdisjExtParams ℓ hc).2, fun σ hc => (hdisjExtParamsSym σ hc).2,
        hpmut_ext, hpshr_ext, hbmap_env, hrwf₀⟩
    isplitl [Hfr]; · iexact Hfr
    · rw [← hwp_eq]; iexact Hwp

/-! ## Section 3: Return Epilogue (`finalSym_exit_to_funSpecPost`) -/

private theorem optShrTok_of_le {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ : Loan} {r x : Option ShrFrac} (h : optQpLe r x) :
    optShrTok (GF := GF) γt L S ℓ x ⊢ optShrTok γt L S ℓ r := by
  rw [← optQpAdd_optQpSub_cancel h]
  iintro H
  icases (optShrTok_split γt L S ℓ r (optQpSub x r)).mp $$ H with ⟨Hr, _⟩
  iexact Hr

private theorem shrTokBag_list_append {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) (xs ys : List Loan) :
    shrTokBag (GF := GF) γt L S f (xs ++ ys) ⊣⊢
      shrTokBag γt L S f xs ∗ shrTokBag γt L S f ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons ℓ xs ih =>
    dsimp only [List.cons_append, shrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem shrTokBag_focus_sublist {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {ls_pool ls_sub : List Loan}
    (hnd_pool : ls_pool.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_sub : ls_sub.Nodup) :
    shrTokBag (GF := GF) γt L S f ls_pool ⊢ shrTokBag γt L S f ls_sub := by
  let f_sub : FracMap := fun ℓ => if ℓ ∈ ls_sub then f ℓ else none
  have hmono : ∀ ls, shrTokBag (GF := GF) γt L S f ls ⊢ shrTokBag γt L S f_sub ls := fun ls => by
    induction ls with
    | nil => exact .rfl
    | cons ℓ ls ih =>
      dsimp only [shrTokBag, f_sub]
      split
      · exact BI.sep_mono .rfl ih
      · iintro ⟨_, Htl⟩; isplitl []; · (dsimp only [optShrTok]; ipureintro; trivial)
        · iapply ih $$ Htl
  have heq_sub : shrTokBag (GF := GF) γt L S f_sub ls_sub ⊢ shrTokBag γt L S f ls_sub := by
    have go : ∀ {xs : List Loan}, (∀ ℓ ∈ xs, ℓ ∈ ls_sub) →
        shrTokBag (GF := GF) γt L S f_sub xs ⊢ shrTokBag γt L S f xs := by
      intro xs hxs; induction xs with
      | nil => exact .rfl
      | cons ℓ xs ih =>
        dsimp only [shrTokBag, f_sub]; simp only [hxs ℓ (.head _), ↓reduceIte]
        exact BI.sep_mono .rfl (ih fun ℓ' hm => hxs ℓ' (.tail _ hm))
    exact go fun _ h => h
  have hcov₁ : ∀ ℓ, (f_sub ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
    dsimp only [f_sub] at hs; split at hs; · exact hcov ℓ hs
    · simp at hs
  have hcov₂ : ∀ ℓ, (f_sub ℓ).isSome = Bool.true → ℓ ∈ ls_sub := fun ℓ hs => by
    dsimp only [f_sub] at hs; split at hs; · assumption
    · simp at hs
  exact (hmono ls_pool).trans ((shrTokBag_relist (f := f_sub) hnd_pool hnd_sub hcov₁ hcov₂).1.trans heq_sub)

private theorem shrTokAt_append (r : RegionVar) (xs ys : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    shrTokAt r (xs ++ ys) = shrTokAt r xs ++ shrTokAt r ys := by
  simp [shrTokAt, List.filter_append, List.map_append]

private theorem shrTokAt_map_eq {α : Type} (r : RegionVar) (ρ_of : α → RegionVar)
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

private theorem exit_shr_in_to_req {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool q_req : FracMap}
    {es : List RetShrLeaf}
    (hLS : ∀ e ∈ es, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hle : ∀ e ∈ es, optQpLe (q_req e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac))) :
    shrTokBag (GF := GF) γt L S f_pool (es.map RetShrLeaf.ℓ_ret) ∗
      rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag γt L S q_req (es.map RetShrLeaf.ℓ_ret) := by
  induction es with
  | nil =>
    dsimp only [List.map, shrTokBag, rawShrTokBag]
    iintro ⟨_, _⟩; ipureintro; trivial
  | cons e es ih =>
    dsimp only [List.map, shrTokBag, rawShrTokBag, rawShrTok]
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    iintro ⟨⟨Hp_hd, Hp_tl⟩, ⟨⟨%a_pl, Hshr, Haddr⟩, Hr_tl⟩⟩
    isplitl [Hp_hd Hshr Haddr]
    · iapply optShrTok_of_le (hle e (.head _))
      iapply (optShrTok_split γt L S e.ℓ_ret (f_pool e.ℓ_ret) (some e.q.toShrFrac)).mpr
      isplitl [Hp_hd]; · iexact Hp_hd
      · dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
        rw [← hLe]; isplitl []; · ipureintro; exact hSe
        · iframe Hshr Haddr
    · iapply (ih (fun x hx => hLS x (.tail _ hx)) (fun x hx => hle x (.tail _ hx)))
      iframe Hp_tl Hr_tl

private theorem exit_shr_out_to_raw {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool f_out : FracMap}
    {es : List InitShrLeaf}
    (hLS : ∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hsum : ∀ e ∈ es, optQpAdd (f_pool e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    shrTokBag (GF := GF) γt L S f_pool (es.map InitShrLeaf.ℓ_ext) ∗
      shrTokBag γt L S f_out (es.map InitShrLeaf.ℓ_ext) ⊢
      rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  induction es with
  | nil =>
    dsimp only [List.map, shrTokBag, rawShrTokBag]
    iintro ⟨_, _⟩; ipureintro; trivial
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

private theorem absMutLoanInputs_id_map {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (xs : List (Loan × Ty)) (hvs : List DataVal) :
    absMutLoanInputs (GF := GF) γt id (xs.map fun p => (L p.1, p.2)) hvs ⊢
      absMutLoanInputs γt L xs hvs := by
  induction xs generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons p xs ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs => exact BI.sep_mono .rfl (ih hvs)

private theorem absMutBorrowOutputs_map_id {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ms : List InitMutLeaf}
    (hL : ∀ m ∈ ms, L m.ℓ_ext = m.ℓ_pl) (hvs : List DataVal) :
    absMutBorrowOutputs (GF := GF) γt L (ms.map fun m => (m.ℓ_ext, m.τ)) hvs ⊢
      absMutBorrowOutputs γt id (ms.map fun m => (m.ℓ_pl, m.τ)) hvs := by
  induction ms generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons m ms ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs =>
      simp only [List.map_cons]; dsimp only [absMutBorrowOutputs]; rw [hL m (.head _)]
      exact BI.sep_mono .rfl (ih (fun m' hm' => hL m' (.tail _ hm')) hvs)

private theorem exitAbsEntry_to_concreteAbsInterpProjG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal} {f_bor_ret f_loan_ret f_pool : FracMap}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List RetSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hb_ret : RetProjBundle L S S_sym retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret shrRets muts_ret shrs_ret symBs_ret)
    {id_r : AbsId} {r : RegionVar} {q_req f_out : FracMap} (hasMut : Bool)
    (hret_mut : ∀ hvs, hvs.length = (llbcMutProjSlotsAt r retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret r).2 hvs)
    (hret_shr : rawShrTokBag (GF := GF) γt (shrTokAt r (symBs_ret.flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r retTy v_ret_llbc) ⊢
      absProjShrInputs γt S_sym (A_out_ret r).2)
    (hext_mut : ∀ hvs, hvs.length = ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
      absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
        concreteProjMut γt r ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hext_shr : absProjShrOutputs (GF := GF) γt S_sym (A_ext r).2 ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
        concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (hno_mut : hasMut = Bool.false →
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧
      llbcLoansAt r retTy v_ret_llbc = [] ∧
      ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∧
      llbcMutProjSlotsAt r retTy v_ret_llbc = [])
    (hL_mut : ∀ m ∈ muts, m.ρ = r → L m.ℓ_ext = m.ℓ_pl)
    (hLS_in : ∀ e ∈ paramShrs.flatten, e.ρ = r → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hle_req : ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (q_req e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)))
    (hsum_out : ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac)
    (hshr_pure : (params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    OwnAbsEntry (GF := GF) (Eff := Eff) γt E L S S_sym ρ₁ q_req f_out
      { absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
        projs := (A_out_ret r).2 ++ (A_ext r).2 } ∗
      shrTokBag γt L S f_pool ((shrs_ret.filter (fun e => e.ρ == r)).map RetShrLeaf.ℓ_ret) ∗
      shrTokBag γt L S f_pool ((paramShrs.flatten.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext) ⊢
      ∃ v_back_act,
        ⌜ρ₁.getBack id_r = some v_back_act⌝ ∗
        ConcreteAbsInterpProjG γt E r
          (llbcLoansAt r retTy v_ret_llbc)
          (llbcMutProjSlotsAt r retTy v_ret_llbc)
          (adtShrSlotsAt r retTy v_ret_llbc)
          (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map fun p => (p.1, p.2, none))
          ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          (shrTokAt r shrRets)
          (shrTokAt r shrArgs)
          (if hasMut then v_back_act else unitBackITree)
          Bool.true := by
  let A_r : RegionAbs :=
    { absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
      projs := (A_out_ret r).2 ++ (A_ext r).2 }
  let shrs_ret_r := shrs_ret.filter (fun e => e.ρ == r)
  let shrs_in_r := paramShrs.flatten.filter (fun e => e.ρ == r)
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hb_ret.shrs_nodup
  have hnd_in_r : (shrs_in_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
  have hmut_in_eq : regionAbsLoanMutTys A_r =
      (muts_ret.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ) := by
    dsimp only [regionAbsLoanMutTys, A_r]
    rw [List.flatMap_append, hb_ret.mut_out r]
    have hemp : (A_ext r).1.flatMap activeLoanMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hemp, List.append_nil]
  have hmut_out_eq : regionAbsBorrowMutTys A_r =
      (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, A_r]
    rw [List.flatMap_append, hb.mut_ext r]
    have hemp : (A_out_ret r).1.flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb_ret.out_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeBorrowMutTys]
        · rfl
    rw [hemp, List.nil_append]
  have hlen_loans_eq : (llbcLoansAt r retTy v_ret_llbc).length = A_r.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A_r, hmut_in_eq, hb_ret.mut_llbc r]; simp
  have hlen_bors_eq : ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length = A_r.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A_r, hmut_out_eq, hb.mut_llbc r]; simp
  have hret_no_pb : ∀ p ∈ (A_out_ret r).2, (AbsProj.projBorrowsSlotData? p).isSome = Bool.false := fun p hp => by
    obtain ⟨b, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r p).mp hp; rfl
  have hext_no_pl : ∀ σ τ R, AbsProj.projLoans σ τ R ∈ (A_ext r).2 → False := fun σ τ R hp => by
    rw [hb.ext_projs_eq r] at hp; obtain ⟨_, _, h⟩ := List.mem_map.mp hp; cases h
  have hlen_pm_in : A_r.numInSlots =
      (llbcLoansAt r retTy v_ret_llbc).length + (llbcMutProjSlotsAt r retTy v_ret_llbc).length := by
    rw [RegionAbs.numInSlots_eq, hlen_loans_eq]
    dsimp only [A_r]; rw [List.filterMap_append, List.length_append, hb_ret.projLoans_len r]
    have hnil_ext : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        rw [hb.ext_projs_eq r] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    rw [hnil_ext, List.length_nil, Nat.add_zero]
  have hlen_pm_out : A_r.numOutSlots =
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length +
      ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length := by
    rw [RegionAbs.numOutSlots_eq, hlen_bors_eq]
    dsimp only [A_r]; rw [List.filterMap_append, List.length_append, hb.projBorrows_len r]
    have hnil_ret : (A_out_ret r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨b, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r p).mp hp; rfl
    rw [hnil_ret, List.length_nil, Nat.zero_add]
  have hno_kp : ∀ p ∈ regionAbsBorrowMutTys A_r, absProjKeyPresFor? p.1 A_r.projs = none := by
    have go : ∀ ℓ (ps : List AbsProj), (∀ q ∈ ps, ¬ ∃ a b c, q = .keyPres a b c) →
        absProjKeyPresFor? ℓ ps = none := fun ℓ ps hps => by
      induction ps with
      | nil => rfl
      | cons x xs ih =>
        cases x with
        | keyPres a b c => exact absurd ⟨a, b, c, rfl⟩ (hps _ (.head _))
        | _ => exact ih fun q hq => hps q (.tail _ hq)
    intro p _
    refine go p.1 A_r.projs fun q hq ⟨a, b, c, hqeq⟩ => ?_
    dsimp only [A_r] at hq
    rcases List.mem_append.mp hq with hq_ret | hq_ext
    · obtain ⟨_, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r q).mp hq_ret; cases hqeq
    · rw [hb.ext_projs_eq r] at hq_ext; obtain ⟨_, _, heq⟩ := List.mem_map.mp hq_ext; cases heq.trans hqeq
  have hpmut_in_ent : ∀ hvs,
      hvs.length = ((llbcMutProjSlotsAt r retTy v_ret_llbc) ++ []).length →
      concreteProjMut (GF := GF) γt r ((llbcMutProjSlotsAt r retTy v_ret_llbc) ++ []) hvs ⊢
        absProjMutInputs γt S_sym A_r.projs hvs := fun hvs hlen =>
    concreteProjMut_ent_absProjMutInputs_append (hb_ret.projLoans_len r) hret_mut
      (fun hvs' hlen' => by
        have hnil : hvs' = [] := List.eq_nil_of_length_eq_zero hlen'
        subst hnil
        have hemp := absProjMutInputs_emp_of_noProjLoans (GF := GF) (γt := γt) (S_sym := S_sym) (ps := (A_ext r).2)
          (fun p hp => by rw [hb.ext_projs_eq r] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        iintro _; iapply hemp; ipureintro; trivial)
      hvs hlen
  have hpmut_out_ent : ∀ hvs,
      hvs.length = ([] ++ (params.zip arg_llbcs).flatMap fun q : (Var × Ty) × LLBC.Val => llbcMutProjSlotsAt r q.1.2 q.2).length →
      absProjMutOutputs (GF := GF) γt S_sym A_r.projs hvs ⊢
        concreteProjMut γt r ([] ++ (params.zip arg_llbcs).flatMap fun q : (Var × Ty) × LLBC.Val => llbcMutProjSlotsAt r q.1.2 q.2) hvs :=
    fun hvs hlen =>
      have hlen0 : ((A_out_ret r).2.filterMap AbsProj.projBorrowsSlotData?).length =
          ([] : List (Ty × LLBC.Val)).length := by
        rw [List.filterMap_eq_nil_iff.mpr fun p hp => by
          obtain ⟨b, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r p).mp hp; rfl]; rfl
      absProjMutOutputs_append_ent_concreteProjMut hlen0
        (fun hvs' hlen' => by
          have hnil : hvs' = [] := List.eq_nil_of_length_eq_zero hlen'
          subst hnil
          exact (absProjMutOutputs_emp_of_noProjBorrows hret_no_pb).trans (BI.pure_intro trivial))
        hext_mut hvs hlen
  have hshr_in_ent :
      rawShrTokBag (GF := GF) γt (shrTokAt r (symBs_ret.flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r retTy v_ret_llbc) ⊢
      absProjShrInputs γt S_sym A_r.projs := by
    iintro H
    ihave Hret := hret_shr $$ H
    ihave Hext := absProjShrInputs_emp_of_noProjLoans (GF := GF) (γt := γt) (S_sym := S_sym) hext_no_pl $$ []
    · ipureintro; trivial
    · iapply (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) (A_out_ret r).2 (A_ext r).2).mpr
      iframe Hret Hext
  have hshr_out_ent :
      absProjShrOutputs (GF := GF) γt S_sym A_r.projs ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) := by
    iintro H
    icases (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) (A_out_ret r).2 (A_ext r).2).mp $$ H
      with ⟨_, Hext⟩
    iapply hext_shr $$ Hext
  dsimp only [OwnAbsEntry, InterpAbs, ConcreteAbsInterpProjG]
  iintro ⟨⟨_, %v_back_act, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hlook, %hq_dom⟩,
      Hraw_held, Hpsh_park, Hpmut_park, %_, Hcall_both⟩, Hpool_ret, Hpool_in⟩
  iexists v_back_act
  isplitl []; · ipureintro; exact hlook
  have hcov_in : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret := fun ℓ hs => by
    obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp (hq_dom ℓ hs)
    rcases List.mem_append.mp hw with hw_o | hw_e
    · rcases (hb_ret.out_mem r w).mp hw_o with ⟨e, he, hr_e, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [Val.containsLoanShr, Val.mkSym_containsLoanShr, Bool.or_false, beq_iff_eq] at hwc
        exact hwc ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hr_e⟩)
      · simp [Val.containsLoanShr] at hwc
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hwc
  have hp_in : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup ∧
      ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret := ⟨hnd_ret_r, hcov_in⟩
  have hperm_shr_in := shrTokAt_perm r hb_ret.shrRets_perm
  have hperm_shr_out := shrTokAt_perm r hb.shrArgs_perm
  isplit
  · rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
    · iintro _ _
      imodintro
      rw [hnil]
      isplitl []
      · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
      · iapply (concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false γt r hno_shr); ipureintro; trivial
    · icases BI.and_elim_l $$ Hcall_both with Hrel
      iintro _ ⟨Hshr_in, Hpsi_in⟩
      ihave Hshr_in' : rawShrTokBag γt (shrTokAt r ((shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
          symBs_ret.flatMap RetSymBLeaf.shrRets)) $$ [Hshr_in]
      · iapply (rawShrTokBag_perm hperm_shr_in).mp $$ Hshr_in
      irevert Hshr_in'; rw [shrTokAt_append]; iintro Hshr_in'
      icases (rawShrTokBag_append _ _).mp $$ Hshr_in' with ⟨Hshr_ret, Hshr_symB⟩
      ihave Hshr_req : shrTokBag γt L S q_req (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hpool_ret Hshr_ret]
      · irevert Hshr_ret
        rw [shrTokAt_map_eq r RetShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) shrs_ret]
        iintro Hshr_ret
        iapply (exit_shr_in_to_req (fun e he => hb_ret.shr_LS e (List.mem_filter.mp he).1)
          (fun e he => hle_req e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
        iframe Hpool_ret Hshr_ret
      ihave Hpsi_in' := hshr_in_ent $$ [Hshr_symB Hpsi_in]
      · iframe Hshr_symB Hpsi_in
      imod Hrel $$ %hpure %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_in Hshr_req Hraw_held Hpsh_park Hpsi_in'
        with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpsi_out⟩
      imodintro
      ihave Hraw_p : rawShrTokBag γt (shrTokAt r (paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) $$
          [Hpool_in Hshr_out]
      · rw [shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
        ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
        iapply (exit_shr_out_to_raw
          (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
          (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
        iframe Hpool_in Hshr_out'
      icases hshr_out_ent $$ Hpsi_out with ⟨Hraw_s, Hpsi_fin⟩
      isplitl [Hraw_p Hraw_s]
      · iapply (rawShrTokBag_perm hperm_shr_out).mpr
        rw [shrTokAt_append]
        iapply (rawShrTokBag_append _ _).mpr; iframe Hraw_p Hraw_s
      · iexact Hpsi_fin
  · iintro %loanHVs %Φ_panic %Ψ %hlen_lvs Hwp ⟨Hmut_in, Hpmut_in, Hshr_in, Hpsi_in⟩
    have hlen_in : loanHVs.length = A_r.numInSlots := hlen_lvs.trans hlen_pm_in.symm
    ihave Hshr_in' : rawShrTokBag γt (shrTokAt r ((shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
        symBs_ret.flatMap RetSymBLeaf.shrRets)) $$ [Hshr_in]
    · iapply (rawShrTokBag_perm hperm_shr_in).mp $$ Hshr_in
    irevert Hshr_in'; rw [shrTokAt_append]; iintro Hshr_in'
    icases (rawShrTokBag_append _ _).mp $$ Hshr_in' with ⟨Hshr_ret, Hshr_symB⟩
    ihave Hshr_req : shrTokBag γt L S q_req (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hpool_ret Hshr_ret]
    · irevert Hshr_ret
      rw [shrTokAt_map_eq r RetShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) shrs_ret]
      iintro Hshr_ret
      iapply (exit_shr_in_to_req (fun e he => hb_ret.shr_LS e (List.mem_filter.mp he).1)
        (fun e he => hle_req e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
      iframe Hpool_ret Hshr_ret
    ihave Hpsi_in' := hshr_in_ent $$ [Hshr_symB Hpsi_in]
    · iframe Hshr_symB Hpsi_in
    cases hasMut with
    | true =>
      icases BI.and_elim_r $$ Hcall_both with Hcall
      ihave Hmut_in' : absMutLoanInputs γt L (regionAbsLoanMutTys A_r) (loanHVs.take A_r.numLoansMut) $$ [Hmut_in]
      · rw [hmut_in_eq, ← hlen_loans_eq]
        have hmap_mut : llbcLoansAt r retTy v_ret_llbc =
            ((muts_ret.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).map (fun p => (L p.1, p.2)) := by
          rw [hb_ret.mut_llbc r, List.map_map]; rfl
        irevert Hmut_in; rw [hmap_mut]; iintro Hmut_in
        iapply absMutLoanInputs_id_map γt L _ _ $$ Hmut_in
      ihave Hpmut_in' : absProjMutInputs γt S_sym A_r.projs (loanHVs.drop A_r.numLoansMut) $$ [Hpmut_in]
      · rw [← hlen_loans_eq]
        have hlen_d : (loanHVs.drop (llbcLoansAt r retTy v_ret_llbc).length).length =
            ((llbcMutProjSlotsAt r retTy v_ret_llbc) ++ []).length := by
          rw [List.length_drop, hlen_lvs, List.length_append, List.length_nil]; omega
        irevert Hpmut_in
        rw [← List.append_nil (llbcMutProjSlotsAt r retTy v_ret_llbc)]
        iintro Hpmut_in
        iapply hpmut_in_ent _ hlen_d $$ Hpmut_in
      irevert Hwp; simp only [↓reduceIte]; iintro Hwp
      have hp_call : loanHVs.length = A_r.numInSlots ∧
          (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup ∧
          ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret :=
        ⟨hlen_in, hp_in⟩
      imod Hcall $$ %loanHVs %Φ_panic %Ψ %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_call Hwp
        Hmut_in' Hpmut_in' Hpmut_park Hshr_req Hraw_held Hpsh_park Hpsi_in'
        with ⟨%retHVs, %ls_out, ⟨%hlen_out, %hnd_out, %hcov_out⟩, HΨ, Hmut_out, Hpmut_out, Hshr_out, Hpsi_out⟩
      have hlen_bor : retHVs.length =
          (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map
            fun p => (p.1, p.2, (none : Option (LLBC.Val × ShrList)))).length +
          ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length := by
        rw [hlen_out, hlen_pm_out, List.length_map]
      imodintro
      iexists retHVs
      isplitl []; · ipureintro; exact hlen_bor
      iframe HΨ
      isplitl [Hmut_out]
      · rw [List.length_map, hlen_bors_eq, concreteAbsMutOutputsKP_eq_map_none, hb.mut_llbc r]
        irevert Hmut_out
        rw [absMutBorrowOutputsWithKP_eq_of_noKeyPres hno_kp, hmut_out_eq]
        iintro Hmut_out
        iapply (absMutBorrowOutputs_map_id fun m hm =>
          hL_mut m (List.mem_filter.mp hm).1 (beq_iff_eq.mp (List.mem_filter.mp hm).2)) $$ Hmut_out
      isplitl [Hpmut_out]
      · rw [List.length_map, hlen_bors_eq]
        have hlen_d : (retHVs.drop A_r.numBorrowsMut).length =
            ([] ++ (params.zip arg_llbcs).flatMap fun q : (Var × Ty) × LLBC.Val => llbcMutProjSlotsAt r q.1.2 q.2).length := by
          rw [List.length_drop, hlen_bor, List.length_map, hlen_bors_eq, List.nil_append]; omega
        rw [← List.nil_append ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)]
        iapply hpmut_out_ent _ hlen_d $$ Hpmut_out
      · ihave Hraw_p : rawShrTokBag γt (shrTokAt r (paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) $$
            [Hpool_in Hshr_out]
        · rw [shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
          ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
          iapply (exit_shr_out_to_raw
            (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
            (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
          iframe Hpool_in Hshr_out'
        icases hshr_out_ent $$ Hpsi_out with ⟨Hraw_s, Hpsi_fin⟩
        isplitl [Hraw_p Hraw_s]
        · iapply (rawShrTokBag_perm hperm_shr_out).mpr
          rw [shrTokAt_append]
          iapply (rawShrTokBag_append _ _).mpr; iframe Hraw_p Hraw_s
        · iexact Hpsi_fin
    | false =>
      obtain ⟨hbors_nil, hloans_nil, hpb_nil, hpl_nil⟩ := hno_mut rfl
      have hlvs_nil : loanHVs = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hlen_lvs, hloans_nil, hpl_nil]; rfl)
      subst hlvs_nil
      irevert Hwp
      simp only [Bool.false_eq_true, ↓reduceIte, LeanDev.ITree.Iris.wpMWith, unitBackITree,
        LeanDev.ITree.Iris.wpWith_ret]
      iintro Hwp
      imod Hwp with HΨ
      rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
      · imodintro
        iexists ([] : List DataVal)
        isplitl []; · ipureintro; simp [hbors_nil, hpb_nil]
        isplitl [HΨ]; · iexact HΨ
        isplitl []; · rw [hbors_nil, List.map_nil, List.take_nil]; dsimp only [concreteAbsMutOutputsKP]; ipureintro; trivial
        isplitl []; · rw [hbors_nil, hpb_nil, List.map_nil, List.length_nil, List.drop_zero]; dsimp only [concreteProjMut]; ipureintro; trivial
        isplitl []
        · rw [hnil]; dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
        · iapply (concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false γt r hno_shr); ipureintro; trivial
      · icases BI.and_elim_l $$ Hcall_both with Hrel
        imod Hrel $$ %hpure %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_in Hshr_req Hraw_held Hpsh_park Hpsi_in'
          with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpsi_out⟩
        imodintro
        iexists ([] : List DataVal)
        isplitl []; · ipureintro; simp [hbors_nil, hpb_nil]
        isplitl [HΨ]; · iexact HΨ
        isplitl []; · rw [hbors_nil, List.map_nil, List.take_nil]; dsimp only [concreteAbsMutOutputsKP]; ipureintro; trivial
        isplitl []; · rw [hbors_nil, hpb_nil, List.map_nil, List.length_nil, List.drop_zero]; dsimp only [concreteProjMut]; ipureintro; trivial
        · ihave Hraw_p : rawShrTokBag γt (shrTokAt r (paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) $$
              [Hpool_in Hshr_out]
          · rw [shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
            ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
            iapply (exit_shr_out_to_raw
              (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
              (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
            iframe Hpool_in Hshr_out'
          icases hshr_out_ent $$ Hpsi_out with ⟨Hraw_s, Hpsi_fin⟩
          isplitl [Hraw_p Hraw_s]
          · iapply (rawShrTokBag_perm hperm_shr_out).mpr
            rw [shrTokAt_append]
            iapply (rawShrTokBag_append _ _).mpr; iframe Hraw_p Hraw_s
          · iexact Hpsi_fin

private theorem exitAbsList_to_concreteAbsInterpProjG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal} {f_bor_ret f_loan_ret f_pool : FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {ls_pool : List Loan}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List RetSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hb_ret : RetProjBundle L S S_sym retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret shrRets muts_ret shrs_ret symBs_ret)
    {absIds : List AbsId} {regions : List RegionVar} (hasMut : Bool)
    (hlen : absIds.length = regions.length) (hnd_reg : regions.Nodup)
    (hnd_pool : ls_pool.Nodup) (hcov_pool : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_mut : ∀ r hvs, hvs.length = (llbcMutProjSlotsAt r retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret r).2 hvs)
    (hret_shr : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r (symBs_ret.flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r retTy v_ret_llbc) ⊢
      absProjShrInputs γt S_sym (A_out_ret r).2)
    (hext_mut : ∀ r hvs, hvs.length = ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
      absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
        concreteProjMut γt r ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hext_shr : ∀ r, absProjShrOutputs (GF := GF) γt S_sym (A_ext r).2 ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
        concreteProjShr γt r ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (hno_mut : hasMut = Bool.false → ∀ r,
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧
      llbcLoansAt r retTy v_ret_llbc = [] ∧
      ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∧
      llbcMutProjSlotsAt r retTy v_ret_llbc = [])
    (hL_mut : ∀ m ∈ muts, L m.ℓ_ext = m.ℓ_pl)
    (hLS_in : ∀ e ∈ paramShrs.flatten, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hle_req : ∀ (id_r : AbsId) (r : RegionVar), (id_r, r) ∈ absIds.zip regions →
      ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (fracsAbsReq id_r e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)))
    (hsum_out : ∀ (id_r : AbsId) (r : RegionVar), (id_r, r) ∈ absIds.zip regions →
      ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac)
    (hshr_pure : (params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    OwnAbsList (GF := GF) (Eff := Eff) γt E L S S_sym ρ₁ fracsAbsReq fracsAbsOut
      ((absIds.zip regions).map fun (id_r, r) =>
        { absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
          projs := (A_out_ret r).2 ++ (A_ext r).2 }) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ backHVs_act,
        ⌜List.Forall₂ (fun id hv => ρ₁.getBack id = some hv) absIds backHVs_act⌝ ∗
        ([∗list] p ∈ regions.zip (if hasMut then backHVs_act else regions.map fun _ => unitBackITree),
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 retTy v_ret_llbc)
            (adtShrSlotsAt p.1 retTy v_ret_llbc)
            (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map fun x => (x.1, x.2, none))
            ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets)
            (shrTokAt p.1 shrArgs) p.2 Bool.true) := by
  let sliceOf (r : RegionVar) : List Loan :=
    (shrs_ret.filter (fun e => e.ρ == r)).map RetShrLeaf.ℓ_ret ++
    (paramShrs.flatten.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext
  have hnd_one : ∀ r, (sliceOf r).Nodup := fun r => by
    refine List.nodup_append.mpr ⟨(List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hb_ret.shrs_nodup,
      (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup, fun _ ha _ hc heq => ?_⟩
    obtain ⟨er, her, rfl⟩ := List.mem_map.mp ha; obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp hc
    exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq
  have hdisj_two : ∀ {r₁ r₂ : RegionVar}, r₁ ≠ r₂ → ∀ x ∈ sliceOf r₁, ∀ y ∈ sliceOf r₂, x ≠ y := by
    intro r₁ r₂ hne x hx y hy heq; subst heq
    rcases List.mem_append.mp hx with hx_r | hx_i <;> rcases List.mem_append.mp hy with hy_r | hy_i
    · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx_r; obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hy_r
      have h1 := list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup (List.mem_filter.mp he₁).1
      rw [← heq, list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup (List.mem_filter.mp he₂).1] at h1
      exact hne ((beq_iff_eq.mp (List.mem_filter.mp he₁).2).symm.trans
        ((Option.some.inj h1) ▸ beq_iff_eq.mp (List.mem_filter.mp he₂).2))
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hx_r; obtain ⟨ei, hei, heq⟩ := List.mem_map.mp hy_i
      exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq.symm
    · obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp hx_i; obtain ⟨er, her, heq⟩ := List.mem_map.mp hy_r
      exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq
    · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx_i; obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hy_i
      have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup (List.mem_filter.mp he₁).1
      rw [← heq, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup (List.mem_filter.mp he₂).1] at h1
      exact hne ((beq_iff_eq.mp (List.mem_filter.mp he₁).2).symm.trans
        ((Option.some.inj h1) ▸ beq_iff_eq.mp (List.mem_filter.mp he₂).2))
  have hnd_all : (regions.flatMap sliceOf).Nodup := by
    have go : ∀ {rs : List RegionVar}, rs.Nodup → (rs.flatMap sliceOf).Nodup := by
      intro rs hr; induction rs with
      | nil => exact .nil
      | cons r rs ih =>
        obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hr
        refine List.nodup_append.mpr ⟨hnd_one r, ih hnd_rs, fun x hx y hy => ?_⟩
        obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
        exact hdisj_two (fun heq => hr_not (by subst heq; exact hr')) x hx y hy'
    exact go hnd_reg
  have hstep : OwnAbsList (GF := GF) (Eff := Eff) γt E L S S_sym ρ₁ fracsAbsReq fracsAbsOut
        ((absIds.zip regions).map fun (id_r, r) =>
          { absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
            projs := (A_out_ret r).2 ++ (A_ext r).2 }) ∗
        shrTokBag γt L S f_pool (regions.flatMap sliceOf) ⊢
      ∃ backHVs_act,
        ⌜List.Forall₂ (fun id hv => ρ₁.getBack id = some hv) absIds backHVs_act⌝ ∗
        ([∗list] p ∈ regions.zip (if hasMut then backHVs_act else regions.map fun _ => unitBackITree),
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 retTy v_ret_llbc)
            (adtShrSlotsAt p.1 retTy v_ret_llbc)
            (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map fun x => (x.1, x.2, none))
            ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets)
            (shrTokAt p.1 shrArgs) p.2 Bool.true) := by
    clear ls_pool hnd_pool hcov_pool hnd_all
    unfold OwnAbsList
    induction regions generalizing absIds with
    | nil =>
      cases absIds <;> simp at hlen
      iintro ⟨_, _⟩; iexists []; isplitl []; · ipureintro; exact .nil
      · cases hasMut <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_nil, List.zip_nil_left] <;>
          (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    | cons r rs ih =>
      cases absIds with | nil => simp at hlen | cons id_r ids =>
      obtain ⟨_, hnd_rs⟩ := List.nodup_cons.mp hnd_reg
      simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons]
      iintro ⟨Habs, Hpool_sub⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Habs with ⟨Ha_hd, Ha_tl⟩
      icases (shrTokBag_list_append γt L S f_pool (sliceOf r) (rs.flatMap sliceOf)).mp $$ Hpool_sub
        with ⟨Hp_r, Hp_rs⟩
      icases (shrTokBag_list_append γt L S f_pool _ _).mp $$ Hp_r with ⟨Hp_ret_r, Hp_in_r⟩
      icases (exitAbsEntry_to_concreteAbsInterpProjG hb hb_ret hasMut
        (hret_mut r) (hret_shr r) (hext_mut r) (hext_shr r)
        (fun hf => hno_mut hf r)
        (fun m hm _ => hL_mut m hm) (fun e he _ => hLS_in e he)
        (hle_req id_r r (.head _)) (hsum_out id_r r (.head _)) hshr_pure) $$
        [Ha_hd Hp_ret_r Hp_in_r] with ⟨%vb₀, %hlook₀, Hc₀⟩
      · iframe Ha_hd Hp_ret_r Hp_in_r
      icases (ih (Nat.succ.inj hlen) hnd_rs
        (fun id' r' hm => hle_req id' r' (.tail _ hm))
        (fun id' r' hm => hsum_out id' r' (.tail _ hm))) $$ [Ha_tl Hp_rs] with ⟨%vbs, %hlooks, Hcs⟩
      · iframe Ha_tl Hp_rs
      iexists (vb₀ :: vbs)
      isplitl []; · ipureintro; exact .cons hlook₀ hlooks
      · cases hasMut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons]
          iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hc₀ Hcs
        · simp only [↓reduceIte, List.zip_cons_cons]
          iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hc₀ Hcs
  exact (BI.sep_mono .rfl (shrTokBag_focus_sublist hnd_pool hcov_pool hnd_all)).trans hstep

private theorem unregister_bot_vars_bMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {vars : List (Var × Ty)} {blocks : List PL.BlockId}
    (hlen : blocks.length = vars.length)
    (hnd : (vars.map Prod.fst).Nodup)
    (hget : ∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2))
    (hb : ∀ k (hv : k < vars.length) (hb_k : k < blocks.length), bMap (vars[k]'hv).1 = some (blocks[k]'hb_k))
    (hu : Ω.UniqueLoanShr) :
    OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ vs_llbc,
        ⌜blocks.length = vs_llbc.length ∧ ∀ v ∈ vs_llbc, v.hasOuterLoan = Bool.false⌝ ∗
        ([∗list] q ∈ blocks.zip vs_llbc, (q.1 ↦var[γt] q.2)) ∗
        OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (vars.foldl (fun acc p => acc.erase (.var p.1)) Ω) ρ := by
  induction vars generalizing Ω blocks with
  | nil =>
    cases blocks <;> simp at hlen
    simp only [List.zip_nil_left, List.foldl_nil]
    iintro Hst; iexists []; isplitl []; · ipureintro; exact ⟨rfl, by nofun⟩
    isplitl []; · (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    · iexact Hst
  | cons p vs ih =>
    cases blocks with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hu' : (Ω.erase (.var x)).UniqueLoanShr := fun ℓ => (hu ℓ).of_erase (.var x)
    iintro Hst
    icases OwnStateWith.unregister_block (hget (x, τ) (.head _)) hu rfl $$ Hst with ⟨Hvar, Hst'⟩
    unfold OwnVarEntry OwnValLoanFrac
    icases Hvar with ⟨%bi', %v_llbc, %_, ⟨%hb₀, %_⟩, Hbi, %τ_llbc, %hv_eq, %_, %_, %_⟩
    have hbi_eq : bi' = bi := by
      have h0 := hb 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      exact Option.some.inj (hb₀.symm.trans h0)
    subst hbi_eq hv_eq
    icases (ih (Nat.succ.inj hlen) hnd_vs hget_vs
      (fun k hv hb_k => hb (k + 1) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ hb_k)) hu') $$ Hst'
      with ⟨%vs_tl, ⟨%hlen_tl, %hloan_tl⟩, Hbs, Hst_fin⟩
    simp only [List.foldl_cons]
    iexists (LLBC.Val.bot τ_llbc :: vs_tl)
    isplitl []
    · ipureintro; exact ⟨congrArg Nat.succ hlen_tl,
        fun v hv => (List.mem_cons.mp hv).elim (fun h => by subst h; rfl) (hloan_tl v)⟩
    isplitl [Hbi Hbs]
    · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hbi Hbs
    · iexact Hst_fin

private theorem entryBMap_props {fd_sym : FunDecl} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hnd : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_len : localBlocks'.length = fd_sym.locals.length) :
    let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
    let vars := fd_sym.params ++ fd_sym.locals
    let blocks := paramBlocks ++ localBlocks'
    bMap fd_sym.retVar = some retBlock ∧
    ∀ k (hv : k < vars.length) (hb_k : k < blocks.length),
      bMap (vars[k]'hv).1 = some (blocks[k]'hb_k) := by
  intro bMap vars blocks
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnd
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hlvb_get : ∀ {xs : List Var} {bs : List PL.BlockId}, xs.Nodup → bs.length = xs.length →
      ∀ k (hx : k < xs.length) (hb_k : k < bs.length), PL.lookupVarBlock (xs.zip bs) (xs[k]'hx) = some (bs[k]'hb_k) := by
    intro xs bs hnd_x hl; induction xs generalizing bs with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      cases bs with | nil => simp at hl | cons b bs =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd_x
      intro k hx hb_k; cases k with
      | zero => simp [PL.lookupVarBlock]
      | succ k =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
        have hne : (xs[k]'(Nat.lt_of_succ_lt_succ hx) == x) = Bool.false :=
          beq_false_of_ne fun h => hx_not (h ▸ List.getElem_mem _)
        rw [hne]; exact ih hnd_xs (Nat.succ.inj hl) k _ _
  refine ⟨by simp [bMap, entryBMap], fun k hv hb_k => ?_⟩
  have hmem_k : (vars[k]'hv).1 ∈ fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst := by
    rw [← List.map_append]; exact List.mem_map.mpr ⟨vars[k]'hv, List.getElem_mem _, rfl⟩
  have hne_ret : ((vars[k]'hv).1 == fd_sym.retVar) = Bool.false :=
    beq_false_of_ne fun h => hr_not (h ▸ hmem_k)
  dsimp only [bMap, entryBMap]; rw [hne_ret]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← bindBMap_append, ← List.zip_append (by simp [hb_len])]
  have hlen_all : blocks.length = (vars.map Prod.fst).length := by simp [vars, blocks, hb_len, hl_len]
  have hnd_zip : (((fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst).zip blocks).map Prod.fst).Nodup := by
    rw [hfst_zip (by simp [blocks, hb_len, hl_len])]; exact hnd_pl
  rw [bindBMap_eq_lookupVarBlock hnd_zip]
  rw [← List.map_append]
  have hget_map : (vars[k]'hv).1 = (vars.map Prod.fst)[k]'(by simp [hv]) := (List.getElem_map _).symm
  rw [hget_map]
  exact hlvb_get (by rwa [List.map_append]) hlen_all k _ hb_k

private theorem finalSym_foldl_erase_props {fd_sym : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State} {v_out : Val}
    (hinit : InitSym fd_sym absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁)
    (hret_get : Ω₁ (.var fd_sym.retVar) = some v_out) :
    let vars := fd_sym.params ++ fd_sym.locals
    let Ω_rem := vars.foldl (fun acc p => acc.erase (.var p.1)) Ω₁
    (∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2)) ∧
    Ω_rem (.var fd_sym.retVar) = some v_out ∧
    Ω_rem.abs = Ω₁.abs ∧
    (∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar)) := by
  intro vars Ω_rem
  have hnd := InitSym.nodup_vars hinit
  obtain ⟨hr_not, _⟩ := List.nodup_cons.mp hnd
  have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
      (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
        if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
    intro qs Ω id; induction qs generalizing Ω with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
      by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
      · simp [hmem]
      · simp only [hmem, or_false]
        by_cases heq : id = .var q.1
        · subst heq; simp [State.erase_apply]
        · simp [heq, State.erase_apply, beq_false_of_ne heq]
  have habs_eq : Ω_rem.abs = Ω₁.abs := by
    have go : ∀ (qs : List (Var × Ty)) (Ω : State),
        (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω).abs = Ω.abs := by
      intro qs Ω; induction qs generalizing Ω with
      | nil => rfl
      | cons _ qs ih => exact ih _
    exact go vars Ω₁
  have hret_rem : Ω_rem (.var fd_sym.retVar) = some v_out := by
    rw [herase_list]
    have hnot : Ident.var fd_sym.retVar ∉ vars.map fun p => Ident.var p.1 := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      injection heq with heq'
      exact hr_not (heq' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp [hnot, hret_get]
  refine ⟨fun p hp => (List.mem_append.mp hp).elim
    (FinalSym.lookup?_param_bot hinit hfinal) (FinalSym.lookup?_local_bot hinit hfinal),
    hret_rem, habs_eq, fun fracsEnv => ?_⟩
  rw [foldEnvFrac_delete fracsEnv hret_rem]
  have hdel_empty : foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω_rem.env (.var fd_sym.retVar)) fracsEnv =
      FracMap.empty := by
    unfold foldEnvFrac
    have hnil : Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.delete (M := StateF) Ω_rem.env (.var fd_sym.retVar)) = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨id', u'⟩ hm => ?_
      have hg := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      by_cases hr : id' = .var fd_sym.retVar
      · subst hr; rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := StateF) rfl] at hg; cases hg
      · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := StateF) (Ne.symm hr)] at hg
        have hg' : Ω_rem id' = some u' := hg
        rw [herase_list] at hg'
        split at hg'
        · cases hg'
        · rename_i hnot_v
          cases id' with
          | unnamed u => rw [FinalSym.lookup?_unnamed_none hfinal u] at hg'; cases hg'
          | var x =>
            have hx_ne : x ≠ fd_sym.retVar := fun h => hr (congrArg _ h)
            have hxp : x ∉ fd_sym.params.map Prod.fst := fun hm_p => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_p
              exact hnot_v (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)
            have hxl : x ∉ fd_sym.locals.map Prod.fst := fun hm_l => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_l
              exact hnot_v (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)
            rw [FinalSym.lookup?_other hfinal hx_ne hxp hxl] at hg'; cases hg'
    rw [hnil]; rfl
  rw [hdel_empty, FracMap.add_empty]

private theorem ownAbsList_extract_fout_dom {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) :
    OwnAbsList (GF := GF) (Eff := Eff) γt E L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsList γt E L S S_sym ρ fracsReq fracsOut abs ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ⌝ := by
  unfold OwnAbsList
  induction abs with
  | nil =>
    iintro H; isplitl [H]; · iexact H
    · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    have hA_dom : OwnAbsEntry (GF := GF) (Eff := Eff) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
        ⌜∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      unfold OwnAbsEntry InterpAbs; iintro ⟨_, %_, %_, %_, %_, %_, _, _, _, %hf, _⟩; ipureintro; exact hf
    icases hA_dom $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) (r : RegionVar) (v_l : LLBC.Val) :
    llbcLoansAt r τ v_l = [] := by
  induction τ generalizing v_l with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v_l <;> simp [llbcLoansAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => simp [Ty.hasMutBorrows] at h
  | bool | int | unit | rawPtr _ _ | adt _ | unsafeCell _ _ | sum _ _ _ _ | ref _ _ _ => cases v_l <;> rfl

private theorem finalSym_absFrac_values
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_bor_ret f_loan_ret : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List RetSymBLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hb_ret : RetProjBundle L S S_sym retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret shrRets muts_ret shrs_ret symBs_ret)
    {absIds : List AbsId} {regions : List RegionVar} {fracsAbsOut : AbsId → FracMap}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hfout_dom : ∀ A ∈ ((absIds.zip regions).map fun (id_r, r) =>
      ({ absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
         projs := (A_out_ret r).2 ++ (A_ext r).2 } : RegionAbs)),
      ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ) :
    let A_sig := (absIds.zip regions).map fun (id_r, r) =>
      ({ absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
         projs := (A_out_ret r).2 ++ (A_ext r).2 } : RegionAbs)
    (∀ e_r ∈ shrs_ret, foldAbsFrac A_sig fracsAbsOut e_r.ℓ_ret = none) ∧
    (∀ e_i ∈ paramShrs.flatten, retShrFold shrs_ret e_i.ℓ_ext = none) ∧
    (∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∀ e_i ∈ paramShrs.flatten, e_i.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e_i.ℓ_ext = fracsAbsOut id_r e_i.ℓ_ext) := by
  intro A_sig
  have hnone_of : ∀ {As : List RegionAbs} {ℓ : Loan},
      (∀ B ∈ As, fracsAbsOut B.absId ℓ = none) → foldAbsFrac As fracsAbsOut ℓ = none := by
    intro As ℓ hall; induction As with
    | nil => rfl
    | cons B Bs ih => simp [foldAbsFrac_cons, FracMap.add_apply, hall B (.head _), ih (fun C hC => hall C (.tail _ hC)), optQpAdd]
  have hA_nd : (A_sig.map RegionAbs.absId).Nodup := by
    have : A_sig.map RegionAbs.absId = absIds := by
      dsimp only [A_sig]; rw [List.map_map]
      have go : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => simp
        | cons x xs ih => cases ys with | nil => simp at hl | cons _ ys => simp [ih (Nat.succ.inj hl)]
      exact go hlen
    rwa [this]
  have hzip_inj_r : ∀ {xs : List AbsId} {ys : List RegionVar},
      xs.length = ys.length → xs.Nodup → ys.Nodup →
      ∀ {id₁ id₂ : AbsId} {r : RegionVar}, (id₁, r) ∈ xs.zip ys → (id₂, r) ∈ xs.zip ys → id₁ = id₂ := by
    intro xs ys; induction ys generalizing xs with
    | nil => intro _ _ _ _ _ _ h₁; simp at h₁
    | cons r₀ rs ih =>
      intro hl hnd_x hnd_y id₁ id₂ r h₁ h₂
      cases xs with | nil => simp at hl | cons a₀ as_tl =>
      obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_y
      obtain ⟨_, hnd_as⟩ := List.nodup_cons.mp hnd_x
      rcases List.mem_cons.mp h₁ with h₁_eq | h₁_tl <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂_tl
      · cases h₁_eq; cases h₂_eq; rfl
      · cases h₁_eq; exact absurd (List.of_mem_zip h₂_tl).2 hr_not
      · cases h₂_eq; exact absurd (List.of_mem_zip h₁_tl).2 hr_not
      · exact ih (Nat.succ.inj hl) hnd_as hnd_rs h₁_tl h₂_tl
  have hfold_unique : ∀ {As : List RegionAbs} {A : RegionAbs} {ℓ : Loan},
      (As.map RegionAbs.absId).Nodup → A ∈ As →
      (∀ B ∈ As, B.absId ≠ A.absId → fracsAbsOut B.absId ℓ = none) →
      foldAbsFrac As fracsAbsOut ℓ = fracsAbsOut A.absId ℓ := by
    intro As A ℓ hnd_as hA hall; induction As with
    | nil => cases hA
    | cons B Bs ih =>
      obtain ⟨hB_not, hnd_bs⟩ := List.nodup_cons.mp hnd_as
      simp only [foldAbsFrac_cons, FracMap.add_apply]
      rcases List.mem_cons.mp hA with rfl | htl
      · rw [hnone_of fun C hC => hall C (.tail _ hC) fun heq => hB_not (heq ▸ List.mem_map_of_mem hC)]
        cases fracsAbsOut A.absId ℓ <;> rfl
      · have hne : B.absId ≠ A.absId := fun heq => hB_not (heq ▸ List.mem_map_of_mem htl)
        rw [hall B (.head _) hne, ih hnd_bs htl (fun C hC => hall C (.tail _ hC))]
        cases fracsAbsOut A.absId ℓ <;> rfl
  refine ⟨fun e_r her => hnone_of fun B hB => ?_, fun e_i hei => ?_, fun id_r r hz e_i hei hr_eq => ?_⟩
  · have hdom := hfout_dom B hB e_r.ℓ_ret
    obtain ⟨⟨id_b, r_b⟩, _, rfl⟩ := List.mem_map.mp hB
    have hnb : (RegionAbs.mk id_b [r_b] ((A_out_ret r_b).1 ++ (A_ext r_b).1)
        ((A_out_ret r_b).2 ++ (A_ext r_b).2) [] []).containsBorrowShrRes e_r.ℓ_ret = Bool.false := by
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hwo | hwe
      · rcases (hb_ret.out_mem r_b w).mp hwo with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.ext_mem r_b w).mp hwe with ⟨ei, hei, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc; exact hdisj_ri e_r her ei hei hwc
        · simp [Val.containsBorrowShrRes] at hwc
    rw [hnb] at hdom; cases h : fracsAbsOut id_b e_r.ℓ_ret <;> simp_all
  · rw [retShrFold_apply hb_ret.shrs_nodup]
    have hnf : shrs_ret.find? (fun e => e.ℓ_ret == e_i.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun er her hc => hdisj_ri er her e_i hei (beq_iff_eq.mp hc)
    simp [hnf]
  · have hAr_mem : RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
        ((A_out_ret r).2 ++ (A_ext r).2) [] [] ∈ A_sig :=
      List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩
    refine hfold_unique hA_nd hAr_mem fun B hB_m hB_ne => ?_
    have hdom := hfout_dom B hB_m e_i.ℓ_ext
    obtain ⟨⟨id_b, r_b⟩, hzb, rfl⟩ := List.mem_map.mp hB_m
    have hnb : (RegionAbs.mk id_b [r_b] ((A_out_ret r_b).1 ++ (A_ext r_b).1)
        ((A_out_ret r_b).2 ++ (A_ext r_b).2) [] []).containsBorrowShrRes e_i.ℓ_ext = Bool.false := by
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hwo | hwe
      · rcases (hb_ret.out_mem r_b w).mp hwo with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.ext_mem r_b w).mp hwe with ⟨e', he', hr', rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he'
          rw [← hwc, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei] at h1
          have hrb : r_b = r := hr'.symm.trans ((Option.some.inj h1) ▸ hr_eq)
          subst hrb
          exact absurd (hzip_inj_r hlen hnd_abs hnd_reg hzb hz) hB_ne
        · simp [Val.containsBorrowShrRes] at hwc
    rw [hnb] at hdom; cases h : fracsAbsOut id_b e_i.ℓ_ext <;> simp_all

private theorem finalSym_state_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {absIds : List AbsId} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    {Ω₀ Ω' Ω₁ : State} {ρ₁ : SemEnv Eff}
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : InitSym fd_sym absIds A_ext paramVals Ω₀)
    (hnested : fd_sym.nestedInnerRegions = [])
    (hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁)
    (hregs_ret : ∀ ρ ∈ fd_sym.retTy.allRegions, ρ ∈ fd_sym.regions)
    (hb : InitParamsBundle fd_sym.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_loc_len : localBlocks'.length = fd_sym.locals.length)
    (hrwf₁ : ReorgWF Ω₁ ρ₁)
    (hshr_pure : (fd_sym.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    OwnStateFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁ ρ₁
      (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (backHVs_act : List (BackClosure Eff)) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            TyMatchesLLBC fd_sym.retTy v_ret_llbc hv_ret ∧
            ShrTokMatch shrRets (llbcShrLeaves fd_sym.retTy v_ret_llbc hv_ret) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            List.Forall₂ (fun id hv => ρ₁.getBack id = some hv) absIds backHVs_act⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          ([∗list] p ∈ fd_sym.regions.zip
              (if fd_sym.hasMutSignature then backHVs_act
                else fd_sym.regions.map fun _ => unitBackITree),
            ConcreteAbsInterpProjG γt E p.1
              (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 fd_sym.retTy v_ret_llbc)
              (adtShrSlotsAt p.1 fd_sym.retTy v_ret_llbc)
              (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map fun x => (x.1, x.2, none))
              ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true)) := by
  have hnd_vars := InitSym.nodup_vars hinit
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have hnd_reg := InitSym.nodup_regions hinit
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree hdisjExt
  cases hfinal with
  | mkNested hne => exact absurd hnested hne
  | @mk v_out A_out_ret A_sig hret₀ hret' hA_sig hnested' =>
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    have hfinal' : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁_st := .mk hret₀ hret' hA_sig hnested'
    obtain ⟨hb_ret_blk, hb_vars⟩ := entryBMap_props hnd_vars hb_len hl_loc_len
    obtain ⟨hget_vars, hret_rem, habs_rem, hfe_rem⟩ :=
      finalSym_foldl_erase_props hinit hfinal' (FunDecl.finalSymState_retVar fd_sym v_out A_sig)
    have hnd_pl : ((fd_sym.params ++ fd_sym.locals).map Prod.fst).Nodup := by
      rw [List.map_append]; exact (List.nodup_cons.mp hnd_vars).2
    have hlen_pl_blk : (paramBlocks ++ localBlocks').length = (fd_sym.params ++ fd_sym.locals).length := by
      simp [hb_len, hl_loc_len]
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
      %f_pool, %ls_pool, %hpin, Hst₁⟩
    have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own =>
      (hpin b.σ_ext b.real (initExtSymCtx_apply_of_mem hb.symBs_ext_nodup hb_m hb_own)).2.2.2
    have hextr_val : OwnStateWith (GF := GF) (Eff := Eff) γt E L S S_sym uMap
        (entryBMap fd_sym paramBlocks localBlocks' retBlock) fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool (shrExtFullFold paramShrs.flatten) ls_pool
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ⊢
      OwnStateWith γt E L S S_sym uMap
        (entryBMap fd_sym paramBlocks localBlocks' retBlock) fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool (shrExtFullFold paramShrs.flatten) ls_pool
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ∗
      ⌜∀ ℓ v_shr, Ω₁_st.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars v_shr u_pl hv_s S_sym⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      unfold OwnStateWith
      iintro ⟨⟨_, _, _, _, _, _, _, _, _, _, _, %hv, _, _, _⟩, _, _, _, _⟩
      ipureintro; intro ℓ v_shr hf; obtain ⟨u_pl, hv_s, hS, _, hvm⟩ := hv ℓ v_shr hf; exact ⟨u_pl, hv_s, hS, hvm⟩
    icases hextr_val $$ Hst₁ with ⟨Hst₁, %hval₁⟩
    icases unregister_bot_vars_bMap hlen_pl_blk hnd_pl hget_vars hb_vars hrwf₁.uniqueLoanShr $$ Hst₁
      with ⟨%vs_llbc, ⟨%hlen_vs, %hloan_vs⟩, Hbvars, Hst_rem⟩
    unfold OwnStateWith
    icases Hst_rem with ⟨⟨_, _, _, _, %hls_nd, %hcov_pool, _, _, %hshr_a, %hqt, _, _, _, %hL_ext, %hS_ext_map⟩,
      Henv_rem, Habs_rem, Hpool, Hsb_rem⟩
    imod (llbcThread_unregister_blocks (paramBlocks ++ localBlocks') vs_llbc hlen_vs hloan_vs) $$
      Hbvars with ⟨%bvs, %hbvs_fst, Hbvs, _⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hret_rem).1 $$ Henv_rem with ⟨Hret_id, _⟩
    dsimp only [OwnIdEntry]; unfold OwnVarEntry
    icases Hret_id with ⟨%bi_r, %v_ret_llbc, %hv_ret, ⟨%hbi_r, %hρ_ret_fn⟩, Hret_pt, Hv_ret⟩
    have hbi_eq : bi_r = retBlock := Option.some.inj (hbi_r.symm.trans hb_ret_blk)
    subst hbi_eq
    have hshr_val : ∀ r ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ (A_out_ret r).1 →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars (Val.mkSym σ τ') u_pl hv_s S_sym := by
      intro r ℓ σ τ' hm
      obtain ⟨idx_r, hidx_r, hr_eq⟩ := List.getElem_of_mem (hregs_ret r (projOutput_mem_allRegions hret₀ hm))
      have hidx_a : idx_r < absIds.length := hlen_abs.symm ▸ hidx_r
      let A_r : RegionAbs :=
        { absId := absIds[idx_r]'hidx_a, regions := [r],
          vals := (A_out_ret r).1 ++ (A_ext r).1, projs := (A_out_ret r).2 ++ (A_ext r).2 }
      have hA_mem : A_r ∈ Ω₁_st.abs := by
        rw [FunDecl.finalSymState_abs, hA_sig]
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx_r) (by simp [List.length_zip]; omega)
        refine List.mem_map.mpr ⟨(absIds[idx_r]'hidx_a, r), ?_, rfl⟩
        simpa [List.getElem_zip, hr_eq] using hz
      obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem (List.mem_append_left (A_ext r).1 hm)
      have hlook : Ω₁_st.lookup (.abs A_r.absId j) = some (.loanShr ℓ (Val.mkSym σ τ')) := by
        have hfa : Ω₁_st.findAbs? A_r.absId = some A_r :=
          list_find?_unique_key RegionAbs.absId hrwf₁.wf.allUniqueAbs hA_mem
        unfold State.lookup; rw [hfa]; exact List.getElem?_eq_some_iff.mpr ⟨hj, hw_eq⟩
      exact hval₁ ℓ _ (State.findSharedLoanVal?_of_lookup_loanShr (hrwf₁.uniqueLoanShr ℓ) hlook
        (hrwf₁.wf.allUniqueAbs.uniqueAbsIn _))
    ihave Hsb_ret := symRawShrBagOf_split_var hret_rem $$ Hsb_rem
    icases retProjOutput_extract hret₀ hshr_val $$ [Hv_ret Hsb_ret]
      with ⟨%shrRets, %muts_ret, %shrs_ret, %symBs_ret, %hb_ret, Hraw_ret, ⟨%hret_mut, %hret_shr⟩⟩
    · iframe Hv_ret Hsb_ret
    have hft_eq : ∀ ℓ,
        FracMap.add f_pool (FracMap.add
          (foldEnvFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).env) fracsEnv)
          (foldAbsFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs) fracsAbsOut)) ℓ =
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ)
          (foldAbsFrac ((absIds.zip fd_sym.regions).map fun (id_r, r) =>
            ({ absId := id_r, regions := [r], vals := (A_out_ret r).1 ++ (A_ext r).1,
               projs := (A_out_ret r).2 ++ (A_ext r).2 } : RegionAbs)) fracsAbsOut ℓ)) := by
      intro ℓ
      rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, habs_rem, FunDecl.finalSymState_abs, hA_sig]
      rfl
    rw [habs_rem, FunDecl.finalSymState_abs, hA_sig] at hshr_a
    irevert Habs_rem; rw [habs_rem, FunDecl.finalSymState_abs, hA_sig]; iintro Habs_rem
    icases ownAbsList_extract_fout_dom _ $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
    have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext := by
      intro e_r her e_i hei heq
      have h_ext_q : shrExtFullFold paramShrs.flatten e_i.ℓ_ext = some e_i.q.toShrFrac := by
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei]; rfl
      have hncls := (hqt e_i.ℓ_ext e_i.q.toShrFrac h_ext_q).2.1
      obtain ⟨idx_r, hidx_r, hr_eq⟩ := List.getElem_of_mem (hregs_ret e_r.ρ
        (projOutput_mem_allRegions hret₀ ((hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩))))
      have hidx_a : idx_r < absIds.length := hlen_abs.symm ▸ hidx_r
      have hAr_m : RegionAbs.mk (absIds[idx_r]'hidx_a) [e_r.ρ]
          ((A_out_ret e_r.ρ).1 ++ (A_ext e_r.ρ).1)
          ((A_out_ret e_r.ρ).2 ++ (A_ext e_r.ρ).2) [] [] ∈
          ((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs := by
        rw [habs_rem, FunDecl.finalSymState_abs, hA_sig]
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx_r) (by simp [List.length_zip]; omega)
        refine List.mem_map.mpr ⟨(absIds[idx_r]'hidx_a, e_r.ρ), ?_, rfl⟩
        simpa [List.getElem_zip, hr_eq] using hz
      have hcls : ((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).containsLoanShr e_r.ℓ_ret :=
        .inr ⟨_, hAr_m, by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr
            ⟨.loanShr e_r.ℓ_ret (Val.mkSym e_r.σ e_r.τ),
              List.mem_append_left _ ((hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩)),
              by cases hbor : e_r.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]⟩⟩
      exact hncls (heq ▸ hcls)
    obtain ⟨hfa_ret, hrf_in, hfa_in⟩ :=
      finalSym_absFrac_values hb hb_ret hlen_abs hnd_abs hnd_reg hdisj_ri hfout_dom
    have hno_mut : fd_sym.hasMutSignature = Bool.false →
        ∀ r, ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧
          llbcLoansAt r fd_sym.retTy v_ret_llbc = [] ∧
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∧
          llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] := by
      intro hno r
      obtain ⟨_, hno_p, hno_ret⟩ := (FunDecl.hasMutSignature_eq_false_iff fd_sym).mp hno
      refine ⟨List.flatMap_eq_nil_iff.mpr fun q hq => ?_,
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hno_ret r v_ret_llbc,
        List.flatMap_eq_nil_iff.mpr fun q hq => ?_,
        llbcMutProjSlotsAt_eq_nil_of_hasMutBorrows_false (r := r) hno_ret⟩
      · exact llbcLoansAt_eq_nil_of_hasMutBorrows_false
          (Bool.eq_false_iff.mpr (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1)) r q.2
      · exact llbcMutProjSlotsAt_eq_nil_of_hasMutBorrows_false (r := r)
          (Bool.eq_false_iff.mpr (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1))
    have hle_req : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
        ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (fracsAbsReq id_r e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)) := by
      intro id_r r hz e her hr_e
      have hAr_m : RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
          ((A_out_ret r).2 ++ (A_ext r).2) [] [] ∈
          ((absIds.zip fd_sym.regions).map fun (id_r, r) =>
            RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
              ((A_out_ret r).2 ++ (A_ext r).2) [] []) :=
        List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩
      have hcls : (RegionAbs.mk id_r [r] ((A_out_ret r).1 ++ (A_ext r).1)
          ((A_out_ret r).2 ++ (A_ext r).2) [] []).containsLoanShr e.ℓ_ret = Bool.true := by
        dsimp only [RegionAbs.containsLoanShr]
        exact List.any_eq_true.mpr
          ⟨.loanShr e.ℓ_ret (Val.mkSym e.σ e.τ),
            List.mem_append_left _ ((hb_ret.out_mem r _).mpr (.inl ⟨e, her, hr_e, rfl⟩)),
            by cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]⟩
      have hle := hshr_a e.ℓ_ret _ hAr_m hcls
      change optQpLe (fracsAbsReq id_r e.ℓ_ret)
        (optQpAdd (f_pool e.ℓ_ret) (optQpAdd (foldEnvFrac _ fracsEnv e.ℓ_ret) (foldAbsFrac _ fracsAbsOut e.ℓ_ret))) at hle
      rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, retShrFold_apply hb_ret.shrs_nodup,
        list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup her, hfa_ret e her] at hle
      simpa [optQpAdd] using hle
    have hsum_out : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
        ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac := by
      intro id_r r hz e hei hr_e
      have h_ext_q : shrExtFullFold paramShrs.flatten e.ℓ_ext = some e.q.toShrFrac := by
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei]; rfl
      have hft := (hqt e.ℓ_ext e.q.toShrFrac h_ext_q).2.2
      rw [hft_eq e.ℓ_ext, hrf_in e hei, hfa_in id_r r hz e hei hr_e] at hft
      simpa [optQpAdd] using hft
    icases (exitAbsList_to_concreteAbsInterpProjG hb hb_ret fd_sym.hasMutSignature
      hlen_abs hnd_reg hls_nd hcov_pool hdisj_ri hret_mut hret_shr
      (fun r => hpmut_ext r S_sym hS_ext) (fun r => hpshr_ext r S_sym hS_ext)
      hno_mut
      (fun m hm => (hL_ext m.ℓ_ext m.ℓ_pl (hmap_m m hm).2.2.1).2.2.2)
      (fun e he => ⟨(hL_ext e.ℓ_ext e.ℓ_pl (hmap_s e he).2.2.1).2.2.2,
        (hS_ext_map e.ℓ_ext (e.u_pl, e.hv) (hmap_s e he).2.2.2.2.2.2.1).2⟩)
      hle_req hsum_out hshr_pure) $$ [Habs_rem Hpool] with ⟨%backHVs_act, %hbacks, Hconcs⟩
    · iframe Habs_rem Hpool
    have hret_cond : if fd_sym.retTy == .unit then hv_ret = .lit .unit
        else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret := by
      by_cases hu : fd_sym.retTy == .unit
      · have htm := hb_ret.ty_match; rw [beq_iff_eq.mp hu] at htm
        cases htm with | plain _ hp => cases hp; simp [hu]
      · simp [hu, SemEnv.getVar, hρ_ret_fn (ProjOutput.isBot_false hret₀)]
    iapply LLBC.Iris.LUpd_intro
    iexists bvs, v_ret_llbc, hv_ret, backHVs_act, shrRets
    isplitl []
    · ipureintro; exact ⟨hbvs_fst, hb_ret.ty_match, hb_ret.shr_match, hret_cond, hbacks⟩
    isplitl [Hbvs]; · iexact Hbvs
    isplitl [Hret_pt]; · iexact Hret_pt
    isplitl [Hraw_ret]; · iexact Hraw_ret
    · iexact Hconcs

private theorem llbcLoansAt_map_eraseTyData_direct {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v_llbc hv) :
    (llbcLoansAt r τ v_llbc).map (fun p => eraseTyData p.2) = τ.directMutDataTysAt r := by
  induction htm with
  | @plain τ _ _ hnb _ =>
    rw [llbcLoansAt_eq_nil_of_hasBorrows_false (r := r) hnb, List.map_nil, Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false r hnb]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcLoansAt, Ty.directMutDataTysAt, List.map_append, ih₀, ih₁]
  | @«mut» ρ₀ _ _ _ _ _ _ =>
    by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, Ty.directMutDataTysAt, hr]
  | @mutProj ρ₀ _ _ _ _ _ _ _ =>
    by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, Ty.directMutDataTysAt, hr]
  | left _ _ | right _ _ | adt _ _ _ _ | shr _ | shrProj _ _ _ => rfl

private theorem absMutLoanInputs_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (loans : List (LLBC.Loan × Ty)) (loanHVs : List DataVal) :
    absMutLoanInputs (GF := GF) γt L loans loanHVs ⊢
      absMutLoanInputs γt L loans loanHVs ∗
        ⌜List.Forall₂ DataValHasTy loanHVs (loans.map fun p => eraseTyData p.2)⌝ := by
  induction loans generalizing loanHVs with
  | nil =>
    cases loanHVs with
    | nil =>
      iintro _
      isplitl []
      · dsimp only [absMutLoanInputs]; ipureintro; trivial
      · ipureintro; exact .nil
    | cons _ _ => dsimp only [absMutLoanInputs]; iintro Hfalse; icases Hfalse with ⟨⟩
  | cons p ps ih =>
    cases loanHVs with
    | nil => dsimp only [absMutLoanInputs]; iintro Hfalse; icases Hfalse with ⟨⟩
    | cons hv hvs =>
      dsimp only [absMutLoanInputs, List.map_cons]
      iintro ⟨⟨%v_in, Hu, %hp⟩, Htl⟩
      icases ih hvs $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hu Htl']
      · isplitl [Hu]
        · iexists v_in; iframe Hu; ipureintro; exact hp
        · iexact Htl'
      · ipureintro; exact .cons hp.valHasType hfa

private theorem concreteAbsInterpProjG_normalizeBackIn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar} {retTy : Ty} {v_ret_llbc : LLBC.Val}
    {hv_ret : DataVal}
    {projShrIn : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {b : BackClosure Eff} {pureShr : Bool}
    (htm : TyMatchesLLBC retTy v_ret_llbc hv_ret) :
    ConcreteAbsInterpProjG (GF := GF) (Eff := Eff) γt E r
      (llbcLoansAt r retTy v_ret_llbc) (llbcMutProjSlotsAt r retTy v_ret_llbc) projShrIn
      borrowsOutKP projMutOut projShrOut shrIn shrOut b pureShr ⊢
    ConcreteAbsInterpProjG γt E r
      (llbcLoansAt r retTy v_ret_llbc) (llbcMutProjSlotsAt r retTy v_ret_llbc) projShrIn
      borrowsOutKP projMutOut projShrOut shrIn shrOut
      (normalizeBackIn (retTy.mutBorrowDataTysAt r) b) pureShr := by
  unfold ConcreteAbsInterpProjG
  iintro H
  isplit
  · icases BI.and_elim_l $$ H with Hl; iexact Hl
  · icases BI.and_elim_r $$ H with Hr
    iintro %loanHVs %Φ_panic %Ψ %hlen Hwp ⟨Hmut, Hpmut, Hshr, Hpsi⟩
    icases absMutLoanInputs_extract_dataValHasTy γt id (llbcLoansAt r retTy v_ret_llbc)
      (loanHVs.take (llbcLoansAt r retTy v_ret_llbc).length) $$ Hmut with ⟨Hmut, %hfa_dir⟩
    icases concreteProjMut_extract_dataValHasTy γt r (llbcMutProjSlotsAt r retTy v_ret_llbc)
      (loanHVs.drop (llbcLoansAt r retTy v_ret_llbc).length) $$ Hpmut with ⟨Hpmut, %hfa_proj⟩
    rw [llbcLoansAt_map_eraseTyData_direct htm] at hfa_dir
    rw [llbcMutProjSlotsAt_map_giveBackDataTy htm] at hfa_proj
    have hfa : List.Forall₂ DataValHasTy loanHVs (retTy.mutBorrowDataTysAt r) := by
      rw [← List.take_append_drop (llbcLoansAt r retTy v_ret_llbc).length loanHVs, Ty.mutBorrowDataTysAt]
      exact hfa_dir.append hfa_proj
    irevert Hwp
    rw [normalizeBackIn_of_forall2 b hfa]
    iintro Hwp
    iapply Hr $$ %loanHVs %Φ_panic %Ψ %hlen Hwp [Hmut Hpmut Hshr Hpsi]
    · iframe Hmut Hpmut Hshr Hpsi

private theorem bigSepL_zip_normalizeFinalBacks {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {retTy : Ty} {v_ret_llbc : LLBC.Val}
    {params : List (Var × Ty)} {arg_llbcs : List LLBC.Val}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {rs : List RegionVar} {bs : List (BackClosure Eff)}
    (hlen : rs.length = bs.length) (hv : DataVal) (htm : TyMatchesLLBC retTy v_ret_llbc hv) :
    ([∗list] p ∈ rs.zip bs,
      ConcreteAbsInterpProjG γt E p.1
        (llbcLoansAt p.1 retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 retTy v_ret_llbc)
        (adtShrSlotsAt p.1 retTy v_ret_llbc)
        (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map fun x => (x.1, x.2, none))
        ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true) ⊢@{IProp GF}
      ([∗list] p ∈ rs.zip ((rs.zip bs).map fun (r, b) => normalizeBackIn (retTy.mutBorrowDataTysAt r) b),
        ConcreteAbsInterpProjG γt E p.1
          (llbcLoansAt p.1 retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 retTy v_ret_llbc)
          (adtShrSlotsAt p.1 retTy v_ret_llbc)
          (((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map fun x => (x.1, x.2, none))
          ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true) := by
  induction rs generalizing bs with
  | nil => cases bs with | nil => exact .rfl | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases bs with | nil => simp at hlen | cons b bs =>
    simp only [List.zip_cons_cons, List.map_cons]
    exact BI.sep_mono (concreteAbsInterpProjG_normalizeBackIn htm) (ih (Nat.succ.inj hlen))

private theorem llbcBorrowsOutKPListAt_eq_map_none_any (r : RegionVar) :
    ∀ (idx : Nat) (ps : List (Var × Ty)) (vs : List LLBC.Val),
      llbcBorrowsOutKPListAt r [] idx ps vs =
        ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map (fun p => (p.1, p.2, none))
  | _, [], _ => rfl
  | _, _ :: _, [] => by simp [llbcBorrowsOutKPListAt]
  | idx, (_, τ) :: ps, v :: vs => by
    simp only [llbcBorrowsOutKPListAt, List.zip_cons_cons, List.flatMap_cons, List.map_append]
    rw [llbcBorrowsOutKPAt_eq_none_of_paramKP_nil, llbcBorrowsOutKPListAt_eq_map_none_any r (idx + 1) ps vs]

private theorem funSpecPost_proj_elem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {v_ret_llbc : LLBC.Val} {arg_llbcs : List LLBC.Val}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hkp : fd_sym.paramKeyPreserving = [])
    (r : RegionVar) (b : BackClosure Eff) :
    ConcreteAbsInterpProjG γt E r
      (llbcLoansAt r fd_sym.retTy v_ret_llbc)
      (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
      (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
      (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map
        fun x => (x.1, x.2, (none : Option (LLBC.Val × ShrList))))
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
      (shrTokAt r shrRets) (shrTokAt r shrArgs) b Bool.true ⊢@{IProp GF}
    (if fd_sym.hasProjSig then
      ConcreteAbsInterpProjG γt E r
        (llbcLoansAt r fd_sym.retTy v_ret_llbc)
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
        (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt r fd_sym.paramKeyPreserving 0 fd_sym.params arg_llbcs)
        ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
        ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        (shrTokAt r shrRets) (shrTokAt r shrArgs) b Bool.true
    else
      ConcreteAbsInterpG γt E
        (llbcLoansAt r fd_sym.retTy v_ret_llbc)
        ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
        (shrTokAt r shrRets) (shrTokAt r shrArgs) b Bool.true) := by
  cases hp : fd_sym.hasProjSig
  · simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff] at hp
    have hret_np : fd_sym.retTy.hasProjTy = Bool.false := hp.1.2
    have hpar_np : ∀ q ∈ fd_sym.params, q.2.hasProjTy = Bool.false :=
      fun q hq => Bool.eq_false_iff.mpr (List.any_eq_false.mp hp.2 q hq)
    rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret_np,
      adtShrSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret_np,
      List.flatMap_eq_nil_iff.mpr (fun q hq =>
        llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 (hpar_np q.1 (List.of_mem_zip hq).1)),
      List.flatMap_eq_nil_iff.mpr (fun q hq =>
        adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 (hpar_np q.1 (List.of_mem_zip hq).1))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hiff := (concreteAbsInterpG_iff_projG (GF := GF) γt E r
      (llbcLoansAt r fd_sym.retTy v_ret_llbc)
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
      (shrTokAt r shrRets) (shrTokAt r shrArgs) b Bool.true).mpr
    refine Eq.mp ?_ hiff
    congr 1
  · simp only [↓reduceIte]
    rw [hkp, llbcBorrowsOutKPListAt_eq_map_none_any]

private theorem funSpecPost_proj_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {v_ret_llbc : LLBC.Val} {arg_llbcs : List LLBC.Val}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hkp : fd_sym.paramKeyPreserving = [])
    {rs : List RegionVar} {bs : List (BackClosure Eff)} :
    ([∗list] p ∈ rs.zip bs,
      ConcreteAbsInterpProjG γt E p.1
        (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd_sym.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd_sym.retTy v_ret_llbc)
        (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map
          fun x => (x.1, x.2, (none : Option (LLBC.Val × ShrList))))
        ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true) ⊢@{IProp GF}
    ([∗list] p ∈ rs.zip bs,
      if fd_sym.hasProjSig then
        ConcreteAbsInterpProjG γt E p.1
          (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          (adtShrSlotsAt p.1 fd_sym.retTy v_ret_llbc)
          (llbcBorrowsOutKPListAt p.1 fd_sym.paramKeyPreserving 0 fd_sym.params arg_llbcs)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true
      else
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 Bool.true) := by
  induction rs.zip bs with
  | nil => exact .rfl
  | cons p _ ih => exact BI.sep_mono (funSpecPost_proj_elem hkp p.1 p.2) ih

theorem finalSym_exit_to_funSpecPost {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    {absIds : List AbsId} {A_ext A_out : RegionVar → List Val × List AbsProj} {paramVals : List Val}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {symBs : List InitSymBLeaf}
    {Ω₀ : State} {S_out : List (Outcome × State)} {K_out : List (ContITree Eff (FnRetData Eff))}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hregs_ret : ∀ ρ ∈ (toSymbolicFunDecl fd).retTy.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs i.shrArgs
        muts paramShrs syms symBs)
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
    (hlen_SK : S_out.length = K_out.length)
    (hexit : ∀ (idx : Nat) (hidx : idx < S_out.length),
      (∃ Ω', S_out[idx]'hidx = (.panic, Ω') ∧ K_out[idx]'(hlen_SK ▸ hidx) = fun _ => LeanDev.ITree.ITree.panic) ∨
      (∃ Ω' Ω₁, S_out[idx]'hidx = (.ret, Ω') ∧
        FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁ ∧
        ∃ (hrel : StateRelITree Ω' Ω₁ (finalContITree (toSymbolicFunDecl fd) absIds) (K_out[idx]'(hlen_SK ▸ hidx))),
          hrel.IsNonNested))
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (w : PL.Iris.RtVal) :
    BranchPost (GF := GF) (Eff := Eff) γt E
      (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtx symBs)
      S_out K_out i.Φ_panic i.Ψ_itree w ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val w))
        st E (funSpecPost γt E i) := by
  let fd_sym := toSymbolicFunDecl fd
  have hb_len_s : paramBlocks.length = fd_sym.params.length := by simpa [fd_sym, toSymbolicFunDecl] using hb_len
  have hl_loc_s : localBlocks'.length = fd_sym.locals.length := by simpa [fd_sym, toSymbolicFunDecl] using hl_loc_len
  have hret_sz_eq : fd_sym.retTy.sizeof = fd.retTy.sizeof := by
    have := sizeof_toLLBCTy fd_sym.retTy
    dsimp only [fd_sym, toSymbolicFunDecl] at this
    rw [toLLBCTy_toSymbolicTy_eq fd.retTy] at this; exact this.symm
  iintro Hbr; unfold BranchPost
  icases Hbr with (⟨%hw, Hpanic⟩ | ⟨%idx, %hidx, %hk, %ρ', ⟨%hw, %hne_p, %hrwf'⟩, Hfr, Hwp⟩)
  · subst hw
    iapply LLBC.Iris.lwp_callWrap_panic
    iintro !>; unfold funSpecPost; imodintro; iexact Hpanic
  · rcases hexit idx hidx with ⟨Ω', hS_eq, _⟩ | ⟨Ω', Ω₁, hS_eq, hfinal, hrel, hrel_nn⟩
    · rw [hS_eq] at hne_p; exact absurd rfl hne_p
    · rw [hS_eq] at hw hrwf'; irevert Hfr; rw [hS_eq]; iintro Hfr
      dsimp only [outcomeToRtVal] at hw; subst hw
      iapply LLBC.Iris.LUpd_lwp
      imod (stateRelITree_sound hsub hrel_nn hrwf') $$ Hfr Hwp with ⟨%ρ₁, %hrwf₁, Hfr₁, Hwp₁⟩
      imod (finalSym_state_extract hinit hnested hfinal hregs_ret hb hpmut_ext hpshr_ext
        hdisjExt hb_len_s hl_loc_s hrwf₁ hshr_pure) $$
        Hfr₁ with ⟨%bvs, %v_ret_llbc, %hv_ret, %backHVs_act, %shrRets,
          ⟨%hbvs_fst, %htm_ret, %hsm_ret, %hret_cond, %hbacks⟩, Hbvs, Hret_pt, Hraw_ret, Hconcs⟩
      iapply LLBC.Iris.LUpd_intro
      have hlen_backs_act : backHVs_act.length = fd_sym.regions.length :=
        hbacks.length_eq.symm.trans (InitSym.regions_length hinit)
      have hlu_backs : lookupBacksITree ρ₁ absIds = some backHVs_act :=
        lookupBacksITree_eq_some_of_forall₂ ρ₁ hbacks
      iapply (LLBC.Iris.lwp_callWrap_llbc_ret bvs hbvs_fst htm_ret.hasOuterLoan_false
        (htm_ret.sizeof_eq.trans hret_sz_eq)) $$ Hbvs Hret_pt
      iintro !> %vs_ret %hlen_vs_ret Hown_ret
      unfold funSpecPost; dsimp only []; rw [hi_fd]
      dsimp only [fd_sym] at hlen_backs_act ⊢
      rw [show (!(toSymbolicFunDecl fd).emitBack) = Bool.true from rfl]
      have hfinish : ∀ {bs : List (BackClosure Eff)},
          ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs,
            ConcreteAbsInterpProjG γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              ((((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map
                fun x => (x.1, x.2, none))
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢@{IProp GF}
          ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip bs,
            if (toSymbolicFunDecl fd).hasProjSig then
              ConcreteAbsInterpProjG γt E p.1
                (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
                (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
                (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
                (llbcBorrowsOutKPListAt p.1 (toSymbolicFunDecl fd).paramKeyPreserving 0
                  (toSymbolicFunDecl fd).params i.arg_llbcs)
                (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
                (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
                (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true
            else
              ConcreteAbsInterpG γt E
                (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
                (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
                (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) :=
        fun {_} => funSpecPost_proj_finish rfl
      irevert Hwp₁ Hconcs
      cases hm : (toSymbolicFunDecl fd).hasMutSignature
      · have hwp_eq := wpWith_finalContITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
          E i.Φ_panic fd_sym absIds ρ₁ hret_cond (by simp [fd_sym, hm]; rfl) i.Ψ_itree
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hwp₁ Hconcs
        irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [hwp_eq, normalizeFinalBacks_nil]; iintro Hwp₁
        iexists v_ret_llbc, hv_ret, [], shrRets
        isplitl []
        · ipureintro; exact ⟨hlen_vs_ret.trans hret_sz_eq.symm, htm_ret.isLLBC,
            htm_ret.hasOuterLoan_false, htm_ret.sizeof_eq, htm_ret, rfl, hsm_ret⟩
        iframe Hown_ret Hraw_ret Hwp₁
        iapply hfinish $$ Hconcs
      · have hwp_eq := wpWith_finalContITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
          E i.Φ_panic fd_sym absIds ρ₁ hret_cond (by simpa [fd_sym, hm] using hlu_backs) i.Ψ_itree
        simp only [↓reduceIte]
        iintro Hwp₁ Hconcs
        irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [hwp_eq]; iintro Hwp₁
        have hlen_norm : (normalizeFinalBacks (toSymbolicFunDecl fd) backHVs_act).length =
            (toSymbolicFunDecl fd).regions.length := by
          simp [normalizeFinalBacks, hlen_backs_act]
        ihave Hconcs' : ([∗list] p ∈ (toSymbolicFunDecl fd).regions.zip (normalizeFinalBacks (toSymbolicFunDecl fd) backHVs_act),
            ConcreteAbsInterpProjG γt E p.1
              (llbcLoansAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              (adtShrSlotsAt p.1 (toSymbolicFunDecl fd).retTy v_ret_llbc)
              ((((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2).map
                fun x => (x.1, x.2, none))
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 Bool.true) $$ [Hconcs]
        · rw [show normalizeFinalBacks (toSymbolicFunDecl fd) backHVs_act =
              ((toSymbolicFunDecl fd).regions.zip backHVs_act).map (fun (r, b) =>
                normalizeBackIn ((toSymbolicFunDecl fd).retTy.mutBorrowDataTysAt r) b) by
            simp [normalizeFinalBacks, hlen_backs_act]]
          iapply bigSepL_zip_normalizeFinalBacks hlen_backs_act.symm hv_ret htm_ret $$ Hconcs
        iexists v_ret_llbc, hv_ret, normalizeFinalBacks (toSymbolicFunDecl fd) backHVs_act, shrRets
        isplitl []
        · ipureintro; exact ⟨hlen_vs_ret.trans hret_sz_eq.symm, htm_ret.isLLBC,
            htm_ret.hasOuterLoan_false, htm_ret.sizeof_eq, htm_ret, hlen_norm, hsm_ret⟩
        iframe Hown_ret Hraw_ret Hwp₁
        iapply hfinish $$ Hconcs'

/-! ## Section 4: Callee Body Verification (`fn_body_sound_sym`, `fn_body_sound`) & Mutual Fixpoint (`prog_fnSpecs_sound`) -/

private theorem llbcShrLeaves_eq_nil_of_hasShrBorrows_false {τ : Ty}
    (h : τ.hasShrBorrows = Bool.false) (v : LLBC.Val) (hv : DataVal) :
    llbcShrLeaves τ v hv = [] := by
  induction τ generalizing v hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ => simp [Ty.hasShrBorrows] at h
  | _ => cases v <;> cases hv <;> rfl

theorem funSpecPreBody_extract_shrArgs_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    funSpecPreBody γt E fnEnv i ⊢
      funSpecPreBody γt E fnEnv i ∗
      ⌜i.fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.false → i.shrArgs = []⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  unfold funSpecPreBody
  iintro ⟨%_, ⟨_, _, _, _, %hsm⟩, _, _, _⟩
  ipureintro
  intro hno
  have hnil : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
    have hp_mem : q.1 ∈ i.fd.params := (List.of_mem_zip hq).1
    have hfalse : q.1.2.hasShrBorrows = Bool.false :=
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 hp_mem)
    exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false hfalse q.2.1 q.2.2
  rw [hnil] at hsm
  cases h : i.shrArgs
  · rfl
  · rw [h] at hsm; cases hsm

theorem concreteAbsInterpG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff) (pureShr : Bool) :
    @ConcreteAbsInterpG hlc GF _ Eff inst₁ γt E loansIn borrowsOut shrIn shrOut v_back pureShr =
    @ConcreteAbsInterpG hlc GF _ Eff inst₂ γt E loansIn borrowsOut shrIn shrOut v_back pureShr := by
  unfold ConcreteAbsInterpG LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem concreteAbsInterpProjG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOutKP : List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × ShrList)))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff) (pureShr : Bool) :
    @ConcreteAbsInterpProjG hlc GF _ Eff inst₁ γt E r loansIn projMutIn projShrIn borrowsOutKP
      projMutOut projShrOut shrIn shrOut v_back pureShr =
    @ConcreteAbsInterpProjG hlc GF _ Eff inst₂ γt E r loansIn projMutIn projShrIn borrowsOutKP
      projMutOut projShrOut shrIn shrOut v_back pureShr := by
  unfold ConcreteAbsInterpProjG LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem funSpecPre_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff) :
    @funSpecPre hlc γt E GF _ Eff inst₁ prog fnEnv = @funSpecPre hlc γt E GF _ Eff inst₂ prog fnEnv := by
  funext i; unfold funSpecPre LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem funSpecPreBody_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff) :
    @funSpecPreBody hlc γt E GF _ Eff inst₁ prog fnEnv = @funSpecPreBody hlc γt E GF _ Eff inst₂ prog fnEnv := by
  funext i; unfold funSpecPreBody LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem funSpecPost_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} :
    @funSpecPost hlc γt E GF _ Eff inst₁ prog = @funSpecPost hlc γt E GF _ Eff inst₂ prog := by
  funext i r
  cases r with
  | val vs =>
    simp only [funSpecPost, concreteAbsInterpG_congr_mspecs inst₁ inst₂ hm,
      concreteAbsInterpProjG_congr_mspecs inst₁ inst₂ hm]
  | eff e => cases e <;> rfl

theorem progFnSpecs_congr_mspecs {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) (prog : Prog) (fnEnv : FnEnv Eff) :
    @ProgFnSpecs hlc γt st E GF _ Eff inst₁ prog fnEnv = @ProgFnSpecs hlc γt st E GF _ Eff inst₂ prog fnEnv := by
  unfold ProgFnSpecs
  rw [funSpecPre_congr_mspecs inst₁ inst₂ hm, funSpecPost_congr_mspecs inst₁ inst₂ hm]

end LeanDev.LLBCSharp.IrisWP
