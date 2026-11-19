import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts

/-!
# `LLBC.Iris` ↔ `OwnVal` / `LLBCSharp` WP Bridge Rules (`LLBCBridgeRules`)

Bridges `LLBCSharp` symbolic / place / operand / rvalue / branching / call-frame
judgments to `LLBC.Iris.WeakestPre` (`TWP` and `WP`) over `OwnValFrac` / `OwnVal`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure `LLBCSharp` ↔ `LLBC` / `PL` Translation & `OwnVal` Peek Helpers -/

@[simp] theorem toLLBCLit_ofSymbolicLit (l : LLBCSharp.Lit) :
    ofSymbolicLit l = toLLBCLit l := by
  cases l <;> rfl

@[simp] theorem toLLBCField_ofSymbolicField (f : LLBCSharp.Field) :
    toLLBCField f = ofSymbolicField f := by
  cases f <;> rfl

@[simp] theorem toLLBCTy_ofSymbolicTy (τ : LLBCSharp.Ty) :
    (ofSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ ih₁ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | ref _ τ _ | refMut _ τ _ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof]

@[simp] theorem toLLBCTy_sizeof_eq_ofSymbolic (τ : LLBCSharp.Ty) :
    (toLLBCTy τ).sizeof = (ofSymbolicTy τ).sizeof := by
  simp [sizeof_toLLBCTy]

@[simp] theorem compileFieldOffset_ofSymbolic (τ : LLBCSharp.Ty) (f : LLBCSharp.Field) :
    PL.compileFieldOffset (ofSymbolicTy τ) (ofSymbolicField f) =
      match f with
      | .fst => 0
      | .snd => τ.fstSize
      | .left => 1
      | .right => 1 := by
  cases f with
  | fst | left | right => rfl
  | snd =>
    cases τ <;> simp [PL.compileFieldOffset, ofSymbolicField, ofSymbolicTy,
      LLBC.Ty.fstSize, LLBCSharp.Ty.fstSize]

theorem LLBC.CopyVal.copy_self_of_copyVal {v v' : LLBC.Val} (h : LLBC.CopyVal v v') :
    LLBC.CopyVal v' v' := by
  induction h with
  | scalar l => exact .scalar l
  | rawPtr bi off => exact .rawPtr bi off
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | ptr ℓ => exact .ptr ℓ
  | sharedLoan _ ih | loc _ ih => exact ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

theorem LLBC.CopyVal.isLLBC_out {v v' : LLBC.Val} (hv : v.isLLBC = Bool.true)
    (h : LLBC.CopyVal v v') : v'.isLLBC = Bool.true := by
  induction h with
  | scalar _ | rawPtr _ _ | sharedBorrow _ => rfl
  | ptr _ | loc _ _ => simp [LLBC.Val.isLLBC] at hv
  | sharedLoan _ ih => exact ih hv
  | sumLeft _ ih | sumRight _ ih => exact ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at hv ⊢
    exact ⟨ih₀ hv.1, ih₁ hv.2⟩

theorem LLBC.CopyVal.hasOuterLoan_false_out {v v' : LLBC.Val} (h : LLBC.CopyVal v v') :
    v'.hasOuterLoan = Bool.false := by
  induction h with
  | scalar _ | rawPtr _ _ | sharedBorrow _ | ptr _ => rfl
  | sharedLoan _ ih | loc _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasOuterLoan, ih₀, ih₁]

theorem OwnPlainVal.inv_lit {v : LLBC.Val} {l : LLBC.Lit}
    (h : OwnPlainVal v (.lit l)) : v = .lit l := by
  cases h; rfl

theorem OwnPlainVal.inv_pair {v : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
    (h : OwnPlainVal v (.pair hv₀ hv₁)) :
    ∃ v₀ v₁, v = .pair v₀ v₁ ∧ OwnPlainVal v₀ hv₀ ∧ OwnPlainVal v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

theorem OwnPlainVal.inv_inl {v : LLBC.Val} {hv₀ : HLLC.Val}
    (h : OwnPlainVal v (.inl hv₀)) :
    ∃ v₀ τ₁, v = .left v₀ τ₁ ∧ OwnPlainVal v₀ hv₀ := by
  cases h with | left h₀ => exact ⟨_, _, rfl, h₀⟩

theorem OwnPlainVal.inv_inr {v : LLBC.Val} {hv₀ : HLLC.Val}
    (h : OwnPlainVal v (.inr hv₀)) :
    ∃ v₀ τ₀, v = .right v₀ τ₀ ∧ OwnPlainVal v₀ hv₀ := by
  cases h with | right h₀ => exact ⟨_, _, rfl, h₀⟩

private theorem val_containsSym_of_lookup {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {σ : LLBCSharp.SymId} (hlook : v.lookup vh = some u)
    (hsym : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hsym
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> exact ih ‹_› (by simp [LLBCSharp.Val.containsSym, hsym])

section BridgeVars

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset}

theorem OwnValFrac.lookup_peek {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ∃ u_llbc hu f_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ hllcValLookup? hv vh = some hu⌝ ∗
        OwnValFrac L S ρ f_u u u_llbc hu ∗
        (OwnValFrac L S ρ f_u u u_llbc hu -∗ OwnValFrac L S ρ f v v_llbc hv) := by
  iintro Hv
  icases OwnValFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %f_u, %f_ctx, ⟨%hlu, %hlh, %hf⟩, Hu, Hclose⟩
  iexists u_llbc, hu, f_u
  isplit; · ipureintro; exact ⟨hlu, hlh⟩
  iframe Hu
  iintro Hu'
  icases Hclose $$ %u %u_llbc %hu %f_u %v [] Hu' with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact LLBCSharp.Val.update_self_of_lookup hlook
  · rw [LLBC.Val.update_self_of_lookup hlu] at hv_upd'; injection hv_upd' with hv_eq; subst hv_eq
    rw [hllcValUpdate?_self hv vh hlh] at hh_upd'; injection hh_upd' with hh_eq; subst hh_eq
    rw [← hf]
    iexact Hv'

theorem OwnValFrac.copyValEnv_at_hole {m : SymMode} {S_env : EnvState}
    {v u u' : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {ρ' : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hlook : v.lookup vh = some u)
    (hcopy : LLBCSharp.CopyValEnv m S_env u u' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnValFrac (GF := GF) L S S_env.ρ f v v_llbc hv ⊢
      ∃ u_llbc hu v_copy f' f_c,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧
          LLBC.CopyVal u_llbc v_copy ∧
          f = FracMap.add f' f_c⌝ ∗
        OwnValFrac L S ρ' f' v v_llbc hv ∗
        OwnValFrac L S ρ' f_c u' v_copy hu := by
  unfold OwnValFrac
  iintro ⟨%f_loan, Hv⟩
  icases OwnValLoanFrac.copyValEnv_at_hole hlook hcopy hclosed $$ Hv with
    ⟨%u_llbc, %v_copy, %hu, %fb_u, %fb_ctx, ⟨%hlu, %hlh, %hcopy_llbc, %hf⟩, Hv', Hcopy⟩
  iexists u_llbc, hu, v_copy, (FracMap.add fb_u.half fb_ctx), fb_u.half
  isplitl []
  · ipureintro
    refine ⟨hlu, hlh, hcopy_llbc, ?_⟩
    rw [hf]
    conv => lhs; rw [← FracMap.half_add_half fb_u]
    rw [FracMap.add_assoc, FracMap.add_comm _ fb_u.half, ← FracMap.add_assoc]
  isplitl [Hv']
  · iexists f_loan; iexact Hv'
  · iexists FracMap.empty; iexact Hcopy

theorem OwnVal.copyValEnv_at_hole {m : SymMode} {S_env : EnvState}
    {v u u' : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {ρ' : HLLCEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hlook : v.lookup vh = some u)
    (hcopy : LLBCSharp.CopyValEnv m S_env u u' ρ')
    (hclosed : ∀ σ, v.containsSym σ = Bool.true → ¬ S_env.FreshSym σ) :
    OwnVal (GF := GF) L S S_env.ρ v v_llbc hv ⊢
      ∃ u_llbc hu v_copy,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          hllcValLookup? hv vh = some hu ∧
          LLBC.CopyVal u_llbc v_copy⌝ ∗
        OwnVal L S ρ' v v_llbc hv ∗
        OwnVal L S ρ' u' v_copy hu := by
  unfold OwnVal; iintro ⟨%f, H⟩
  icases OwnValFrac.copyValEnv_at_hole hlook hcopy hclosed $$ H with
    ⟨%u_llbc, %hu, %v_copy, %f', %f_c, ⟨%hlu, %hlh, %hc, _⟩, Hv, Hu'⟩
  iexists u_llbc, hu, v_copy
  isplit; · ipureintro; exact ⟨hlu, hlh, hc⟩
  isplitl [Hv]
  · iexists f'; iexact Hv
  · iexists f_c; iexact Hu'

/-! ## Section 2: Program & Block Registration / Unregistration Frame Helpers -/

theorem ownLLBCProg_findFun {prog : LLBC.Prog} {fnName : FunName} {fd : LLBCSharp.FunDecl}
    (hfind : (toSymbolicProg prog).findFun? fnName = some fd) :
    ownLLBCProg (GF := GF) prog ⊢ (fnName ↦llbc_fn (ofSymbolicFunDecl fd)) := by
  rw [toSymbolicProg_findFun?] at hfind
  cases h : prog.findFun? fnName with
  | none => simp [h] at hfind
  | some fd_llbc =>
    simp only [h, Option.map_some, Option.some.injEq] at hfind
    subst hfind
    rw [ofSymbolicFunDecl_toSymbolicFunDecl]
    exact ownLLBCProg_lookup h

theorem llbcInv_register_block_bots (hsub : ↑llbcN ⊆ E) :
    ∀ (localBlocks : List PL.BlockId) (τs : List LLBCSharp.Ty),
      localBlocks.length = τs.length →
      ⊢@{IProp GF} LLBCInv -∗
        PL.Iris.ownBlocks (localBlocks.zip (τs.map (fun τ => List.replicate τ.sizeof .bot))) ={E}=∗
        [∗list] p ∈ localBlocks.zip τs, (p.1 ↦var (.bot (toLLBCTy p.2))) := by
  intro localBlocks
  induction localBlocks with
  | nil =>
    intro τs hlen
    cases τs with
    | nil =>
      simp only [List.zip_nil_left, PL.Iris.ownBlocks_nil, Algebra.BigOpL.bigOpL_nil]
      iintro _ _; imodintro; itrivial
    | cons _ _ => simp at hlen
  | cons bi bs ih =>
    intro τs hlen
    cases τs with
    | nil => simp at hlen
    | cons τ τs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.zip_cons_cons, PL.Iris.ownBlocks_cons,
        Algebra.BigOpL.bigOpL_cons]
      rw [List.length_replicate, ← sizeof_toLLBCTy τ]
      iintro #Hinv ⟨Hsz, Hsl, Hrest⟩
      imod (llbcInv_register_block_bot (τ := toLLBCTy τ) hsub) $$ Hinv Hsz Hsl with Hbi
      imod (ih τs' hlen) $$ Hinv Hrest with Hbs
      imodintro
      iframe Hbi Hbs

theorem llbcInv_register_block_bots_compileFunDecl (hsub : ↑llbcN ⊆ E) :
    ∀ (localBlocks : List PL.BlockId) (locals : List (Var × LLBCSharp.Ty)),
      localBlocks.length = locals.length →
      ⊢@{IProp GF} LLBCInv -∗
        PL.Iris.ownBlocks
          (localBlocks.zip ((locals.map ofSymbolicVarTy).map
            (fun xt => List.replicate (PL.compileVarDecl xt).2 .bot))) ={E}=∗
        [∗list] p ∈ localBlocks.zip locals, (p.1 ↦var (.bot (toLLBCTy p.2.2))) := by
  intro localBlocks
  induction localBlocks with
  | nil =>
    intro locals hlen
    cases locals with
    | nil =>
      simp only [List.zip_nil_left, PL.Iris.ownBlocks_nil, Algebra.BigOpL.bigOpL_nil]
      iintro _ _; imodintro; itrivial
    | cons _ _ => simp at hlen
  | cons bi bs ih =>
    intro locals hlen
    cases locals with
    | nil => simp at hlen
    | cons xt xts =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.zip_cons_cons, PL.Iris.ownBlocks_cons,
        Algebra.BigOpL.bigOpL_cons]
      rw [List.length_replicate,
        show (PL.compileVarDecl (ofSymbolicVarTy xt)).2 = (toLLBCTy xt.2).sizeof from by
          simp [PL.compileVarDecl, ofSymbolicVarTy]]
      iintro #Hinv ⟨Hsz, Hsl, Hrest⟩
      imod (llbcInv_register_block_bot (τ := toLLBCTy xt.2) hsub) $$ Hinv Hsz Hsl with Hbi
      imod (ih xts hlen) $$ Hinv Hrest with Hbs
      imodintro
      iframe Hbi Hbs

theorem llbcInv_register_blocks_from_anon (hsub : ↑llbcN ⊆ E) :
    ∀ (paramBlocks : List PL.BlockId) (argVals : List PL.PLVal) (vs : List LLBC.Val) (us : List Unnamed),
      paramBlocks.length = argVals.length → argVals.length = vs.length → vs.length = us.length →
      (∀ v ∈ vs, v.hasOuterLoan = Bool.false) →
      ⊢@{IProp GF} LLBCInv -∗ PL.Iris.ownBlocks (paramBlocks.zip argVals) -∗
        ([∗list] p ∈ argVals.zip (vs.zip us), HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) ={E}=∗
        ([∗list] p ∈ paramBlocks.zip vs, (p.1 ↦var p.2)) ∗
        ([∗list] p ∈ vs.zip us, (p.2 ↦anon (.bot p.1.ty))) := by
  intro paramBlocks
  induction paramBlocks with
  | nil =>
    intro argVals vs us h₁ h₂ h₃ _
    cases argVals <;> cases vs <;> cases us <;> simp at h₁ h₂ h₃
    simp only [List.zip_nil_left, PL.Iris.ownBlocks_nil, Algebra.BigOpL.bigOpL_nil]
    iintro _ _ _; imodintro; isplit <;> itrivial
  | cons bi bs ih =>
    intro argVals vs us h₁ h₂ h₃ hloan
    cases argVals <;> cases vs <;> cases us <;> simp at h₁ h₂ h₃
    simp only [List.zip_cons_cons, PL.Iris.ownBlocks_cons, Algebra.BigOpL.bigOpL_cons]
    iintro #Hinv ⟨Hsz, Hsl, Hrest⟩ ⟨⟨#Hvc, Hanon⟩, Hargs⟩
    imod (llbcInv_register_block_from_anon hsub (hloan _ List.mem_cons_self)) $$
      Hinv Hvc Hsz Hsl Hanon with ⟨Hbi, Hanon'⟩
    imod (ih _ _ _ h₁ h₂ h₃ fun w hw => hloan w (List.mem_cons_of_mem _ hw)) $$
      Hinv Hrest Hargs with ⟨Hbs, Hanons⟩
    imodintro; isplitl [Hbi Hbs]
    · iframe Hbi Hbs
    · iframe Hanon' Hanons

theorem llbcInv_register_blocks_copy (hsub : ↑llbcN ⊆ E) :
    ∀ (paramBlocks : List PL.BlockId) (argVals : List PL.PLVal) (vs : List LLBC.Val),
      paramBlocks.length = argVals.length → argVals.length = vs.length →
      (∀ v ∈ vs, v.isLLBC = Bool.true) → (∀ v ∈ vs, LLBC.CopyVal v v) →
      ⊢@{IProp GF} LLBCInv -∗ PL.Iris.ownBlocks (paramBlocks.zip argVals) -∗
        ([∗list] p ∈ argVals.zip vs, HasValConcretizes p.2 p.1) ={E}=∗
        [∗list] p ∈ paramBlocks.zip vs, (p.1 ↦var p.2) := by
  intro paramBlocks
  induction paramBlocks with
  | nil =>
    intro argVals vs h₁ h₂ _ _
    cases argVals <;> cases vs <;> simp at h₁ h₂
    simp only [List.zip_nil_left, PL.Iris.ownBlocks_nil, Algebra.BigOpL.bigOpL_nil]
    iintro _ _ _; imodintro; itrivial
  | cons bi bs ih =>
    intro argVals vs h₁ h₂ hisLLBC hcopy
    cases argVals <;> cases vs <;> simp at h₁ h₂
    simp only [List.zip_cons_cons, PL.Iris.ownBlocks_cons, Algebra.BigOpL.bigOpL_cons]
    iintro #Hinv ⟨Hsz, Hsl, Hrest⟩ ⟨#Hvc, Hargs⟩
    imod (llbcInv_register_block_copy hsub (hisLLBC _ List.mem_cons_self) (hcopy _ List.mem_cons_self)) $$
      Hinv Hvc Hsz Hsl with Hbi
    imod (ih _ _ h₁ h₂ (fun w hw => hisLLBC w (List.mem_cons_of_mem _ hw))
        (fun w hw => hcopy w (List.mem_cons_of_mem _ hw))) $$
      Hinv Hrest Hargs with Hbs
    imodintro; iframe Hbi Hbs

theorem llbcInv_unregister_blocks (hsub : ↑llbcN ⊆ E) :
    ∀ (blocks : List PL.BlockId) (vs : List LLBC.Val),
      blocks.length = vs.length →
      (∀ v ∈ vs, v.hasOuterLoan = Bool.false) →
      ⊢@{IProp GF} LLBCInv -∗ ([∗list] p ∈ blocks.zip vs, (p.1 ↦var p.2)) ={E}=∗
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
          ([∗list] v ∈ vs, ∃ u_drop, u_drop ↦anon v) := by
  intro blocks
  induction blocks with
  | nil =>
    intro vs hlen _
    cases vs <;> simp at hlen
    simp only [List.zip_nil_left, Algebra.BigOpL.bigOpL_nil]
    iintro _ _; imodintro; iexists []; simp only [List.map_nil, PL.Iris.ownBlocks_nil]
    isplit; · itrivial
    isplit <;> itrivial
  | cons bi bs ih =>
    intro vs hlen hloan
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, Algebra.BigOpL.bigOpL_cons]
      iintro #Hinv ⟨Hbi, Hbs⟩
      imod (llbcInv_unregister_block hsub (hloan v List.mem_cons_self)) $$ Hinv Hbi with
        ⟨%vs₀, %u_drop, %hlen₀, _, Hsz, Hsl, Hanon⟩
      imod (ih vs' hlen fun w hw => hloan w (List.mem_cons_of_mem _ hw)) $$ Hinv Hbs with
        ⟨%bvs', %hbvs', Hbvs', Hanons⟩
      imodintro
      iexists ((bi, vs₀) :: bvs')
      simp only [List.map_cons, PL.Iris.ownBlocks_cons, hlen₀]
      isplit; · ipureintro; congr 1
      isplitl [Hsz Hsl Hbvs']; · iframe Hsz Hsl Hbvs'
      · isplitl [Hanon]; · iexists u_drop; iexact Hanon
        · iexact Hanons

theorem llbcInv_unregister_blocks_bot (hsub : ↑llbcN ⊆ E) :
    ∀ (blocks : List PL.BlockId) (τs : List LLBC.Ty),
      blocks.length = τs.length →
      ⊢@{IProp GF} LLBCInv -∗
        ([∗list] p ∈ blocks.zip (τs.map (fun τ => LLBC.Val.bot τ)), (p.1 ↦var p.2)) ={E}=∗
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
          ([∗list] v ∈ τs.map (fun τ => LLBC.Val.bot τ), ∃ u_drop, u_drop ↦anon v) := by
  intro blocks τs hlen
  refine llbcInv_unregister_blocks hsub blocks (τs.map (fun τ => LLBC.Val.bot τ))
    (by simp [hlen]) (fun v hv => ?_)
  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hv
  rfl

/-! ## Section 3: Place Resolution (`ResolvePlace` / `ReadPlace` → `HasHoleAddr` / `HasShrHoleAddr`) -/

private theorem twp_place_proj_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {f : LLBC.Field}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimePlace env p) @ s; E
      [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗
          Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }] ⊢
      WP (toRuntimePlace env (.proj p f)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimePlace_proj]
  rw [← show (PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem
        (toRuntimePlace env p) =
      .proj (toRuntimePlace env p) (PL.compileFieldOffset p.ty f) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iexact HΦ

private theorem twp_resolvePlace_owned_aux {env : PL.Iris.VarEnv}
    {Ω : LLBCSharp.State} (hsub : ↑llbcN ⊆ E) :
    ∀ {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω k p h → k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
        {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
        {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root →
        env p.rootVar = some bi →
        ⊢@{IProp GF}
          LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
            Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  refine @LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
        {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
        {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
            Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
        {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
        {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
            Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ x τ _ _
    refine ⟨rfl, rfl, fun {_ _ _ _ _ _ _ _ _ _} _ henv => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at henv
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole]
    iintro _ Hloc Hv HΦ
    iapply (twp_place_var henv)
    iapply HΦ $$ [] Hloc Hv
    iapply HasHoleAddr.block_here
  · intro k p h₀ v₀ v₁ hp _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hroot henv => ?_⟩
    simp only [ofSymbolicPlace, ofSymbolicField, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ
    iapply twp_place_proj_cps
    iapply (ih_wp hroot henv) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    iexists a₀; isplit; · ipureintro; rfl
    · rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .fst = 0 from
        compileFieldOffset_ofSymbolic p.ty .fst, PL.Addr.shift_zero]
      iapply HΦ $$ [] Hloc Hv
      iapply HasHoleAddr.step_fst $$ Hha₀
  · intro k p h₀ v₀ v₁ hp hlook hfst ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hroot henv => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at hroot
    rw [State.lookup_eq_root_valLookup, hr] at hlook
    simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
    simp only [ofSymbolicPlace, ofSymbolicField, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ
    icases OwnValFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
    icases OwnValFrac.peek_pair $$ Hu with ⟨%v₀_llbc, %v₁_llbc, ⟨%heq_p, %hsz₀⟩, Hu⟩
    subst heq_p
    have hv₀_fst : v₀_llbc.sizeof = p.ty.fstSize := hsz₀.trans hfst
    ihave Hv := Hrestore $$ Hu
    iapply twp_place_proj_cps
    iapply (ih_wp hroot henv) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    iexists a₀; isplit; · ipureintro; rfl
    · rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .snd = p.ty.fstSize from
        compileFieldOffset_ofSymbolic p.ty .snd, ← hv₀_fst]
      iapply HΦ $$ [] Hloc Hv
      iapply (HasHoleAddr.step_snd hlu) $$ Hha₀
  · intro k p h₀ v τ₁ hp _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hroot henv => ?_⟩
    simp only [ofSymbolicPlace, ofSymbolicField, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ
    iapply twp_place_proj_cps
    iapply (ih_wp hroot henv) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    iexists a₀; isplit; · ipureintro; rfl
    · rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .left = 1 from
        compileFieldOffset_ofSymbolic p.ty .left]
      iapply HΦ $$ [] Hloc Hv
      iapply HasHoleAddr.step_left $$ Hha₀
  · intro k p h₀ v τ₀ hp _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hroot henv => ?_⟩
    simp only [ofSymbolicPlace, ofSymbolicField, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ
    iapply twp_place_proj_cps
    iapply (ih_wp hroot henv) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    iexists a₀; isplit; · ipureintro; rfl
    · rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .right = 1 from
        compileFieldOffset_ofSymbolic p.ty .right]
      iapply HΦ $$ [] Hloc Hv
      iapply HasHoleAddr.step_right $$ Hha₀
  · intro k p h₀ ℓ v _ hp hlook ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hroot henv => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at hroot
    rw [State.lookup_eq_root_valLookup, hr] at hlook
    simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
    have hns_llbc : (toLLBCValHole (holeToValHole h₀)).insideSharedValue = Bool.false := by
      simpa using hns
    simp only [ofSymbolicPlace, toRuntimePlace_deref, holeToValHole, toLLBCValHole, toLLBCValStep]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env (ofSymbolicPlace p)) =
        .load (toRuntimePlace env (ofSymbolicPlace p)) 1 from rfl]
    iintro #Hinv Hloc Hv HΦ
    icases OwnValFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
    icases OwnValFrac.peek_borrowMut $$ Hu with ⟨%v_in, %heq, Hu⟩
    subst heq
    ihave Hv := Hrestore $$ Hu
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih_wp hroot henv) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (twp_deref_mut_load hsub hlu hns_llbc) $$ Hinv Hha₀ Hloc
    iintro %a' Hloc _ #Hha'
    iapply HΦ $$ Hha' Hloc Hv
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem resolvePlace_owned_hole_facts {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false := by
  refine (@LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => k ≠ LLBCSharp.Cap.imm →
      h.root = LLBCSharp.HoleRoot.id (.var p.rootVar) ∧
        (holeToValHole h).insideSharedValue = Bool.false)
    (fun k p h _ => k ≠ LLBCSharp.Cap.imm →
      h.root = LLBCSharp.HoleRoot.id (.var p.rootVar) ∧
        (holeToValHole h).insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hres hk
  · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem twp_resolvePlace_owned {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] :=
  (twp_resolvePlace_owned_aux hsub hres hk).2.2 hroot henv

theorem wp_resolvePlace_owned {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hv HΦ
  iapply Iris.twp.to_wp
  iapply (twp_resolvePlace_owned hsub hres hk hroot henv) $$ Hinv Hloc Hv HΦ

theorem twp_resolvePlace_owned_ownVal {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnVal L S ρ v_root v_loc hv_root -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc{dq} v_loc) -∗ OwnVal L S ρ v_root v_loc hv_root -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  iintro Hinv Hloc Hv HΦ
  unfold OwnVal
  icases Hv with ⟨%f, Hv⟩
  iapply (twp_resolvePlace_owned hsub hres hk hroot henv) $$ Hinv Hloc Hv
  iintro %a #Hha Hloc Hv
  iapply HΦ $$ Hha Hloc [Hv]
  iexists f; iexact Hv

theorem wp_resolvePlace_owned_ownVal {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnVal L S ρ v_root v_loc hv_root -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc{dq} v_loc) -∗ OwnVal L S ρ v_root v_loc hv_root -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hv HΦ
  iapply Iris.twp.to_wp
  iapply (twp_resolvePlace_owned_ownVal hsub hres hk hroot henv) $$ Hinv Hloc Hv HΦ

/-! ### General Place Resolution (`ResolvePlace`, including `derefSharedBorrow` & `sharedLoan`) -/

def HasShrLoanAcc (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (Ω : LLBCSharp.State) (P_all : IProp GF) : Prop :=
  ∀ h_loan ℓ w,
    Ω.lookup h_loan = some (.loanShr ℓ w) →
    ⊢@{IProp GF} P_all -∗
      ∃ q u_pl hv_s,
        ⌜S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ w u_pl hv_s⌝ ∗
        ((L ℓ) ↦shr{q} u_pl) ∗
        (((L ℓ) ↦shr{q} u_pl) -∗ P_all)

theorem shrLoanTok_lookup_loanShr_addr {q : Qp} {ℓ_s ℓ : LLBC.Loan} {a_r a : PL.Addr}
    {u_pl u₀ : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : u_pl.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF}
      (ℓ_s ↦addr a_r) -∗ HasShrHoleAddr a_r u_pl vh a -∗ (ℓ_s ↦shr{q} u_pl) -∗
      (ℓ_s ↦shr{q} u_pl) ∗ (ℓ ↦addr a) := by
  iintro #Haddr_s #Hha Hshr
  icases shrLoanTok_addr_equiv.mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Haddr_s Hshr
  icases shrValCells_lookup_self_acc_at vh hlook hnotShr $$ Hha Hcells with ⟨Hcell, Hclose⟩
  have hcell_ent : shrValCells (GF := GF) q a (.loanShr ℓ u₀) ⊢ (ℓ ↦addr a) := by
    change (ℓ ↦addr a) ⊢ (ℓ ↦addr a); exact BI.entails_refl
  icases hcell_ent $$ Hcell with #Haddr_out
  ihave Hcells' := Hclose $$ [Haddr_out]
  · rw [show shrValCells (GF := GF) q a (.loanShr ℓ u₀) = iprop(ℓ ↦addr a) from rfl]
    iexact Haddr_out
  icases shrLoanTok_addr_equiv.mpr $$ [Hcells'] with ⟨_, Hshr'⟩
  · iframe Haddr_s Hcells'
  iframe Hshr' Haddr_out

def PlaceResFocus (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (Ω : LLBCSharp.State) (bi : PL.BlockId) (p_root : LLBCSharp.Var)
    (v_root : LLBCSharp.Val) (dq : DFrac) (v_loc : LLBC.Val) (hv_root : HLLC.Val)
    (f : FracMap) (P_rest : IProp GF) (h : LLBCSharp.Hole) (a : PL.Addr) : IProp GF := iprop(
  (⌜h.root = .id (.var p_root) ∧ (holeToValHole h).insideSharedValue = Bool.false⌝ ∗
    HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a ∗
    ((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest) ∨
  (∃ (ℓ_s : LLBCSharp.Loan) (q_s : Qp) (a_r : PL.Addr) (u_pl : LLBC.Val) (hv_s : HLLC.Val)
      (h_loan : LLBCSharp.Hole) (w_s : LLBCSharp.Val)
      (atLoan : Bool) (vh_sub : LLBCSharp.ValHole),
    ⌜Ω.lookup h_loan = some (.loanShr ℓ_s w_s) ∧ S ℓ_s = some (u_pl, hv_s) ∧
      ValMatchesLLBC L S ρ w_s u_pl hv_s ∧
      (if atLoan then h = h_loan ∧ vh_sub = .here
       else h = (h_loan.step .loanShr).append vh_sub)⌝ ∗
    ((L ℓ_s) ↦addr a_r) ∗
    ((L ℓ_s) ↦shr{q_s} u_pl) ∗
    HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a ∗
    (((L ℓ_s) ↦shr{q_s} u_pl) -∗
      (((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))))

private theorem lookup_step_loanShr_append {Ω : LLBCSharp.State} {h_loan : LLBCSharp.Hole}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : Ω.lookup h_loan = some (.loanShr ℓ w)) :
    Ω.lookup ((h_loan.step .loanShr).append vh) = w.lookup vh :=
  LLBCSharp.State.lookup_append (by simp only [LLBCSharp.State.lookup, hl]) vh

private theorem twp_resolvePlace_simple_proj {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    {p : LLBCSharp.Place} {h₀ : LLBCSharp.Hole} {f_cs : LLBCSharp.Field} {δ : LLBCSharp.ValStep}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hnot_loan : ∀ ℓ₀ w₀, Ω.lookup h₀ ≠ some (.loanShr ℓ₀ w₀))
    (hnotShr_step : (toLLBCValStep δ).isShared = Bool.false)
    (hstep_ha : ∀ (vh : LLBC.ValHole) (a : PL.Addr),
      ⊢@{IProp GF} HasHoleAddr (.block bi) v_loc vh a -∗
        HasHoleAddr (.block bi) v_loc (vh.step (toLLBCValStep δ))
          (a.shift (PL.compileFieldOffset (ofSymbolicPlace p).ty (ofSymbolicField f_cs))))
    (hstep_sha : ∀ (a_r : PL.Addr) (u_pl : LLBC.Val) (vh : LLBC.ValHole) (a : PL.Addr),
      ⊢@{IProp GF} HasShrHoleAddr a_r u_pl vh a -∗
        HasShrHoleAddr a_r u_pl (vh.step (toLLBCValStep δ))
          (a.shift (PL.compileFieldOffset (ofSymbolicPlace p).ty (ofSymbolicField f_cs))))
    (ih_wp : ∀ {Ψ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h₀ a -∗ Ψ (.val [.ptr a])) -∗
        WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Ψ }])
    (hacc : HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var (p.proj f_cs).rootVar) = some v_root)
    (henv : env (p.proj f_cs).rootVar = some bi) :
    ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗ P_rest -∗
      (∀ a, PlaceResFocus L S ρ Ω bi (p.proj f_cs).rootVar v_root dq v_loc hv_root f P_rest (h₀.step δ) a -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace (p.proj f_cs))) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hv Hrest HΦ
  dsimp only [ofSymbolicPlace]
  iapply twp_place_proj_cps
  iapply (ih_wp hacc hroot henv) $$ Hinv Hloc Hv Hrest
  iintro %a₀ Hfocus
  iexists a₀; isplit; · ipureintro; rfl
  dsimp only [PlaceResFocus]
  icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS, %hm_w, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
  · iapply HΦ
    ileft
    isplit
    · ipureintro; refine ⟨hr, ?_⟩
      change (holeToValHole (h₀.step δ)).insideSharedValue = Bool.false
      rw [show holeToValHole (h₀.step δ) = (holeToValHole h₀).step δ from rfl]
      rw [← toLLBCValHole_insideSharedValue]
      simp only [toLLBCValHole, LLBC.ValHole.insideSharedValue, hnotShr_step, Bool.false_or]
      rw [toLLBCValHole_insideSharedValue]; exact hns
    isplitl []
    · rw [show toLLBCValHole (holeToValHole (h₀.step δ)) =
          (toLLBCValHole (holeToValHole h₀)).step (toLLBCValStep δ) from rfl]
      iapply hstep_ha $$ Hha
    · iframe Hloc Hv Hrest
  · cases atLoan with
    | true =>
      obtain ⟨rfl, _⟩ := hh_eq
      exact False.elim (hnot_loan _ _ hl_loan)
    | false =>
      have hstrip_step : stripShrValHole (vh_sub.step δ) =
          (stripShrValHole vh_sub).step (toLLBCValStep δ) := by
        cases δ <;> first | rfl | cases hnotShr_step
      iapply HΦ
      iright
      iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step δ)
      isplit
      · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hl_loan, hS, hm_w,
          (congrArg (·.step δ) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
      isplitl []; · iexact Haddr_s
      isplitl [Hshr_s]; · iexact Hshr_s
      isplitl []
      · rw [hstrip_step]; iapply hstep_sha $$ Hsha
      · iexact Hclose

private theorem twp_resolvePlace_aux {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    (hsub : ↑llbcN ⊆ E) :
    ∀ {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω k p h →
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest) →
        Ω (.var p.rootVar) = some v_root →
        env p.rootVar = some bi →
        ⊢@{IProp GF}
          LLBCInv -∗
          ((.block bi) ↦llbc{dq} v_loc) -∗
          OwnValFrac L S ρ f v_root v_loc hv_root -∗
          P_rest -∗
          (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a -∗
            Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  refine @LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a -∗ Φ (.val [.ptr a])) -∗
        WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗ OwnValFrac L S ρ f v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a -∗ Φ (.val [.ptr a])) -∗
        WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ x τ _ _ hacc _ henv
    dsimp only [LLBCSharp.Place.rootVar] at henv
    simp only [ofSymbolicPlace]
    iintro _ Hloc Hv Hrest HΦ
    iapply (twp_place_var henv)
    iapply HΦ
    dsimp only [PlaceResFocus, holeToValHole, toLLBCValHole]; ileft
    isplit; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []
    · iapply HasHoleAddr.block_here
    · iframe Hloc Hv Hrest
  · intro _ p h₀ v₀ v₁ _ hlook ih _ hacc hroot henv
    refine twp_resolvePlace_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .fst, PL.Addr.shift_zero]
        exact HasHoleAddr.step_fst)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .fst, PL.Addr.shift_zero]
        exact HasShrHoleAddr.step_fst)
      ih hacc hroot henv
  · intro _ p h₀ v₀ v₁ _ hlook hfst ih _ hacc hroot henv
    dsimp only [LLBCSharp.Place.rootVar] at hroot
    iintro #Hinv Hloc Hv Hrest HΦ
    dsimp only [ofSymbolicPlace, ofSymbolicField]
    iapply twp_place_proj_cps
    iapply (ih hacc hroot henv) $$ Hinv Hloc Hv Hrest
    iintro %a₀ Hfocus
    iexists a₀; isplit; · ipureintro; rfl
    dsimp only [PlaceResFocus]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hm_w, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
      icases OwnValFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValFrac.peek_pair $$ Hu with ⟨%v₀_llbc, %v₁_llbc, ⟨%heq_p, %hsz₀⟩, Hu⟩
      subst heq_p
      have hv₀_fst : v₀_llbc.sizeof = p.ty.fstSize := hsz₀.trans hfst
      ihave Hv := Hrestore $$ Hu
      iapply HΦ; ileft
      isplit; · ipureintro; exact ⟨hr, hns⟩
      rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .snd = p.ty.fstSize from
        compileFieldOffset_ofSymbolic p.ty .snd, ← hv₀_fst]
      isplitl []
      · rw [show toLLBCValHole (holeToValHole (h₀.step .snd)) =
            (toLLBCValHole (holeToValHole h₀)).step .snd from rfl]
        iapply (HasHoleAddr.step_snd hlu) $$ Hha
      · iframe Hloc Hv Hrest
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (v₀.pair v₁) := by
          rw [← lookup_step_loanShr_append hl_loan, ← hh_eq]; exact hlook
        obtain ⟨u_llbc, _, hlu, _, hmu⟩ := ValMatchesLLBC.lookup hlook_w hm_w
        rcases hmu with ⟨v₀_llbc, v₁_llbc, _, _, rfl, _, hm₀, _⟩
        have hv₀_fst : v₀_llbc.sizeof = p.ty.fstSize := hm₀.sizeof_eq.trans hfst
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .snd)
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hl_loan, hS, hm_w, (congrArg (·.step .snd) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy p.ty) .snd = p.ty.fstSize from
          compileFieldOffset_ofSymbolic p.ty .snd, ← hv₀_fst]
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []
        · rw [show stripShrValHole (vh_sub.step .snd) = (stripShrValHole vh_sub).step .snd from rfl]
          iapply (HasShrHoleAddr.step_snd hlu) $$ Hsha
        · iexact Hclose
  · intro _ p h₀ v τ₁ _ hlook ih _ hacc hroot henv
    refine twp_resolvePlace_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .left]
        exact HasHoleAddr.step_left)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .left]
        exact HasShrHoleAddr.step_left)
      ih hacc hroot henv
  · intro _ p h₀ v τ₀ _ hlook ih _ hacc hroot henv
    refine twp_resolvePlace_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .right]
        exact HasHoleAddr.step_right)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p.ty .right]
        exact HasShrHoleAddr.step_right)
      ih hacc hroot henv
  · intro _ p h₀ ℓ v _ _ hlook ih _ hacc hroot henv
    dsimp only [LLBCSharp.Place.rootVar] at hroot
    simp only [ofSymbolicPlace, toRuntimePlace_deref]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env (ofSymbolicPlace p)) =
        .load (toRuntimePlace env (ofSymbolicPlace p)) 1 from rfl]
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih hacc hroot henv) $$ Hinv Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PL.Iris.EctxItem.fillItem]
    dsimp only [PlaceResFocus]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hm_w, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
      icases OwnValFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValFrac.peek_borrowMut $$ Hu with ⟨%v_in, %heq, Hu⟩
      subst heq
      ihave Hv := Hrestore $$ Hu
      iapply (twp_deref_mut_load hsub hlu (by simpa using hns)) $$ Hinv Hha Hloc
      iintro %a' Hloc _ #Hha'
      iapply HΦ; ileft
      isplit; · ipureintro; exact ⟨hr, hns⟩
      isplitl []
      · rw [show toLLBCValHole (holeToValHole (h₀.step .borrowMut)) =
            (toLLBCValHole (holeToValHole h₀)).step .borrowMut from rfl]
        iexact Hha'
      · iframe Hloc Hv Hrest
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (.borrowMut ℓ v) := by
          rw [← lookup_step_loanShr_append hl_loan, ← hh_eq]; exact hlook
        obtain ⟨u_llbc, _, hlu, _, hmu⟩ := ValMatchesLLBC.lookup hlook_w hm_w
        rcases hmu with ⟨v_in, rfl, _⟩
        iapply (twp_shr_deref_mut_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$
          Haddr_s Hsha Hshr_s
        iintro %a' Hshr_s _ #Hsha'
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .borrowMut)
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hl_loan, hS, hm_w, (congrArg (·.step .borrowMut) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []
        · rw [show stripShrValHole (vh_sub.step .borrowMut) = (stripShrValHole vh_sub).step .borrowMut from rfl]
          iexact Hsha'
        · iexact Hclose
  · intro p h₀ h_loan ℓ τ_b w _ hlook₀ hlook_loan ih _ hacc hroot henv
    dsimp only [LLBCSharp.Place.rootVar] at hroot
    simp only [ofSymbolicPlace, toRuntimePlace_deref]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env (ofSymbolicPlace p)) =
        .load (toRuntimePlace env (ofSymbolicPlace p)) 1 from rfl]
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih hacc hroot henv) $$ Hinv Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PL.Iris.EctxItem.fillItem]
    dsimp only [PlaceResFocus]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan_s, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan_s, %hS_s, %hm_w, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_s⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook₀
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook₀
      icases OwnValFrac.lookup_peek hlook₀ hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValFrac.peek_borrowShr $$ Hu with ⟨%_, %_, %_, ⟨%heq_b, _, _⟩, #_, Hu⟩
      subst heq_b
      ihave Hv := Hrestore $$ Hu
      iapply (twp_deref_shr_load hsub hlu (by simpa using hns)) $$ Hinv Hha Hloc
      iintro %a' Hloc #Haddr'
      icases hacc h_loan ℓ w hlook_loan $$ [Hloc Hv Hrest] with
        ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hm_new⟩, Hshr_new, Hclose_new⟩
      · iframe Hloc Hv Hrest
      iapply HΦ; iright
      iexists ℓ, q_new, a', u_pl_new, hv_s_new, h_loan, w, Bool.true, .here
      isplit
      · ipureintro; exact ⟨hlook_loan, hS_new, hm_new, by simp⟩
      isplitl []; · iexact Haddr'
      isplitl [Hshr_new]; · iexact Hshr_new
      isplitl []; · dsimp only [stripShrValHole]; iapply HasShrHoleAddr.here
      · iexact Hclose_new
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan_s] at hlook₀; cases hlook₀
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (.borrowShr ℓ τ_b) := by
          rw [← lookup_step_loanShr_append hl_loan_s, ← hh_eq]; exact hlook₀
        obtain ⟨u_llbc, _, hlu, _, hmu⟩ := ValMatchesLLBC.lookup hlook_w hm_w
        rcases hmu with ⟨_, rfl, _⟩
        iapply (twp_shr_deref_shr_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$
          Haddr_s Hsha Hshr_s
        iintro %a' Hshr_s #Haddr'
        ihave Hall := Hclose_s $$ Hshr_s
        icases hacc h_loan ℓ w hlook_loan $$ Hall with
          ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hm_new⟩, Hshr_new, Hclose_new⟩
        iapply HΦ; iright
        iexists ℓ, q_new, a', u_pl_new, hv_s_new, h_loan, w, Bool.true, .here
        isplit
        · ipureintro; exact ⟨hlook_loan, hS_new, hm_new, by simp⟩
        isplitl []; · iexact Haddr'
        isplitl [Hshr_new]; · iexact Hshr_new
        isplitl []; · dsimp only [stripShrValHole]; iapply HasShrHoleAddr.here
        · iexact Hclose_new
  · intro _ _ _ _ ih; exact ih
  · intro p h₀ ℓ w _ hlook ih _ hacc hroot henv
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply Iris.twp.twp_fupd
    iapply (ih hacc hroot henv) $$ Hinv Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PlaceResFocus]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hm_w, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · have hlook_orig := hlook
      rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
      icases OwnValFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %f_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValFrac.peek_loanShr $$ Hu with ⟨%_, %v_in, ⟨%heq, _, _⟩, #_, Hu⟩
      subst heq
      ihave Hv := Hrestore $$ Hu
      imod (llbcInv_loanShr_addr hsub hlu (by simpa using hns)) $$ Hinv [Hloc] with ⟨Hloc, #Haddr⟩
      · iframe Hha Hloc
      icases hacc h₀ ℓ w hlook_orig $$ [Hloc Hv Hrest] with
        ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hm_new⟩, Hshr_new, Hclose_new⟩
      · iframe Hloc Hv Hrest
      imodintro
      iapply HΦ; iright
      iexists ℓ, q_new, a₀, u_pl_new, hv_s_new, h₀, w, Bool.false, .here
      isplit
      · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlook_orig, hS_new, hm_new, rfl⟩
      isplitl []; · iexact Haddr
      isplitl [Hshr_new]; · iexact Hshr_new
      isplitl []; · dsimp only [stripShrValHole]; iapply HasShrHoleAddr.here
      · iexact Hclose_new
    · cases atLoan with
      | true =>
        obtain ⟨rfl, rfl⟩ := hh_eq
        rw [hl_loan] at hlook; cases hlook
        imodintro
        iapply HΦ; iright
        iexists ℓ, q_s, a_r, u_pl, hv_s, h₀, w, Bool.false, .here
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hm_w, rfl⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []; · iexact Hsha
        · iexact Hclose
      | false =>
        imodintro
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .loanShr)
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hl_loan, hS, hm_w,
            (congrArg (·.step .loanShr) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []; · dsimp only [stripShrValHole]; iexact Hsha
        · iexact Hclose

theorem twp_resolvePlace {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h)
    (hacc : HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗
      ((.block bi) ↦llbc{dq} v_loc) -∗
      OwnValFrac L S ρ f v_root v_loc hv_root -∗
      P_rest -∗
      (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] :=
  twp_resolvePlace_aux hsub hres hacc hroot henv

theorem wp_resolvePlace {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h)
    (hacc : HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗
      ((.block bi) ↦llbc{dq} v_loc) -∗
      OwnValFrac L S ρ f v_root v_loc hv_root -∗
      P_rest -∗
      (∀ a, PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hv Hrest HΦ
  iapply Iris.twp.to_wp
  iapply (twp_resolvePlace hsub hres hacc hroot henv) $$ Hinv Hloc Hv Hrest HΦ

theorem twp_readPlace {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {v : LLBCSharp.Val}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hread : LLBCSharp.ReadPlace Ω k p v)
    (hacc : HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗
      ((.block bi) ↦llbc{dq} v_loc) -∗
      OwnValFrac L S ρ f v_root v_loc hv_root -∗
      P_rest -∗
      (∀ a, (∃ h, ⌜Ω.lookup h = some v ∧ v.sizeof = p.ty.sizeof⌝ ∗
        PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a) -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  cases hread with
  | mk hres hlook hsz =>
    iintro Hinv Hloc Hv Hrest HΦ
    iapply (twp_resolvePlace hsub hres hacc hroot henv) $$ Hinv Hloc Hv Hrest
    iintro %a Hfocus
    iapply HΦ
    iexists _
    isplit
    · ipureintro; exact ⟨hlook, hsz⟩
    · iexact Hfocus

theorem wp_readPlace {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f : FracMap} {P_rest : IProp GF}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {v : LLBCSharp.Val}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hread : LLBCSharp.ReadPlace Ω k p v)
    (hacc : HasShrLoanAcc L S ρ Ω iprop(((.block bi) ↦llbc{dq} v_loc) ∗ OwnValFrac L S ρ f v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗
      ((.block bi) ↦llbc{dq} v_loc) -∗
      OwnValFrac L S ρ f v_root v_loc hv_root -∗
      P_rest -∗
      (∀ a, (∃ h, ⌜Ω.lookup h = some v ∧ v.sizeof = p.ty.sizeof⌝ ∗
        PlaceResFocus L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f P_rest h a) -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hv Hrest HΦ
  iapply Iris.twp.to_wp
  iapply (twp_readPlace hsub hread hacc hroot henv) $$ Hinv Hloc Hv Hrest HΦ

/-! ## Section 4: CPS Operand, Rvalue, Branch, and Assignment Bridge Rules -/

theorem twp_operand_copy_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc} {dq : DFrac}
    {v_loc u v_copy : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u) (hcopy : LLBC.CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof) (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ vs, ⌜vs.length = p.ty.sizeof⌝ -∗ (loc ↦llbc{dq} v_loc) -∗
              HasValConcretizes v_copy vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.copy p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeOperand_copy,
    ← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_operand_copy_load hsub hlook hcopy hsz hnoShr hnotShr) $$ Hinv Hha Hloc Hk

theorem twp_shr_operand_copy_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {q : Qp}
    {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root u v_copy : LLBC.Val} {vh : LLBC.ValHole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some u) (hcopy : LLBC.CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof) (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            (∀ vs, ⌜vs.length = p.ty.sizeof⌝ -∗ (ℓ ↦shr{q} v_root) -∗
              HasValConcretizes v_copy vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.copy p)) @ s; E [{ Φ }] := by
  iintro #Haddr Hshr Hwp
  rw [toRuntimeOperand_copy,
    ← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Haddr Hha Hshr Hk

theorem twp_operand_move_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc}
    {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot p.ty) = some v_loc') (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ vs u_anon, ⌜vs.length = p.ty.sizeof⌝ -∗ (loc ↦llbc v_loc') -∗
              (u_anon ↦anon u) -∗ HasValConcretizes u vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.move p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeOperand_move,
    ← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_operand_move_load hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hloc Hk

theorem twp_operand_left_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₁ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.left v τ₁) (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
            Φ (.val (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_left]
  rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))) =
    (PL.Iris.Expr.val (.val [.false])).splat
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.false]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))).fillItem
      (toRuntimeOperand env op) =
    (toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%v, %vs₀, ⟨%hw, %hsz⟩, #Hvc, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  rw [show [PL.Cell.false] ++ (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof) =
      PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof) from rfl]
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, ((PL.compileOperand op).sumPad τ₁.sizeof)
  isplit
  · ipureintro; refine ⟨rfl, ?_⟩
    dsimp [PL.Operand.sumPad]; simp [List.length_replicate, hsz]; omega
  · iexact Hvc

theorem twp_operand_right_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₀ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.right v τ₀) (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
            Φ (.val (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_right]
  rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))) =
    (PL.Iris.Expr.val (.val [.true])).splat
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.true]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))).fillItem
      (toRuntimeOperand env op) =
    (toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%v, %vs₀, ⟨%hw, %hsz⟩, #Hvc, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  rw [show [PL.Cell.true] ++ (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof) =
      PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof) from rfl]
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, ((PL.compileOperand op).sumPad τ₀.sizeof)
  isplit
  · ipureintro; refine ⟨rfl, ?_⟩
    dsimp [PL.Operand.sumPad]; simp [List.length_replicate, hsz]; omega
  · iexact Hvc

theorem twp_operand_pair_cps {env : PL.Iris.VarEnv} {op₀ op₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op₀) @ s; E
      [{ w₀, ∃ v₀ vs₀, ⌜w₀ = .val vs₀⌝ ∗ HasValConcretizes v₀ vs₀ ∗
          WP (toRuntimeOperand env op₁) @ s; E
            [{ w₁, ∃ v₁ vs₁, ⌜w₁ = .val vs₁⌝ ∗ HasValConcretizes v₁ vs₁ ∗
                (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗ Φ (.val (vs₀ ++ vs₁))) }] }] ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_pair]
  rw [← show (PL.Iris.EctxItem.splatL (toRuntimeOperand env op₁)).fillItem (toRuntimeOperand env op₀) =
      (toRuntimeOperand env op₀).splat (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (toRuntimeOperand env op₁)))
  iapply twp.wand $$ Hwp
  iintro %w₀ ⟨%v₀, %vs₀, %hw₀, #Hvc₀, Hwp₁⟩; subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.splatR vs₀).fillItem (toRuntimeOperand env op₁) =
      (PL.Iris.Expr.val (.val vs₀)).splat (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR vs₀))
  iapply twp.wand $$ Hwp₁
  iintro %w₁ ⟨%v₁, %vs₁, %hw₁, #Hvc₁, Hk⟩; subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, vs₁
  isplit
  · ipureintro; rfl
  · iframe Hvc₀ Hvc₁

theorem hasValConcretizes_of_lit (l : LLBC.Lit) :
    ⊢@{IProp GF} HasValConcretizes (.lit l) [PL.Cell.lit (PL.compileLit l)] := by
  dsimp only [HasValConcretizes]; ipureintro; rfl

theorem hasValConcretizes_lit_int_inv {n : Int} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) (.lit (.int n)) vs ⊢ ⌜vs = PL.PLVal.int n⌝ := by
  dsimp only [HasValConcretizes]; exact BI.entails_refl

theorem hasValConcretizes_lit_bool_inv {b : Bool} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) (.lit (.bool b)) vs ⊢ ⌜vs = PL.PLVal.int (if b then 1 else 0)⌝ := by
  dsimp only [HasValConcretizes]; exact BI.entails_refl

theorem twp_rval_unop_cps {env : PL.Iris.VarEnv} {uop : LLBC.UnOp} {o : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E
      [{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }] ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeRval_unop,
    ← show (PL.Iris.EctxItem.unop (PL.compileUnOp uop)).fillItem (toRuntimeOperand env o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.unop (PL.compileUnOp uop)))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%n, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_unop
  iexact HΦ

theorem twp_rval_binop_cps {env : PL.Iris.VarEnv} {bop : LLBC.BinOp} {o₀ o₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o₀) @ s; E
      [{ w₀, ∃ n₀ : Int, ⌜w₀ = .val (PL.PLVal.int n₀)⌝ ∗
          WP (toRuntimeOperand env o₁) @ s; E
            [{ w₁, ∃ n₁ : Int, ⌜w₁ = .val (PL.PLVal.int n₁)⌝ ∗
                Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }] }] ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeRval_binop,
    ← show (PL.Iris.EctxItem.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)).fillItem
        (toRuntimeOperand env o₀) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)))
  iapply twp.wand $$ Hwp
  iintro %w₀ ⟨%n₀, %hw₀, Hwp₁⟩; subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR (PL.compileBinOp bop) (PL.PLVal.int n₀)).fillItem
        (toRuntimeOperand env o₁) =
      .binop (PL.compileBinOp bop) (.val (.val (PL.PLVal.int n₀))) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR (PL.compileBinOp bop) (PL.PLVal.int n₀)))
  iapply twp.wand $$ Hwp₁
  iintro %w₁ ⟨%n₁, %hw₁, HΦ⟩; subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop
  iexact HΦ

theorem twp_place_proj_zero_fupd_cps {env : PL.Iris.VarEnv} {p : LLBC.Place}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimePlace env p) @ s; E
      [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ |={E}=> Φ (.val [.ptr a]) }] ⊢
      WP ((toRuntimePlace env p).proj 0) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [← show (PL.Iris.EctxItem.proj 0).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).proj 0 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj 0))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.twp_fupd
  iapply PL.Iris.twp_proj
  rw [PL.Addr.shift_zero]
  iexact HΦ

theorem evalUnOp_neg (n : Int) :
    PL.Iris.evalUnOp (PL.compileUnOp .neg) n = PL.PLVal.int (-n) := rfl

theorem evalUnOp_not (b : Bool) :
    PL.Iris.evalUnOp (PL.compileUnOp .not) (if b then 1 else 0) =
      PL.PLVal.int (if !b then 1 else 0) := by
  cases b <;> rfl

theorem evalBinOp_add (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .add) n₀ n₁ = PL.PLVal.int (n₀ + n₁) := rfl

theorem evalBinOp_sub (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .sub) n₀ n₁ = PL.PLVal.int (n₀ - n₁) := rfl

theorem evalBinOp_mul (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .mul) n₀ n₁ = PL.PLVal.int (n₀ * n₁) := rfl

theorem evalBinOp_le (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .le) n₀ n₁ =
      PL.PLVal.int (if decide (n₀ ≤ n₁) then 1 else 0) := by
  dsimp only [PL.Iris.evalBinOp, PL.compileBinOp]; split <;> simp_all

theorem evalBinOp_eq (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .eq) n₀ n₁ =
      PL.PLVal.int (if decide (n₀ = n₁) then 1 else 0) := by
  dsimp only [PL.Iris.evalBinOp, PL.compileBinOp]; split <;> simp_all

theorem twp_rval_op_cps {env : PL.Iris.VarEnv} {o : LLBC.Operand} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E [{ Φ }] ⊢
      WP (toRuntimeRval env (.op o)) @ s; E [{ Φ }] :=
  twp_rval_op

theorem twp_rval_mutBorrow_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc}
    {v_loc u : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u) (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ ℓ u_anon v_loc', ⌜v_loc.update vh (.loanMut ℓ p.ty) = some v_loc'⌝ -∗
              (loc ↦llbc v_loc') -∗ (u_anon ↦anon .borrowMut ℓ u) -∗ (ℓ ↦addr a) -∗
              HasValConcretizes (.borrowMut ℓ u) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (.mutBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeRval_mutBorrow]
  iapply twp_place_proj_zero_fupd_cps
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  iexists a; isplit
  · ipureintro; rfl
  imod (llbcInv_mutBorrow hsub hlook hsz hnotShr) $$ Hinv [Hloc] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc', Hanon, #Haddr, #Hvc⟩
  · iframe Hha Hloc
  imodintro
  iapply Hk $$ [] Hloc' Hanon Haddr Hvc
  ipureintro; exact hupd

theorem twp_rval_sharedReservedBorrow_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {loc : RtLoc} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ ℓ u_anon v_loc', ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
              (loc ↦llbc v_loc') -∗ (ℓ ↦shr{1} u) -∗
              (u_anon ↦anon borrowShrResVal isRes ℓ) -∗ (ℓ ↦addr a) -∗
              HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte, toRuntimeRval_sharedBorrow]
    iapply twp_place_proj_zero_fupd_cps
    iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
    iexists a; isplit
    · ipureintro; rfl
    imod (llbcInv_sharedReservedBorrow false hsub hlook hnotShr) $$ Hinv [Hloc] with
      ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc', Hshr, Hanon, #Haddr, #Hvc⟩
    · iframe Hha Hloc
    imodintro
    iapply Hk $$ [] Hloc' Hshr Hanon Haddr Hvc
    ipureintro; exact hupd
  · simp only [↓reduceIte, toRuntimeRval_reservedBorrow]
    iapply twp_place_proj_zero_fupd_cps
    iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
    iexists a; isplit
    · ipureintro; rfl
    imod (llbcInv_sharedReservedBorrow true hsub hlook hnotShr) $$ Hinv [Hloc] with
      ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc', Hshr, Hanon, #Haddr, #Hvc⟩
    · iframe Hha Hloc
    imodintro
    iapply Hk $$ [] Hloc' Hshr Hanon Haddr Hvc
    ipureintro; exact hupd

theorem twp_rval_sharedReservedBorrow_reuse_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {loc : RtLoc} {dq : DFrac} {v_loc u₀ : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ : LLBC.Loan} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ u_anon, (loc ↦llbc{dq} v_loc) -∗ (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
              (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
              Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte, toRuntimeRval_sharedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    imod (llbcInv_sharedReservedBorrow_reuse false hsub hlook hnotShr) $$ Hinv [Hloc] with
      ⟨%u_anon, Hloc', Hanon, #Haddr, #Hvc⟩
    · iframe Hha Hloc
    imodintro; iapply Hk $$ Hloc' Hanon Haddr Hvc
  · simp only [↓reduceIte, toRuntimeRval_reservedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    imod (llbcInv_sharedReservedBorrow_reuse true hsub hlook hnotShr) $$ Hinv [Hloc] with
      ⟨%u_anon, Hloc', Hanon, #Haddr, #Hvc⟩
    · iframe Hha Hloc
    imodintro; iapply Hk $$ Hloc' Hanon Haddr Hvc

theorem twp_rval_sharedBorrow_shr_reuse_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {q : Qp} {ℓ_s ℓ : LLBC.Loan} {a_r : PL.Addr}
    {u_pl u₀ : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : u_pl.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (ℓ_s ↦addr a_r) -∗ (ℓ_s ↦shr{q} u_pl) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_r u_pl vh a ∗
            (∀ u_anon, (ℓ_s ↦shr{q} u_pl) -∗ (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
              (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
              Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv #Haddr_s Hshr Hwp
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte, toRuntimeRval_sharedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    icases shrLoanTok_lookup_loanShr_addr hlook hnotShr $$ Haddr_s Hha Hshr with ⟨Hshr', #Haddr⟩
    imod (llbcInv_alloc_borrowShrRes false hsub) $$ Hinv Haddr with ⟨%u_anon, Hanon, #Hvc⟩
    imodintro; iapply Hk $$ Hshr' Hanon Haddr Hvc
  · simp only [↓reduceIte, toRuntimeRval_reservedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    icases shrLoanTok_lookup_loanShr_addr hlook hnotShr $$ Haddr_s Hha Hshr with ⟨Hshr', #Haddr⟩
    imod (llbcInv_alloc_borrowShrRes true hsub) $$ Hinv Haddr with ⟨%u_anon, Hanon, #Hvc⟩
    imodintro; iapply Hk $$ Hshr' Hanon Haddr Hvc

theorem twp_rval_sharedReservedBorrow_addr_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗
            |={E}=> ∃ ℓ, (ℓ ↦addr a) ∗
              (∀ u_anon, (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
                HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
                Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv Hwp
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte, toRuntimeRval_sharedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, Hupd⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    imod Hupd with ⟨%ℓ, #Haddr, Hk⟩
    imod (llbcInv_alloc_borrowShrRes false hsub) $$ Hinv Haddr with ⟨%u_anon, Hanon, #Hvc⟩
    imodintro; iapply Hk $$ Hanon Hvc
  · simp only [↓reduceIte, toRuntimeRval_reservedBorrow]
    iapply twp_place_proj_zero_fupd_cps; iapply twp.wand $$ Hwp
    iintro %w ⟨%a, %hw, Hupd⟩; subst hw; iexists a; isplit
    · ipureintro; rfl
    imod Hupd with ⟨%ℓ, #Haddr, Hk⟩
    imod (llbcInv_alloc_borrowShrRes true hsub) $$ Hinv Haddr with ⟨%u_anon, Hanon, #Hvc⟩
    imodintro; iapply Hk $$ Hanon Hvc

theorem twp_rval_sharedBorrow_shr_fresh_cps {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {q : Qp} {ℓ_s : LLBC.Loan} {a_r : PL.Addr}
    {u_pl u_sub : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : u_pl.lookup vh = some u_sub)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (ℓ_s ↦addr a_r) -∗ (ℓ_s ↦shr{q} u_pl) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_r u_pl vh a ∗
            (∀ ℓ_fresh u_anon u_pl', ⌜u_pl.update vh (.loanShr ℓ_fresh u_sub) = some u_pl'⌝ -∗
              (ℓ_s ↦shr{q} u_pl') -∗ (ℓ_fresh ↦addr a) -∗ (ℓ_fresh ↦shr{q} u_sub) -∗
              (u_anon ↦anon .borrowShr ℓ_fresh) -∗
              HasValConcretizes (.borrowShr ℓ_fresh) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (.sharedBorrow p)) @ s; E [{ Φ }] := by
  iintro #Hinv #Haddr_s Hshr Hwp
  rw [toRuntimeRval_sharedBorrow]
  iapply twp_place_proj_zero_fupd_cps
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  iexists a; isplit
  · ipureintro; rfl
  icases shrLoanTok_addr_equiv.mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Haddr_s Hshr
  icases shrValCells_lookup_acc vh hlook hnotShr $$ Hcells with ⟨%a', #Hha', Hsub_cells, Hclose⟩
  icases hasShrHoleAddr_agree $$ Hha Hha' with %ha_eq
  subst ha_eq
  imod (llbcInv_mint_sub_shrLoan hsub) $$ Hinv Hsub_cells with ⟨%ℓ_fresh, #Haddr_fresh, Hshr_fresh⟩
  obtain ⟨u_pl', hupd, _⟩ := LLBC.Val.update_lookup_self u_pl vh hlook (.loanShr ℓ_fresh u_sub)
  have had_ent : (ℓ_fresh ↦addr a) ⊢ shrValCells (GF := GF) q a (.loanShr ℓ_fresh u_sub) := by
    change (ℓ_fresh ↦addr a) ⊢ (ℓ_fresh ↦addr a); exact BI.entails_refl
  icases had_ent $$ Haddr_fresh with Hfresh_cell
  ihave Hcells' := Hclose $$ [] Hfresh_cell
  · ipureintro; exact ⟨rfl, hupd⟩
  icases shrLoanTok_addr_equiv.mpr $$ [Hcells'] with ⟨_, Hshr'⟩
  · iframe Haddr_s Hcells'
  imod (llbcInv_alloc_borrowShrRes false hsub) $$ Hinv Haddr_fresh with ⟨%u_anon, Hanon, #Hvc⟩
  have hanon_ent : (iprop(u_anon ↦anon borrowShrResVal false ℓ_fresh) : IProp GF) ⊢
      iprop(u_anon ↦anon LLBC.Val.borrowShr ℓ_fresh) := by
    change iprop(u_anon ↦anon LLBC.Val.borrowShr ℓ_fresh) ⊢ _; exact BI.entails_refl
  have hvc_ent : HasValConcretizes (GF := GF) (borrowShrResVal false ℓ_fresh) [.ptr a] ⊢
      HasValConcretizes (.borrowShr ℓ_fresh) [.ptr a] := by
    change HasValConcretizes (.borrowShr ℓ_fresh) [.ptr a] ⊢ _; exact BI.entails_refl
  icases hanon_ent $$ Hanon with Hanon'
  icases hvc_ent $$ Hvc with #Hvc'
  imodintro
  iapply Hk $$ [] Hshr' Haddr_fresh Hshr_fresh Hanon' Hvc'
  ipureintro; exact hupd

theorem twp_ite_cps {env : PL.Iris.VarEnv} {cond : LLBC.Operand} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env cond) @ s; E
      [{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          if n ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
          else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }] }] ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeStmt_ite,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      (toRuntimeOperand env cond).ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%n, %hw, Hbr⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  by_cases hn : n = 0
  · subst hn
    have hbr_ent : iprop(if (0 : Int) ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
        else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) ⊢
        WP (toRuntimeStmt env s₁) @ s; E [{ Φ }] := by simp
    icases hbr_ent $$ Hbr with Hbr'
    iapply PL.Iris.twp_ite_false; iexact Hbr'
  · have hbr_ent : iprop(if n ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
        else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) ⊢
        WP (toRuntimeStmt env s₀) @ s; E [{ Φ }] := by simp [hn]
    icases hbr_ent $$ Hbr with Hbr'
    iapply (PL.Iris.twp_ite_true hn); iexact Hbr'

theorem twp_matchSum_left_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {τ₁ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            ((loc ↦llbc{dq} v_loc) -∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]) }] -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_sum_tag_left hsub hlook hnotShr) $$ Hinv Hha Hloc
  iintro Hloc
  rw [show [PL.Cell.false] = PL.PLVal.int 0 from rfl]
  iapply PL.Iris.twp_ite_false
  iapply Hk $$ Hloc

theorem twp_matchSum_right_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {τ₀ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            ((loc ↦llbc{dq} v_loc) -∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) }] -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_sum_tag_right hsub hlook hnotShr) $$ Hinv Hha Hloc
  iintro Hloc
  rw [show [PL.Cell.true] = PL.PLVal.int 1 from rfl]
  iapply (PL.Iris.twp_ite_true (by decide : (1 : Int) ≠ 0))
  iapply Hk $$ Hloc

theorem twp_shr_matchSum_left_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {q : Qp} {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root v : LLBC.Val} {vh : LLBC.ValHole}
    {τ₁ : LLBC.Ty} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            ((ℓ ↦shr{q} v_root) -∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]) }] -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  iintro #Haddr Hshr Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Haddr Hha Hshr
  iintro Hshr
  rw [show [PL.Cell.false] = PL.PLVal.int 0 from rfl]
  iapply PL.Iris.twp_ite_false
  iapply Hk $$ Hshr

theorem twp_shr_matchSum_right_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {q : Qp} {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root v : LLBC.Val} {vh : LLBC.ValHole}
    {τ₀ : LLBC.Ty} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            ((ℓ ↦shr{q} v_root) -∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) }] -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  iintro #Haddr Hshr Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Haddr Hha Hshr
  iintro Hshr
  rw [show [PL.Cell.true] = PL.PLVal.int 1 from rfl]
  iapply (PL.Iris.twp_ite_true (by decide : (1 : Int) ≠ 0))
  iapply Hk $$ Hshr

theorem twp_assign_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {rv : LLBC.Rval}
    {Φ : PL.Iris.RtVal → IProp GF} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimeRval env rv) @ s; E
        [{ w_rv, ∃ (vs : PL.PLVal) (loc : RtLoc) (v_loc v_loc' v_old v_new : LLBC.Val) (vh : LLBC.ValHole),
            ⌜w_rv = .val vs ∧ v_loc.lookup vh = some v_old ∧ v_old.hasOuterLoan = Bool.false ∧
              v_loc.update vh v_new = some v_loc' ∧ v_new.sizeof = v_old.sizeof ∧
              v_new.isLLBC = Bool.true ∧ LLBC.CopyVal v_new v_new ∧
              vh.insideSharedValue = Bool.false⌝ ∗
            HasValConcretizes v_new vs ∗ (loc ↦llbc v_loc) ∗
            WP (toRuntimePlace env p) @ s; E
              [{ w_p, ∃ a, ⌜w_p = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
                  (∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) }] }] -∗
      WP (toRuntimeStmt env (.assign p rv)) @ s; E [{ Φ }] := by
  iintro #Hinv Hwp
  rw [toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      (toRuntimePlace env p).store (toRuntimeRval env rv) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply twp.wand $$ Hwp
  iintro %w_rv ⟨%vs, %loc, %v_loc, %v_loc', %v_old, %v_new, %vh,
    ⟨%hw_rv, %hlook, %hloan, %hupd, %hsz, %hisLLBC, %hcopy, %hnotShr⟩, #Hvc, Hloc, Hwp_p⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).store (.val (.val vs)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL vs))
  iapply twp.wand $$ Hwp_p
  iintro %w_p ⟨%a, %hw_p, #Hha, Hk⟩; subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_assign_store hsub hlook hloan hupd hsz hisLLBC hcopy hnotShr) $$ Hinv Hha Hvc Hloc Hk

theorem twp_assign_from_anon_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {rv : LLBC.Rval}
    {Φ : PL.Iris.RtVal → IProp GF} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimeRval env rv) @ s; E
        [{ w_rv, ∃ (vs : PL.PLVal) (loc : RtLoc) (u_src : LLBC.Unnamed)
            (v_loc v_loc' v_old v_new : LLBC.Val) (vh : LLBC.ValHole),
            ⌜w_rv = .val vs ∧ v_loc.lookup vh = some v_old ∧ v_old.hasOuterLoan = Bool.false ∧
              v_loc.update vh v_new = some v_loc' ∧ v_new.sizeof = v_old.sizeof ∧
              vh.insideSharedValue = Bool.false⌝ ∗
            HasValConcretizes v_new vs ∗ (loc ↦llbc v_loc) ∗ (u_src ↦anon v_new) ∗
            WP (toRuntimePlace env p) @ s; E
              [{ w_p, ∃ a, ⌜w_p = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
                  ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }] }] -∗
      WP (toRuntimeStmt env (.assign p rv)) @ s; E [{ Φ }] := by
  iintro #Hinv Hwp
  rw [toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      (toRuntimePlace env p).store (toRuntimeRval env rv) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply twp.wand $$ Hwp
  iintro %w_rv ⟨%vs, %loc, %u_src, %v_loc, %v_loc', %v_old, %v_new, %vh,
    ⟨%hw_rv, %hlook, %hloan, %hupd, %hsz, %hnotShr⟩, #Hvc, Hloc, Hanon, Hwp_p⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).store (.val (.val vs)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL vs))
  iapply twp.wand $$ Hwp_p
  iintro %w_p ⟨%a, %hw_p, #Hha, Hk⟩; subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_assign_from_anon_store hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc Hanon Hk

def CallArgsWP (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    List PL.PLVal → List PL.Iris.Expr → IProp GF
  | before, [] => iprop(WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before)) @ s; E {{ Φ }})
  | before, e :: after =>
      iprop(WP e @ s; E {{ w, ∃ v, ⌜w = .val v⌝ ∗ CallArgsWP fnName Φ (before ++ [v]) after }})

theorem wp_call_eval_args (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    ∀ (after : List PL.Iris.Expr) (before : List PL.PLVal),
      CallArgsWP (s := s) (E := E) fnName Φ before after ⊢
        WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ after)) @ s; E {{ Φ }} := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [CallArgsWP, List.append_nil]
    exact BI.entails_refl
  | cons e after ih =>
    intro before
    dsimp only [CallArgsWP]
    iintro H
    rw [← show (PL.Iris.EctxItem.callArg fnName before after).fillItem e =
        PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.callArg fnName before after))
    iapply wp_wand $$ H
    iintro %w ⟨%v, %hw, Hrest⟩; subst hw
    dsimp only [PL.Iris.EctxItem.fillItem]
    have heq : PL.Iris.EctxItem.valExprs before ++ PL.Iris.Expr.val (PL.Iris.RtVal.val v) :: after =
        PL.Iris.EctxItem.valExprs (before ++ [v]) ++ after := by
      simp [PL.Iris.EctxItem.valExprs_append, PL.Iris.EctxItem.valExprs_cons,
        PL.Iris.EctxItem.valExprs_nil]
    rw [heq]
    iapply ih
    iexact Hrest

theorem wp_call_cps {env : PL.Iris.VarEnv} {dest : LLBC.Place} {fnName : FunName}
    {args : List LLBC.Operand} {Φ : PL.Iris.RtVal → IProp GF} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) @ s; E
        {{ w_call, ∃ (vs : PL.PLVal) (loc : RtLoc) (u_src : LLBC.Unnamed)
            (v_loc v_loc' v_old v_ret : LLBC.Val) (vh : LLBC.ValHole),
            ⌜w_call = .val vs ∧ v_loc.lookup vh = some v_old ∧ v_old.hasOuterLoan = Bool.false ∧
              v_loc.update vh v_ret = some v_loc' ∧ v_ret.sizeof = v_old.sizeof ∧
              vh.insideSharedValue = Bool.false⌝ ∗
            HasValConcretizes v_ret vs ∗ (loc ↦llbc v_loc) ∗ (u_src ↦anon v_ret) ∗
            WP (toRuntimePlace env dest) @ s; E
              {{ w_p, ∃ a, ⌜w_p = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
                  ▷ ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }} }} -∗
      WP (toRuntimeStmt env (.call dest fnName args)) @ s; E {{ Φ }} := by
  iintro #Hinv Hwp
  rw [toRuntimeStmt_call,
    ← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) =
      (toRuntimePlace env dest).store
        (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply wp_wand $$ Hwp
  iintro %w_call ⟨%vs, %loc, %u_src, %v_loc, %v_loc', %v_old, %v_ret, %vh,
    ⟨%hw_call, %hlook, %hloan, %hupd, %hsz, %hnotShr⟩, #Hvc, Hloc, Hanon, Hwp_p⟩
  subst hw_call
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      (toRuntimePlace env dest).store (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ Hwp_p
  iintro %w_p ⟨%a, %hw_p, #Hha, Hk⟩; subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_assign_from_anon_store hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc Hanon Hk

theorem wp_ite_cps {env : PL.Iris.VarEnv} {cond : LLBC.Operand} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env cond) @ s; E
      {{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
          else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} }} ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E {{ Φ }} := by
  iintro Hwp
  rw [toRuntimeStmt_ite,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      (toRuntimeOperand env cond).ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%n, %hw, Hbr⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  by_cases hn : n = 0
  · subst hn
    have hbr_ent : iprop(if (0 : Int) ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} := by simp
    icases hbr_ent $$ Hbr with Hbr'
    iapply PL.Iris.wp_ite_false; iexact Hbr'
  · have hbr_ent : iprop(if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }} := by simp [hn]
    icases hbr_ent $$ Hbr with Hbr'
    iapply (PL.Iris.wp_ite_true hn); iexact Hbr'

theorem wp_matchSum_left_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {τ₁ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        {{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            ((loc ↦llbc{dq} v_loc) -∗ ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}) }} -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.to_wp
  iapply (twp_sum_tag_left hsub hlook hnotShr) $$ Hinv Hha Hloc
  iintro Hloc
  rw [show [PL.Cell.false] = PL.PLVal.int 0 from rfl]
  iapply PL.Iris.wp_ite_false
  iapply Hk $$ Hloc

theorem wp_matchSum_right_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {τ₀ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        {{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            ((loc ↦llbc{dq} v_loc) -∗ ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) }} -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  iintro #Hinv Hloc Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.to_wp
  iapply (twp_sum_tag_right hsub hlook hnotShr) $$ Hinv Hha Hloc
  iintro Hloc
  rw [show [PL.Cell.true] = PL.PLVal.int 1 from rfl]
  iapply (PL.Iris.wp_ite_true (by decide : (1 : Int) ≠ 0))
  iapply Hk $$ Hloc

theorem wp_shr_matchSum_left_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {q : Qp} {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root v : LLBC.Val} {vh : LLBC.ValHole}
    {τ₁ : LLBC.Ty} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        {{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            ((ℓ ↦shr{q} v_root) -∗ ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}) }} -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  iintro #Haddr Hshr Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.to_wp
  iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Haddr Hha Hshr
  iintro Hshr
  rw [show [PL.Cell.false] = PL.PLVal.int 0 from rfl]
  iapply PL.Iris.wp_ite_false
  iapply Hk $$ Hshr

theorem wp_shr_matchSum_right_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {s₀ s₁ : LLBC.Stmt}
    {q : Qp} {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root v : LLBC.Val} {vh : LLBC.ValHole}
    {τ₀ : LLBC.Ty} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        {{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            ((ℓ ↦shr{q} v_root) -∗ ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) }} -∗
      WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  iintro #Haddr Hshr Hwp
  rw [toRuntimeStmt_matchSum,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        ((toRuntimePlace env p).load 1) =
      ((toRuntimePlace env p).load 1).ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).load 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%a, %hw, #Hha, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.to_wp
  iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Haddr Hha Hshr
  iintro Hshr
  rw [show [PL.Cell.true] = PL.PLVal.int 1 from rfl]
  iapply (PL.Iris.wp_ite_true (by decide : (1 : Int) ≠ 0))
  iapply Hk $$ Hshr

theorem wp_assign_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {rv : LLBC.Rval}
    {Φ : PL.Iris.RtVal → IProp GF} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimeRval env rv) @ s; E
        {{ w_rv, ∃ (vs : PL.PLVal) (loc : RtLoc) (v_loc v_loc' v_old v_new : LLBC.Val) (vh : LLBC.ValHole),
            ⌜w_rv = .val vs ∧ v_loc.lookup vh = some v_old ∧ v_old.hasOuterLoan = Bool.false ∧
              v_loc.update vh v_new = some v_loc' ∧ v_new.sizeof = v_old.sizeof ∧
              v_new.isLLBC = Bool.true ∧ LLBC.CopyVal v_new v_new ∧
              vh.insideSharedValue = Bool.false⌝ ∗
            HasValConcretizes v_new vs ∗ (loc ↦llbc v_loc) ∗
            WP (toRuntimePlace env p) @ s; E
              {{ w_p, ∃ a, ⌜w_p = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
                  (▷ ∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) }} }} -∗
      WP (toRuntimeStmt env (.assign p rv)) @ s; E {{ Φ }} := by
  iintro #Hinv Hwp
  rw [toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      (toRuntimePlace env p).store (toRuntimeRval env rv) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply wp_wand $$ Hwp
  iintro %w_rv ⟨%vs, %loc, %v_loc, %v_loc', %v_old, %v_new, %vh,
    ⟨%hw_rv, %hlook, %hloan, %hupd, %hsz, %hisLLBC, %hcopy, %hnotShr⟩, #Hvc, Hloc, Hwp_p⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).store (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ Hwp_p
  iintro %w_p ⟨%a, %hw_p, #Hha, Hk⟩; subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_assign_store hsub hlook hloan hupd hsz hisLLBC hcopy hnotShr) $$ Hinv Hha Hvc Hloc Hk

theorem wp_assign_from_anon_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {rv : LLBC.Rval}
    {Φ : PL.Iris.RtVal → IProp GF} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimeRval env rv) @ s; E
        {{ w_rv, ∃ (vs : PL.PLVal) (loc : RtLoc) (u_src : LLBC.Unnamed)
            (v_loc v_loc' v_old v_new : LLBC.Val) (vh : LLBC.ValHole),
            ⌜w_rv = .val vs ∧ v_loc.lookup vh = some v_old ∧ v_old.hasOuterLoan = Bool.false ∧
              v_loc.update vh v_new = some v_loc' ∧ v_new.sizeof = v_old.sizeof ∧
              vh.insideSharedValue = Bool.false⌝ ∗
            HasValConcretizes v_new vs ∗ (loc ↦llbc v_loc) ∗ (u_src ↦anon v_new) ∗
            WP (toRuntimePlace env p) @ s; E
              {{ w_p, ∃ a, ⌜w_p = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
                  ▷ ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }} }} -∗
      WP (toRuntimeStmt env (.assign p rv)) @ s; E {{ Φ }} := by
  iintro #Hinv Hwp
  rw [toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      (toRuntimePlace env p).store (toRuntimeRval env rv) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply wp_wand $$ Hwp
  iintro %w_rv ⟨%vs, %loc, %u_src, %v_loc, %v_loc', %v_old, %v_new, %vh,
    ⟨%hw_rv, %hlook, %hloan, %hupd, %hsz, %hnotShr⟩, #Hvc, Hloc, Hanon, Hwp_p⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).store (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ Hwp_p
  iintro %w_p ⟨%a, %hw_p, #Hha, Hk⟩; subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_assign_from_anon_store hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc Hanon Hk

theorem wp_operand_copy_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc} {dq : DFrac}
    {v_loc u v_copy : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u) (hcopy : LLBC.CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof) (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ vs, ⌜vs.length = p.ty.sizeof⌝ -∗ (loc ↦llbc{dq} v_loc) -∗
              HasValConcretizes v_copy vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.copy p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hwp; iapply Iris.twp.to_wp
  iapply (twp_operand_copy_cps hsub hlook hcopy hsz hnoShr hnotShr) $$ Hinv Hloc Hwp

theorem wp_shr_operand_copy_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {q : Qp}
    {ℓ : LLBC.Loan} {a_root : PL.Addr} {v_root u v_copy : LLBC.Val} {vh : LLBC.ValHole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some u) (hcopy : LLBC.CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof) (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      (ℓ ↦addr a_root) -∗ (ℓ ↦shr{q} v_root) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_root v_root vh a ∗
            (∀ vs, ⌜vs.length = p.ty.sizeof⌝ -∗ (ℓ ↦shr{q} v_root) -∗
              HasValConcretizes v_copy vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.copy p)) @ s; E {{ Φ }} := by
  iintro Haddr Hshr Hwp; iapply Iris.twp.to_wp
  iapply (twp_shr_operand_copy_cps hlook hcopy hsz hnoShr hnotShr) $$ Haddr Hshr Hwp

theorem wp_operand_move_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc}
    {v_loc v_loc' u : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot p.ty) = some v_loc') (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ vs u_anon, ⌜vs.length = p.ty.sizeof⌝ -∗ (loc ↦llbc v_loc') -∗
              (u_anon ↦anon u) -∗ HasValConcretizes u vs -∗ Φ (.val vs)) }] -∗
      WP (toRuntimeOperand env (.move p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hwp; iapply Iris.twp.to_wp
  iapply (twp_operand_move_cps hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hloc Hwp

theorem wp_operand_left_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₁ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.left v τ₁) (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
            Φ (.val (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_operand_left_cps; iexact H

theorem wp_operand_right_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₀ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.right v τ₀) (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
            Φ (.val (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_operand_right_cps; iexact H

theorem wp_operand_pair_cps {env : PL.Iris.VarEnv} {op₀ op₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op₀) @ s; E
      [{ w₀, ∃ v₀ vs₀, ⌜w₀ = .val vs₀⌝ ∗ HasValConcretizes v₀ vs₀ ∗
          WP (toRuntimeOperand env op₁) @ s; E
            [{ w₁, ∃ v₁ vs₁, ⌜w₁ = .val vs₁⌝ ∗ HasValConcretizes v₁ vs₁ ∗
                (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗ Φ (.val (vs₀ ++ vs₁))) }] }] ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_operand_pair_cps; iexact H

theorem wp_rval_op_cps {env : PL.Iris.VarEnv} {o : LLBC.Operand} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E [{ Φ }] ⊢
      WP (toRuntimeRval env (.op o)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_rval_op_cps; iexact H

theorem wp_rval_unop_cps {env : PL.Iris.VarEnv} {uop : LLBC.UnOp} {o : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E
      [{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }] ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_rval_unop_cps; iexact H

theorem wp_rval_binop_cps {env : PL.Iris.VarEnv} {bop : LLBC.BinOp} {o₀ o₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o₀) @ s; E
      [{ w₀, ∃ n₀ : Int, ⌜w₀ = .val (PL.PLVal.int n₀)⌝ ∗
          WP (toRuntimeOperand env o₁) @ s; E
            [{ w₁, ∃ n₁ : Int, ⌜w₁ = .val (PL.PLVal.int n₁)⌝ ∗
                Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }] }] ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E {{ Φ }} := by
  iintro H; iapply Iris.twp.to_wp; iapply twp_rval_binop_cps; iexact H

theorem wp_rval_mutBorrow_cps {env : PL.Iris.VarEnv} {p : LLBC.Place} {loc : RtLoc}
    {v_loc u : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u) (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ ℓ u_anon v_loc', ⌜v_loc.update vh (.loanMut ℓ p.ty) = some v_loc'⌝ -∗
              (loc ↦llbc v_loc') -∗ (u_anon ↦anon .borrowMut ℓ u) -∗ (ℓ ↦addr a) -∗
              HasValConcretizes (.borrowMut ℓ u) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (.mutBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_mutBorrow_cps hsub hlook hsz hnotShr) $$ Hinv Hloc Hwp

theorem wp_rval_sharedReservedBorrow_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {loc : RtLoc} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ ℓ u_anon v_loc', ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
              (loc ↦llbc v_loc') -∗ (ℓ ↦shr{1} u) -∗
              (u_anon ↦anon borrowShrResVal isRes ℓ) -∗ (ℓ ↦addr a) -∗
              HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_sharedReservedBorrow_cps isRes hsub hlook hnotShr) $$ Hinv Hloc Hwp

theorem wp_rval_sharedReservedBorrow_reuse_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {loc : RtLoc} {dq : DFrac} {v_loc u₀ : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ : LLBC.Loan} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (loc ↦llbc{dq} v_loc) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasHoleAddr loc v_loc vh a ∗
            (∀ u_anon, (loc ↦llbc{dq} v_loc) -∗ (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
              (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
              Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Hloc Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_sharedReservedBorrow_reuse_cps isRes hsub hlook hnotShr) $$ Hinv Hloc Hwp

theorem wp_rval_sharedBorrow_shr_reuse_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {q : Qp} {ℓ_s ℓ : LLBC.Loan} {a_r : PL.Addr}
    {u_pl u₀ : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : u_pl.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (ℓ_s ↦addr a_r) -∗ (ℓ_s ↦shr{q} u_pl) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_r u_pl vh a ∗
            (∀ u_anon, (ℓ_s ↦shr{q} u_pl) -∗ (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
              (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
              Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Haddr Hshr Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_sharedBorrow_shr_reuse_cps isRes hsub hlook hnotShr) $$ Hinv Haddr Hshr Hwp

theorem wp_rval_sharedBorrow_shr_fresh_cps {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {q : Qp} {ℓ_s : LLBC.Loan} {a_r : PL.Addr}
    {u_pl u_sub : LLBC.Val} {vh : LLBC.ValHole} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hlook : u_pl.lookup vh = some u_sub)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBCInv -∗ (ℓ_s ↦addr a_r) -∗ (ℓ_s ↦shr{q} u_pl) -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ HasShrHoleAddr a_r u_pl vh a ∗
            (∀ ℓ_fresh u_anon u_pl', ⌜u_pl.update vh (.loanShr ℓ_fresh u_sub) = some u_pl'⌝ -∗
              (ℓ_s ↦shr{q} u_pl') -∗ (ℓ_fresh ↦addr a) -∗ (ℓ_fresh ↦shr{q} u_sub) -∗
              (u_anon ↦anon .borrowShr ℓ_fresh) -∗
              HasValConcretizes (.borrowShr ℓ_fresh) [.ptr a] -∗ Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (.sharedBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Haddr Hshr Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_sharedBorrow_shr_fresh_cps hsub hlook hnotShr) $$ Hinv Haddr Hshr Hwp

theorem wp_rval_sharedReservedBorrow_addr_cps (isRes : Bool) {env : PL.Iris.VarEnv}
    {p : LLBC.Place} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF}
      LLBCInv -∗
      WP (toRuntimePlace env p) @ s; E
        [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗
            |={E}=> ∃ ℓ, (ℓ ↦addr a) ∗
              (∀ u_anon, (u_anon ↦anon borrowShrResVal isRes ℓ) -∗
                HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] -∗
                Φ (.val [.ptr a])) }] -∗
      WP (toRuntimeRval env (if isRes then .reservedBorrow p else .sharedBorrow p)) @ s; E {{ Φ }} := by
  iintro Hinv Hwp; iapply Iris.twp.to_wp
  iapply (twp_rval_sharedReservedBorrow_addr_cps isRes hsub) $$ Hinv Hwp

end BridgeVars

end LeanDev.LLBCSharp.IrisWP
