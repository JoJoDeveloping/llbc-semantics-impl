import LeanDev.LLBCSharp.Generic.SubstTopExpand
import LeanDev.LLBCSharp.Generic.SubstTopExpandCall
import LeanDev.LLBCSharp.Generic.ComposeGenDeriv
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeExterns
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.Examples.NormITreeLhs
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for `apply_id_twice<&'2 mut Int>` (`Examples/GenericSafeComposeMut.lean`)

Sub-Wave B2 deliverable proving `id_twice_mut_int_adequate`:
1. Instantiates **both** `Decls.idGenDeriv` (via `SubstTopExpand`) and
   `ComposeGenDeriv.applyIdTwiceGenDeriv` (via `SubstTopExpandCall`) at
   `θ_mutInt 2 := fun _ => .refMut 2 .int` (`T = &'2 mut Int`), lowering `.callSymbolic` +
   dual `MergeAbsGen.projCancel` → `LLBCSharp.MergeAbs.mutCancel` with **zero**
   monomorphic `#compile_llbc_prog` re-borrow-checking on either `id` or `apply_id_twice`.
2. Concrete caller `main_id_twice_mut_int` initializes `x : Int = 10`, calls `r := apply_id_twice(&mut x)`,
   writes `*r = 42`, ends the borrow, executes an explicit `assert_` checking `x == 42`, and returns `42`.
3. Proves closed unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` returning `.val [.lit (.int 42)]`.
-/

namespace LeanDev.LLBC.GenericSafeComposeMut

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

local macro "step_wp_itree" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

/-! ## Section 1: Monomorphized Signatures, Concrete Caller, & `LinkedProgNested` -/

def applyIdTwiceMutIntSafeDecl : SafeFunDecl := substGFunDecl (θ_mutInt 2) applyIdTwiceGenDecl

theorem applyIdTwiceMutIntSafeDecl_wf : funDeclNestedSigWF applyIdTwiceMutIntSafeDecl.toSymbolicFunDecl = true := by decide

def mainIdTwiceMutIntDecl : LLBC.FunDecl :=
  let (x, rx, r, c, ret) := (Var.of "x" .int, Var.of "rx" (.refMut 2 .int), Var.of "r" (.refMut 2 .int), Var.of "c" .bool, Var.of "ret" .int)
  { name := "main_id_twice_mut_int", regions := [2], params := [], locals := [x.decl, rx.decl, r.decl, c.decl],
    retVar := ret, retTy := .int,
    body := seq [x.assign_to (i 10), rx.assign_to (x.borrowed Mut), call r "apply_id_twice" [rx.moved],
      r.deref.assign_to (i 42), c.assign_to (x.copied.eq (i 42)), assert_ c.copied, ret.assign_to x.copied, .ret] }

def mainIdTwiceMutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idMutIntSafeDecl, applyIdTwiceMutIntSafeDecl, SafeFunDecl.ofDecl mainIdTwiceMutIntDecl]

private abbrev noReorgHint (tps : List TyParamDecl) : ReorgHint tps := fun _ _ => none
private abbrev noRelHint (tps : List TyParamDecl) : RelHint tps := fun _ _ => none
private abbrev mutComposeLoanOf : LLBCSharp.SymId → LLBC.Loan := fun σ => σ + 100

private theorem mutComposeLoanOf_inj : Function.Injective mutComposeLoanOf := fun _ _ h =>
  Nat.add_right_cancel (h : _ + 100 = _ + 100)

noncomputable def idMutIntSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpand mutComposeLoanOf (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams) prog fnEnv (θ_mutInt 2) idGenDeriv idFinalHint

noncomputable def fSemIdMut : FnSem EmptyE := idMutIntSem [] (fun _ => none)

noncomputable def applyIdTwiceMutSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandCall mutComposeLoanOf applyIdTwiceReorgHint applyIdTwiceRelHint mainIdTwiceMutIntProg fnEnv (θ_mutInt 2) applyIdTwiceGenDeriv applyIdTwiceFinalHint

noncomputable def fSemApplyIdTwiceMut : FnSem EmptyE := applyIdTwiceMutSem (fun nm => if nm == "id" then some fSemIdMut else none)

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

def mainIdTwiceMutIntSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol mainIdTwiceMutIntProg fnEnv (toSymbolicFunDecl mainIdTwiceMutIntDecl) 200).get rfl

private noncomputable def threeFunBaseEnv : FnEnv EmptyE :=
  fun nm => if nm == "id" then some fSemIdMut else if nm == "apply_id_twice" then some fSemApplyIdTwiceMut else none

noncomputable def mainIdTwiceMutIntLP : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := [idMutIntSafeDecl, applyIdTwiceMutIntSafeDecl, SafeFunDecl.ofDecl mainIdTwiceMutIntDecl],
    safeFnEnv := fun nm =>
      if nm == "id" then some fSemIdMut else if nm == "apply_id_twice" then some fSemApplyIdTwiceMut
      else if nm == "main_id_twice_mut_int" then some (mainIdTwiceMutIntSem threeFunBaseEnv) else none }

private theorem mainIdTwiceMutIntLP_nodup : (mainIdTwiceMutIntLP.allSigs.map (·.name)).Nodup := by
  dsimp only [mainIdTwiceMutIntLP, LinkedProgNested.allSigs]; decide

/-! ## Section 2: WF, Eval, & Exit-Branch Validity for `apply_id_twice<&'2 mut Int>` -/

private theorem singleTvarFunDeclFlatWF (gfd : GFunDecl)
    (htps : gfd.tyParams = [{ id := 0, implicitRegion := some 10 }])
    (hregs : gfd.regions = []) (hout : gfd.outlives = [])
    (hparams : ∀ p ∈ gfd.params, p.2 = .tvar 0) (hret : gfd.retTy = .tvar 0)
    (hval : ValidTySubst gfd.tyParams gfd.regions (θ_mutInt 2))
    (hlocals_shape : ∀ p ∈ gfd.locals, GTy.staticShapeOkOf gfd.tyParams p.2 = true := by decide)
    (hbody_shape : GStmt.staticShapeOkOf gfd.tyParams gfd.body = true := by decide) :
    FunDeclFlatSubstWFExpand gfd (θ_mutInt 2) := by
  have himp_mem : ∀ {tp}, tp ∈ gfd.tyParams → tp = { id := 0, implicitRegion := some 10 } := by
    intro tp htp; rw [htps, List.mem_singleton] at htp; exact htp
  refine ⟨hval, by rw [htps]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout, ?_,
    by rw [hregs]; rfl, by rw [htps]; decide,
    fun p hp => by rw [hparams p hp, htps]; decide,
    hlocals_shape, by rw [hret, htps]; decide, hbody_shape⟩
  · intro tp htp _; rw [himp_mem htp]; exact ⟨10, rfl⟩
  · intro tp htp hnb; rw [himp_mem htp] at hnb; cases hnb
  · intro tp htp r_tp hr; rw [himp_mem htp] at hr; cases hr; rw [hregs]; decide
  · intro tp htp tp' htp' hne _; rw [himp_mem htp, himp_mem htp'] at hne; exact absurd rfl hne
  · intro tp htp _; rw [himp_mem htp]; decide
  · intro p hp; rw [hparams p hp, htps]; decide
  · rw [hret, htps]; decide
  · intro p hp; rw [hparams p hp, hregs]; decide
  · rw [hret, hregs]; decide
  · intro p hp; rw [hparams p hp, htps]; decide
  · rw [hret, htps]; decide
  · intro p hp; rw [hparams p hp, htps]; decide
  · rw [hret, htps]; decide
  · intro tp htp _ _; rw [himp_mem htp]

private theorem validTySubst_applyIdTwice_mutInt :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions (θ_mutInt 2) :=
  validTySubstBool_sound (by decide)

private theorem applyIdTwiceMutInt_wf :
    FunDeclFlatSubstWFExpand applyIdTwiceGenDecl (θ_mutInt 2) :=
  singleTvarFunDeclFlatWF applyIdTwiceGenDecl rfl rfl rfl
    (fun p hp => by simp [applyIdTwiceGenDecl] at hp; rcases hp with rfl | rfl <;> rfl)
    rfl validTySubst_applyIdTwice_mutInt

private theorem applyIdTwice_mutInt_eval_valid :
    symEvalStmtGen_validExpandCall mutComposeLoanOf applyIdTwiceReorgHint applyIdTwiceRelHint
      mainIdTwiceMutIntProg applyIdTwiceGenDecl.regions (θ_mutInt 2) applyIdTwiceGenDeriv.hevalOf := by
  have hreg10 : ∀ r, (GTy.tvar 0).containsRegion applyIdTwiceGenDecl.tyParams r = true →
      r ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen applyIdTwiceGenDecl.tyParams := by
    intro r hr; dsimp [applyIdTwiceGenDecl, GTy.containsRegion] at hr; simp at hr; subst hr; decide
  have hsc10 : SubstGInstSig.ScopedReg applyIdTwiceGenDecl.tyParams (θ_mutInt 2) 10 :=
    Or.inr ⟨{ id := 0, implicitRegion := some 10 }, List.mem_singleton.mpr rfl, rfl, rfl⟩
  have hfd_id : mainIdTwiceMutIntProg.findFun? "id" = some idMutIntSafeDecl.toSymbolicFunDecl := by decide
  have hregs_id : idMutIntSafeDecl.toSymbolicFunDecl.regions =
      (idGenSig.regions.map id ++ implicitRegsGen applyIdTwiceGenDecl.tyParams).flatMap (mapRegion applyIdTwiceGenDecl.tyParams (θ_mutInt 2)) := by
    decide
  have hparams_id : idMutIntSafeDecl.toSymbolicFunDecl.params.map Prod.snd =
      (idGenSig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen (fun _ => .tvar 0) τ))).map (substGTySym (θ_mutInt 2)) := by
    decide
  have hret_id : idMutIntSafeDecl.toSymbolicFunDecl.retTy =
      substGTySym (θ_mutInt 2) (mapRegionsGTy id (substGTyGen (fun _ => .tvar 0) idGenSig.retTy)) := by
    decide
  have hni_id : LLBCSharp.nestedInnerRegionsOf idMutIntSafeDecl.toSymbolicFunDecl.regions
      (idMutIntSafeDecl.toSymbolicFunDecl.params.map Prod.snd) idMutIntSafeDecl.toSymbolicFunDecl.retTy = [] := by
    decide
  have hft' : ∀ tp ∈ applyIdTwiceGenDecl.tyParams, tp.noBorrows = false →
      SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ_mutInt 2 tp.id)) = true := by
    intro tp htp _; simp only [applyIdTwiceGenDecl, List.mem_singleton] at htp; subst htp; decide
  have hproj_ok : ∀ {σ_b σ₀ σ : LLBCSharp.SymId} {τ : GTy} {R : List LLBC.RegionVar},
      GAbsProj.projLoans σ τ R ∈ [GAbsProj.projBorrows σ_b (.tvar 0) [10], GAbsProj.projLoans σ₀ (.tvar 0) [10]] →
      τ.nestedMutShapeOkGen applyIdTwiceGenDecl.tyParams = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped applyIdTwiceGenDecl.tyParams (θ_mutInt 2) ρ) ∧
      (∀ r, τ.containsRegion applyIdTwiceGenDecl.tyParams r = true → SubstGInstSig.ScopedReg applyIdTwiceGenDecl.tyParams (θ_mutInt 2) r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg applyIdTwiceGenDecl.tyParams (θ_mutInt 2) r) ∧
      (∀ r ∈ R, τ.containsRegion applyIdTwiceGenDecl.tyParams r = true) := by
    intro σ_b σ₀ σ τ R hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with hp | hp <;> cases hp
    exact ⟨by decide, (fun _ h => by cases h),
      (fun r hr => by have := hreg10 r hr; simp [implicitRegsGen, applyIdTwiceGenDecl] at this; subst this; exact hsc10),
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
  have hsig_exp : ∀ τ ∈ idGenSig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen (fun _ => .tvar 0) τ)),
      ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped applyIdTwiceGenDecl.tyParams (θ_mutInt 2) ρ := by
    intro τ hτ ρ hρ
    simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists, List.mem_singleton] at hτ
    rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; cases hρ
  have hsig_reg : ∀ τ ∈ idGenSig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen (fun _ => .tvar 0) τ)),
      ∀ r, τ.containsRegion applyIdTwiceGenDecl.tyParams r = true →
        r ∈ idGenSig.regions.map id ++ implicitRegsGen applyIdTwiceGenDecl.tyParams := by
    intro τ hτ r hr
    simp only [idGenSig, Decls.idGenDecl, List.mem_map, Prod.exists, List.mem_singleton] at hτ
    rcases hτ with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; exact hreg10 r hr
  dsimp only [applyIdTwiceGenDeriv, GenDeriv.hevalOf, applyIdTwice_eval,
    applyIdTwice_step1, applyIdTwice_step2, symEvalStmtGen_validExpandCall, symEvalContGen_validExpandCall]
  refine ⟨?_, ⟨?_, trivial, trivial⟩, trivial⟩
  · refine ⟨⟨rfl, trivial⟩, hft', (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, applyIdTwice_Ω₁_n]; conv => lhs; whnf),
      (fun v hv _ => by simp at hv; subst hv; rfl), (fun _ => rfl),
      (fun B hB _ => by simp at hB; subst hB; exact ⟨rfl, by simp [applyIdTwice_call1_abs, GAbsProj.containsLoan]⟩),
      (fun v hv σ hvs => by
        simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsSym, beq_iff_eq] at hvs; subst hvs
        intro h; dsimp only [GState.FreshSym] at h; rw [(by decide : applyIdTwice_Ω₁_n.containsSym 0 = true)] at h; cases h),
      idMutIntSafeDecl.toSymbolicFunDecl, hfd_id, hregs_id, hparams_id, hret_id, rfl, rfl, (fun _ h => by cases h),
      by decide, by decide, by decide, hsig_exp,
      (fun τ hτ r hr => .inr (hsig_reg τ hτ r hr)),
      by decide, (fun _ h => by cases h),
      (fun r hr => .inr (hreg10 r hr)),
      (fun A hA σ τ R hp => by
        have habs : applyIdTwice_Ω₁_n.abs = [applyIdTwice_init_abs] := rfl
        rw [habs, List.mem_singleton] at hA; subst hA; exact hproj_ok hp),
      (fun A hA id hid => by
        have : applyIdTwice_Ω₁_n.abs = [applyIdTwice_init_abs] := rfl
        rw [this, List.mem_singleton] at hA; subst hA; cases hid), hni_id⟩
  · refine ⟨⟨rfl, trivial⟩, hft', (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, applyIdTwice_Ω₂_n]; conv => lhs; whnf),
      (fun v hv _ => by simp at hv; subst hv; rfl), (fun _ => rfl),
      (fun B hB _ => by simp at hB; subst hB; exact ⟨rfl, by simp [applyIdTwice_call2_abs, GAbsProj.containsLoan]⟩),
      (fun v hv σ hvs => by
        simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsSym, beq_iff_eq] at hvs; subst hvs
        intro h; dsimp only [GState.FreshSym] at h; rw [(by decide : applyIdTwice_Ω₂_n.containsSym 2 = true)] at h; cases h),
      idMutIntSafeDecl.toSymbolicFunDecl, hfd_id, hregs_id, hparams_id, hret_id, rfl, rfl, (fun _ h => by cases h),
      by decide, by decide, by decide, hsig_exp,
      (fun τ hτ r hr => .inr (hsig_reg τ hτ r hr)),
      by decide, (fun _ h => by cases h),
      (fun r hr => .inr (hreg10 r hr)),
      (fun A hA σ τ R hp => by
        have habs : applyIdTwice_Ω₂_n.abs = [applyIdTwice_init_abs, applyIdTwice_call1_abs] := rfl
        rw [habs] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
        cases hA with
        | inl h => subst h; exact hproj_ok hp
        | inr h => subst h; exact hproj_ok (by dsimp only [applyIdTwice_call1_abs] at hp; exact hp)),
      (fun A hA id hid => by
        have : applyIdTwice_Ω₂_n.abs = [applyIdTwice_init_abs, applyIdTwice_call1_abs] := rfl
        rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
        rcases hA with rfl | rfl <;> cases hid), hni_id⟩

private theorem applyIdTwice_Ω_er_lookupIdent?_cases {id : LLBCSharp.Ident} {v : GVal}
    (h : applyIdTwice_Ω_er.lookupIdent? id = some v) :
    (id = .var "x" ∧ v = .bot (.tvar 0)) ∨ (id = .var "y" ∧ v = .bot (.tvar 0)) ∨ (id = .var "ret" ∧ v = .symB 3 (.tvar 0)) := by
  rw [GState.lookupIdent?, (by decide : applyIdTwice_Ω_er.env = [(.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)), (.var "ret", .symB 3 (.tvar 0))])] at h
  cases id with
  | unnamed _ => cases h
  | var s =>
    dsimp only [List.lookup] at h
    split at h; · rename_i hx; simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hx, ← h]; exact .inl ⟨rfl, rfl⟩
    · split at h; · rename_i hy; simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hy, ← h]; exact .inr (.inl ⟨rfl, rfl⟩)
      · split at h; · rename_i hr; simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hr, ← h]; exact .inr (.inr ⟨rfl, rfl⟩)
        · cases h

private theorem applyIdTwice_Ω_m2_lookupIdent?_cases {id : LLBCSharp.Ident} {v : GVal}
    (h : applyIdTwice_Ω_m2.lookupIdent? id = some v) :
    (id = .var "x" ∧ v = .bot (.tvar 0)) ∨ (id = .var "y" ∧ v = .bot (.tvar 0)) ∨ (id = .var "ret" ∧ v = .symB 3 (.tvar 0)) := by
  rw [GState.lookupIdent?, (by decide : applyIdTwice_Ω_m2.env = applyIdTwice_Ω_er.env)] at h
  exact applyIdTwice_Ω_er_lookupIdent?_cases h

private theorem applyIdTwice_Ω_er_c_abs :
    (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) applyIdTwice_Ω_er).abs =
      [{ absId := 1, regions := [2], vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
       { absId := 2, regions := [2], vals := [.borrowMut 100 (.ignored .int), .loanMut 102 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
       { absId := 3, regions := [2], vals := [.borrowMut 102 (.ignored .int), .loanMut 103 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide

private theorem applyIdTwice_Ω_m1_c_abs :
    (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) applyIdTwice_Ω_m1).abs =
      [{ absId := 3, regions := [2], vals := [.borrowMut 102 (.ignored .int), .loanMut 103 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
       { absId := 1, regions := [2], vals := [.borrowMut 101 (.ignored .int), .loanMut 102 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide

private theorem applyIdTwice_Ω_m2_c_abs :
    (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) applyIdTwice_Ω_m2).abs =
      [{ absId := 1, regions := [2], vals := [.borrowMut 101 (.ignored .int), .loanMut 103 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide

private theorem mergeConcreteValid_twoStep_helper
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs} {ℓ₀ ℓ₁ ℓ₂ : LLBC.Loan}
    (hner₀ : A₀.isErased applyIdTwiceGenDecl.tyParams (θ_mutInt 2) = false)
    (hner₁ : A₁.isErased applyIdTwiceGenDecl.tyParams (θ_mutInt 2) = false)
    (hnoEdge : ∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId → A₀.absId ∉ B.edgeOutIds ∧ A₁.absId ∉ B.edgeOutIds)
    (hnoWC : ∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds)
    (hdisjReg : ∀ r₁ ∈ A₀.regions ++ A₁.regions, ∀ r₂ ∈ A₀.regions ++ A₁.regions,
      r₁ ≠ r₂ → ∀ c ∈ mapRegion applyIdTwiceGenDecl.tyParams (θ_mutInt 2) r₁,
        c ∉ mapRegion applyIdTwiceGenDecl.tyParams (θ_mutInt 2) r₂)
    (hnoRaw : ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A₀.projs → τ.noRawPtrRegionsOf applyIdTwiceGenDecl.tyParams = true)
    (hfind₀ : (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) Ω_l).findAbs? A₀.absId =
      some { absId := A₀.absId, regions := [2], vals := [.borrowMut ℓ₀ (.ignored .int), .loanMut ℓ₁ .int],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hfind₁ : (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) Ω_l).findAbs? A₁.absId =
      some { absId := A₁.absId, regions := [2], vals := [.borrowMut ℓ₁ (.ignored .int), .loanMut ℓ₂ .int],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hsubA : substGRegionAbsWith? true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2)
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased applyIdTwiceGenDecl.tyParams (θ_mutInt 2))).map GRegionAbs.absId ++ [A_out.absId]) A_out =
      some { absId := A_out.absId, regions := [2], vals := [.borrowMut ℓ₀ (.ignored .int), .loanMut ℓ₂ .int],
             projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hfresh : ((substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) Ω_l).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ₁)
    (hne01 : ℓ₀ ≠ ℓ₁) (hne12 : ℓ₁ ≠ ℓ₂)
    (hnoPend : ∀ C ∈ (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) Ω_l).abs,
      ∀ p ∈ C.projs, p.isPending = false) :
    MergeConcreteValid true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2)
      Ω_l A₀ A₁ A_out false false := by
  constructor
  · intro h; cases h <;> contradiction
  · right
    refine ⟨hner₀, hner₁, hnoEdge, hnoWC, hdisjReg, hnoRaw, (fun h => by cases h), ?_⟩
    dsimp only; rw [hfind₀, hfind₁, hsubA]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun h => False.elim h), (fun h => False.elim h), ?_⟩
    · intro ℓ h0 _; simp [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes] at h0
    · intro ℓ h0 hf
      simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_cons, List.any_nil, Bool.or_false,
        LLBCSharp.Val.containsLoanMut, beq_iff_eq, Bool.false_or] at h0 hf
      subst h0; refine ⟨hfresh, ?_⟩
      simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
        LLBCSharp.RegionAbs.containsProjsLoan, LLBCSharp.Val.containsLoan, hne01.symm, hf]
    · intro ℓ h0 _
      simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_cons, List.any_nil, Bool.or_false,
        LLBCSharp.Val.containsLoanMut, beq_iff_eq, Bool.false_or] at h0
      subst h0; simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne12]
    · intro _ _ _ _ _ hp _; cases hp
    · intro p hp; cases hp
    · rfl
    · intro ℓ τ R ⟨C, hC, hmem⟩ _; have hnp := hnoPend C hC _ hmem; cases hnp
    · intro ℓ τ R ⟨C, hC, hmem⟩ _; have hnp := hnoPend C hC _ hmem; cases hnp
    · intro _ p hp; cases hp

private theorem substSymBAt_ret_valid
    (tps : List TyParamDecl) (Ω Ω_b : GState) (σ_new σ_old : LLBCSharp.SymId)
    (hσ_ne : σ_new ≠ σ_old) (hσ_new_ne1 : σ_new ≠ 1) (hσ_old_ne1 : σ_old ≠ 1)
    (habs_g : Ω.abs = [
      { absId := 1, regions := [10],
        projs := [.projBorrows 1 (.tvar 0) [10], .projLoans σ_old (.tvar 0) [10]],
        isImplicit := true, isPipe := false }])
    (habs_c : (substGStateWith true mutComposeLoanOf tps (θ_mutInt 2) Ω).abs =
      [{ absId := 1, regions := [2],
         vals := [.borrowMut 101 (.ignored .int), .loanMut (mutComposeLoanOf σ_old) .int],
         projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }])
    (hlook_cases : ∀ {id v}, Ω.lookupIdent? id = some v →
      (id ≠ .var "ret" ∧ v = .bot (.tvar 0)) ∨ (id = .var "ret" ∧ v = .symB σ_old (.tvar 0)))
    (hupd_b : Ω.updateHole? (.inVar (.var "ret") .hole) (.bot (.tvar 0)) = some Ω_b)
    (hupd_ret : Ω_b.lookupIdent? (.var "ret") = some (.bot (.tvar 0))) :
    (∀ σ, σ ≠ σ_old → mutComposeLoanOf σ ≠ mutComposeLoanOf σ_old) ∧
    (substGStateWith true mutComposeLoanOf tps (θ_mutInt 2) Ω).FreshLoan (mutComposeLoanOf σ_new) ∧
    (substGStateWith true mutComposeLoanOf tps (θ_mutInt 2) Ω).ValidSubstLoan (mutComposeLoanOf σ_old) ∧
    (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.containsLoan (mutComposeLoanOf σ_old) = false) ∧
    (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsLoan (mutComposeLoanOf σ_old) = false) ∧
    (∀ id' w, id' ≠ .var "ret" →
      Ω.lookupIdent? id' = some w → w.containsLoan (mutComposeLoanOf σ_old) = false) ∧
    (∃ Ω_b', Ω.updateHole? (.inVar (.var "ret") .hole) (.bot (.tvar 0)) = some Ω_b' ∧
      ∀ v_b, (match GHole.inVar (.var "ret") .hole with
        | .inVar id _ => Ω_b'.lookupIdent? id = some v_b | _ => False) →
        v_b.containsLoan (mutComposeLoanOf σ_old) = false) := by
  let Ω_c := substGStateWith true mutComposeLoanOf tps (θ_mutInt 2) Ω
  have hsubty : substGTySym (θ_mutInt 2) (GTy.tvar 0) = .refMut 2 .int := rfl
  have h101_ne_new : (101 : LLBC.Loan) ≠ mutComposeLoanOf σ_new := fun h =>
    hσ_new_ne1 (Nat.add_right_cancel (h.symm : σ_new + 100 = 1 + 100))
  have h101_ne_old : (101 : LLBC.Loan) ≠ mutComposeLoanOf σ_old := fun h =>
    hσ_old_ne1 (Nat.add_right_cancel (h.symm : σ_old + 100 = 1 + 100))
  have habs0 : Ω_c.absCountBorrowMut (mutComposeLoanOf σ_old) = 0 := by
    dsimp only [Ω_c, LLBCSharp.State.absCountBorrowMut]; rw [habs_c]
    simp [LLBCSharp.RegionAbs.countBorrowMut, LLBCSharp.Val.countBorrowMut, h101_ne_old.symm]
  refine ⟨fun σ hne => mutComposeLoanOf_inj.ne hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem; rcases hmem with ⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_l⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hlook : Ω.lookupIdent? id with
      | none => rw [hlook] at hid; cases hid
      | some v =>
        rw [hlook] at hid; cases hid; rcases hlook_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp [substGValWith] at hvc; cases hvc
        · simp [substGValWith, hsubty, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.containsLoan] at hvc; exact hσ_ne hvc
    · rw [habs_c, List.mem_singleton] at hAc; subst hAc
      simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
        LLBCSharp.RegionAbs.containsProjsLoan, LLBCSharp.Val.containsLoan] at hAc_l
      exact hAc_l.elim (fun h => h101_ne_new h.symm) hσ_ne
  · left; refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · let Ac : LLBCSharp.RegionAbs :=
        { absId := 1, regions := [2],
          vals := [.borrowMut 101 (.ignored .int), .loanMut (mutComposeLoanOf σ_old) .int],
          projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }
      refine Or.inr ⟨Ac, ?_, by simp [Ac, LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut]⟩
      rw [habs_c]; exact List.mem_cons_self
    · intro id vc hvc; rw [substGStateWith_lookupIdent?] at hvc
      cases hlook : Ω.lookupIdent? id with
      | none => rw [hlook] at hvc; cases hvc
      | some v =>
        rw [hlook] at hvc; cases hvc; rcases hlook_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp [substGValWith, LLBCSharp.Val.countBorrowMut]
        · simp [substGValWith, hsubty, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.countBorrowMut]
    · intro id₁ id₂ vc₁ vc₂ hne hvc₁ hvc₂ hb₁; rw [substGStateWith_lookupIdent?] at hvc₁ hvc₂
      cases hl₁ : Ω.lookupIdent? id₁ with
      | none => rw [hl₁] at hvc₁; cases hvc₁
      | some v₁ =>
        cases hl₂ : Ω.lookupIdent? id₂ with
        | none => rw [hl₂] at hvc₂; cases hvc₂
        | some v₂ =>
          rw [hl₁] at hvc₁; cases hvc₁; rw [hl₂] at hvc₂; cases hvc₂
          rcases hlook_cases hl₁ with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · simp [substGValWith, LLBCSharp.Val.containsBorrowMut] at hb₁
          · rcases hlook_cases hl₂ with ⟨_, rfl⟩ | ⟨hret2, _⟩
            · simp [substGValWith, LLBCSharp.Val.containsBorrowMut]
            · exact absurd hret2.symm hne
    · rw [habs0]; decide
    · rintro ⟨_, h1⟩; rw [habs0] at h1; cases h1
    · rintro (⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_s⟩)
      · rw [substGStateWith_lookupIdent?] at hid
        cases hlook : Ω.lookupIdent? id with
        | none => rw [hlook] at hid; cases hid
        | some v =>
          rw [hlook] at hid; cases hid; rcases hlook_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp [substGValWith, LLBCSharp.Val.containsLoanShr] at hvc
          · simp [substGValWith, hsubty, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.containsLoanShr] at hvc
      · rw [habs_c, List.mem_singleton] at hAc; subst hAc
        simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] at hAc_s
    · rintro (⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_b⟩)
      · rw [substGStateWith_lookupIdent?] at hid
        cases hlook : Ω.lookupIdent? id with
        | none => rw [hlook] at hid; cases hid
        | some v =>
          rw [hlook] at hid; cases hid; rcases hlook_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp [substGValWith, LLBCSharp.Val.containsBorrowShrRes] at hvc
          · simp [substGValWith, hsubty, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.containsBorrowShrRes] at hvc
      · rw [habs_c, List.mem_singleton] at hAc; subst hAc
        simp [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes] at hAc_b
  · intro A hA v hv; rw [habs_g, List.mem_singleton] at hA; subst hA; cases hv
  · intro A hA q hq; rw [habs_g, List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hq; rcases hq with rfl | rfl <;> simp [GAbsProj.containsLoan]
  · intro id' w hne hlook; rcases hlook_cases hlook with ⟨_, rfl⟩ | ⟨hret, _⟩
    · rfl
    · exact absurd hret hne
  · refine ⟨Ω_b, hupd_b, fun v_b hv => ?_⟩; dsimp only at hv; rw [hupd_ret] at hv; cases hv; rfl

private theorem applyIdTwice_Ω_er_abs_eq :
    applyIdTwice_Ω_er.abs = [applyIdTwice_init_abs, applyIdTwice_call1_abs, applyIdTwice_call2_abs] := by
  decide

private theorem applyIdTwice_Ω_m1_abs_eq :
    applyIdTwice_Ω_m1.abs = [applyIdTwice_call2_abs, applyIdTwice_merged12_abs] := by
  decide

private theorem applyIdTwiceMutInt_exit_valid :
    GenDerivFlatExitValidExpandCall mutComposeLoanOf applyIdTwiceFinalHint (θ_mutInt 2)
      applyIdTwiceGenDeriv.hinitOf applyIdTwiceGenDeriv.hexitOf := by
  intro p hp hret
  simp only [GenDeriv.SOf, GenDeriv.hinitOf, applyIdTwiceGenDeriv] at hp ⊢
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some applyIdTwiceFinalHint_exit]
  dsimp only [finalSymRelOf, applyIdTwiceFinal, StateRelGen.validForConcrete,
    StateRelGen.mergeExpandOk]
  refine ⟨rfl, ⟨trivial, trivial, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial, trivial⟩,
    ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩,
      ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine mergeConcreteValid_twoStep_helper (ℓ₀ := 101) (ℓ₁ := 100) (ℓ₂ := 102)
      rfl rfl (by rw [applyIdTwice_Ω_er_abs_eq]; decide) (by rw [applyIdTwice_Ω_er_abs_eq]; decide) (by decide)
      (fun σ τ R hp => by simp only [applyIdTwice_init_abs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with hp | hp <;> cases hp; rfl)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [applyIdTwice_Ω_er_c_abs]; decide)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [applyIdTwice_Ω_er_c_abs]; decide)
      (by decide) ?_ (by decide) (by decide) ?_
    · intro hmem
      rcases hmem with ⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_l⟩
      · change (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) applyIdTwice_Ω_er).get? id = some vc at hid
        rw [substGStateWith_lookupIdent?] at hid
        cases hlook : applyIdTwice_Ω_er.lookupIdent? id with
        | none => rw [hlook] at hid; cases hid
        | some v => rw [hlook] at hid; cases hid; rcases applyIdTwice_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (revert hvc; decide)
      · dsimp only [LLBCSharp.State.removeAbs] at hAc; rw [applyIdTwice_Ω_er_c_abs] at hAc; revert Ac hAc hAc_l; decide
    · intro C hC _ _; rw [applyIdTwice_Ω_er_c_abs] at hC; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hC; rcases hC with rfl | rfl | rfl <;> contradiction
  · refine mergeConcreteValid_twoStep_helper (ℓ₀ := 101) (ℓ₁ := 102) (ℓ₂ := 103)
      rfl rfl (by rw [applyIdTwice_Ω_m1_abs_eq]; decide) (by rw [applyIdTwice_Ω_m1_abs_eq]; decide) (by decide)
      (fun σ τ R hp => by simp only [applyIdTwice_merged12_abs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with hp | hp <;> cases hp; rfl)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [applyIdTwice_Ω_m1_c_abs]; decide)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [applyIdTwice_Ω_m1_c_abs]; decide)
      (by decide) ?_ (by decide) (by decide) ?_
    · intro hmem
      rcases hmem with ⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_l⟩
      · change (substGStateWith true mutComposeLoanOf applyIdTwiceGenDecl.tyParams (θ_mutInt 2) applyIdTwice_Ω_m1).get? id = some vc at hid
        rw [substGStateWith_lookupIdent?] at hid
        have hl' : applyIdTwice_Ω_m1.lookupIdent? id = applyIdTwice_Ω_er.lookupIdent? id := by
          simp [GState.lookupIdent?, (by decide : applyIdTwice_Ω_m1.env = applyIdTwice_Ω_er.env)]
        rw [hl'] at hid
        cases hlook : applyIdTwice_Ω_er.lookupIdent? id with
        | none => rw [hlook] at hid; cases hid
        | some v => rw [hlook] at hid; cases hid; rcases applyIdTwice_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (revert hvc; decide)
      · dsimp only [LLBCSharp.State.removeAbs] at hAc; rw [applyIdTwice_Ω_m1_c_abs] at hAc; revert Ac hAc; decide
    · intro C hC _ _; rw [applyIdTwice_Ω_m1_c_abs] at hC; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hC; rcases hC with rfl | rfl <;> contradiction
  · intro _ ρ_r τ_in hty _
    simp only [substGTySym] at hty
    cases hty
    refine substSymBAt_ret_valid applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_m2
      ((applyIdTwice_Ω_m2.updateHole? (.inVar (.var "ret") .hole) (.bot (.tvar 0))).get!)
      4 3 (by decide) (by decide) (by decide) rfl applyIdTwice_Ω_m2_c_abs
      (fun hlook => by
        rcases applyIdTwice_Ω_m2_lookupIdent?_cases hlook with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨by decide, rfl⟩
        · exact .inl ⟨by decide, rfl⟩
        · exact .inr ⟨rfl, rfl⟩)
      rfl (by decide)
  · intro A_c hA
    conv at hA => lhs; whnf
    cases hA
    decide
  · intro σ; dsimp only [GState.FreshLoan, GState.containsLoan, applyIdTwice_Ω_exit]; conv => lhs; whnf
  · intro σ; dsimp only [GState.FreshLoan, GState.containsLoan, applyIdTwiceFinalState]; conv => lhs; whnf

/-! ## Section 3: `BorrowChecksSafeNested` & Closed `.NotStuck` Adequacy (`id_twice_mut_int_adequate`) -/

private theorem idMutInt_wf : FunDeclFlatSubstWFExpand idGenDecl (θ_mutInt 2) :=
  singleTvarFunDeclFlatWF idGenDecl rfl rfl rfl
    (fun p hp => by simp [idGenDecl] at hp; subst hp; rfl)
    rfl validTySubst_id_mutInt

private theorem idMutInt_exit_valid :
    GenDerivFlatExitValidExpand mutComposeLoanOf idFinalHint (θ_mutInt 2)
      idGenDeriv.hinitOf idGenDeriv.hexitOf := by
  intro p hp hret
  simp only [GenDeriv.SOf, GenDeriv.hinitOf, idGenDeriv] at hp ⊢
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some idFinalHint_exit]
  dsimp only [finalSymRelOf, idFinal, StateRelGen.validForConcrete]
  refine ⟨rfl, ⟨by (conv => whnf); trivial, trivial, by (conv => whnf); trivial⟩,
    ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro _ ρ_r τ_in hty _; simp only [substGTySym] at hty; cases hty
    refine substSymBAt_ret_valid idGenDecl.tyParams (id_Ω_exit.eraseIdent (.unnamed 0))
      (((id_Ω_exit.eraseIdent (.unnamed 0)).updateHole? (.inVar (.var "ret") .hole) (.bot (.tvar 0))).get!)
      2 0 (by decide) (by decide) (by decide) rfl
      (by decide : (substGStateWith true mutComposeLoanOf idGenDecl.tyParams (θ_mutInt 2) (id_Ω_exit.eraseIdent (.unnamed 0))).abs =
        [{ absId := 1, regions := [2], vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }])
      (fun h => by
        rw [GState.lookupIdent?, (by decide : (id_Ω_exit.eraseIdent (.unnamed 0)).env = [(.var "x", .bot (.tvar 0)), (.var "ret", .symB 0 (.tvar 0))])] at h
        cases ‹LLBCSharp.Ident› with
        | unnamed _ => cases h
        | var x =>
          dsimp only [List.lookup] at h
          split at h; · rename_i hx; simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hx, ← h]; exact .inl ⟨by decide, rfl⟩
          · split at h; · rename_i hr; simp only [Option.some.injEq] at h; rw [beq_iff_eq.mp hr, ← h]; exact .inr ⟨rfl, rfl⟩
            · cases h)
      rfl (by decide)
  · intro A_c hA
    have hfind : (substGStateWith true mutComposeLoanOf idGenDecl.tyParams (θ_mutInt 2) ((id_Ω_exit.eraseIdent (.unnamed 0)).substSymB 2 0)).findAbs? 1 =
        some { absId := 1, regions := [2], vals := [.borrowMut 101 (.ignored .int), .loanMut 102 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false } := by decide
    change (substGStateWith true mutComposeLoanOf idGenDecl.tyParams (θ_mutInt 2) ((id_Ω_exit.eraseIdent (.unnamed 0)).substSymB 2 0)).findAbs? 1 = some A_c at hA
    rw [hfind] at hA; simp only [Option.some.injEq] at hA; subst hA; decide
  · intro σ; dsimp only [GState.FreshLoan, GState.containsLoan, id_Ω_exit]; rfl
  · intro σ; dsimp only [GState.FreshLoan, GState.containsLoan, idFinalState]; rfl

private theorem idMut_hbc :
    BorrowChecksSafeNested mainIdTwiceMutIntLP.toSymbolicProg mainIdTwiceMutIntLP.fnEnv
      idMutIntSafeDecl.toSymbolicFunDecl fSemIdMut :=
  borrowChecksSafeNested_of_genDeriv_flat_expand_with mutComposeLoanOf
    (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams)
    mainIdTwiceMutIntLP.toSymbolicProg mainIdTwiceMutIntLP.fnEnv
    (θ_mutInt 2) mutComposeLoanOf_inj idMutInt_wf idGenDeriv idFinalHint
    (fun σ => by dsimp only [GenDeriv.Ω₀Of, idGenDeriv, GState.FreshLoan, GState.containsLoan, id_Ω₀]; conv => lhs; whnf)
    (by dsimp only [GenDeriv.hevalOf, idGenDeriv]; repeat' constructor; all_goals first | rfl | trivial)
    idMutInt_exit_valid

private theorem applyIdTwiceMut_hbc :
    BorrowChecksSafeNested mainIdTwiceMutIntLP.toSymbolicProg mainIdTwiceMutIntLP.fnEnv
      applyIdTwiceMutIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceMut := by
  have hbc0 : BorrowChecksSafeNested mainIdTwiceMutIntProg (fun nm => if nm == "id" then some fSemIdMut else none)
      applyIdTwiceMutIntSafeDecl.toSymbolicFunDecl fSemApplyIdTwiceMut :=
    borrowChecksSafeNested_of_genDeriv_flat_expand_call_with mutComposeLoanOf applyIdTwiceReorgHint applyIdTwiceRelHint
      mainIdTwiceMutIntProg _ (θ_mutInt 2) mutComposeLoanOf_inj applyIdTwiceMutInt_wf
      applyIdTwiceGenDeriv applyIdTwiceFinalHint
      (fun σ => by dsimp only [GenDeriv.Ω₀Of, applyIdTwiceGenDeriv, GState.FreshLoan, GState.containsLoan, applyIdTwice_Ω₀]; conv => lhs; whnf)
      applyIdTwice_mutInt_eval_valid applyIdTwiceMutInt_exit_valid
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc0
  have hall : ∀ x ∈ applyIdTwiceMutIntSafeDecl.toSymbolicFunDecl.body.calledFuns, x = "id" := by decide
  rw [hall fn hmem]; simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv]

private theorem mainIdTwiceMut_hbc :
    BorrowChecksSafeNested mainIdTwiceMutIntLP.toSymbolicProg mainIdTwiceMutIntLP.fnEnv
      (SafeFunDecl.ofDecl mainIdTwiceMutIntDecl).toSymbolicFunDecl (mainIdTwiceMutIntSem threeFunBaseEnv) := by
  have hbc0 : BorrowChecksSafeNested mainIdTwiceMutIntProg threeFunBaseEnv
      (SafeFunDecl.ofDecl mainIdTwiceMutIntDecl).toSymbolicFunDecl (mainIdTwiceMutIntSem threeFunBaseEnv) :=
    borrowChecksSafeNested_of_flat_compiled (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get rfl).symm)
  refine _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc0
  have hall : ∀ x ∈ (SafeFunDecl.ofDecl mainIdTwiceMutIntDecl).toSymbolicFunDecl.body.calledFuns, x = "apply_id_twice" := by decide
  rw [hall fn hmem]; simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv, threeFunBaseEnv]

private theorem applyIdTwice_ret_get_eq :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (mutComposeLoanOf 4) (mutComposeLoanOf 3) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
                (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
                (LLBCSharp.Ident.var "ret") fun _ => some (substGValWith true mutComposeLoanOf (θ_mutInt 2) (GVal.symB 3 (GTy.tvar 0))))
              (LLBCSharp.Ident.var "y") fun _ => some (substGValWith true mutComposeLoanOf (θ_mutInt 2) (GVal.bot (GTy.tvar 0))))
            (LLBCSharp.Ident.var "x") fun _ => some (substGValWith true mutComposeLoanOf (θ_mutInt 2) (GVal.bot (GTy.tvar 0))))).inner
      (LLBCSharp.Ident.var "ret") = some (.borrowMut 104 (.sym 3 .int)) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]; decide

private theorem id_ret_get_eq :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (mutComposeLoanOf 2) (mutComposeLoanOf 0) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
              (LLBCSharp.Ident.var "ret") fun _ => some (substGValWith true mutComposeLoanOf (θ_mutInt 2) (GVal.symB 0 (GTy.tvar 0))))
            (LLBCSharp.Ident.var "x") fun _ => some (substGValWith true mutComposeLoanOf (θ_mutInt 2) (GVal.bot (GTy.tvar 0))))).inner
      (LLBCSharp.Ident.var "ret") = some (.borrowMut 102 (.sym 0 .int)) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]; decide

private abbrev mutRetSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (x : Int) (r : FnOutcome EmptyE) : IProp GF :=
  Sum.casesOn r
    (fun r =>
      iprop(⌜r.1 = .lit (.int x)⌝ ∗ ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ z : Int, wpPure ⊤ (back [.lit (.int z)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int z)]⌝)))))
    (fun _ => iprop(False))

private theorem initAbs1_not_isStatic :
    Option.any LLBCSharp.RegionAbs.isStatic
      (List.find? (fun x : LLBCSharp.RegionAbs => x.absId == 1)
        [{ absId := 1, regions := [2],
           vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int] }]) = false := by
  decide

private theorem fSemIdMut_wp {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (fSemIdMut [.lit (.int x)]) (mutRetSpec x) := by
  istart; unfold wpPure fSemIdMut idMutIntSem synthGenFnSemFlatExpand
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree; rw [id_ret_get_eq]; step_wp_itree
  imodintro; isplitl []; · ipureintro; trivial
  iexists _; isplitl []; · ipureintro; rfl
  iintro %z; unfold wpPure
  have h102 : ((SlotKey.loan 102, DataTy.int) == (SlotKey.loan 102, DataTy.int)) = true := rfl
  dsimp only [LLBCSharp.normalizeBackIn]
  rw [(by decide : LLBCSharp.Ty.mutBorrowDataTysAt 2 (substGFunDecl (θ_mutInt 2) idGenDecl).toSymbolicFunDecl.retTy = [DataTy.int])]
  simp only [LLBCSharp.toDataTupleD, LLBCSharp.fromDataTupleD, LLBCSharp.lookupSlotDataVal,
    List.zip, List.zipWith, List.findSome?, List.map, List.drop, List.append_nil,
    initAbs1_not_isStatic, Bool.false_eq_true, h102, ↓reduceIte]
  step_wp_itree

private theorem fSemApplyIdTwiceMut_wp_gen {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (fnEnv : FnEnv EmptyE) (hid : fnEnv "id" = some fSemIdMut) (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (applyIdTwiceMutSem fnEnv [.lit (.int x)]) (mutRetSpec x) := by
  istart; unfold wpPure applyIdTwiceMutSem synthGenFnSemFlatExpandCall
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree; rw [hid]; dsimp only; wp_step_later; wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False)) (Φ₁ := mutRetSpec x))
  · iintro %r1 Hr1
    rcases r1 with ⟨rv1, bs1⟩ | pbs1; rotate_left 1; · iexfalso; iexact Hr1
    icases Hr1 with ⟨%hr1, %b1, %hb1, Hb1⟩
    dsimp only at hr1 hb1; subst hr1; subst hb1
    step_wp_itree; rw [hid]; dsimp only; wp_step_later; wp_bind
    ihave Hw2 : wpPure ⊤ (fSemIdMut [.lit (.int x)]) (mutRetSpec x) $$ []; · iapply (fSemIdMut_wp x)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False)) (Φ₁ := mutRetSpec x)) $$ [Hb1] Hw2
    iintro %r2 Hr2
    rcases r2 with ⟨rv2, bs2⟩ | pbs2; rotate_left 1; · iexfalso; iexact Hr2
    icases Hr2 with ⟨%hr2, %b2, %hb2, Hb2⟩
    dsimp only at hr2 hb2; subst hr2; subst hb2
    step_wp_itree; rw [applyIdTwice_ret_get_eq]; step_wp_itree
    imodintro; isplitl []; · ipureintro; trivial
    iexists _; isplitl []; · ipureintro; rfl
    iintro %z; unfold wpPure
    have h101 : ((SlotKey.loan 101, DataTy.int) == (SlotKey.loan 101, DataTy.int)) = true := rfl
    have h104 : ((SlotKey.loan 104, DataTy.int) == (SlotKey.loan 104, DataTy.int)) = true := rfl
    dsimp only [LLBCSharp.normalizeBackIn]
    rw [(by decide : LLBCSharp.Ty.mutBorrowDataTysAt 2 (substGFunDecl (θ_mutInt 2) applyIdTwiceGenDecl).toSymbolicFunDecl.retTy = [DataTy.int])]
    simp only [LLBCSharp.toDataTupleD, LLBCSharp.fromDataTupleD, LLBCSharp.lookupSlotDataVal,
      List.zip, List.zipWith, List.findSome?, List.map, List.drop, List.append_nil, h101, h104, ↓reduceIte]
    step_wp_itree; wp_bind
    simp only [List.headD, fromDataValD, ofDataValD, Option.getD, toDataValD]
    ispecialize Hb2 $$ %z
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int z)]⌝))) $$ [Hb1] Hb2
    iintro %outs2 %houts2; subst houts2; step_wp_itree; wp_bind
    simp only [LLBCSharp.cancelProjOutTable, List.zipWith, List.findSome?, List.filterMap,
      List.cons_append, List.nil_append]
    ispecialize Hb1 $$ %z
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int z)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1
    simp only [List.zipWith, List.findSome?, List.cons_append, List.nil_append,
      initAbs1_not_isStatic, Bool.false_eq_true, ↓reduceIte]
    step_wp_itree
  · iapply (fSemIdMut_wp x)

private theorem mainIdTwiceMutInt_wp_gen {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (fnEnv : FnEnv EmptyE)
    (happly : fnEnv "apply_id_twice" = some fSemApplyIdTwiceMut) :
    ⊢@{IProp GF} wpPure ⊤ (mainIdTwiceMutIntSem fnEnv [])
      (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 42)) (fun _ => False)⌝)) := by
  istart
  unfold wpPure mainIdTwiceMutIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]; step_wp_itree; rw [happly]; dsimp only
  wp_step_later; wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False)) (Φ₁ := mutRetSpec 10))
  · iintro %r1 Hr1
    rcases r1 with ⟨rv1, bs1⟩ | pbs1; rotate_left 1; · iexfalso; iexact Hr1
    icases Hr1 with ⟨%hr1, %b1, %hb1, Hb1⟩
    dsimp only at hr1 hb1; subst hr1; subst hb1
    step_wp_itree; wp_bind
    ispecialize Hb1 $$ %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree
  · exact fSemApplyIdTwiceMut_wp_gen _ (by simp) 10

theorem id_twice_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mut_int" [])
      (initPLProgRtState mainIdTwiceMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  have hfnName1 : idMutIntSafeDecl.decl.name = "id" := rfl
  have hfnName2 : applyIdTwiceMutIntSafeDecl.decl.name = "apply_id_twice" := rfl
  have hfnName3 : mainIdTwiceMutIntDecl.name = "main_id_twice_mut_int" := rfl
  have hbc : ∀ fd ∈ mainIdTwiceMutIntLP.safeFuns, ∃ f_sem,
      mainIdTwiceMutIntLP.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested mainIdTwiceMutIntLP.toSymbolicProg mainIdTwiceMutIntLP.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd; simp only [mainIdTwiceMutIntLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl | rfl
    · exact ⟨fSemIdMut, by simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv, hfnName1], idMut_hbc⟩
    · exact ⟨fSemApplyIdTwiceMut, by simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv, hfnName2], applyIdTwiceMut_hbc⟩
    · exact ⟨mainIdTwiceMutIntSem threeFunBaseEnv, by simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv, hfnName3], mainIdTwiceMut_hbc⟩
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS mainIdTwiceMutIntLP
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h)
      (fun fd hfd => by simp only [mainIdTwiceMutIntLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd; rcases hfd with rfl | rfl | rfl <;> decide)
      hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := mainIdTwiceMutIntLP)
    mainIdTwiceMutIntLP_nodup (fun _ h => nomatch h) hbc (.int 42)
    (sig := mainIdTwiceMutIntDecl.sig) (by decide) rfl rfl (f_sem := mainIdTwiceMutIntSem threeFunBaseEnv)
    (by simp [mainIdTwiceMutIntLP, LinkedProgNested.fnEnv, hfnName3]) (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @mainIdTwiceMutInt_wp_gen .hasLC LLBC.Iris.LLBCS (lpNestedGS mainIdTwiceMutIntLP)
      threeFunBaseEnv (by simp [threeFunBaseEnv])

end LeanDev.LLBC.GenericSafeComposeMut
