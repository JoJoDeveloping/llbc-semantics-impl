import LeanDev.LLBCSharp.IrisWP.StmtSound
import LeanDev.LLBCSharp.IrisWP.FnSoundFinalProj

/-!
# Stage 1a Entry/BMap Helpers, `funSpecPreBody`, & `HasMagicSpecs` Congruence (`FnSoundBase`)

Minimal Stage 1a base module retained for Stage 1b/linking consumers:
1. Entry fraction/loan/shared-context maps and `bindBMap`/`entryBMap`.
2. `funSpecPreBody` and `HasMagicSpecs` (`mspecs`) congruence lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

def shrOutFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es => FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)

def shrExtFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es =>
    if e.ρ == staticRegion then shrExtFullFold es
    else FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)

def initLoanExt (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : Option LLBC.Loan :=
  match muts.find? (fun m => m.ρ != staticRegion && m.ℓ_ext == ℓ) with
  | some m => some m.ℓ_pl
  | none => (shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ)).map InitShrLeaf.ℓ_pl

def initLoanMap (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : LLBC.Loan :=
  match muts.find? (fun m => m.ℓ_ext == ℓ) with
  | some m => m.ℓ_pl
  | none =>
    match shrs.find? (fun e => e.ℓ_ext == ℓ) with
    | some e => e.ℓ_pl
    | none =>
      match muts.find? (fun m => m.ℓ_out == ℓ) with
      | some m => m.ℓ_pl
      | none =>
        match shrs.find? (fun e => e.ℓ_out == ℓ) with
        | some e => e.ℓ_pl
        | none => 0

def initShrExt (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × DataVal) :=
  (shrs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ)).map fun e => (e.u_pl, e.hv)

def initShrCtx (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × DataVal) :=
  match (shrs.find? (fun e => e.ℓ_ext == ℓ)).map fun e => (e.u_pl, e.hv) with
  | some p => some p
  | none => (shrs.find? (fun e => e.ℓ_out == ℓ)).map fun e => (e.u_pl, e.hv)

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

theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    toLLBCTy (toSymbolicTy t) = t := by
  induction t <;> simp_all [toSymbolicTy, toLLBCTy]

def bindBMap (bMap : Var → Option PL.BlockId) : List (Var × PL.BlockId) → (Var → Option PL.BlockId)
  | [] => bMap
  | (x, bi) :: rest => bindBMap (fun x' => if x' == x then some bi else bMap x') rest

abbrev entryBMap (fd_sym : FunDecl) (paramBlocks localBlocks' : List PL.BlockId)
    (retBlock : PL.BlockId) : Var → Option PL.BlockId :=
  fun x' => if x' == fd_sym.retVar then some retBlock
    else bindBMap (bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks))
      ((fd_sym.locals.map Prod.fst).zip localBlocks') x'

/-- Body-level function precondition matching `StmtSound.funSpecPre` without the outer `▷`
    on the semantic `wpMWithFail` (stripped by `lwp_call_invoke` in `prog_fnSpecs_sound`). -/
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
    LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree)

theorem concreteAbsInterpG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff) (pureShr : Bool) :
    @ConcreteAbsInterpG hlc GF _ Eff inst₁ γt E loansIn borrowsOut shrIn shrOut v_back pureShr =
    @ConcreteAbsInterpG hlc GF _ Eff inst₂ γt E loansIn borrowsOut shrIn shrOut v_back pureShr := by
  unfold ConcreteAbsInterpG LeanDev.ITree.Iris.wpMWithFail
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem concreteAbsInterpProjG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff) (pureShr : Bool) :
    @ConcreteAbsInterpProjG hlc GF _ Eff inst₁ γt E r loansIn projMutIn projShrIn borrowsOut
      projMutOut projShrOut shrIn shrOut v_back pureShr =
    @ConcreteAbsInterpProjG hlc GF _ Eff inst₂ γt E r loansIn projMutIn projShrIn borrowsOut
      projMutOut projShrOut shrIn shrOut v_back pureShr := by
  unfold ConcreteAbsInterpProjG LeanDev.ITree.Iris.wpMWithFail
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem funSpecPre_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff) :
    @funSpecPre hlc γt E GF _ Eff inst₁ prog fnEnv = @funSpecPre hlc γt E GF _ Eff inst₂ prog fnEnv := by
  funext i; unfold funSpecPre LeanDev.ITree.Iris.wpMWithFail
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

theorem funSpecPreBody_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff) :
    @funSpecPreBody hlc γt E GF _ Eff inst₁ prog fnEnv = @funSpecPreBody hlc γt E GF _ Eff inst₂ prog fnEnv := by
  funext i; unfold funSpecPreBody LeanDev.ITree.Iris.wpMWithFail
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
  | eff e =>
    cases e <;>
      simp only [funSpecPost, concreteAbsInterpG_congr_mspecs inst₁ inst₂ hm,
        concreteAbsInterpProjG_congr_mspecs inst₁ inst₂ hm]

theorem progFnSpecs_congr_mspecs {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset) (prog : Prog) (fnEnv : FnEnv Eff) :
    @ProgFnSpecs hlc γt st E GF _ Eff inst₁ prog fnEnv = @ProgFnSpecs hlc γt st E GF _ Eff inst₂ prog fnEnv := by
  unfold ProgFnSpecs
  rw [funSpecPre_congr_mspecs inst₁ inst₂ hm, funSpecPost_congr_mspecs inst₁ inst₂ hm]

end LeanDev.LLBCSharp.IrisWP
