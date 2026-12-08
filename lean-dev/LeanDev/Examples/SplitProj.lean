import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.ITree
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.ITree.Iris.Tactics
import LeanDev.LLBCSharp.SpecE
import LeanDev.LLBCSharp.Extern
import LeanDev.LLBC.Iris.GhostState
import LeanDev.PL.Iris.WeakestPre
import LeanDev.PL.Iris.SemanticFacts
import LeanDev.LinkedProgNested

/-!
# Split-Projector `EitherMut` & `Pair2Mut` Examples (`Examples/SplitProj.lean`)

Tests and verifies Layer 0b-iii (`splitProjBorrows` and `splitProjLoans`):
1. **Part 1 (`EitherMut`)**: pure safe `.sum` tag-matched `splitProjBorrows` + `splitProjLoans`
   (`main_split_proj_true` = `120`, `main_split_proj_false` = `210`, `main_split_proj c` = `if c then 120 else 210`).
2. **Part 2 (`Pair2Mut`)**: 2-region `.adt` ascending-index `mergeGB`/`splitGB` interleaving
   (`main_pair2_split` = `300`).
-/

namespace LeanDev.LLBC.SplitProj

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Part 1: `EitherMut` (`.sum` Tag-Matched `splitProjBorrows` + `splitProjLoans`) -/

section EitherMut

abbrev EitherMut (r₁ r₂ : RegionVar) : LLBC.Ty :=
  .sum (.refMut r₁ .int) (.refMut r₂ .int)

def rA : RegionVar := 0
def r1 : RegionVar := 1
def r2 : RegionVar := 2

def X_ID : TypedVar := Var.of "x" (EitherMut rA rA)
def RET_ID : TypedVar := Var.of "ret" (EitherMut rA rA)

def idEitherUnifiedDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "id_either_unified"
        regions := [rA]
        params := [X_ID.decl]
        locals := []
        retVar := RET_ID
        retTy := EitherMut rA rA
        body := seq [RET_ID.assign_to X_ID.moved, ret] } }

def X_IDS : TypedVar := Var.of "x" (EitherMut r1 r2)
def RET_IDS : TypedVar := Var.of "ret" (EitherMut r1 r2)

def idEitherSplitDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "id_either_split"
        regions := [r1, r2]
        params := [X_IDS.decl]
        locals := []
        retVar := RET_IDS
        retTy := EitherMut r1 r2
        body := seq [RET_IDS.assign_to X_IDS.moved, ret] } }

def E_WE : TypedVar := Var.of "e" (EitherMut r1 r2)
def P_WE : TypedVar := Var.of "p" (.refMut r1 .int)
def Q_WE : TypedVar := Var.of "q" (.refMut r2 .int)
def RET_WE : TypedVar := Var.of "ret" .unit

def writeEitherSplitDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "write_either_split"
        regions := [r1, r2]
        params := [E_WE.decl]
        locals := [P_WE.decl, Q_WE.decl]
        retVar := RET_WE
        retTy := .unit
        body := matchon E_WE.toPlace
          (seq [
            P_WE.assign_to (E_WE.field Left).moved,
            P_WE.deref.assign_to (i 100),
            RET_WE.assign_to u,
            ret
          ])
          (seq [
            Q_WE.assign_to (E_WE.field Right).moved,
            Q_WE.deref.assign_to (i 200),
            RET_WE.assign_to u,
            ret
          ]) } }

def C_ME   : TypedVar := Var.of "c" .bool
def PA_ME  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_ME  : TypedVar := Var.of "pb" (.refMut rA .int)
def RET_ME : TypedVar := Var.of "ret" (EitherMut rA rA)

def mkEitherUnifiedDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "mk_either_unified"
        regions := [rA]
        params := [C_ME.decl, PA_ME.decl, PB_ME.decl]
        locals := []
        retVar := RET_ME
        retTy := EitherMut rA rA
        body := ifthen C_ME.copied
          (seq [RET_ME.assign_to (l PA_ME.moved (.refMut rA .int)), ret])
          (seq [RET_ME.assign_to (r PB_ME.moved (.refMut rA .int)), ret]) } }

def C_MAIN  : TypedVar := Var.of "c" .bool
def A_MAIN  : TypedVar := Var.of "a" .int
def B_MAIN  : TypedVar := Var.of "b" .int
def PA_MAIN : TypedVar := Var.of "pa" (.refMut r1 .int)
def PB_MAIN : TypedVar := Var.of "pb" (.refMut r2 .int)
def E_MAIN  : TypedVar := Var.of "e" (EitherMut r1 r2)
def E0_MAIN : TypedVar := Var.of "e0" (EitherMut r1 r2)
def E1_MAIN : TypedVar := Var.of "e1" (EitherMut r1 r2)
def U_MAIN  : TypedVar := Var.of "u" .unit
def RET_MAIN : TypedVar := Var.of "ret" .int

def mainSplitProjTrueDecl : LLBC.FunDecl :=
  { name := "main_split_proj_true"
    regions := []
    params := []
    locals := []
    retVar := RET_MAIN
    retTy := .int
    body := seq [
      call RET_MAIN "main_split_proj" [b true],
      ret
    ] }

def mainSplitProjFalseDecl : LLBC.FunDecl :=
  { name := "main_split_proj_false"
    regions := []
    params := []
    locals := []
    retVar := RET_MAIN
    retTy := .int
    body := seq [
      call RET_MAIN "main_split_proj" [b false],
      ret
    ] }

def mainSplitProjDecl : LLBC.FunDecl :=
  { name := "main_split_proj"
    regions := [r1, r2]
    params := [C_MAIN.decl]
    locals := [A_MAIN.decl, B_MAIN.decl, PA_MAIN.decl, PB_MAIN.decl, E_MAIN.decl, E0_MAIN.decl, E1_MAIN.decl, U_MAIN.decl]
    retVar := RET_MAIN
    retTy := .int
    body := seq [
      A_MAIN.assign_to (i 10),
      B_MAIN.assign_to (i 20),
      PA_MAIN.assign_to (A_MAIN.borrowed Mut),
      PB_MAIN.assign_to (B_MAIN.borrowed Mut),
      call E_MAIN "mk_either_unified" [C_MAIN.copied, PA_MAIN.moved, PB_MAIN.moved],
      call E0_MAIN "id_either_split" [E_MAIN.moved],
      call E1_MAIN "id_either_unified" [E0_MAIN.moved],
      call U_MAIN "write_either_split" [E1_MAIN.moved],
      RET_MAIN.assign_to (A_MAIN.copied.add B_MAIN.copied),
      ret
    ] }

def eitherMutProg : LLBCSharp.SafeProg :=
  [ mkEitherUnifiedDecl,
    idEitherSplitDecl,
    idEitherUnifiedDecl,
    writeEitherSplitDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainSplitProjDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainSplitProjTrueDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainSplitProjFalseDecl ]

#compile_llbc_prog eitherMutProg

section EitherMutWP

theorem wp_mk_either_unified {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (mk_either_unified (c, x, y))
      (fun res => iprop(⌜res.1 = if c then .inl x else .inr y⌝ ∗
        □ (∀ a : Int, ⌜c = Bool.true⌝ -∗
          wpPure ⊤ (res.2 (.inl a)) (fun r => iprop(⌜r = (a, y)⌝))) ∗
        □ (∀ b : Int, ⌜c = Bool.false⌝ -∗
          wpPure ⊤ (res.2 (.inr b)) (fun r => iprop(⌜r = (x, b)⌝))))) := by
  dsimp only [mk_either_unified]
  cases c
  · simp
    erw [wpPure_ret]
    imodintro
    isplitr; · ipureintro; rfl
    isplitr
    · imodintro; iintro %a %hc; cases hc
    · imodintro; iintro %b _; erw [wpPure_ret]; ipureintro; rfl
  · simp
    erw [wpPure_ret]
    imodintro
    isplitr; · ipureintro; rfl
    isplitr
    · imodintro; iintro %a _; erw [wpPure_ret]; ipureintro; rfl
    · imodintro; iintro %b %hc; cases hc

theorem wp_id_either_split {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (e : Int ⊕ Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_either_split e)
      (fun res => iprop(⌜res.1 = e⌝ ∗
        □ (∀ g : Int ⊕ PUnit, wpPure ⊤ (res.2.1 g) (fun g' => iprop(⌜g' = g⌝))) ∗
        □ (∀ g : PUnit ⊕ Int, wpPure ⊤ (res.2.2 g) (fun g' => iprop(⌜g' = g⌝))))) := by
  dsimp only [id_either_split]
  erw [wpPure_ret]; imodintro
  isplitr; · ipureintro; rfl
  isplitr
  · imodintro; iintro %g; erw [wpPure_ret]; ipureintro; rfl
  · imodintro; iintro %g; erw [wpPure_ret]; ipureintro; rfl

theorem wp_id_either_unified {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (e : Int ⊕ Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_either_unified e)
      (fun res => iprop(⌜res.1 = e⌝ ∗
        □ (∀ g : Int ⊕ Int, wpPure ⊤ (res.2 g) (fun g' => iprop(⌜g' = g⌝))))) := by
  dsimp only [id_either_unified]
  erw [wpPure_ret]; imodintro
  isplitr; · ipureintro; rfl
  · imodintro; iintro %g; erw [wpPure_ret]; ipureintro; rfl

theorem wp_write_either_split {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (e : Int ⊕ Int) :
    ⊢@{IProp GF} wpPure ⊤ (write_either_split e)
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun g => iprop(⌜g = Sum.casesOn e (fun _ => .inl (100 : Int)) (fun _ => .inr ())⌝)) ∗
        wpPure ⊤ (res.2.2 ()) (fun g => iprop(⌜g = Sum.casesOn e (fun _ => .inl ()) (fun _ => .inr (200 : Int))⌝)))) := by
  dsimp only [write_either_split]
  cases e with
  | inl x =>
    erw [wpPure_ret]; imodintro
    isplitr; · ipureintro; rfl
    isplitr <;> (erw [wpPure_ret]; ipureintro; rfl)
  | inr y =>
    erw [wpPure_ret]; imodintro
    isplitr; · ipureintro; rfl
    isplitr <;> (erw [wpPure_ret]; ipureintro; rfl)

theorem wp_main_split_proj {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (main_split_proj c)
      (fun r => iprop(⌜r = if c then 120 else 210⌝)) := by
  dsimp only [main_split_proj, LLBCSharp.eraseDataTy, LLBCSharp.giveBackDataTy?,
    LLBCSharp.toSymbolicTy, Option.getD]
  wp_step_later
  ihave HmkU := wp_mk_either_unified (hlc := hlc) (GF := GF) c 10 20
  wp_bind; iapply wpWith_wand $$ [] HmkU
  iintro %res ⟨%hres, #Hmk1, #Hmk2⟩
  wp_step_later
  ihave HidS := wp_id_either_split (hlc := hlc) (GF := GF) res.1
  wp_bind; iapply wpWith_wand $$ [] HidS
  iintro %res1 ⟨%hres1, #Hb11, #Hb12⟩
  wp_step_later
  ihave HidU := wp_id_either_unified (hlc := hlc) (GF := GF) res1.1
  wp_bind; iapply wpWith_wand $$ [] HidU
  iintro %res2 ⟨%hres2, #Hb2⟩
  wp_step_later
  ihave HwrS := wp_write_either_split (hlc := hlc) (GF := GF) res2.1
  wp_bind; iapply wpWith_wand $$ [] HwrS
  iintro %res3 ⟨%hres3, Hbw1, Hbw2⟩
  wp_bind; iapply wpWith_wand $$ [Hbw2] Hbw1
  iintro %g1 %hg1; subst hg1
  wp_bind; iapply wpWith_wand $$ [] Hbw2
  iintro %g2 %hg2; subst hg2
  rw [hres2, hres1, hres]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun g => iprop(⌜g = Sum.inr (200 : Int)⌝)))
    · iintro %g3 %hg3; subst hg3
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun g => iprop(⌜g = (Sum.inr () : Int ⊕ PUnit)⌝)))
      · iintro %g4 %hg4; subst hg4
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun g => iprop(⌜g = (Sum.inr (200 : Int) : PUnit ⊕ Int)⌝)))
        · iintro %g5 %hg5; subst hg5
          wp_bind
          iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
            (Φ₁ := fun r => iprop(⌜r = ((10 : Int), (200 : Int))⌝)))
          · iintro %g6 %hg6; subst hg6
            change _root_.Iris.ProofMode.Entails' _ (wpPure (GF := GF) ⊤ (ITree.ret 210) _)
            have hdone : ⊢@{IProp GF} wpPure ⊤ (ITree.ret (210 : Int)) (fun r => iprop(⌜r = 210⌝)) := by
              erw [wpPure_ret]; ipureintro; rfl
            iapply hdone
          · ihave Hmk := Hmk2 $$ %200 %(by decide)
            change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res.2 (.inr 200)) _)
            iexact Hmk
        · ihave H12 := Hb12 $$ %(.inr (200 : Int))
          change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res1.2.2 (.inr 200)) _)
          iexact H12
      · ihave H11 := Hb11 $$ %(.inr ())
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res1.2.1 (.inr ())) _)
        iexact H11
    · ihave H2 := Hb2 $$ %(.inr (200 : Int))
      change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res2.2 (.inr 200)) _)
      iexact H2
  · simp only [↓reduceIte]
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun g => iprop(⌜g = Sum.inl (100 : Int)⌝)))
    · iintro %g3 %hg3; subst hg3
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun g => iprop(⌜g = (Sum.inl (100 : Int) : Int ⊕ PUnit)⌝)))
      · iintro %g4 %hg4; subst hg4
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun g => iprop(⌜g = (Sum.inl () : PUnit ⊕ Int)⌝)))
        · iintro %g5 %hg5; subst hg5
          wp_bind
          iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
            (Φ₁ := fun r => iprop(⌜r = ((100 : Int), (20 : Int))⌝)))
          · iintro %g6 %hg6; subst hg6
            change _root_.Iris.ProofMode.Entails' _ (wpPure (GF := GF) ⊤ (ITree.ret 120) _)
            have hdone : ⊢@{IProp GF} wpPure ⊤ (ITree.ret (120 : Int)) (fun r => iprop(⌜r = 120⌝)) := by
              erw [wpPure_ret]; ipureintro; rfl
            iapply hdone
          · ihave Hmk := Hmk1 $$ %100 %(by decide)
            change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res.2 (.inl 100)) _)
            iexact Hmk
        · ihave H12 := Hb12 $$ %(.inl ())
          change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res1.2.2 (.inl ())) _)
          iexact H12
      · ihave H11 := Hb11 $$ %(.inl (100 : Int))
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res1.2.1 (.inl 100)) _)
        iexact H11
    · ihave H2 := Hb2 $$ %(.inl (100 : Int))
      change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (res2.2 (.inl 100)) _)
      iexact H2

theorem wp_main_split_proj_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_split_proj_true ()) (fun r => iprop(⌜r = 120⌝)) := by
  dsimp only [main_split_proj_true]
  wp_step_later
  erw [ITree.bind_ret_right]
  have h := wp_main_split_proj (hlc := hlc) (GF := GF) true
  simp only [↓reduceIte] at h
  exact h

theorem wp_main_split_proj_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_split_proj_false ()) (fun r => iprop(⌜r = 210⌝)) := by
  dsimp only [main_split_proj_false]
  wp_step_later
  erw [ITree.bind_ret_right]
  have h := wp_main_split_proj (hlc := hlc) (GF := GF) false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h

end EitherMutWP

section EitherMutAdequacy

open LLBCSharp.IrisWP

private theorem findSafe_of_mem_nodup {prog : LLBCSharp.SafeProg}
    (hnodup : (prog.map fun s => s.decl.name).Nodup) {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ prog) :
    prog.find? (fun s => s.decl.name == fd.decl.name) = some fd := by
  induction prog with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : d.decl.name ≠ fd.decl.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem pl_adequate_int_boolArg_flat_of_borrowChecksNested_itree_wp
    {prog : LLBCSharp.SafeProg} {fnEnv : FnEnv EmptyE} {fd : LLBCSharp.SafeFunDecl} (c : Bool) (n : Int)
    (f_main : Bool → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hnodup : (prog.map fun s => s.decl.name).Nodup)
    (hbc : ∀ d ∈ prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested prog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem)
    (hsafe_sound :
      let lp : LinkedProgNested EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv };
      ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
        SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
          (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)))
    (hmem : fd ∈ prog)
    (hflat : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.true := by decide)
    (hnoMut : fd.toSymbolicFunDecl.hasMutSignature = Bool.false := by decide)
    (hparams : fd.decl.params = [("c", .bool)] := by rfl)
    (hret : fd.decl.retTy = .int := by rfl)
    {f_sem : FnSem EmptyE} (hfind_sem : fnEnv fd.decl.name = some f_sem)
    (hsem_eq : f_sem [.lit (.bool c)] =
      ITree.bind (f_main c) (fun m => .ret (.lit (.int m), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg prog.toLLBCProg))
      (fun v _ => v = .val [.lit (.int n)]) := by
  let lp : LinkedProgNested EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv }
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, LinkedProgNested.allSigs, List.map_map, Function.comp_def] using hnodup
  have hnd_pl : (lp.toPLProg.map PL.FunDecl.name).Nodup := by
    have hmap : (PL.compileProg prog.toLLBCProg).map PL.FunDecl.name = prog.map fun s => s.decl.name := by
      simp [PL.compileProg, LLBCSharp.SafeProg.toLLBCProg, List.map_map, Function.comp_def, PL.compileFunDecl]
    simpa [lp, LinkedProgNested.toPLProg, hmap] using hnodup
  have hpl_eq : lp.toPLProg = PL.compileProg prog.toLLBCProg := by simp [lp, LinkedProgNested.toPLProg]
  rw [← hpl_eq]
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := LLBC.Iris.LLBCS) .NotStuck
    (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
    (initPLProgRtState lp.toPLProg) (fun v => v = .val [.lit (.int n)]) ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := LLBC.Iris.LLBCS) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp
  letI instM : HasMagicSpecs LLBC.Iris.LLBCS EmptyE :=
    { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) with ⟨%γt, Hth⟩
  ihave #Hprog : LLBC.Iris.ownPLProg lp.toPLProg $$ [Hfns]
  · iapply (LLBC.Iris.ownPLProg_of_toFnEnv lp.toPLProg hnd_pl); iexact Hfns
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    have hfn_eq : lp.fnEnv = fnEnv := rfl
    have hsym_eq : lp.toSymbolicProg = prog.toSymbolicProg := by
      simp [lp, LinkedProgNested.toSymbolicProg]
    rw [hfn_eq, hsym_eq]; exact hbc
  ihave #Hall := linkedProgNested_fnSpecs_sound (γt := γt) (st := .NotStuck)
    (E := ⊤) (GF := LLBC.Iris.LLBCS) (instM := instM) CoPset.subseteq_top
    hnodup_lp (fun _ h => nomatch h) hbc_lp (@hsafe_sound instBase) (fun _ h => nomatch h) $$ Hprog
  have hfd_sym : lp.toSymbolicProg.findFun? fd.decl.name = some fd.toSymbolicFunDecl := by
    have hfind_raw : prog.find? (fun s => s.decl.name == fd.decl.name) = some fd :=
      findSafe_of_mem_nodup hnodup hmem
    have hs : prog.toSymbolicProg.findFun? fd.decl.name = some fd.toSymbolicFunDecl := by
      rw [LLBCSharp.SafeProg.toSymbolicProg_findFun?, hfind_raw]; rfl
    simp only [lp, LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?] at hs ⊢
    rw [List.find?_append, hs]; rfl
  let idx : FunSpecIdxNested (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) (Eff := EmptyE)
      lp.toSymbolicProg :=
    { fnName := fd.decl.name
      fd := fd.toSymbolicFunDecl
      hfd := hfd_sym
      arg_pls := [[PL.Cell.lit (PL.compileLit (.bool c))]]
      arg_llbcs := [.lit (.bool c)]
      arg_hvs := [.lit (.bool c)]
      shrArgs := []
      hlen_pls := by simp [SafeFunDecl.toSymbolicFunDecl, hparams]
      Φ_panic := iprop(False)
      Ψ_itree := fun r => iprop(⌜r.1 = .lit (.int n)⌝) }
  have hparam_sym : idx.fd.params = [("c", .bool)] := by
    simp [idx, SafeFunDecl.toSymbolicFunDecl, hparams, toSymbolicTy]
  have hret_sym : idx.fd.retTy = .int := by simp [idx, SafeFunDecl.toSymbolicFunDecl, hret, toSymbolicTy]
  have hflat_sym : idx.fd.isStage1aFlatSig = Bool.true := hflat
  have hnoMut_sym : idx.fd.hasMutSignature = Bool.false := hnoMut
  ihave Hpre : @funSpecPreNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤
      lp.toSymbolicProg lp.fnEnv idx $$ []
  · unfold funSpecPreNested
    rw [hflat_sym]
    simp only [↓reduceIte]
    iexists f_sem
    isplitl []
    · ipureintro
      rw [hparam_sym]
      refine ⟨hfind_sem, rfl, rfl, trivial, ?_, .nil⟩
      exact .cons (.plain rfl (.bool c)) .nil
    isplitl []
    · dsimp only [idx]; simp only [List.zip_cons_cons, List.zip_nil_left]
      iapply _root_.Iris.BI.BigSepL.bigSepL_cons.mpr
      isplitr
      · isplit; · ipureintro; rfl
        unfold LLBC.Iris.ownVal LLBC.Iris.ownValCellsNoAddr
        isplit
        · iapply (LLBC.Iris.hasValConcretizes_iff_plain (τ := LLBC.Ty.bool) (v := .lit (.bool c))
            (vs := [PL.Cell.lit (PL.compileLit (.bool c))]) (.bool c)).mpr
          ipureintro; rfl
        · ipureintro; trivial
      · iapply _root_.Iris.BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, wpMWith]
      iapply _root_.Iris.BI.later_intro
      rw [hsem_eq, wpWith_bind_eq]; simp only [wpWith_ret]
      ihave Hwp_f : wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝)) $$ []
      · iapply (@hwp inst)
      iapply (wpWith_wand (MSpecs := instM.mspecs) (M := ⊤)) $$ [] Hwp_f
      iintro %m %hm; subst hm; imodintro; ipureintro; rfl
  ihave Hwp_l : LLBC.Iris.LWP γt
      (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      .NotStuck ⊤ (fun w => iprop(⌜w = .val [.lit (.int n)]⌝)) $$ [Hpre]
  · iapply LLBC.Iris.lwp_fupd
    iapply (LLBC.Iris.lwp_mono
        (Φ := @funSpecPostNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤ lp.toSymbolicProg idx))
    · intro w; cases w with
      | val vs_ret =>
        unfold funSpecPostNested
        rw [hflat_sym, hnoMut_sym]
        dsimp only [idx]
        rw [hret_sym]
        simp only [↓reduceIte]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%_, %_, %_, %_, %htm, %_, %_⟩,
          Hown, _, Hfupd, _⟩
        unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩
        have hp : OwnPlainValTy .int v_ret_llbc hv_ret := htm.inv_plain rfl
        icases (LLBC.Iris.hasValConcretizes_iff_plain (OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
        imod Hfupd with %hret_eq
        imodintro; ipureintro
        have hpv := hp.to_ownPlainVal
        rw [hret_eq] at hpv
        cases hpv with
        | lit _ => dsimp only [LLBC.PlainValConcretizes] at hvc; subst hvc; rfl
      | eff eff =>
        cases eff with
        | panic =>
          unfold funSpecPostNested; dsimp only [idx]
          iintro Hfalse; imod Hfalse; iexfalso; iexact Hfalse
        | ret | brk _ | cont _ =>
          unfold funSpecPostNested; iintro Hfalse; icases Hfalse with ⟨⟩
    · rw [show PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])] =
          PL.Iris.Expr.call (funSpecFnNested idx)
            (PL.Iris.EctxItem.valExprs (funSpecArgsNested idx)) from rfl]
      irevert Hall; unfold ProgFnSpecsNested LLBC.Iris.LAllFnSpecs; iintro Hall
      iapply Hall $$ %idx Hpre
  ihave Hwp' : WP (PL.Iris.Expr.call fd.decl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      @ Stuckness.NotStuck; ⊤ {{ w, LLBC.Iris.LLBCThread γt ∗ ⌜w = PL.Iris.RtVal.val [.lit (.int n)]⌝ }} $$ [Hwp_l Hth]
  · irevert Hwp_l; unfold LLBC.Iris.LWP; iintro Hwp_l; iapply Hwp_l $$ Hth
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []; iframe Hσ
  iapply _root_.Iris.wp_wand $$ Hwp'
  iintro %v ⟨_, %hv⟩; ipureintro; exact hv

private theorem eitherMutProg_borrowChecksSafe :
    ∀ d ∈ eitherMutProg, ∃ f_sem, eitherMutProg_fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested eitherMutProg.toSymbolicProg eitherMutProg_fnEnv d.toSymbolicFunDecl f_sem := by
  intro d hd
  obtain ⟨f_sem, hfind, hbc⟩ := eitherMutProg_borrow_checks d.toSymbolicFunDecl (List.mem_map_of_mem hd)
  exact ⟨f_sem, hfind, .inl hbc⟩

private theorem eitherMutLinkedProg_safeFnBodySound :
    let lp : LinkedProgNested EmptyE :=
      { externFuns := [], safeFuns := eitherMutProg, safeFnEnv := eitherMutProg_fnEnv };
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun _ h => nomatch h)
    (by decide)
    (fun d hd => by
      have hsym : ({ externFuns := [], safeFuns := eitherMutProg, safeFnEnv := eitherMutProg_fnEnv } :
          LinkedProgNested EmptyE).toSymbolicProg = eitherMutProg.toSymbolicProg := by
        simp [LinkedProgNested.toSymbolicProg]
      rw [hsym]
      exact eitherMutProg_borrowChecksSafe d hd)

/-- End-to-end Stage 1b `PL.Iris` `.NotStuck` adequacy for `main_split_proj_true` (`120`). -/
theorem main_split_proj_true_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj_true" [])
      (initPLProgRtState (PL.compileProg eitherMutProg.toLLBCProg))
      (fun v _ => v = .val [.lit (.int 120)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp
    (fd := LLBCSharp.SafeFunDecl.ofDecl mainSplitProjTrueDecl) 120 main_split_proj_true
    (by decide)
    eitherMutProg_borrowChecksSafe
    eitherMutLinkedProg_safeFnBodySound
    (by simp [eitherMutProg]) rfl rfl
    eitherMutProg_fnEnv_main_split_proj_true rfl
    (fun [_] => wp_main_split_proj_true)

/-- End-to-end Stage 1b `PL.Iris` `.NotStuck` adequacy for `main_split_proj_false` (`210`). -/
theorem main_split_proj_false_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj_false" [])
      (initPLProgRtState (PL.compileProg eitherMutProg.toLLBCProg))
      (fun v _ => v = .val [.lit (.int 210)]) :=
  pl_adequate_int_of_borrowChecksNested_itree_wp
    (fd := LLBCSharp.SafeFunDecl.ofDecl mainSplitProjFalseDecl) 210 main_split_proj_false
    (by decide)
    eitherMutProg_borrowChecksSafe
    eitherMutLinkedProg_safeFnBodySound
    (by simp [eitherMutProg]) rfl rfl
    eitherMutProg_fnEnv_main_split_proj_false rfl
    (fun [_] => wp_main_split_proj_false)

/-- End-to-end Stage 1b `PL.Iris` `.NotStuck` adequacy for `main_split_proj c` (`if c then 120 else 210`). -/
theorem main_split_proj_adequate (c : Bool) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj" [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg eitherMutProg.toLLBCProg))
      (fun v _ => v = .val [.lit (.int (if c then 120 else 210))]) :=
  pl_adequate_int_boolArg_flat_of_borrowChecksNested_itree_wp
    (fd := LLBCSharp.SafeFunDecl.ofDecl mainSplitProjDecl) c (if c then 120 else 210)
    main_split_proj (by decide)
    eitherMutProg_borrowChecksSafe
    eitherMutLinkedProg_safeFnBodySound
    (by simp [eitherMutProg]) (by decide) (by decide) rfl rfl
    eitherMutProg_fnEnv_main_split_proj
    (by cases c <;> rfl) (fun [_] => wp_main_split_proj c)

end EitherMutAdequacy

end EitherMut

/-! ## Part 2: `Pair2Mut` (`.adt` Ascending-Index `mergeGB`/`splitGB` Test) -/

section Pair2Mut

@[reducible] def pair2MutSpec (ρ₁ ρ₂ : LLBC.RegionVar) : LLBC.AdtSpec :=
  .mk "Pair2Mut" .nil 1 (.prod .int .int)
    { isFreeze := Bool.false, isSend := Bool.false, isSync := Bool.false }
    [ρ₁, ρ₂] [some (.prod .int .int), some (.prod .int .int)]

def pR1 : RegionVar := 1
def pR2 : RegionVar := 2
def pRA : RegionVar := 0

@[reducible] def pair2NewSig : LLBC.FunSig :=
  { name := "pair2_new"
    regions := [pR1, pR2]
    params := [("pa", .refMut pR1 .int), ("pb", .refMut pR2 .int)]
    retTy := .adt (pair2MutSpec pR1 pR2)
    emitBack := Bool.true }

@[reducible] def pair2WriteSplitSig : LLBC.FunSig :=
  { name := "pair2_write_split"
    regions := [pR1, pR2]
    params := [("p", .adt (pair2MutSpec pR1 pR2))]
    retTy := .unit
    emitBack := Bool.true }

def pair2NewCore {Eff : Effect} :
    LLBCSharp.FnLean Eff pair2NewSig.toSymbolicStub :=
  fun (x, y) => .ret ((x, y), (fun (x', _) => .ret x', fun (_, y') => .ret y'))

def pair2WriteSplitCore {Eff : Effect} :
    LLBCSharp.FnLean Eff pair2WriteSplitSig.toSymbolicStub :=
  fun _ => .ret ((), (fun () => .ret ((100 : Int), (0 : Int)), fun () => .ret ((0 : Int), (200 : Int))))

def pair2NewSem (Eff : Effect := EmptyE) : LLBCSharp.FnSem Eff :=
  LLBCSharp.wrapFnToSem pair2NewSig.toSymbolicStub pair2NewCore

def pair2WriteSplitSem (Eff : Effect := EmptyE) : LLBCSharp.FnSem Eff :=
  LLBCSharp.wrapFnToSem pair2WriteSplitSig.toSymbolicStub pair2WriteSplitCore

def pair2ExternFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("pair2_new", pair2NewSem EmptyE),
      ("pair2_write_split", pair2WriteSplitSem EmptyE) ]
    (fun _ => none)

def pair2ExternStubs : LLBCSharp.Prog :=
  [ pair2NewSig.toSymbolicStub, pair2WriteSplitSig.toSymbolicStub ]

def X_P2 : TypedVar := Var.of "x" (.adt (pair2MutSpec pRA pRA))
def RET_P2 : TypedVar := Var.of "ret" (.adt (pair2MutSpec pRA pRA))

def idPair2UnifiedDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "id_pair2_unified"
        regions := [pRA]
        params := [X_P2.decl]
        locals := []
        retVar := RET_P2
        retTy := .adt (pair2MutSpec pRA pRA)
        body := seq [RET_P2.assign_to X_P2.moved, ret] } }

def A_P2   : TypedVar := Var.of "a" .int
def B_P2   : TypedVar := Var.of "b" .int
def PA_P2  : TypedVar := Var.of "pa" (.refMut pR1 .int)
def PB_P2  : TypedVar := Var.of "pb" (.refMut pR2 .int)
def P_P2   : TypedVar := Var.of "p" (.adt (pair2MutSpec pR1 pR2))
def P1_P2  : TypedVar := Var.of "p1" (.adt (pair2MutSpec pR1 pR2))
def U_P2   : TypedVar := Var.of "u" .unit
def RET_MP2 : TypedVar := Var.of "ret" .int

def mainPair2SplitDecl : LLBC.FunDecl :=
  { name := "main_pair2_split"
    regions := [pR1, pR2]
    params := []
    locals := [A_P2.decl, B_P2.decl, PA_P2.decl, PB_P2.decl, P_P2.decl, P1_P2.decl, U_P2.decl]
    retVar := RET_MP2
    retTy := .int
    body := seq [
      A_P2.assign_to (i 10),
      B_P2.assign_to (i 20),
      PA_P2.assign_to (A_P2.borrowed Mut),
      PB_P2.assign_to (B_P2.borrowed Mut),
      call P_P2 "pair2_new" [PA_P2.moved, PB_P2.moved],
      call P1_P2 "id_pair2_unified" [P_P2.moved],
      call U_P2 "pair2_write_split" [P1_P2.moved],
      RET_MP2.assign_to (A_P2.copied.add B_P2.copied),
      ret
    ] }

def pair2SafeProg : LLBCSharp.SafeProg :=
  [ idPair2UnifiedDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainPair2SplitDecl ]

def pair2SymProg : LLBCSharp.Prog :=
  pair2SafeProg.toSymbolicProg ++ pair2ExternStubs

#compile_llbc (eff := EmptyE)
  (fnEnv := pair2ExternFnEnv)
  pair2SymProg
  idPair2UnifiedDecl.toSymbolicFunDecl

def pair2FullFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("id_pair2_unified",
        LLBCSharp.wrapFnToSem idPair2UnifiedDecl.toSymbolicFunDecl id_pair2_unified) ]
    pair2ExternFnEnv

#compile_llbc (eff := EmptyE)
  (fnEnv := pair2FullFnEnv)
  pair2SymProg
  (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl)

section Pair2MutWP

theorem wp_id_pair2_unified {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (p : Int × Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_pair2_unified p)
      (fun res => iprop(⌜res.1 = p⌝ ∗
        □ (∀ g : (Int × Int) × (Int × Int), wpPure ⊤ (res.2 g) (fun g' => iprop(⌜g' = g⌝))))) := by
  dsimp only [id_pair2_unified]
  erw [wpPure_ret]; imodintro
  isplitr; · ipureintro; rfl
  · imodintro; iintro %g; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_pair2_split {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_pair2_split ()) (fun r => iprop(⌜r = 300⌝)) := by
  dsimp only [main_pair2_split, pair2NewCore, pair2WriteSplitCore,
    LLBCSharp.eraseDataTy, LLBCSharp.giveBackDataTy?, LLBCSharp.toSymbolicTy, Option.getD]
  wp_step_later
  wp_step_later
  wp_step_later
  change _root_.Iris.ProofMode.Entails' _ (wpPure (GF := GF) ⊤ (ITree.ret 300) _)
  erw [wpPure_ret]
  ipureintro
  rfl

end Pair2MutWP

section Pair2MutSemAndPL

def pair2AdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (_γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (a₁ a₂ : PL.Addr) (x₁ x₂ : Int),
    ⌜mv = .prod (.int x₁) (.int x₂) ∧
      ownAux = .prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                     (.prod (.nat a₂.blockId) (.nat a₂.offset)) ∧
      vs = [.ptr a₁, .ptr a₂]⌝ ∗
    (a₁ ↦slice{.own 1} [.lit (.int x₁)]) ∗
    (a₂ ↦slice{.own 1} [.lit (.int x₂)])

def pair2AdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (a₁ a₂ : PL.Addr) (γ_cinv : _root_.Iris.GName),
    ⌜shrAux = .prod (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                           (.prod (.nat a₂.blockId) (.nat a₂.offset)))
                    (.nat γ_cinv)⌝ ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (3 : Nat)) .@ a₁.blockId) γ_cinv
      (iprop((a ↦slice{.own 1} [.ptr a₁, .ptr a₂]) ∗
        pair2AdtOwn γt mv
          (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                 (.prod (.nat a₂.blockId) (.nat a₂.offset)))
          [.ptr a₁, .ptr a₂])) ∗
    _root_.Iris.CancelableInvariant.own γ_cinv q

def pair2AdtProj {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (idx : Nat) (_γt : LLBC.ThreadId) (key : LLBC.ModelVal) (gb : LLBCSharp.DataVal) :
    IProp GF := iprop%
  ∃ (a₁ a₂ : PL.Addr) (y₁ y₂ : Int),
    ⌜key = .prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                 (.prod (.nat a₂.blockId) (.nat a₂.offset)) ∧
      gb = .pair (.lit (.int y₁)) (.lit (.int y₂))⌝ ∗
    (if idx == 0 then a₁ ↦slice{.own 1} [.lit (.int y₁)]
     else if idx == 1 then a₂ ↦slice{.own 1} [.lit (.int y₂)]
     else iprop(False))

private theorem pair2AdtOwn_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (pair2AdtOwn γt mv ownAux vs) := by
  unfold pair2AdtOwn
  repeat (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
  repeat (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
  all_goals infer_instance

private theorem pair2_libSyncN_tag_sub_syncN (tag id : Nat) :
    (↑((LLBC.Iris.libSyncN .@ tag) .@ id) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans
    (CoPset.subseteq_trans (nclose_subseteq _ _) (nclose_subseteq _ _))
    LLBC.Iris.libSyncN_sub_syncN

def pair2MutSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (ρ₁ ρ₂ : LLBC.RegionVar) :
    LLBC.Iris.SemAdtEntry hlc GF (pair2MutSpec ρ₁ ρ₂) where
  adtOwn := pair2AdtOwn
  adtShr := pair2AdtShr
  timeless_own := pair2AdtOwn_timeless
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold pair2AdtShr
      iintro ⟨%a₁, %a₂, %γ_cinv, %haux, #Hcinv, Ho⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_cinv r) p q).mp $$ Ho with ⟨Ho1, Ho2⟩
      isplitl [Ho1]
      · iexists a₁, a₂, γ_cinv; isplitl []; · ipureintro; exact haux
        iframe Hcinv Ho1
      · iexists a₁, a₂, γ_cinv; isplitl []; · ipureintro; exact haux
        iframe Hcinv Ho2
    · unfold pair2AdtShr
      iintro ⟨⟨%a1₁, %a1₂, %γ1, %haux1, #Hcinv1, Ho1⟩, ⟨%a2₁, %a2₂, %γ2, %haux2, _, Ho2⟩⟩
      rw [haux1] at haux2
      injection haux2 with hps hγ
      injection hγ with hγ
      subst hγ
      injection hps with hp1 hp2
      injection hp1 with hb1 ho1; injection hb1 with hb1; injection ho1 with ho1
      injection hp2 with hb2 ho2; injection hb2 with hb2; injection ho2 with ho2
      have ha1_eq : a2₁ = a1₁ := by cases a1₁; cases a2₁; simp only at hb1 ho1; subst hb1 ho1; rfl
      have ha2_eq : a2₂ = a1₂ := by cases a1₂; cases a2₂; simp only at hb2 ho2; subst hb2 ho2; rfl
      subst ha1_eq ha2_eq
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ1 r) p q).mpr $$ [$Ho1 $Ho2] with Ho
      iexists a2₁, a2₂, γ1
      isplitl []; · ipureintro; exact haux1
      iframe Hcinv1 Ho
  share {E γt a mv ownAux vs} _ := by
    unfold pair2AdtOwn
    iintro ⟨Hsl, %a₁, %a₂, %x₁, %x₂, ⟨%hmv, %haux, %hvs⟩, Ha1, Ha2⟩
    subst hmv hvs
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (3 : Nat)) .@ a₁.blockId) with ⟨%γ_cinv, _, Ho_cinv, Halloc⟩
    imod Halloc $$ %(iprop((a ↦slice{.own 1} [.ptr a₁, .ptr a₂]) ∗
        pair2AdtOwn γt (.prod (.int x₁) (.int x₂))
          (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                 (.prod (.nat a₂.blockId) (.nat a₂.offset)))
          [.ptr a₁, .ptr a₂])) [Hsl Ha1 Ha2] with #Hcinv
    · inext
      iframe Hsl
      unfold pair2AdtOwn
      iexists a₁, a₂, x₁, x₂
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      iframe Ha1 Ha2
    imodintro
    iexists (.prod (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                          (.prod (.nat a₂.blockId) (.nat a₂.offset)))
                   (.nat γ_cinv))
    unfold pair2AdtShr
    iexists a₁, a₂, γ_cinv
    isplitl []; · ipureintro; rfl
    iframe Hcinv Ho_cinv
  unshare {E γt a mv shrAux} hsub := by
    letI := pair2AdtOwn_timeless (hlc := hlc) (GF := GF)
    unfold pair2AdtShr
    iintro ⟨%a₁, %a₂, %γ_cinv, %haux, #Hcinv, Ho⟩
    have hsub' := pair2_libSyncN_tag_sub_syncN 3 a₁.blockId
    have hsubE : ↑((LLBC.Iris.libSyncN .@ (3 : Nat)) .@ a₁.blockId) ⊆ E :=
      CoPset.subseteq_trans hsub' hsub
    imod (_root_.Iris.CancelableInvariant.cancel E hsubE) $$ Hcinv Ho with >⟨Hsl, Hown⟩
    imodintro
    iexists (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                   (.prod (.nat a₂.blockId) (.nat a₂.offset))), [.ptr a₁, .ptr a₂]
    isplitl []; · ipureintro; rfl
    iframe Hsl Hown
  hSend hsend_s := by dsimp only [pair2MutSpec] at hsend_s; cases hsend_s
  hSync hsync_s := by dsimp only [pair2MutSpec] at hsync_s; cases hsync_s
  projKeyOf := fun _ ownAux => ownAux
  shrProjKeyOf := fun _ shrAux => match shrAux with | .prod k (.nat _) => k | _ => .unit
  shareKeyed _ {E γt a mv ownAux vs} _ := by
    unfold pair2AdtOwn
    iintro ⟨Hsl, %a₁, %a₂, %x₁, %x₂, ⟨%hmv, %haux, %hvs⟩, Ha1, Ha2⟩
    subst hmv haux hvs
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (3 : Nat)) .@ a₁.blockId) with ⟨%γ_cinv, _, Ho_cinv, Halloc⟩
    imod Halloc $$ %(iprop((a ↦slice{.own 1} [.ptr a₁, .ptr a₂]) ∗
        pair2AdtOwn γt (.prod (.int x₁) (.int x₂))
          (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                 (.prod (.nat a₂.blockId) (.nat a₂.offset)))
          [.ptr a₁, .ptr a₂])) [Hsl Ha1 Ha2] with #Hcinv
    · inext
      iframe Hsl
      unfold pair2AdtOwn
      iexists a₁, a₂, x₁, x₂
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      iframe Ha1 Ha2
    imodintro
    iexists (.prod (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                          (.prod (.nat a₂.blockId) (.nat a₂.offset)))
                   (.nat γ_cinv))
    isplitl []; · ipureintro; rfl
    unfold pair2AdtShr
    iexists a₁, a₂, γ_cinv
    isplitl []; · ipureintro; rfl
    iframe Hcinv Ho_cinv
  unshareKeyed _ {E γt a mv shrAux} hsub := by
    letI := pair2AdtOwn_timeless (hlc := hlc) (GF := GF)
    unfold pair2AdtShr
    iintro ⟨%a₁, %a₂, %γ_cinv, %haux, #Hcinv, Ho⟩
    subst haux
    have hsub' := pair2_libSyncN_tag_sub_syncN 3 a₁.blockId
    have hsubE : ↑((LLBC.Iris.libSyncN .@ (3 : Nat)) .@ a₁.blockId) ⊆ E :=
      CoPset.subseteq_trans hsub' hsub
    imod (_root_.Iris.CancelableInvariant.cancel E hsubE) $$ Hcinv Ho with >⟨Hsl, Hown⟩
    imodintro
    iexists (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                   (.prod (.nat a₂.blockId) (.nat a₂.offset))), [.ptr a₁, .ptr a₂]
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hsl Hown
  adtProj := pair2AdtProj
  hProjSend hsend_s := by dsimp only [pair2MutSpec] at hsend_s; cases hsend_s
  hProjTy idx key gb γt := by
    cases idx with
    | zero =>
      unfold pair2AdtProj
      iintro ⟨%a₁, %a₂, %y₁, %y₂, ⟨%hkey, %hgb⟩, H⟩
      subst hgb; ipureintro; exact .pair (.litInt _) (.litInt _)
    | succ idx =>
      cases idx with
      | zero =>
        unfold pair2AdtProj
        iintro ⟨%a₁, %a₂, %y₁, %y₂, ⟨%hkey, %hgb⟩, H⟩
        subst hgb; ipureintro; exact .pair (.litInt _) (.litInt _)
      | succ idx' =>
        unfold pair2AdtProj
        iintro ⟨%a₁, %a₂, %y₁, %y₂, ⟨%hkey, %hgb⟩, H⟩
        irevert H
        rw [show (idx' + 1 + 1 == 0) = false from by rw [beq_eq_false_iff_ne]; omega,
          show (idx' + 1 + 1 == 1) = false from by rw [beq_eq_false_iff_ne]; omega]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro H; iexfalso; iexact H
  forgetBackVal := fun idx mv => LLBC.adtForgetBackVal (pair2MutSpec ρ₁ ρ₂) idx mv
  hForget {E γt mv ownAux vs} _ := by
    iintro Hown
    irevert Hown; unfold pair2AdtOwn
    iintro ⟨%a₁, %a₂, %x₁, %x₂, ⟨%hmv, %haux, %hvs⟩, Ha1, Ha2⟩
    subst hmv haux
    imodintro
    rw [show List.range (pair2MutSpec ρ₁ ρ₂).regionArgs.length = [0, 1] from rfl]
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Ha1]
    · rw [show LLBC.adtForgetBackVal (pair2MutSpec ρ₁ ρ₂) 0 (.prod (.int x₁) (.int x₂)) =
        .pair (.lit (.int x₁)) (.lit (.int x₂)) from rfl]
      unfold pair2AdtProj
      iexists a₁, a₂, x₁, x₂
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte]
      iexact Ha1
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Ha2]
    · rw [show LLBC.adtForgetBackVal (pair2MutSpec ρ₁ ρ₂) 1 (.prod (.int x₁) (.int x₂)) =
        .pair (.lit (.int x₁)) (.lit (.int x₂)) from rfl]
      unfold pair2AdtProj
      iexists a₁, a₂, x₁, x₂
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      rw [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Ha2
    iapply BI.BigSepL.bigSepL_nil.mpr
    itrivial
  hForgetVal _ _ := rfl

def pair2MutAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s _ =>
  match s.name, s.typeArgs, s.regionArgs, s.regionBackModels with
  | "Pair2Mut", .nil, [ρ₁, ρ₂], [some (.prod .int .int), some (.prod .int .int)] =>
    if h : s = pair2MutSpec ρ₁ ρ₂ then h ▸ pair2MutSemAdtEntry ρ₁ ρ₂
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _, _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem evalAdtSpecSem_pair2Mut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (ρ₁ ρ₂ : LLBC.RegionVar) :
    LLBC.Iris.evalAdtSpecSem (pair2MutAdtEnv (hlc := hlc) (GF := GF)) (pair2MutSpec ρ₁ ρ₂) =
      pair2MutSemAdtEntry ρ₁ ρ₂ := by
  dsimp only [LLBC.Iris.evalAdtSpecSem, pair2MutAdtEnv, pair2MutSpec]
  exact dite_eq_left_of_eq_true (eq_true rfl)

theorem pair2MutAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (pair2MutAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

def pair2NewPLDecl : PL.FunDecl :=
  { name := "pair2_new"
    params := ["pa", "pb"]
    locals := []
    retVar := "ret"
    retSz := 2
    body :=
      .seq (.assign (.proj (.var "ret") 0) (.op (.copy (.var "pa") 1)))
        (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "pb") 1))) .ret) }

def pair2WriteSplitPLDecl : PL.FunDecl :=
  { name := "pair2_write_split"
    params := ["p"]
    locals := []
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.deref (.proj (.var "p") 0)) (.op (.lit (.int 100))))
        (.seq (.assign (.deref (.proj (.var "p") 1)) (.op (.lit (.int 200))))
          (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

section Pair2PLWPs

open PL.Iris _root_.Iris.ProgramLogic

private theorem twp_bind_callWrap {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    (localBlocks : List PL.BlockId) (retBlock : PL.BlockId) (retSz : Nat)
    (e : Expr) (Φ : RtVal → IProp GF) :
    WP e @ st; E [{ v, WP (Expr.callWrap localBlocks retBlock retSz (.val v)) @ st; E [{ Φ }] }] ⊢
      WP (Expr.callWrap localBlocks retBlock retSz e) @ st; E [{ Φ }] :=
  PL.Iris.twp_bind_fillItem (.callWrap localBlocks retBlock retSz) e

private theorem twp_bind_storeR {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    (e_place e_val : Expr) (Φ : RtVal → IProp GF) :
    WP e_val @ st; E [{ v, WP (Expr.store e_place (.val v)) @ st; E [{ Φ }] }] ⊢
      WP (Expr.store e_place e_val) @ st; E [{ Φ }] :=
  PL.Iris.twp_bind_fillItem (.storeR e_place) e_val

private theorem twp_bind_storeL {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    (e_place : Expr) (v_val : PL.PLVal) (Φ : RtVal → IProp GF) :
    WP e_place @ st; E [{ v, WP (Expr.store (.val v) (.val (.val v_val))) @ st; E [{ Φ }] }] ⊢
      WP (Expr.store e_place (.val (.val v_val))) @ st; E [{ Φ }] :=
  PL.Iris.twp_bind_fillItem (.storeL v_val) e_place

private theorem twp_bind_load {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    (e_place : Expr) (sz : Nat) (Φ : RtVal → IProp GF) :
    WP e_place @ st; E [{ v, WP (Expr.load (.val v) sz) @ st; E [{ Φ }] }] ⊢
      WP (Expr.load e_place sz) @ st; E [{ Φ }] :=
  PL.Iris.twp_bind_fillItem (.load sz) e_place

theorem wp_pair2_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_pa b_pb retBlock : PL.BlockId}
    {a₁ a₂ : PL.Addr} {Φ : PL.Iris.RtVal → IProp GF}
    (hpa : calleeEnv "pa" = some b_pa) (hpb : calleeEnv "pb" = some b_pb)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate 2 .bot)) -∗
      PL.Iris.ownBlocks [(b_pa, [.ptr a₁]), (b_pb, [.ptr a₂])] -∗
      (▷ Φ (.val [.ptr a₁, .ptr a₂])) -∗
      WP (Expr.callWrap [b_pa, b_pb] retBlock 2
        (PL.Iris.toRuntimeStmt calleeEnv pair2NewPLDecl.body)) @ st; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks HΦ
  irevert Hblocks
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbpa_sz, Hbpa_sl, Hbpb_sz, Hbpb_sl, _⟩
  iapply (twp.wp_step iprop(Φ (.val [.ptr a₁, .ptr a₂])) rfl) $$ HΦ
  dsimp only [pair2NewPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand]
  rw [hpa, hpb, hret]
  dsimp only
  have hsplit : List.replicate 2 PL.Cell.bot = [.bot] ++ [.bot] := rfl
  irevert Hret_sl; rw [hsplit]
  rw [(PL.Iris.pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.bot] [.bot]).to_eq]
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro ⟨Hret0, Hret1⟩
  iapply twp_bind_callWrap
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply (PL.Iris.twp_load (addr := ⟨b_pa, 0⟩) (sz := 1) (vs := [.ptr a₁]) rfl (by nofun)) $$ Hbpa_sl
  iintro Hbpa_sl
  iapply twp_bind_storeL
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift, Nat.add_zero]
  iapply (PL.Iris.twp_store (addr := ⟨retBlock, 0⟩) (old_vs := [.bot]) (v := [.ptr a₁])
    (by nofun) rfl) $$ Hret0
  iintro Hret0
  dsimp only
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply (PL.Iris.twp_load (addr := ⟨b_pb, 0⟩) (sz := 1) (vs := [.ptr a₂]) rfl (by nofun)) $$ Hbpb_sl
  iintro Hbpb_sl
  iapply twp_bind_storeL
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply (PL.Iris.twp_store (addr := ⟨retBlock, 0 + (0 + 1)⟩) (old_vs := [.bot]) (v := [.ptr a₂])
    (by nofun) rfl) $$ Hret1
  iintro Hret1
  dsimp only
  have hret_join : (⟨retBlock, 0⟩ ↦slice [.ptr a₁]) ∗ (⟨retBlock, 0 + (0 + 1)⟩ ↦slice [.ptr a₂]) ⊢@{IProp GF}
      (⟨retBlock, 0⟩ ↦slice [.ptr a₁, .ptr a₂]) := by
    rw [show ([PL.Cell.ptr a₁, PL.Cell.ptr a₂] : PL.PLVal) = [.ptr a₁] ++ [.ptr a₂] from rfl,
      (PL.Iris.pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.ptr a₁] [.ptr a₂]).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hret_all := hret_join $$ [Hret0 Hret1]
  · iframe Hret0 Hret1
  iapply PL.Iris.twp_val
  rw [show ([b_pa, b_pb] : List PL.BlockId) =
      ([(b_pa, [.ptr a₁]), (b_pb, [.ptr a₂])] : List (PL.BlockId × PL.PLVal)).map Prod.fst from rfl,
    show (2 : Nat) = ([PL.Cell.ptr a₁, .ptr a₂] : PL.PLVal).length from rfl]
  iapply (PL.Iris.twp_callWrap_ret [(b_pa, [.ptr a₁]), (b_pb, [.ptr a₂])]
      (retBlock := retBlock) (v_ret := [.ptr a₁, .ptr a₂]) rfl rfl)
    $$ [Hbpa_sz Hbpa_sl Hbpb_sz Hbpb_sl] Hret_sz Hret_all
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbpa_sz Hbpa_sl Hbpb_sz Hbpb_sl
  · iintro HΦ; imodintro; iexact HΦ

theorem wp_pair2_write_split_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_p retBlock : PL.BlockId}
    {a₁ a₂ : PL.Addr} {x₁ x₂ : Int} {Φ : PL.Iris.RtVal → IProp GF}
    (hp : calleeEnv "p" = some b_p) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate 1 .bot)) -∗
      PL.Iris.ownBlocks [(b_p, [.ptr a₁, .ptr a₂])] -∗
      (a₁ ↦slice{.own 1} [.lit (.int x₁)]) -∗
      (a₂ ↦slice{.own 1} [.lit (.int x₂)]) -∗
      (▷ ((a₁ ↦slice{.own 1} [.lit (.int 100)]) -∗
          (a₂ ↦slice{.own 1} [.lit (.int 200)]) -∗
          Φ (.val [.lit .unit]))) -∗
      WP (Expr.callWrap [b_p] retBlock 1
        (PL.Iris.toRuntimeStmt calleeEnv pair2WriteSplitPLDecl.body)) @ st; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Ha1 Ha2 HΦ
  irevert Hblocks
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbp_sz, Hbp_sl, _⟩
  iapply (twp.wp_step iprop((a₁ ↦slice{.own 1} [.lit (.int 100)]) -∗
      (a₂ ↦slice{.own 1} [.lit (.int 200)]) -∗ Φ (.val [.lit .unit])) rfl) $$ HΦ
  dsimp only [pair2WriteSplitPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace,
    PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand]
  rw [hp, hret]
  dsimp only
  have hsplit_p : ([PL.Cell.ptr a₁, PL.Cell.ptr a₂] : PL.PLVal) = [.ptr a₁] ++ [.ptr a₂] := rfl
  irevert Hbp_sl; rw [hsplit_p]
  rw [(PL.Iris.pointsToSlice_append ⟨b_p, 0⟩ (.own 1) [.ptr a₁] [.ptr a₂]).to_eq]
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro ⟨Hp0, Hp1⟩
  irevert Hret_sl; rw [show List.replicate 1 PL.Cell.bot = [.bot] from rfl]
  iintro Hret_sl
  iapply twp_bind_callWrap
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeL
  iapply twp_bind_load
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift, Nat.add_zero]
  iapply (PL.Iris.twp_load (addr := ⟨b_p, 0⟩) (sz := 1) (vs := [.ptr a₁]) rfl (by nofun)) $$ Hp0
  iintro Hp0
  iapply (PL.Iris.twp_store (addr := a₁) (old_vs := [.lit (.int x₁)]) (v := [.lit (.int 100)])
    (by nofun) rfl) $$ Ha1
  iintro Ha1
  dsimp only
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeL
  iapply twp_bind_load
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply (PL.Iris.twp_load (addr := ⟨b_p, 0 + (0 + 1)⟩) (sz := 1) (vs := [.ptr a₂]) rfl (by nofun)) $$ Hp1
  iintro Hp1
  iapply (PL.Iris.twp_store (addr := a₂) (old_vs := [.lit (.int x₂)]) (v := [.lit (.int 200)])
    (by nofun) rfl) $$ Ha2
  iintro Ha2
  dsimp only
  iapply PL.Iris.twp_seq
  iapply (PL.Iris.twp_store (addr := ⟨retBlock, 0⟩) (old_vs := [.bot]) (v := [.lit .unit])
    (by nofun) rfl) $$ Hret_sl
  iintro Hret_sl
  dsimp only
  have hp_join : (⟨b_p, 0⟩ ↦slice [.ptr a₁]) ∗ (⟨b_p, 0 + (0 + 1)⟩ ↦slice [.ptr a₂]) ⊢@{IProp GF}
      (⟨b_p, 0⟩ ↦slice [.ptr a₁, .ptr a₂]) := by
    rw [hsplit_p,
      (PL.Iris.pointsToSlice_append ⟨b_p, 0⟩ (.own 1) [.ptr a₁] [.ptr a₂]).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hp_all := hp_join $$ [Hp0 Hp1]
  · iframe Hp0 Hp1
  iapply PL.Iris.twp_val
  rw [show ([b_p] : List PL.BlockId) =
      ([(b_p, [.ptr a₁, .ptr a₂])] : List (PL.BlockId × PL.PLVal)).map Prod.fst from rfl,
    show (1 : Nat) = ([PL.Cell.lit .unit] : PL.PLVal).length from rfl]
  iapply (PL.Iris.twp_callWrap_ret [(b_p, [.ptr a₁, .ptr a₂])]
      (retBlock := retBlock) (v_ret := [.lit .unit]) rfl rfl)
    $$ [Hbp_sz Hp_all] Hret_sz Hret_sl
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    irevert Hbp_sz
    rw [← hsplit_p]
    iintro Hbp_sz
    iframe Hbp_sz Hp_all
  · iintro HΦ; imodintro
    iapply HΦ $$ Ha1 Ha2

end Pair2PLWPs

end Pair2MutSemAndPL

section Pair2MutAdequacy

open LLBCSharp.IrisWP

def pair2NewExtern : ExternFunNested EmptyE :=
  { sig := pair2NewSig
    plDecl := pair2NewPLDecl
    fSem := pair2NewSem EmptyE }

def pair2WriteSplitExtern : ExternFunNested EmptyE :=
  { sig := pair2WriteSplitSig
    plDecl := pair2WriteSplitPLDecl
    fSem := pair2WriteSplitSem EmptyE }

def pair2ExternFuns : List (ExternFunNested EmptyE) :=
  [pair2NewExtern, pair2WriteSplitExtern]

theorem pair2ExternFuns_wf :
    ∀ ef ∈ pair2ExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [pair2ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl <;> exact ⟨⟨rfl, rfl, rfl, by decide⟩, by decide, by decide⟩

def pair2SafeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("id_pair2_unified",
        LLBCSharp.wrapFnToSem idPair2UnifiedDecl.toSymbolicFunDecl id_pair2_unified),
      ("main_pair2_split",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl) main_pair2_split) ]
    (fun _ => none)

def pair2LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := pair2ExternFuns
    safeFuns := pair2SafeProg
    safeFnEnv := pair2SafeFnEnv
    adtEnv := fun {_ _ _} => pair2MutAdtEnv
    adtEnv_wf := fun {_ _ _} => pair2MutAdtEnv_wf }

private theorem pair2LinkedProg_borrow_checks :
    ∀ fd ∈ pair2LinkedProg.safeFuns, ∃ f_sem, pair2LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested pair2LinkedProg.toSymbolicProg pair2LinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  have hsym : pair2LinkedProg.toSymbolicProg = pair2SymProg := rfl
  simp only [pair2LinkedProg, pair2SafeProg, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · refine ⟨LLBCSharp.wrapFnToSem idPair2UnifiedDecl.toSymbolicFunDecl id_pair2_unified, rfl, .inl ?_⟩
    rw [hsym]
    exact id_pair2_unified_borrow_checks.congr_fnEnv_called (fun fn hfn => by
      have hnil : idPair2UnifiedDecl.toSymbolicFunDecl.body.calledFuns = [] := by decide
      rw [hnil] at hfn; cases hfn)
  · refine ⟨LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl) main_pair2_split,
        rfl, .inl ?_⟩
    rw [hsym]
    exact main_pair2_split_borrow_checks.congr_fnEnv_called (fun fn hfn => by
      have hcf : ∀ g ∈ (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl).body.calledFuns,
          g = "pair2_new" ∨ g = "id_pair2_unified" ∨ g = "pair2_write_split" := by decide
      rcases hcf fn hfn with rfl | rfl | rfl <;> rfl)

private theorem pair2LinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS pair2LinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  exact safeFnBodySoundNestedProp_of_stage1b _
    pair2ExternFuns_wf
    (by decide)
    pair2LinkedProg_borrow_checks

private theorem tyMatchesLLBC_refMut_int_inv {r : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.refMut r .int) v hv) :
    ∃ (ℓ : LLBC.Loan) (n : Int), v = .borrowMut ℓ (.lit (.int n)) ∧ hv = .lit (.int n) := by
  cases htm with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» _ hp => cases hp with | int n => exact ⟨_, n, rfl, rfl⟩
  | mutProj hnb _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem eqUpToRegions_pair2Mut_inv {ρ₁ ρ₂ : RegionVar} {s : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s (pair2MutSpec ρ₁ ρ₂)) :
    ∃ r₁ r₂, s = pair2MutSpec r₁ r₂ := by
  cases s with
  | mk n args szm1 m f rs bms =>
    have hn : n = "Pair2Mut" := heq.name_eq
    have hm : m = .prod .int .int := heq.model_eq
    have hsz : szm1 + 1 = 2 := heq.sizeof_eq
    have hf : f = { isFreeze := Bool.false, isSend := Bool.false, isSync := Bool.false } := heq.flags_eq
    have hbms : bms = [some (.prod .int .int), some (.prod .int .int)] := heq.regionBackModels_eq
    have hlen : rs.length = 2 := heq.regionArgs_length_eq
    have hargs : args = .nil := by
      rw [LLBC.adtSpecEqUpToRegions_iff_eraseRegions_eq] at heq
      cases args <;> simp [LLBC.AdtSpec.eraseRegions, LLBC.TyList.eraseRegions] at heq
      rfl
    have hsz' : szm1 = 1 := by omega
    subst hn hm hf hbms hargs hsz'
    rcases rs with _ | ⟨r₁, _ | ⟨r₂, _ | _⟩⟩ <;> try (simp at hlen; done)
    exact ⟨r₁, r₂, rfl⟩

private theorem tyMatchesLLBC_adt_pair2Mut_inv {ρ₁ ρ₂ : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.adt (pair2MutSpec ρ₁ ρ₂)) v hv) :
    ∃ (r₁ r₂ : RegionVar) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (pair2MutSpec r₁ r₂) mv ownAux vs ∧
      hv = .adt "Pair2Mut" mv := by
  cases htm with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ _ =>
    obtain ⟨r₁, r₂, hsp⟩ := eqUpToRegions_pair2Mut_inv heq
    rw [hsp]
    exact ⟨r₁, r₂, _, _, _, rfl, rfl⟩

private theorem ownVal_borrowMut_elim' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ v) vs ⊢
      ∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝ ∗ (ℓ ↦mut[γt] v) := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨⟨%a, #Haddr, %hvs⟩, ⟨%a', #Haddr', Hcells⟩⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  iexists a; iframe Haddr; isplitl []; · ipureintro; exact hvs
  unfold LLBC.Iris.mutLoanTok
  iexists a; iframe Haddr' Hcells

private theorem mutLoanTok_int_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (n : Int) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ (ℓ ↦mut[γt] .lit (.int n)) -∗ (a ↦slice [.lit (.int n)]) := by
  iintro #Haddr Hmut
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  icases Hmut with ⟨%a', #Haddr', Hc⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  irevert Hc; dsimp only [PL.compileLit]; iintro Hc
  iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int n))).mpr $$ Hc

private theorem mutLoanTok_int_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (n : Int) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ (a ↦slice [.lit (.int n)]) -∗ (ℓ ↦mut[γt] .lit (.int n)) := by
  iintro #Haddr Hsl
  unfold LLBC.Iris.mutLoanTok LLBC.Iris.ownValCells
  icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int n))).mp $$ Hsl with Hc
  dsimp only [PL.compileLit]
  iexists a; iframe Haddr Hc

private theorem ownVal_pair2Mut_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : ∀ r₁ r₂,
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
        (pair2MutSpec r₁ r₂) = pair2MutSemAdtEntry r₁ r₂)
    (γt : LLBC.ThreadId) (ρ₁ ρ₂ : RegionVar) (a₁ a₂ : PL.Addr) (x₁ x₂ : Int) :
    ⊢@{IProp GF}
      (a₁ ↦slice{.own 1} [.lit (.int x₁)]) -∗
      (a₂ ↦slice{.own 1} [.lit (.int x₂)]) -∗
      LLBC.Iris.ownVal γt
        (.adt (pair2MutSpec ρ₁ ρ₂) (.prod (.int x₁) (.int x₂))
          (.prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                 (.prod (.nat a₂.blockId) (.nat a₂.offset)))
          [.ptr a₁, .ptr a₂])
        [.ptr a₁, .ptr a₂] := by
  iintro Ha1 Ha2
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
  rw [hadt ρ₁ ρ₂]
  dsimp only [pair2MutSemAdtEntry, pair2AdtOwn]
  isplitl []; · ipureintro; rfl
  iexists a₁, a₂, x₁, x₂
  isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  iframe Ha1 Ha2

private theorem ownVal_pair2Mut_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : ∀ r₁ r₂,
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
        (pair2MutSpec r₁ r₂) = pair2MutSemAdtEntry r₁ r₂)
    (γt : LLBC.ThreadId) (r₁ r₂ : RegionVar)
    (mv ownAux : LLBC.ModelVal) (vs vs_pl : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.adt (pair2MutSpec r₁ r₂) mv ownAux vs) vs_pl ⊢
      ∃ (a₁ a₂ : PL.Addr) (x₁ x₂ : Int),
        ⌜vs_pl = [.ptr a₁, .ptr a₂] ∧ vs = [.ptr a₁, .ptr a₂] ∧
          mv = .prod (.int x₁) (.int x₂) ∧
          ownAux = .prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
                         (.prod (.nat a₂.blockId) (.nat a₂.offset))⌝ ∗
        (a₁ ↦slice{.own 1} [.lit (.int x₁)]) ∗
        (a₂ ↦slice{.own 1} [.lit (.int x₂)]) := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  rw [hadt r₁ r₂]
  dsimp only [pair2MutSemAdtEntry, pair2AdtOwn]
  iintro ⟨⟨%hvs, _⟩, %_, %a₁, %a₂, %x₁, %x₂, ⟨%hmv, %haux, %hvs'⟩, Ha1, Ha2⟩
  subst hvs hvs'
  iexists a₁, a₂, x₁, x₂
  isplitl []; · ipureintro; exact ⟨rfl, rfl, hmv, haux⟩
  iframe Ha1 Ha2

theorem pair2NewExtern_sound {hlc : HasLC} {st : _root_.Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF EmptyE) :
    ExternFnBodySoundNested st MSpecs pair2LinkedProg pair2NewExtern := by
  intro γt E _ i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS pair2LinkedProg
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE := { mspecs := MSpecs γt }
  have hadt : ∀ r₁ r₂,
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
        (pair2MutSpec r₁ r₂) = pair2MutSemAdtEntry r₁ r₂ :=
    fun r₁ r₂ => evalAdtSpecSem_pair2Mut r₁ r₂
  dsimp only [pair2NewExtern] at hi_fn ⊢
  rw [show pair2NewExtern.toSymbolicStub = pair2NewSig.toSymbolicStub from rfl] at hi_fd
  unfold funSpecPreBodyNested
  iintro _Hprog _HfnSpecs ⟨%f_sem, %hmeta, Hargs, _Hshr, Hwp⟩
    %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_p, %hlen_l, %hcallerEnv⟩
    Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, htm_args, hshr_match⟩
  have hfind_sem : pair2LinkedProg.fnEnv "pair2_new" = some (pair2NewSem EmptyE) := rfl
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls2 : i.arg_pls.length = 2 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc2 : i.arg_llbcs.length = 2 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs2 : i.arg_hvs.length = 2 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_panic, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls2 hlen_llbc2 hlen_hvs2 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_a_pl, _ | ⟨vs_b_pl, _ | _⟩⟩ <;> try (simp at hlen_pls2; done)
  rcases arg_llbcs with _ | ⟨v_a_llbc, _ | ⟨v_b_llbc, _ | _⟩⟩ <;> try (simp at hlen_llbc2; done)
  rcases arg_hvs with _ | ⟨hv_a, _ | ⟨hv_b, _ | _⟩⟩ <;> try (simp at hlen_hvs2; done)
  rcases paramBlocks with _ | ⟨b_pa, _ | ⟨b_pb, _ | _⟩⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | _ <;> try (simp [pair2NewPLDecl] at hlen_l; done)
  have htm_a : TyMatchesLLBC (.refMut pR1 .int) v_a_llbc hv_a := by
    cases htm_args with | cons h _ => exact h
  have htm_b : TyMatchesLLBC (.refMut pR2 .int) v_b_llbc hv_b := by
    cases htm_args with | cons _ htl => cases htl with | cons h _ => exact h
  obtain ⟨ℓ_a, x₁, rfl, rfl⟩ := tyMatchesLLBC_refMut_int_inv htm_a
  obtain ⟨ℓ_b, x₂, rfl, rfl⟩ := tyMatchesLLBC_refMut_int_inv htm_b
  have hshr_nil : shrArgs = [] := ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs; dsimp only [List.zip, List.zipWith]; iintro Hargs
  icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨%_, Hown_a⟩, Hargs_rest⟩
  icases _root_.Iris.BI.BigSepL.bigSepL_singleton.mp $$ Hargs_rest with ⟨%_, Hown_b⟩
  icases (ownVal_borrowMut_elim' γt ℓ_a _ vs_a_pl) $$ Hown_a with ⟨%a₁, #Haddr_a, %hvs_a_pl, Hmut_a⟩
  icases (ownVal_borrowMut_elim' γt ℓ_b _ vs_b_pl) $$ Hown_b with ⟨%a₂, #Haddr_b, %hvs_b_pl, Hmut_b⟩
  subst hvs_a_pl hvs_b_pl
  icases (mutLoanTok_int_elim γt ℓ_a a₁ x₁) $$ Haddr_a Hmut_a with Ha₁
  icases (mutLoanTok_int_elim γt ℓ_b a₂ x₂) $$ Haddr_b Hmut_b with Ha₂
  have hpa : calleeEnv "pa" = some b_pa := by rw [hcallerEnv]; simp [pair2NewPLDecl, PL.lookupVarBlock]
  have hpb : calleeEnv "pb" = some b_pb := by rw [hcallerEnv]; simp [pair2NewPLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [pair2NewPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show pair2NewPLDecl.retSz = 2 from rfl]
  simp only [List.append_nil]
  iintro Hret_sz Hret_sl Hblocks
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_pair2_new_pl_body hpa hpb hret) $$ Hret_sz Hret_sl Hblocks
  iintro !>
  let b_1 : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [.pair .int .int] [.int] (fun (x', _) => .ret x')
  let b_2 : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [.pair .int .int] [.int] (fun (_, y') => .ret y')
  have hsem_eq : pair2NewSem EmptyE [.lit (.int x₁), .lit (.int x₂)] =
      ITree.ret (.adt "Pair2Mut" (.prod (.int x₁) (.int x₂)), [b_1, b_2]) := by
    let argTup : LLBCSharp.EraseTuple (pair2NewSig.toSymbolicStub.params.map Prod.snd) := (x₁, x₂)
    dsimp only [pair2NewSem]
    rw [show ([.lit (.int x₁), .lit (.int x₂)] : List DataVal) =
        LLBCSharp.toDataTuple (pair2NewSig.toSymbolicStub.params.map Prod.snd) argTup from rfl,
      LLBCSharp.wrapFnToSem_toDataTuple]
    dsimp only [pair2NewCore, argTup]
    erw [LeanDev.ITree.bind_ret]
    rfl
  irevert Hwp; dsimp only [wpMWith]; erw [hsem_eq, wpWith_ret]; iintro HΨ
  imodintro
  unfold funSpecPostNested
  have hflat : pair2NewSig.toSymbolicStub.isStage1aFlatSig = Bool.true := by decide
  have hhas_mut : pair2NewSig.toSymbolicStub.hasMutSignature = Bool.true := rfl
  have hhas_proj : pair2NewSig.toSymbolicStub.hasProjSig = Bool.true := rfl
  dsimp only; rw [hflat, hhas_mut, hhas_proj]
  simp only [↓reduceIte]
  let ownAux : LLBC.ModelVal :=
    .prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
          (.prod (.nat a₂.blockId) (.nat a₂.offset))
  let v_ret_llbc : LLBC.Val :=
    .adt (pair2MutSpec pR1 pR2) (.prod (.int x₁) (.int x₂)) ownAux [.ptr a₁, .ptr a₂]
  let hv_ret : DataVal := .adt "Pair2Mut" (.prod (.int x₁) (.int x₂))
  iexists v_ret_llbc, hv_ret, [b_1, b_2], []
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · exact .adt rfl (LLBC.AdtSpec.EqUpToRegions.refl _) (.prod (.int x₁) (.int x₂)) rfl
    · simp [llbcShrLeaves, pair2NewSig]
  isplitl [Ha₁ Ha₂]
  · iapply (ownVal_pair2Mut_intro hadt γt pR1 pR2 a₁ a₂ x₁ x₂) $$ Ha₁ Ha₂
  isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show pair2NewSig.toSymbolicStub.regions = [pR1, pR2] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_right]
    iapply _root_.Iris.BI.BigSepL.bigSepL_cons.mpr
    isplitl []
    · dsimp only [ConcreteAbsInterpProjG]
      isplit
      · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, Hproj, _Hshr, _Hproj_shr⟩
        have hloans1 : llbcLoansAt pR1 pair2NewSig.toSymbolicStub.retTy v_ret_llbc = [] := rfl
        have hproj1 : llbcMutProjSlotsAt pR1 pair2NewSig.toSymbolicStub.retTy v_ret_llbc =
            [(.adt (pair2MutSpec pR1 pR2), v_ret_llbc)] := rfl
        rcases loanHVs with _ | ⟨hv_gb, _ | _⟩ <;> try (rw [hloans1, hproj1] at hlen_in; simp at hlen_in; done)
        irevert Hproj
        rw [hloans1, hproj1]
        dsimp only [List.length_nil, List.drop, concreteProjMut, v_ret_llbc]
        rw [show ProjResMut γt [pR1] (.adt (pair2MutSpec pR1 pR2))
            (.adt (pair2MutSpec pR1 pR2) (.prod (.int x₁) (.int x₂)) ownAux [.ptr a₁, .ptr a₂])
            hv_gb =
            iprop(⌜LLBC.AdtSpec.EqUpToRegions (pair2MutSpec pR1 pR2) (pair2MutSpec pR1 pR2)⌝ ∗
              adtMutProjList γt [pR1] (pair2MutSpec pR1 pR2)
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                  (pair2MutSpec pR1 pR2))
                (LLBC.Iris.SemAdtEntry.projKeyOf
                  (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    (pair2MutSpec pR1 pR2))
                  (.prod (.int x₁) (.int x₂)) ownAux)
                hv_gb) from rfl]
        rw [hadt pR1 pR2]
        dsimp only [pair2MutSemAdtEntry, adtMutProjList]
        rw [show adtMutBackIdxs [pR1] (pair2MutSpec pR1 pR2) = [0] from by decide,
          show peelAdtGB [0] hv_gb = some [(0, hv_gb)] from rfl]
        iintro ⟨⟨%_, Hproj⟩, _⟩
        icases _root_.Iris.BI.BigSepL.bigSepL_singleton.mp $$ Hproj with Hproj
        irevert Hproj
        dsimp only [pair2AdtProj, ownAux]
        iintro ⟨%a₁', %a₂', %y₁, %y₂, ⟨%hkey, %hgb⟩, Ha₁'⟩
        injection hkey with hp1 _hp2
        injection hp1 with hb1 ho1; injection hb1 with hb1; injection ho1 with ho1
        have ha₁_eq : a₁' = a₁ := by cases a₁'; cases a₁; simp only at hb1 ho1; subst hb1 ho1; rfl
        rcases ha₁_eq.symm with rfl
        subst hgb
        irevert Ha₁'; simp only [beq_self_eq_true, ↓reduceIte]; iintro Ha₁'
        have hb_ret : b_1 [.pair (.lit (.int y₁)) (.lit (.int y₂))] = ITree.ret [.lit (.int y₁)] := by
          dsimp only [b_1]
          rw [show ([.pair (.lit (.int y₁)) (.lit (.int y₂))] : List DataVal) =
              LLBCSharp.toDataTupleD [.pair .int .int] (y₁, y₂) from rfl,
            LLBCSharp.wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWith]; erw [hb_ret, wpWith_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor1 : llbcBorrowsOutListAt pR1 pair2NewSig.toSymbolicStub.params
            [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))] =
            [(ℓ_a, .int)] := rfl
        have hshr1 : shrTokAt pR1 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
        rw [hbor1, hshr1]
        iexists [.lit (.int y₁)]
        isplitl []; · dsimp only [List.length_cons, List.length_nil]; ipureintro; rfl
        iframe HΨ_b'
        isplitl [Ha₁']
        · dsimp only [List.take, List.length_cons, List.length_nil, concreteAbsMutOutputs]
          isplitl [Ha₁']
          · iexists (.lit (.int y₁))
            isplitl [Ha₁']
            · iapply (mutLoanTok_int_intro γt ℓ_a a₁ y₁) $$ Haddr_a Ha₁'
            · ipureintro; constructor
          · ipureintro; trivial
        isplitl []
        · have hpm1 : ((pair2NewSig.toSymbolicStub.params.zip
              [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))]).flatMap fun q =>
              llbcMutProjSlotsAt pR1 q.1.2 q.2) = [] := rfl
          rw [hpm1, show List.drop [(ℓ_a, LLBCSharp.Ty.int)].length [DataVal.lit (Lit.int y₁)] = [] from rfl]
          dsimp only [concreteProjMut]; ipureintro; trivial
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        · have hps1 : ((pair2NewSig.toSymbolicStub.params.zip
              [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))]).flatMap fun q =>
              adtShrSlotsAt pR1 q.1.2 q.2) = [] := rfl
          rw [hps1]; dsimp only [concreteProjShr]; ipureintro; trivial
    · iapply _root_.Iris.BI.BigSepL.bigSepL_singleton.mpr
      dsimp only [ConcreteAbsInterpProjG]
      isplit
      · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, Hproj, _Hshr, _Hproj_shr⟩
        have hloans2 : llbcLoansAt pR2 pair2NewSig.toSymbolicStub.retTy v_ret_llbc = [] := rfl
        have hproj2 : llbcMutProjSlotsAt pR2 pair2NewSig.toSymbolicStub.retTy v_ret_llbc =
            [(.adt (pair2MutSpec pR1 pR2), v_ret_llbc)] := rfl
        rcases loanHVs with _ | ⟨hv_gb, _ | _⟩ <;> try (rw [hloans2, hproj2] at hlen_in; simp at hlen_in; done)
        irevert Hproj
        rw [hloans2, hproj2]
        dsimp only [List.length_nil, List.drop, concreteProjMut, v_ret_llbc]
        rw [show ProjResMut γt [pR2] (.adt (pair2MutSpec pR1 pR2))
            (.adt (pair2MutSpec pR1 pR2) (.prod (.int x₁) (.int x₂)) ownAux [.ptr a₁, .ptr a₂])
            hv_gb =
            iprop(⌜LLBC.AdtSpec.EqUpToRegions (pair2MutSpec pR1 pR2) (pair2MutSpec pR1 pR2)⌝ ∗
              adtMutProjList γt [pR2] (pair2MutSpec pR1 pR2)
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                  (pair2MutSpec pR1 pR2))
                (LLBC.Iris.SemAdtEntry.projKeyOf
                  (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    (pair2MutSpec pR1 pR2))
                  (.prod (.int x₁) (.int x₂)) ownAux)
                hv_gb) from rfl]
        rw [hadt pR1 pR2]
        dsimp only [pair2MutSemAdtEntry, adtMutProjList]
        rw [show adtMutBackIdxs [pR2] (pair2MutSpec pR1 pR2) = [1] from by decide,
          show peelAdtGB [1] hv_gb = some [(1, hv_gb)] from rfl]
        iintro ⟨⟨%_, Hproj⟩, _⟩
        icases _root_.Iris.BI.BigSepL.bigSepL_singleton.mp $$ Hproj with Hproj
        irevert Hproj
        dsimp only [pair2AdtProj, ownAux]
        iintro ⟨%a₁', %a₂', %y₁, %y₂, ⟨%hkey, %hgb⟩, Ha₂'⟩
        injection hkey with _hp1 hp2
        injection hp2 with hb2 ho2; injection hb2 with hb2; injection ho2 with ho2
        have ha₂_eq : a₂' = a₂ := by cases a₂'; cases a₂; simp only at hb2 ho2; subst hb2 ho2; rfl
        rcases ha₂_eq.symm with rfl
        subst hgb
        irevert Ha₂'; rw [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]; iintro Ha₂'
        have hb_ret : b_2 [.pair (.lit (.int y₁)) (.lit (.int y₂))] = ITree.ret [.lit (.int y₂)] := by
          dsimp only [b_2]
          rw [show ([.pair (.lit (.int y₁)) (.lit (.int y₂))] : List DataVal) =
              LLBCSharp.toDataTupleD [.pair .int .int] (y₁, y₂) from rfl,
            LLBCSharp.wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWith]; erw [hb_ret, wpWith_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor2 : llbcBorrowsOutListAt pR2 pair2NewSig.toSymbolicStub.params
            [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))] =
            [(ℓ_b, .int)] := rfl
        have hshr2 : shrTokAt pR2 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
        rw [hbor2, hshr2]
        iexists [.lit (.int y₂)]
        isplitl []; · dsimp only [List.length_cons, List.length_nil]; ipureintro; rfl
        iframe HΨ_b'
        isplitl [Ha₂']
        · dsimp only [List.take, List.length_cons, List.length_nil, concreteAbsMutOutputs]
          isplitl [Ha₂']
          · iexists (.lit (.int y₂))
            isplitl [Ha₂']
            · iapply (mutLoanTok_int_intro γt ℓ_b a₂ y₂) $$ Haddr_b Ha₂'
            · ipureintro; constructor
          · ipureintro; trivial
        isplitl []
        · have hpm2 : ((pair2NewSig.toSymbolicStub.params.zip
              [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))]).flatMap fun q =>
              llbcMutProjSlotsAt pR2 q.1.2 q.2) = [] := rfl
          rw [hpm2, show List.drop [(ℓ_b, LLBCSharp.Ty.int)].length [DataVal.lit (Lit.int y₂)] = [] from rfl]
          dsimp only [concreteProjMut]; ipureintro; trivial
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        · have hps2 : ((pair2NewSig.toSymbolicStub.params.zip
              [.borrowMut ℓ_a (.lit (.int x₁)), .borrowMut ℓ_b (.lit (.int x₂))]).flatMap fun q =>
              adtShrSlotsAt pR2 q.1.2 q.2) = [] := rfl
          rw [hps2]; dsimp only [concreteProjShr]; ipureintro; trivial

theorem pair2WriteSplitExtern_sound {hlc : HasLC} {st : _root_.Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF EmptyE) :
    ExternFnBodySoundNested st MSpecs pair2LinkedProg pair2WriteSplitExtern := by
  intro γt E _ i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS pair2LinkedProg
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE := { mspecs := MSpecs γt }
  have hadt : ∀ r₁ r₂,
      LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
        (pair2MutSpec r₁ r₂) = pair2MutSemAdtEntry r₁ r₂ :=
    fun r₁ r₂ => evalAdtSpecSem_pair2Mut r₁ r₂
  dsimp only [pair2WriteSplitExtern] at hi_fn ⊢
  rw [show pair2WriteSplitExtern.toSymbolicStub = pair2WriteSplitSig.toSymbolicStub from rfl] at hi_fd
  unfold funSpecPreBodyNested
  iintro _Hprog _HfnSpecs ⟨%f_sem, %hmeta, Hargs, _Hshr, Hwp⟩
    %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_p, %hlen_l, %hcallerEnv⟩
    Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _, htm_args, hshr_match⟩
  have hfind_sem : pair2LinkedProg.fnEnv "pair2_write_split" = some (pair2WriteSplitSem EmptyE) := rfl
  rw [hi_fn, hfind_sem] at hfn_eq; cases hfn_eq
  have hlen_pls1 : i.arg_pls.length = 1 := by have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc1 : i.arg_llbcs.length = 1 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs1 : i.arg_hvs.length = 1 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_panic, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls1 hlen_llbc1 hlen_hvs1 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_p_pl, _ | _⟩ <;> try (simp at hlen_pls1; done)
  rcases arg_llbcs with _ | ⟨v_p_llbc, _ | _⟩ <;> try (simp at hlen_llbc1; done)
  rcases arg_hvs with _ | ⟨hv_p, _ | _⟩ <;> try (simp at hlen_hvs1; done)
  rcases paramBlocks with _ | ⟨b_p, _ | _⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | _ <;> try (simp [pair2WriteSplitPLDecl] at hlen_l; done)
  have htm_p : TyMatchesLLBC (.adt (pair2MutSpec pR1 pR2)) v_p_llbc hv_p := by
    cases htm_args with | cons h _ => exact h
  obtain ⟨r₁, r₂, mv, ownAux, vs_p, rfl, rfl⟩ := tyMatchesLLBC_adt_pair2Mut_inv htm_p
  have hshr_nil : shrArgs = [] := ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs; dsimp only [List.zip, List.zipWith]; iintro Hargs
  icases _root_.Iris.BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨%_, Hown_p⟩
  icases (ownVal_pair2Mut_elim hadt γt r₁ r₂ mv ownAux vs_p vs_p_pl) $$ Hown_p with
    ⟨%a₁, %a₂, %x₁, %x₂, ⟨%hvs_p_pl, %hvs_p, %hmv, %haux⟩, Ha₁, Ha₂⟩
  subst hvs_p_pl hvs_p hmv haux
  have hp : calleeEnv "p" = some b_p := by rw [hcallerEnv]; simp [pair2WriteSplitPLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by rw [hcallerEnv]; simp [pair2WriteSplitPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show pair2WriteSplitPLDecl.retSz = 1 from rfl]
  simp only [List.append_nil]
  iintro Hret_sz Hret_sl Hblocks
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_pair2_write_split_pl_body hp hret) $$ Hret_sz Hret_sl Hblocks Ha₁ Ha₂
  iintro !> Ha₁' Ha₂'
  let b_1 : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [] [.pair .int .int] (fun () => .ret ((100 : Int), (0 : Int)))
  let b_2 : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [] [.pair .int .int] (fun () => .ret ((0 : Int), (200 : Int)))
  have hsem_eq : pair2WriteSplitSem EmptyE [.adt "Pair2Mut" (.prod (.int x₁) (.int x₂))] =
      ITree.ret (.lit .unit, [b_1, b_2]) := by
    let argTup : LLBCSharp.EraseTuple (pair2WriteSplitSig.toSymbolicStub.params.map Prod.snd) := (x₁, x₂)
    dsimp only [pair2WriteSplitSem]
    rw [show ([.adt "Pair2Mut" (.prod (.int x₁) (.int x₂))] : List DataVal) =
        LLBCSharp.toDataTuple (pair2WriteSplitSig.toSymbolicStub.params.map Prod.snd) argTup from rfl,
      LLBCSharp.wrapFnToSem_toDataTuple]
    dsimp only [pair2WriteSplitCore, argTup]
    erw [LeanDev.ITree.bind_ret]
    rfl
  irevert Hwp; dsimp only [wpMWith]; erw [hsem_eq, wpWith_ret]; iintro HΨ
  imodintro
  unfold funSpecPostNested
  have hflat : pair2WriteSplitSig.toSymbolicStub.isStage1aFlatSig = Bool.true := by decide
  have hhas_mut : pair2WriteSplitSig.toSymbolicStub.hasMutSignature = Bool.true := rfl
  have hhas_proj : pair2WriteSplitSig.toSymbolicStub.hasProjSig = Bool.true := rfl
  dsimp only; rw [hflat, hhas_mut, hhas_proj]
  simp only [↓reduceIte]
  iexists .lit .unit, .lit .unit, [b_1, b_2], []
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, ?_⟩
    simp [llbcShrLeaves, pair2WriteSplitSig]
  isplitl []
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; rfl
    · ipureintro; trivial
  isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]; · iexact HΨ
  · rw [show pair2WriteSplitSig.toSymbolicStub.regions = [pR1, pR2] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_right]
    let ownAux' : LLBC.ModelVal :=
      .prod (.prod (.nat a₁.blockId) (.nat a₁.offset))
            (.prod (.nat a₂.blockId) (.nat a₂.offset))
    let v_p' : LLBC.Val :=
      .adt (pair2MutSpec r₁ r₂) (.prod (.int x₁) (.int x₂)) ownAux' [.ptr a₁, .ptr a₂]
    iapply _root_.Iris.BI.BigSepL.bigSepL_cons.mpr
    isplitl [Ha₁']
    · dsimp only [ConcreteAbsInterpProjG]
      isplit
      · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, _Hproj, _Hshr, _Hproj_shr⟩
        have hloans1 : llbcLoansAt pR1 pair2WriteSplitSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
        have hproj1 : llbcMutProjSlotsAt pR1 pair2WriteSplitSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
        rcases loanHVs with _ | _ <;> try (rw [hloans1, hproj1] at hlen_in; simp at hlen_in; done)
        have hb_ret : b_1 [] = ITree.ret [.pair (.lit (.int 100)) (.lit (.int 0))] := by
          dsimp only [b_1]
          rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
            LLBCSharp.wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWith]; erw [hb_ret, wpWith_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor1 : llbcBorrowsOutListAt pR1 pair2WriteSplitSig.toSymbolicStub.params [v_p'] = [] := rfl
        have hprojOut1 : ((pair2WriteSplitSig.toSymbolicStub.params.zip [v_p']).flatMap fun q =>
            llbcMutProjSlotsAt pR1 q.1.2 q.2) =
            [(.adt (pair2MutSpec pR1 pR2), v_p')] := rfl
        have hshr1 : shrTokAt pR1 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
        rw [hbor1, hprojOut1, hshr1]
        iexists [.pair (.lit (.int 100)) (.lit (.int 0))]
        isplitl []; · dsimp only [List.length_cons, List.length_nil]; ipureintro; rfl
        iframe HΨ_b'
        isplitl []; · dsimp only [List.length_nil, List.take_zero, concreteAbsMutOutputs]; ipureintro; trivial
        isplitl [Ha₁']
        · dsimp only [List.length_nil]; rw [List.drop_zero]; dsimp only [concreteProjMut, v_p']
          rw [show ProjResMut γt [pR1] (.adt (pair2MutSpec pR1 pR2))
              (.adt (pair2MutSpec r₁ r₂) (.prod (.int x₁) (.int x₂)) ownAux' [.ptr a₁, .ptr a₂])
              (.pair (.lit (.int 100)) (.lit (.int 0))) =
              iprop(⌜LLBC.AdtSpec.EqUpToRegions (pair2MutSpec r₁ r₂) (pair2MutSpec pR1 pR2)⌝ ∗
                adtMutProjList γt [pR1] (pair2MutSpec pR1 pR2)
                  (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    (pair2MutSpec r₁ r₂))
                  (LLBC.Iris.SemAdtEntry.projKeyOf
                    (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                      (pair2MutSpec r₁ r₂))
                    (.prod (.int x₁) (.int x₂)) ownAux')
                  (.pair (.lit (.int 100)) (.lit (.int 0)))) from rfl]
          rw [hadt r₁ r₂]
          dsimp only [pair2MutSemAdtEntry, adtMutProjList]
          rw [show adtMutBackIdxs [pR1] (pair2MutSpec pR1 pR2) = [0] from by decide,
            show peelAdtGB [0] (.pair (.lit (.int 100)) (.lit (.int 0))) =
              some [(0, .pair (.lit (.int 100)) (.lit (.int 0)))] from rfl]
          isplitl [Ha₁']
          · isplitl []
            · ipureintro; exact LLBC.AdtSpec.EqUpToRegions.mk rfl .nil
            · iapply _root_.Iris.BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [pair2AdtProj, ownAux']
              iexists a₁, a₂, 100, 0
              isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
              simp only [beq_self_eq_true, ↓reduceIte]
              iexact Ha₁'
          · ipureintro; trivial
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        · have hshrOut1 : ((pair2WriteSplitSig.toSymbolicStub.params.zip [v_p']).flatMap fun q =>
              adtShrSlotsAt pR1 q.1.2 q.2) = [(.adt (pair2MutSpec pR1 pR2), v_p')] := rfl
          rw [hshrOut1]; dsimp only [concreteProjShr]
          rw [ProjResShr_adt,
            show (adtShrBackIdxs [pR1] (pair2MutSpec pR1 pR2)).isEmpty = true from by decide]
          simp only [↓reduceIte]
          iapply _root_.Iris.BI.emp_sep.mpr
          ipureintro; trivial
    · iapply _root_.Iris.BI.BigSepL.bigSepL_singleton.mpr
      dsimp only [ConcreteAbsInterpProjG]
      isplit
      · iintro %hbad _; exfalso; exact Bool.false_ne_true hbad
      · iintro %loanHVs %Φ_p %Ψ %hlen_in Hwp_b ⟨_Hloans, _Hproj, _Hshr, _Hproj_shr⟩
        have hloans2 : llbcLoansAt pR2 pair2WriteSplitSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
        have hproj2 : llbcMutProjSlotsAt pR2 pair2WriteSplitSig.toSymbolicStub.retTy (.lit .unit) = [] := rfl
        rcases loanHVs with _ | _ <;> try (rw [hloans2, hproj2] at hlen_in; simp at hlen_in; done)
        have hb_ret : b_2 [] = ITree.ret [.pair (.lit (.int 0)) (.lit (.int 200))] := by
          dsimp only [b_2]
          rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
            LLBCSharp.wrapBackClosure_toDataTupleD]
          erw [LeanDev.ITree.bind_ret]; rfl
        irevert Hwp_b; dsimp only [wpMWith]; erw [hb_ret, wpWith_ret]; iintro HΨ_b
        imod HΨ_b with HΨ_b'; imodintro
        have hbor2 : llbcBorrowsOutListAt pR2 pair2WriteSplitSig.toSymbolicStub.params [v_p'] = [] := rfl
        have hprojOut2 : ((pair2WriteSplitSig.toSymbolicStub.params.zip [v_p']).flatMap fun q =>
            llbcMutProjSlotsAt pR2 q.1.2 q.2) =
            [(.adt (pair2MutSpec pR1 pR2), v_p')] := rfl
        have hshr2 : shrTokAt pR2 ([] : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) = [] := rfl
        rw [hbor2, hprojOut2, hshr2]
        iexists [.pair (.lit (.int 0)) (.lit (.int 200))]
        isplitl []; · dsimp only [List.length_cons, List.length_nil]; ipureintro; rfl
        iframe HΨ_b'
        isplitl []; · dsimp only [List.length_nil, List.take_zero, concreteAbsMutOutputs]; ipureintro; trivial
        isplitl [Ha₂']
        · dsimp only [List.length_nil]; rw [List.drop_zero]; dsimp only [concreteProjMut, v_p']
          rw [show ProjResMut γt [pR2] (.adt (pair2MutSpec pR1 pR2))
              (.adt (pair2MutSpec r₁ r₂) (.prod (.int x₁) (.int x₂)) ownAux' [.ptr a₁, .ptr a₂])
              (.pair (.lit (.int 0)) (.lit (.int 200))) =
              iprop(⌜LLBC.AdtSpec.EqUpToRegions (pair2MutSpec r₁ r₂) (pair2MutSpec pR1 pR2)⌝ ∗
                adtMutProjList γt [pR2] (pair2MutSpec pR1 pR2)
                  (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    (pair2MutSpec r₁ r₂))
                  (LLBC.Iris.SemAdtEntry.projKeyOf
                    (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                      (pair2MutSpec r₁ r₂))
                    (.prod (.int x₁) (.int x₂)) ownAux')
                  (.pair (.lit (.int 0)) (.lit (.int 200)))) from rfl]
          rw [hadt r₁ r₂]
          dsimp only [pair2MutSemAdtEntry, adtMutProjList]
          rw [show adtMutBackIdxs [pR2] (pair2MutSpec pR1 pR2) = [1] from by decide,
            show peelAdtGB [1] (.pair (.lit (.int 0)) (.lit (.int 200))) =
              some [(1, .pair (.lit (.int 0)) (.lit (.int 200)))] from rfl]
          isplitl [Ha₂']
          · isplitl []
            · ipureintro; exact LLBC.AdtSpec.EqUpToRegions.mk rfl .nil
            · iapply _root_.Iris.BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [pair2AdtProj, ownAux']
              iexists a₁, a₂, 0, 200
              isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
              rw [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl]
              simp only [Bool.false_eq_true, ↓reduceIte]
              iexact Ha₂'
          · ipureintro; trivial
        isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
        · have hshrOut2 : ((pair2WriteSplitSig.toSymbolicStub.params.zip [v_p']).flatMap fun q =>
              adtShrSlotsAt pR2 q.1.2 q.2) = [(.adt (pair2MutSpec pR1 pR2), v_p')] := rfl
          rw [hshrOut2]; dsimp only [concreteProjShr]
          rw [ProjResShr_adt,
            show (adtShrBackIdxs [pR2] (pair2MutSpec pR1 pR2)).isEmpty = true from by decide]
          simp only [↓reduceIte]
          iapply _root_.Iris.BI.emp_sep.mpr
          ipureintro; trivial

private theorem mainPair2Split_sem_eq :
    pair2SafeFnEnv "main_pair2_split" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl) main_pair2_split) := rfl

private theorem mainPair2Split_wrap_eq :
    LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPair2SplitDecl) main_pair2_split [] =
      ITree.bind (main_pair2_split ()) (fun m => .ret (.lit (.int m), [])) := by
  dsimp only [LLBCSharp.wrapFnToSem, mainPair2SplitDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.ofDataTuple, LLBCSharp.wrapReturnData, LLBCSharp.FunDecl.hasMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toDataVal]
  congr 1

/-- End-to-end Stage 1b `PL.Iris` `.NotStuck` adequacy for `main_pair2_split` (`300`), linking
    safe LLBC code against the `PL`-verified `Pair2Mut` external ADT & functions. -/
theorem main_pair2_split_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair2_split" [])
      (initPLProgRtState pair2LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) :=
  pl_adequate_int_of_linkedProgNested_pure_itree_wp
    (by decide)
    pair2ExternFuns_wf
    pair2LinkedProg_borrow_checks
    pair2LinkedProg_safeFnBodySound
    (fun ef hef => by
      simp only [pair2LinkedProg, pair2ExternFuns, List.mem_cons, List.not_mem_nil,
        _root_.or_false] at hef
      rcases hef with rfl | rfl
      · exact pair2NewExtern_sound _
      · exact pair2WriteSplitExtern_sound _)
    300 (sig := mainPair2SplitDecl.sig) (by decide) rfl rfl main_pair2_split
    mainPair2Split_sem_eq mainPair2Split_wrap_eq
    (fun [_] => wp_main_pair2_split) rfl

end Pair2MutAdequacy

end Pair2Mut

end LeanDev.LLBC.SplitProj
