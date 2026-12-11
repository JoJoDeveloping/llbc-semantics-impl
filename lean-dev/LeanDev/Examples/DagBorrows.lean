import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.ITree
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.ITree.Iris.Tactics
import LeanDev.LLBCSharp.SpecE
import LeanDev.LLBCSharp.Extern
import LeanDev.LinkedProgNested
import LeanDev.AdequacyNested

/-!
# Stage 2b Region-DAG & Depth-≥-3 Nested Mutable Borrows (`DagBorrows`)

Part 1 (`#9b` compiler/synthesizer smoke test + `ITree` `wpPure` functional correctness):
1. Sibling `outlives`: `choose_outlives<'a, 'b>(b, x : &'a mut Int, y : &'b mut Int) -> &'b mut Int where 'a : 'b`
   + `main_choose_outlives_true` & `main_choose_outlives_false`.
2. Multi-outer: `f_mut2<'a, 'b, 'c>(x : &'a mut &'c mut Int, y : &'b mut &'c mut Int) -> ()`
   + `main_f_mut2`.
3. Multi-inner (`splitPendingMutBorrowMulti`): `id_pair_mut<'b, 'c, 'd>(p : &'b mut (&'c mut Int, &'d mut Int))`
   + `main_rebor_multi_inner`.
4. Depth-3 nested mutable borrows (callee-side certification): `set_mut3<'c, 'b, 'a>`,
   `id_mut3<'c, 'b, 'a>` (verified via `idMut3OnlyProg_fnSpecs_sound`; concrete local-root
   callers remain an open post-`#9b` limitation documented in `Examples/LIMITATIONS.md`).
-/

namespace LeanDev.LLBC.DagBorrows

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Sibling Outlives (`choose_outlives`) -/

section ChooseOutlives

def r0 : RegionVar := 0
def r1 : RegionVar := 1

def B_CO   : TypedVar := Var.of "b" .bool
def X_CO   : TypedVar := Var.of "x" (.refMut r0 .int)
def Y_CO   : TypedVar := Var.of "y" (.refMut r1 .int)
def RET_CO : TypedVar := Var.of "ret" (.refMut r1 .int)

def chooseOutlivesDecl : LLBC.FunDecl :=
  { name := "choose_outlives"
    regions := [r0, r1]
    params := [B_CO.decl, X_CO.decl, Y_CO.decl]
    locals := []
    retVar := RET_CO
    retTy := .refMut r1 .int
    outlives := [(r0, r1)]
    body := seq [
      ifthen B_CO.copied
        (RET_CO.assign_to (X_CO.deref.borrowed Mut))
        (RET_CO.assign_to Y_CO.moved),
      ret
    ] }

def A_MCO   : TypedVar := Var.of "a" .int
def B_MCO   : TypedVar := Var.of "b" .int
def RA_MCO  : TypedVar := Var.of "ra" (.refMut r0 .int)
def RB_MCO  : TypedVar := Var.of "rb" (.refMut r1 .int)
def R_MCO   : TypedVar := Var.of "r" (.refMut r1 .int)
def RET_MCO : TypedVar := Var.of "ret" .int

def mainChooseOutlivesTrueDecl : LLBC.FunDecl :=
  { name := "main_choose_outlives_true"
    regions := [r0, r1]
    params := []
    locals := [A_MCO.decl, B_MCO.decl, RA_MCO.decl, RB_MCO.decl, R_MCO.decl]
    retVar := RET_MCO
    retTy := .int
    body := seq [
      A_MCO.assign_to (i 10),
      B_MCO.assign_to (i 20),
      RA_MCO.assign_to (A_MCO.borrowed Mut),
      RB_MCO.assign_to (B_MCO.borrowed Mut),
      call R_MCO "choose_outlives" [b true, RA_MCO.moved, RB_MCO.moved],
      R_MCO.deref.assign_to (i 99),
      RET_MCO.assign_to (A_MCO.copied.add B_MCO.copied),
      ret
    ] }

def mainChooseOutlivesFalseDecl : LLBC.FunDecl :=
  { name := "main_choose_outlives_false"
    regions := [r0, r1]
    params := []
    locals := [A_MCO.decl, B_MCO.decl, RA_MCO.decl, RB_MCO.decl, R_MCO.decl]
    retVar := RET_MCO
    retTy := .int
    body := seq [
      A_MCO.assign_to (i 10),
      B_MCO.assign_to (i 20),
      RA_MCO.assign_to (A_MCO.borrowed Mut),
      RB_MCO.assign_to (B_MCO.borrowed Mut),
      call R_MCO "choose_outlives" [b false, RA_MCO.moved, RB_MCO.moved],
      R_MCO.deref.assign_to (i 99),
      RET_MCO.assign_to (A_MCO.copied.add B_MCO.copied),
      ret
    ] }

def chooseOutlivesProg : LLBC.Prog :=
  [ chooseOutlivesDecl,
    mainChooseOutlivesTrueDecl,
    mainChooseOutlivesFalseDecl ]

#compile_llbc_prog chooseOutlivesProg

section ChooseOutlivesWP

theorem wp_choose_outlives {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (b : Bool) (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (choose_outlives (b, x, y))
      (fun res => iprop(
        ⌜res.1 = (if b then x else y)⌝ ∗
        □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (if b then (y, z) else (z, x))⌝))))) := by
  dsimp only [choose_outlives]
  cases b
  · change ⊢ wpPure ⊤ (ITree.ret (y, fun z => ITree.ret z, fun z => ITree.ret (z, x))) _
    erw [wpPure_ret]
    imodintro
    isplitr; · ipureintro; rfl
    isplitr <;> (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  · change ⊢ wpPure ⊤ (ITree.ret (x, fun z => ITree.ret z, fun z => ITree.ret (y, z))) _
    erw [wpPure_ret]
    imodintro
    isplitr; · ipureintro; rfl
    isplitr <;> (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)

theorem wp_main_choose_outlives_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_choose_outlives_true ()) (fun r => iprop(⌜r = 119⌝)) := by
  dsimp only [main_choose_outlives_true]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(
      ⌜res.1 = (if true then (10 : Int) else 20)⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (if true then (20, z) else (z, 10))⌝))))))
  · iintro %res ⟨%_, #Hback, #Hback₁⟩
    rcases res with ⟨_, back, back_1⟩
    ispecialize Hback₁ $$ %99
    wp_bind
    iapply wpWith_wand $$ [] Hback₁
    iintro %p %hp
    have hp' : p = (20, 99) := by simpa using hp
    subst hp'
    ispecialize Hback $$ %99
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %x₂ %hx₂; subst hx₂
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_choose_outlives true 10 20)

theorem wp_main_choose_outlives_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_choose_outlives_false ()) (fun r => iprop(⌜r = 109⌝)) := by
  dsimp only [main_choose_outlives_false]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(
      ⌜res.1 = (if false then (10 : Int) else 20)⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (if false then (20, z) else (z, 10))⌝))))))
  · iintro %res ⟨%_, #Hback, #Hback₁⟩
    rcases res with ⟨_, back, back_1⟩
    ispecialize Hback₁ $$ %99
    wp_bind
    iapply wpWith_wand $$ [] Hback₁
    iintro %p %hp
    have hp' : p = (99, 10) := by simpa using hp
    subst hp'
    ispecialize Hback $$ %10
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %x₂ %hx₂; subst hx₂
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_choose_outlives false 10 20)

end ChooseOutlivesWP

def idSecondOutlivesDecl : LLBC.FunDecl :=
  { name := "id_second_outlives"
    regions := [r0, r1]
    params := [X_CO.decl, Y_CO.decl]
    locals := []
    retVar := RET_CO
    retTy := .refMut r1 .int
    outlives := [(r0, r1)]
    body := seq [
      X_CO.deref.assign_to (X_CO.deref.copied.add (i 1)),
      RET_CO.assign_to Y_CO.moved,
      ret
    ] }

def mainOutlivesDecl : LLBC.FunDecl :=
  { name := "main_id_second_outlives"
    regions := [r0, r1]
    params := []
    locals := [A_MCO.decl, B_MCO.decl, RA_MCO.decl, RB_MCO.decl, R_MCO.decl]
    retVar := RET_MCO
    retTy := .int
    body := seq [
      A_MCO.assign_to (i 10),
      B_MCO.assign_to (i 20),
      RA_MCO.assign_to (A_MCO.borrowed Mut),
      RB_MCO.assign_to (B_MCO.borrowed Mut),
      call R_MCO "id_second_outlives" [RA_MCO.moved, RB_MCO.moved],
      R_MCO.deref.assign_to (i 99),
      RET_MCO.assign_to (A_MCO.copied.add B_MCO.copied),
      ret
    ] }

def outlivesOkProg : LLBC.Prog :=
  [idSecondOutlivesDecl, mainOutlivesDecl]

#compile_llbc_prog outlivesOkProg

section OutlivesWP

theorem wp_id_second_outlives {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_second_outlives (x, y))
      (fun res => iprop(⌜res.1 = y⌝ ∗
        □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (z, x + 1)⌝))))) := by
  dsimp only [id_second_outlives]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr <;> (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)

theorem wp_main_id_second_outlives {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_id_second_outlives ()) (fun r => iprop(⌜r = 110⌝)) := by
  dsimp only [main_id_second_outlives]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = 20⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (z, 10 + 1)⌝))))))
  · iintro %res ⟨%_, #Hback, #Hback₁⟩
    rcases res with ⟨_, back, back_1⟩
    ispecialize Hback₁ $$ %99
    wp_bind
    iapply wpWith_wand $$ [] Hback₁
    iintro %p %hp
    have hp' : p = (99, 10 + 1) := hp
    subst hp'
    ispecialize Hback $$ %(10 + 1)
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %x₁ %hx₁; subst hx₁
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_id_second_outlives 10 20)

end OutlivesWP

end ChooseOutlives

/-! ## Section 2: Multi-Outer (`f_mut2`) -/

section MultiOuter

def rA2 : RegionVar := 0
def rB2 : RegionVar := 1
def rC2 : RegionVar := 2

def X_FM2   : TypedVar := Var.of "x" (.refMut rA2 (.refMut rC2 .int))
def Y_FM2   : TypedVar := Var.of "y" (.refMut rB2 (.refMut rC2 .int))
def RET_FM2 : TypedVar := Var.of "ret" .unit

def fMut2Decl : LLBC.FunDecl :=
  { name := "f_mut2"
    regions := [rA2, rB2, rC2]
    params := [X_FM2.decl, Y_FM2.decl]
    locals := []
    retVar := RET_FM2
    retTy := .unit
    body := seq [
      (Place.deref X_FM2.deref).assign_to ((Place.deref X_FM2.deref).copied.add (i 1)),
      (Place.deref Y_FM2.deref).assign_to ((Place.deref Y_FM2.deref).copied.add (i 2)),
      RET_FM2.assign_to u,
      ret
    ] }

def A_MFM2   : TypedVar := Var.of "a" .int
def B_MFM2   : TypedVar := Var.of "b" .int
def RA_MFM2  : TypedVar := Var.of "ra" (.refMut rC2 .int)
def RB_MFM2  : TypedVar := Var.of "rb" (.refMut rC2 .int)
def RRA_MFM2 : TypedVar := Var.of "rra" (.refMut rA2 (.refMut rC2 .int))
def RRB_MFM2 : TypedVar := Var.of "rrb" (.refMut rB2 (.refMut rC2 .int))
def U_MFM2   : TypedVar := Var.of "_u" .unit
def RET_MFM2 : TypedVar := Var.of "ret" .int

def mainFMut2Decl : LLBC.FunDecl :=
  { name := "main_f_mut2"
    regions := [rA2, rB2, rC2]
    params := []
    locals := [A_MFM2.decl, B_MFM2.decl, RA_MFM2.decl, RB_MFM2.decl,
      RRA_MFM2.decl, RRB_MFM2.decl, U_MFM2.decl]
    retVar := RET_MFM2
    retTy := .int
    body := seq [
      A_MFM2.assign_to (i 10),
      B_MFM2.assign_to (i 20),
      RA_MFM2.assign_to (A_MFM2.borrowed Mut),
      RB_MFM2.assign_to (B_MFM2.borrowed Mut),
      RRA_MFM2.assign_to (RA_MFM2.borrowed Mut),
      RRB_MFM2.assign_to (RB_MFM2.borrowed Mut),
      call U_MFM2 "f_mut2" [RRA_MFM2.moved, RRB_MFM2.moved],
      RET_MFM2.assign_to (A_MFM2.copied.add B_MFM2.copied),
      ret
    ] }

def fMut2Prog : LLBC.Prog :=
  [fMut2Decl, mainFMut2Decl]

#compile_llbc_prog fMut2Prog

section MultiOuterWP

theorem wp_f_mut2 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (f_mut2 (x, y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = x + 1⌝)) ∗
        wpPure ⊤ (res.2.2.1 ()) (fun y' => iprop(⌜y' = y + 2⌝)) ∗
        □ (∀ a b, wpPure ⊤ (res.2.2.2.1 (a, b)) (fun q => iprop(⌜q = (a, b)⌝))) ∗
        □ (∀ a b, wpPure ⊤ (res.2.2.2.2 (a, b)) (fun q => iprop(⌜q = (a, b)⌝))))) := by
  dsimp only [f_mut2]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %a %b; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %a %b; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_f_mut2 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_f_mut2 ()) (fun r => iprop(⌜r = 33⌝)) := by
  dsimp only [main_f_mut2]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
      wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = 10 + 1⌝)) ∗
      wpPure ⊤ (res.2.2.1 ()) (fun y' => iprop(⌜y' = 20 + 2⌝)) ∗
      □ (∀ a b, wpPure ⊤ (res.2.2.2.1 (a, b)) (fun q => iprop(⌜q = (a, b)⌝))) ∗
      □ (∀ a b, wpPure ⊤ (res.2.2.2.2 (a, b)) (fun q => iprop(⌜q = (a, b)⌝))))))
  · iintro %res ⟨%_, Hback, Hback₁, #Hback₂, #Hback₃⟩
    rcases res with ⟨_, back, back_1, back_2, back_3⟩
    wp_bind
    iapply wpWith_wand $$ [Hback₁] Hback
    iintro %x %hx; subst hx
    wp_bind
    iapply wpWith_wand $$ [] Hback₁
    iintro %x₁ %hx₁; subst hx₁
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun q => iprop(⌜q = (10 + 1, 20 + 2)⌝)))
    · iintro %q %hq; subst hq
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun q' => iprop(⌜q' = (10 + 1, 20 + 2)⌝)))
      · iintro %q' %hq'; subst hq'
        erw [wpPure_ret]; ipureintro; rfl
      · ispecialize Hback₃ $$ %(10 + 1) %(20 + 2)
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_3 (10 + 1, 20 + 2)) _)
        iexact Hback₃
    · ispecialize Hback₂ $$ %(10 + 1) %(20 + 2); iapply Hback₂
  · iapply (wp_f_mut2 10 20)

end MultiOuterWP

end MultiOuter

/-! ## Section 3: Multi-Inner (`id_pair_mut` & `splitPendingMutBorrowMulti`) -/

section MultiInner

def rB3 : RegionVar := 0
def rC3 : RegionVar := 1
def rD3 : RegionVar := 2

def PairMutTy : Ty := .pair (.refMut rC3 .int) (.refMut rD3 .int)

def P_IPM   : TypedVar := Var.of "p" (.refMut rB3 PairMutTy)
def RET_IPM : TypedVar := Var.of "ret" (.refMut rB3 PairMutTy)

def idPairMutDecl : LLBC.FunDecl :=
  { name := "id_pair_mut"
    regions := [rB3, rC3, rD3]
    params := [P_IPM.decl]
    locals := []
    retVar := RET_IPM
    retTy := .refMut rB3 PairMutTy
    body := seq [
      RET_IPM.assign_to P_IPM.moved,
      ret
    ] }

def A_RMI   : TypedVar := Var.of "a" .int
def B_RMI   : TypedVar := Var.of "b" .int
def RA_RMI  : TypedVar := Var.of "ra" (.refMut rC3 .int)
def RB_RMI  : TypedVar := Var.of "rb" (.refMut rD3 .int)
def PR_RMI  : TypedVar := Var.of "pr" PairMutTy
def R0_RMI  : TypedVar := Var.of "r0" (.refMut rB3 PairMutTy)
def R_RMI   : TypedVar := Var.of "r" (.refMut rB3 PairMutTy)
def RET_RMI : TypedVar := Var.of "ret" .int

def mainReborMultiInnerDecl : LLBC.FunDecl :=
  { name := "main_rebor_multi_inner"
    regions := [rB3, rC3, rD3]
    params := []
    locals := [A_RMI.decl, B_RMI.decl, RA_RMI.decl, RB_RMI.decl, PR_RMI.decl,
      R0_RMI.decl, R_RMI.decl]
    retVar := RET_RMI
    retTy := .int
    body := seq [
      A_RMI.assign_to (i 1),
      B_RMI.assign_to (i 2),
      RA_RMI.assign_to (A_RMI.borrowed Mut),
      RB_RMI.assign_to (B_RMI.borrowed Mut),
      PR_RMI.assign_to (p RA_RMI.moved RB_RMI.moved),
      R0_RMI.assign_to (PR_RMI.borrowed Mut),
      call R_RMI "id_pair_mut" [R0_RMI.moved],
      (Place.deref (R_RMI.deref.field Fst)).assign_to (i 10),
      (Place.deref (R_RMI.deref.field Snd)).assign_to (i 20),
      RET_RMI.assign_to (A_RMI.copied.add B_RMI.copied),
      ret
    ] }

def idPairMutProg : LLBC.Prog :=
  [idPairMutDecl, mainReborMultiInnerDecl]

#compile_llbc_prog idPairMutProg

section MultiInnerWP

theorem wp_id_pair_mut {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_pair_mut (x, y))
      (fun res => iprop(⌜res.1 = (x, y)⌝ ∗
        □ (∀ a b, wpPure ⊤ (res.2.1 (a, b)) (fun q => iprop(⌜q = ((a, b), a, b)⌝))) ∗
        □ (∀ a b, wpPure ⊤ (res.2.2.1.1 (a, b)) (fun r => iprop(⌜r = a⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.1.2 z) (fun r => iprop(⌜r = z⌝))) ∗
        □ (∀ a b, wpPure ⊤ (res.2.2.2.1 (a, b)) (fun r => iprop(⌜r = a⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.2.2 z) (fun r => iprop(⌜r = z⌝))))) := by
  dsimp only [id_pair_mut]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %a %b; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %a %b; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %a %b; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_rebor_multi_inner {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_multi_inner ()) (fun r => iprop(⌜r = 30⌝)) := by
  dsimp only [main_rebor_multi_inner]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = (1, 2)⌝ ∗
      □ (∀ a b, wpPure ⊤ (res.2.1 (a, b)) (fun q => iprop(⌜q = ((a, b), a, b)⌝))) ∗
      □ (∀ a b, wpPure ⊤ (res.2.2.1.1 (a, b)) (fun r => iprop(⌜r = a⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2.1.2 z) (fun r => iprop(⌜r = z⌝))) ∗
      □ (∀ a b, wpPure ⊤ (res.2.2.2.1 (a, b)) (fun r => iprop(⌜r = a⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2.2.2 z) (fun r => iprop(⌜r = z⌝))))))
  · iintro %res ⟨%_, #Hback, #Hback₁, #Hback₂, #Hback₃, #Hback₄⟩
    rcases res with ⟨_, back, ⟨back_1, back_2⟩, back_3, back_4⟩
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun q => iprop(⌜q = ((10, 20), 10, 20)⌝)))
    · iintro %q %hq; subst hq
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun r => iprop(⌜r = 10⌝)))
      · iintro %x %hx; subst hx
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun r => iprop(⌜r = 10⌝)))
        · iintro %x' %hx'; subst hx'
          wp_bind
          iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
            (Φ₁ := fun r => iprop(⌜r = 20⌝)))
          · iintro %x₃ %hx₃; subst hx₃
            wp_bind
            iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
              (Φ₁ := fun r => iprop(⌜r = 20⌝)))
            · iintro %x₄ %hx₄; subst hx₄
              erw [wpPure_ret]; ipureintro; rfl
            · ispecialize Hback₄ $$ %20; iapply Hback₄
          · ispecialize Hback₃ $$ %20 %20
            change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_3 (20, 20)) _)
            iexact Hback₃
        · ispecialize Hback₂ $$ %10; iapply Hback₂
      · ispecialize Hback₁ $$ %10 %10
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_1 (10, 10)) _)
        iexact Hback₁
    · ispecialize Hback $$ %10 %20; iapply Hback
  · iapply (wp_id_pair_mut 1 2)

end MultiInnerWP

end MultiInner

/-! ## Section 4: Depth-3 Nested Mutable Borrows (`set_mut3`, `id_mut3`) -/

section Depth3

def rC4 : RegionVar := 0
def rB4 : RegionVar := 1
def rA4 : RegionVar := 2

def Mut3Ty : Ty := .refMut rC4 (.refMut rB4 (.refMut rA4 .int))

def P_SM3   : TypedVar := Var.of "p" Mut3Ty
def V_SM3   : TypedVar := Var.of "v" .int
def RET_SM3 : TypedVar := Var.of "ret" .unit

def setMut3Decl : LLBC.FunDecl :=
  { name := "set_mut3"
    regions := [rC4, rB4, rA4]
    params := [P_SM3.decl, V_SM3.decl]
    locals := []
    retVar := RET_SM3
    retTy := .unit
    body := seq [
      (Place.deref (Place.deref P_SM3.deref)).assign_to V_SM3.copied,
      RET_SM3.assign_to u,
      ret
    ] }

def P_IM3   : TypedVar := Var.of "p" Mut3Ty
def RET_IM3 : TypedVar := Var.of "ret" Mut3Ty

def idMut3Decl : LLBC.FunDecl :=
  { name := "id_mut3"
    regions := [rC4, rB4, rA4]
    params := [P_IM3.decl]
    locals := []
    retVar := RET_IM3
    retTy := Mut3Ty
    body := seq [
      RET_IM3.assign_to P_IM3.moved,
      ret
    ] }

def A1_MM3   : TypedVar := Var.of "a1" .int
def A2_MM3   : TypedVar := Var.of "a2" .int
def RA1_MM3  : TypedVar := Var.of "ra1" (.refMut rA4 .int)
def RRA_MM3  : TypedVar := Var.of "rra" (.refMut rB4 (.refMut rA4 .int))
def RRRA1_MM3 : TypedVar := Var.of "rrra1" Mut3Ty
def RRRA2_MM3 : TypedVar := Var.of "rrra2" Mut3Ty
def U_MM3    : TypedVar := Var.of "_u" .unit
def R_MM3    : TypedVar := Var.of "r" Mut3Ty
def RET_MM3  : TypedVar := Var.of "ret" .int

def mainMut3AdversarialDecl : LLBC.FunDecl :=
  { name := "main_mut3_adversarial"
    regions := [rC4, rB4, rA4]
    params := []
    locals := [A1_MM3.decl, A2_MM3.decl, RA1_MM3.decl, RRA_MM3.decl,
      RRRA1_MM3.decl, RRRA2_MM3.decl, U_MM3.decl, R_MM3.decl]
    retVar := RET_MM3
    retTy := .int
    body := seq [
      A1_MM3.assign_to (i 10),
      A2_MM3.assign_to (i 20),
      RA1_MM3.assign_to (A1_MM3.borrowed Mut),
      RRA_MM3.assign_to (RA1_MM3.borrowed Mut),
      RRRA1_MM3.assign_to (RRA_MM3.borrowed Mut),
      call U_MM3 "set_mut3" [RRRA1_MM3.moved, i 30],
      RRRA2_MM3.assign_to (RRA_MM3.borrowed Mut),
      call R_MM3 "id_mut3" [RRRA2_MM3.moved],
      (Place.deref R_MM3.deref).assign_to (A2_MM3.borrowed Mut),
      (Place.deref (Place.deref R_MM3.deref)).assign_to (i 99),
      RET_MM3.assign_to (A1_MM3.copied.add A2_MM3.copied),
      ret
    ] }

def mut3Prog : LLBC.Prog :=
  [setMut3Decl, idMut3Decl, mainMut3AdversarialDecl]

def mainMut3IdOnlyDecl : LLBC.FunDecl :=
  { name := "main_mut3_id_only"
    regions := [rC4, rB4, rA4]
    params := []
    locals := [A1_MM3.decl, A2_MM3.decl, RA1_MM3.decl, RRA_MM3.decl,
      RRRA2_MM3.decl, R_MM3.decl]
    retVar := RET_MM3
    retTy := .int
    body := seq [
      A1_MM3.assign_to (i 10),
      A2_MM3.assign_to (i 20),
      RA1_MM3.assign_to (A1_MM3.borrowed Mut),
      RRA_MM3.assign_to (RA1_MM3.borrowed Mut),
      RRRA2_MM3.assign_to (RRA_MM3.borrowed Mut),
      call R_MM3 "id_mut3" [RRRA2_MM3.moved],
      (Place.deref R_MM3.deref).assign_to (A2_MM3.borrowed Mut),
      (Place.deref (Place.deref R_MM3.deref)).assign_to (i 99),
      RET_MM3.assign_to (A1_MM3.copied.add A2_MM3.copied),
      ret
    ] }

def idMut3Prog : LLBC.Prog :=
  [idMut3Decl, mainMut3IdOnlyDecl]

/- Note: concrete local-root ending of depth-≥-3 borrows (`main_mut3_adversarial` /
   `main_mut3_id_only`) currently stops after `expandSymRefMutNested` at `endMut 6`,
   because ending `'b` (`loanM 6 : &'a mut Int`) inside `pipe 'b` and recovering `'a`'s
   borrow inside `ra1` requires hop-by-hop `resBor` propagation in `ProjResMut` (beyond `#9b`'s
   scope); likewise, depth-3 modular callers calling depth-3 callees (`wrap_set_mut3` /
   `wrap_id_mut3`) require dropping transitive `waitsOn` edges when `mergeAbsWaits` merges
   isomorphic depth-3 caller/callee DAG stacks (`A2.waitsOn = [4, 1]` vs `[4]`).
   Both depth-3 callees (`set_mut3` and `id_mut3`) compile and certify cleanly here. -/
def idMut3OnlyProg : LLBC.Prog :=
  [setMut3Decl, idMut3Decl]

#compile_llbc_prog idMut3OnlyProg

section Depth3WP

theorem wp_set_mut3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x v : Int) :
    ⊢@{IProp GF} wpPure ⊤ (set_mut3 (x, v))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun r => iprop(⌜r = v⌝)) ∗
        □ (∀ y, wpPure ⊤ (res.2.2.1.1 y) (fun r => iprop(⌜r = y⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.1.2 z) (fun r => iprop(⌜r = z⌝))) ∗
        □ (∀ y, wpPure ⊤ (res.2.2.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.2.2 z) (fun r => iprop(⌜r = z⌝))))) := by
  dsimp only [set_mut3]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl

theorem wp_id_mut3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_mut3 x)
      (fun res => iprop(⌜res.1 = x⌝ ∗
        □ (∀ y, wpPure ⊤ (res.2.1 y) (fun q => iprop(⌜q = (y, y, y)⌝))) ∗
        □ (∀ p, wpPure ⊤ (res.2.2.1.1 p) (fun r => iprop(⌜r = p.1⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.1.2 z) (fun r => iprop(⌜r = z⌝))) ∗
        □ (∀ p, wpPure ⊤ (res.2.2.2.1 p) (fun r => iprop(⌜r = p.1⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.2.2 z) (fun r => iprop(⌜r = z⌝))))) := by
  dsimp only [id_mut3]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %p; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %p; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl

end Depth3WP

end Depth3

/-! ## Section 5: Overwritten Outlives Parameter (`overwritten_outlives`) -/

section OverwrittenOutlives

def overwrittenOutlivesDecl : LLBC.FunDecl :=
  { name := "overwritten_outlives"
    regions := [r0, r1]
    params := [X_CO.decl, Y_CO.decl]
    locals := []
    retVar := RET_CO
    retTy := .refMut r1 .int
    outlives := [(r0, r1)]
    body := seq [
      X_CO.deref.assign_to (X_CO.deref.copied.add (i 5)),
      X_CO.assign_to (Y_CO.deref.borrowed Mut),
      RET_CO.assign_to X_CO.moved,
      ret
    ] }

def CHK1_OO : TypedVar := Var.of "chk1" .bool
def CHK2_OO : TypedVar := Var.of "chk2" .bool

def mainOverwrittenOutlivesDecl : LLBC.FunDecl :=
  { name := "main_overwritten_outlives"
    regions := [r0, r1]
    params := []
    locals := [A_MCO.decl, B_MCO.decl, RA_MCO.decl, RB_MCO.decl, R_MCO.decl,
      CHK1_OO.decl, CHK2_OO.decl]
    retVar := RET_MCO
    retTy := .int
    body := seq [
      A_MCO.assign_to (i 10),
      B_MCO.assign_to (i 20),
      RA_MCO.assign_to (A_MCO.borrowed Mut),
      RB_MCO.assign_to (B_MCO.borrowed Mut),
      call R_MCO "overwritten_outlives" [RA_MCO.moved, RB_MCO.moved],
      R_MCO.deref.assign_to (i 99),
      CHK1_OO.assign_to (A_MCO.copied.eq (i 15)),
      assert_ CHK1_OO.copied,
      CHK2_OO.assign_to (B_MCO.copied.eq (i 99)),
      assert_ CHK2_OO.copied,
      RET_MCO.assign_to (A_MCO.copied.add B_MCO.copied),
      ret
    ] }

def overwrittenOutlivesProg : LLBC.Prog :=
  [overwrittenOutlivesDecl, mainOverwrittenOutlivesDecl]

#compile_llbc_prog overwrittenOutlivesProg

section OverwrittenOutlivesWP

theorem wp_overwritten_outlives {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (overwritten_outlives (x, y))
      (fun res => iprop(⌜res.1 = y⌝ ∗
        □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (z, x + 5)⌝))))) := by
  dsimp only [overwritten_outlives]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr <;> (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)

theorem wp_main_overwritten_outlives {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_overwritten_outlives ()) (fun r => iprop(⌜r = 114⌝)) := by
  dsimp only [main_overwritten_outlives]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = 20⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2 z) (fun p => iprop(⌜p = (z, 10 + 5)⌝))))))
  · iintro %res ⟨%_, #Hback, #Hback₁⟩
    rcases res with ⟨_, back, back_1⟩
    ispecialize Hback₁ $$ %99
    wp_bind
    iapply wpWith_wand $$ [] Hback₁
    iintro %p %hp
    have hp' : p = (99, 10 + 5) := hp
    subst hp'
    ispecialize Hback $$ %(10 + 5)
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %x₁ %hx₁; subst hx₁
    simp only [Int.reduceAdd, ↓reduceIte]
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_overwritten_outlives 10 20)

end OverwrittenOutlivesWP

end OverwrittenOutlives

/-! ## Section 6: Untouched Nested Inner Parameter (`noop_inner`) -/

section NoopInner

def X_NI   : TypedVar := Var.of "x" (.refMut r0 (.refMut r1 .int))
def Y_NI   : TypedVar := Var.of "y" (.refMut r1 .int)
def RET_NI : TypedVar := Var.of "ret" .unit

def noopInnerDecl : LLBC.FunDecl :=
  { name := "noop_inner"
    regions := [r0, r1]
    params := [X_NI.decl, Y_NI.decl]
    locals := []
    retVar := RET_NI
    retTy := .unit
    body := seq [
      Y_NI.deref.assign_to (Y_NI.deref.copied.add (i 1)),
      RET_NI.assign_to u,
      ret
    ] }

def A_MNI   : TypedVar := Var.of "a" .int
def B_MNI   : TypedVar := Var.of "b" .int
def RA_MNI  : TypedVar := Var.of "ra" (.refMut r1 .int)
def RRA_MNI : TypedVar := Var.of "rra" (.refMut r0 (.refMut r1 .int))
def RB_MNI  : TypedVar := Var.of "rb" (.refMut r1 .int)
def U_MNI   : TypedVar := Var.of "_u" .unit
def CHK1_NI : TypedVar := Var.of "chk1" .bool
def CHK2_NI : TypedVar := Var.of "chk2" .bool
def RET_MNI : TypedVar := Var.of "ret" .int

def mainNoopNestedInnerDecl : LLBC.FunDecl :=
  { name := "main_noop_nested_inner"
    regions := [r0, r1]
    params := []
    locals := [A_MNI.decl, B_MNI.decl, RA_MNI.decl, RRA_MNI.decl, RB_MNI.decl,
      U_MNI.decl, CHK1_NI.decl, CHK2_NI.decl]
    retVar := RET_MNI
    retTy := .int
    body := seq [
      A_MNI.assign_to (i 10),
      B_MNI.assign_to (i 20),
      RA_MNI.assign_to (A_MNI.borrowed Mut),
      RRA_MNI.assign_to (RA_MNI.borrowed Mut),
      RB_MNI.assign_to (B_MNI.borrowed Mut),
      call U_MNI "noop_inner" [RRA_MNI.moved, RB_MNI.moved],
      CHK1_NI.assign_to (A_MNI.copied.eq (i 10)),
      assert_ CHK1_NI.copied,
      CHK2_NI.assign_to (B_MNI.copied.eq (i 21)),
      assert_ CHK2_NI.copied,
      RET_MNI.assign_to (A_MNI.copied.add B_MNI.copied),
      ret
    ] }

def noopInnerProg : LLBC.Prog :=
  [noopInnerDecl, mainNoopNestedInnerDecl]

#compile_llbc_prog noopInnerProg

section NoopInnerWP

theorem wp_noop_inner {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (noop_inner (x, y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = x⌝)) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.1 z) (fun z' => iprop(⌜z' = z⌝))) ∗
        □ (∀ z, wpPure ⊤ (res.2.2.2 z) (fun q => iprop(⌜q = (y + 1, z)⌝))))) := by
  dsimp only [noop_inner]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr <;> (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)

theorem wp_main_noop_nested_inner {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_noop_nested_inner ()) (fun r => iprop(⌜r = 31⌝)) := by
  dsimp only [main_noop_nested_inner]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
      wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = 10⌝)) ∗
      □ (∀ z, wpPure ⊤ (res.2.2.1 z) (fun z' => iprop(⌜z' = z⌝))) ∗
      □ (∀ z, wpPure ⊤ (res.2.2.2 z) (fun q => iprop(⌜q = (20 + 1, z)⌝))))))
  · iintro %res ⟨%_, Hback0, #Hpipe, #Hmain⟩
    rcases res with ⟨_, back0, backPipe, backMain⟩
    wp_bind
    iapply wpWith_wand $$ [] Hback0
    iintro %x %hx; subst hx
    ispecialize Hpipe $$ %10
    wp_bind
    iapply wpWith_wand $$ [] Hpipe
    iintro %z %hz; subst hz
    ispecialize Hmain $$ %10
    wp_bind
    iapply wpWith_wand $$ [] Hmain
    iintro %q %hq
    have hq' : q = (20 + 1, 10) := hq
    subst hq'
    simp only [Int.reduceAdd, ↓reduceIte]
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_noop_inner 10 20)

end NoopInnerWP

end NoopInner

/-! ## Section 7: End-to-End `PL.Iris` `.NotStuck` Adequacy & Depth-3 `ProgFnSpecsNested` -/

section Adequacy

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_choose_outlives_true` (`119`). -/
theorem main_choose_outlives_true_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_outlives_true" [])
      (initPLProgRtState (PL.compileProg chooseOutlivesProg))
      (fun v _ => v = .val [.lit (.int 119)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainChooseOutlivesTrueDecl) 119 main_choose_outlives_true
    chooseOutlivesProg_borrow_checks
    (by simp [chooseOutlivesProg])
    chooseOutlivesProg_fnEnv_main_choose_outlives_true rfl
    (fun [_] => wp_main_choose_outlives_true)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_choose_outlives_false` (`109`). -/
theorem main_choose_outlives_false_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_outlives_false" [])
      (initPLProgRtState (PL.compileProg chooseOutlivesProg))
      (fun v _ => v = .val [.lit (.int 109)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainChooseOutlivesFalseDecl) 109 main_choose_outlives_false
    chooseOutlivesProg_borrow_checks
    (by simp [chooseOutlivesProg])
    chooseOutlivesProg_fnEnv_main_choose_outlives_false rfl
    (fun [_] => wp_main_choose_outlives_false)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_id_second_outlives` (`110`). -/
theorem main_id_second_outlives_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_second_outlives" [])
      (initPLProgRtState (PL.compileProg outlivesOkProg))
      (fun v _ => v = .val [.lit (.int 110)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainOutlivesDecl) 110 main_id_second_outlives
    outlivesOkProg_borrow_checks
    (by simp [outlivesOkProg])
    outlivesOkProg_fnEnv_main_id_second_outlives rfl
    (fun [_] => wp_main_id_second_outlives)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_f_mut2` (`33`). -/
theorem main_f_mut2_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2" [])
      (initPLProgRtState (PL.compileProg fMut2Prog))
      (fun v _ => v = .val [.lit (.int 33)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainFMut2Decl) 33 main_f_mut2
    fMut2Prog_borrow_checks
    (by simp [fMut2Prog])
    fMut2Prog_fnEnv_main_f_mut2 rfl
    (fun [_] => wp_main_f_mut2)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_multi_inner` (`30`). -/
theorem main_rebor_multi_inner_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_multi_inner" [])
      (initPLProgRtState (PL.compileProg idPairMutProg))
      (fun v _ => v = .val [.lit (.int 30)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainReborMultiInnerDecl) 30 main_rebor_multi_inner
    idPairMutProg_borrow_checks
    (by simp [idPairMutProg])
    idPairMutProg_fnEnv_main_rebor_multi_inner rfl
    (fun [_] => wp_main_rebor_multi_inner)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_overwritten_outlives` (`114`). -/
theorem main_overwritten_outlives_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_overwritten_outlives" [])
      (initPLProgRtState (PL.compileProg overwrittenOutlivesProg))
      (fun v _ => v = .val [.lit (.int 114)]) :=
  pl_adequate_int_of_llbc_dag_itree_wp
    (fd := mainOverwrittenOutlivesDecl) 114 main_overwritten_outlives
    overwrittenOutlivesProg_borrow_checks
    (by simp [overwrittenOutlivesProg])
    overwrittenOutlivesProg_fnEnv_main_overwritten_outlives rfl
    (fun [_] => wp_main_overwritten_outlives)

/-- End-to-end `PL.Iris` `.NotStuck` adequacy for `main_noop_nested_inner` (`31`). -/
theorem main_noop_nested_inner_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_noop_nested_inner" [])
      (initPLProgRtState (PL.compileProg noopInnerProg))
      (fun v _ => v = .val [.lit (.int 31)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp
    (fd := mainNoopNestedInnerDecl) 31 main_noop_nested_inner
    noopInnerProg_borrow_checks
    (by simp [noopInnerProg])
    noopInnerProg_fnEnv_main_noop_nested_inner rfl
    (fun [_] => wp_main_noop_nested_inner)

def idMut3OnlyLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := LLBCSharp.SafeProg.inferOfProg idMut3OnlyProg,
    safeFnEnv := idMut3OnlyProg_fnEnv }

/-- Soundness of `ProgFnSpecsNested` for both depth-3 callees `set_mut3` and `id_mut3`
    in `idMut3OnlyProg`. -/
theorem idMut3OnlyProg_fnSpecs_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : _root_.Iris.Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    [instM : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE] :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS idMut3OnlyLinkedProg;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg idMut3OnlyLinkedProg.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ EmptyE
          { mspecs := instM.mspecs, pureShr := instM.pureShr } γt st E
          idMut3OnlyLinkedProg.toSymbolicProg idMut3OnlyLinkedProg.fnEnv :=
  progFnSpecsNested_sound_of_llbc_dag idMut3OnlyProg_borrow_checks hsub

end Adequacy

/-! ## Section 8: Multi-Hop Outlives Relay & Nested-Inner Sink Routing -/

section OutlivesRelayAndNestedSink

def r2_hop : RegionVar := 2

def X_R2   : TypedVar := Var.of "x" (.refMut r0 .int)
def Y_R2   : TypedVar := Var.of "y" (.refMut r1 .int)
def Z_R2   : TypedVar := Var.of "z" (.refMut r2_hop .int)
def RET_R2 : TypedVar := Var.of "ret" (.refMut r2_hop .int)

/-- 2-hop `outlives` chain (`'0 : '1, '1 : '2`) with un-reborrowed `x` and `y`,
    exercising `hasOutgoingRelay` + `reborrowAndMergeIntoShort?` in `TranslateITreeDag`. -/
def relay2HopDecl : LLBC.FunDecl :=
  { name := "relay_2hop_outlives"
    regions := [r0, r1, r2_hop]
    params := [X_R2.decl, Y_R2.decl, Z_R2.decl]
    locals := []
    retVar := RET_R2
    retTy := .refMut r2_hop .int
    outlives := [(r0, r1), (r1, r2_hop)]
    body := seq [
      X_R2.deref.assign_to (X_R2.deref.copied.add (i 1)),
      Y_R2.deref.assign_to (Y_R2.deref.copied.add (i 2)),
      RET_R2.assign_to Z_R2.moved,
      ret
    ] }

def W_NS   : TypedVar := Var.of "w" (.refMut r0 (.refMut r1 .int))
def X_NS   : TypedVar := Var.of "x" (.refMut r2_hop .int)
def RET_NS : TypedVar := Var.of "ret" .unit

/-- Reborrowing an `outlives` parameter `x : &'2 mut Int` into a nested parameter
    `w : &'0 mut (&'1 mut Int)` (`'2 : '1`, `*w = &mut *x`), exercising
    `findPipeRegionForLoan?` in `absorbReborrowChainStep?` and `satisfyOneOutlSlot?`. -/
def nestedSinkOutlivesDecl : LLBC.FunDecl :=
  { name := "nested_sink_outlives"
    regions := [r0, r1, r2_hop]
    params := [W_NS.decl, X_NS.decl]
    locals := []
    retVar := RET_NS
    retTy := .unit
    outlives := [(r2_hop, r1)]
    body := seq [
      W_NS.deref.assign_to (X_NS.deref.borrowed Mut),
      RET_NS.assign_to u,
      ret
    ] }

def relayAndNestedSinkProg : LLBC.Prog :=
  [relay2HopDecl, nestedSinkOutlivesDecl]

#compile_llbc_prog relayAndNestedSinkProg

def relayAndNestedSinkLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := LLBCSharp.SafeProg.inferOfProg relayAndNestedSinkProg,
    safeFnEnv := relayAndNestedSinkProg_fnEnv }

theorem relayAndNestedSinkProg_fnSpecs_sound {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : _root_.Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (hsub : ↑LLBC.Iris.syncN ⊆ E)
    [instM : LeanDev.ITree.Iris.HasMagicSpecs GF EmptyE] :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS relayAndNestedSinkLinkedProg;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg relayAndNestedSinkLinkedProg.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ EmptyE
          { mspecs := instM.mspecs, pureShr := instM.pureShr } γt st E
          relayAndNestedSinkLinkedProg.toSymbolicProg relayAndNestedSinkLinkedProg.fnEnv :=
  progFnSpecsNested_sound_of_llbc_dag relayAndNestedSinkProg_borrow_checks hsub

end OutlivesRelayAndNestedSink

end LeanDev.LLBC.DagBorrows
