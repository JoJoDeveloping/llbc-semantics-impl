import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.ITree
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.ITree.Iris.Tactics
import LeanDev.LLBCSharp.SpecE
import LeanDev.LLBCSharp.Extern

/-!
# Nested Mutable Borrows (`&'b mut &'a mut T`), `Join`, and `box_leak_mut` (`NestedMutSwap`)

Stage 1b + Stage 2 carryover verified safe + unsafe nested-mutable-borrow examples:
1. `swap_inner<'b, 'a>(x : &'b mut &'a mut Int, y : &'a mut Int) -> ()` + `main_swap_inner`
2. `rebor_pair_set<'b, 'a>(s : &'b mut (&'a mut Int, Int), y : &'a mut Int) -> ()` + `main_rebor_pair_set`
3. `rebor_pair_swap<'b, 'a>(s : &'b mut (&'a mut Int, &'a mut Int), y : &'a mut Int) -> &'b mut &'a mut Int` + `main_rebor_pair_swap`
4. `join_nested_mut_deref<'a>` & `join_nested_mut_replace<'a>` + `main_join_nested_mut`
5. `get<'b, 'a>(s : &'b mut &'a mut Int) -> &'b mut Int` + `main_get_unchanged` & `main_get_replaced`
6. `box_leak_mut<'b, 'a>(y : &'a mut Int) -> &'b mut &'a mut Int` callers `main_leak` & `main_leak_direct`
7. `id_nested<'b, 'a>(x : &'b mut &'a mut Int) -> &'b mut &'a mut Int` + `main_id_nested`
8. `rebor_pair_swap_tuple<'b, 'a>(s : (&'b mut &'a mut Int, &'b mut &'a mut Int), y : &'a mut Int) -> &'b mut &'a mut Int` + `main_rebor_pair_swap_tuple`
-/

namespace LeanDev.LLBC.NestedMutSwap

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `swap_inner` & `main_swap_inner` -/

section SwapInner

def rB : RegionVar := 0
def rA : RegionVar := 1

def X_SI   : TypedVar := Var.of "x" (.refMut rB (.refMut rA .int))
def Y_SI   : TypedVar := Var.of "y" (.refMut rA .int)
def RET_SI : TypedVar := Var.of "ret" .unit

def swapInnerDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "swap_inner"
        regions := [rB, rA]
        params := [X_SI.decl, Y_SI.decl]
        locals := []
        retVar := RET_SI
        retTy := .unit
        body := seq [
          X_SI.deref.assign_to Y_SI.moved,
          RET_SI.assign_to u,
          ret
        ] }
    remSlotTys := [(rA, [.int])] }

def A_MSI   : TypedVar := Var.of "a" .int
def B_MSI   : TypedVar := Var.of "b" .int
def PA_MSI  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MSI  : TypedVar := Var.of "pb" (.refMut rA .int)
def PX_MSI  : TypedVar := Var.of "px" (.refMut rB (.refMut rA .int))
def U_MSI   : TypedVar := Var.of "_u" .unit
def C1_MSI  : TypedVar := Var.of "c1" .bool
def C2_MSI  : TypedVar := Var.of "c2" .bool
def RET_MSI : TypedVar := Var.of "ret" .int

def mainSwapInnerDecl : LLBC.FunDecl :=
  { name := "main_swap_inner"
    regions := [rB, rA]
    params := []
    locals := [A_MSI.decl, B_MSI.decl, PA_MSI.decl, PB_MSI.decl, PX_MSI.decl,
      U_MSI.decl, C1_MSI.decl, C2_MSI.decl]
    retVar := RET_MSI
    retTy := .int
    body := seq [
      A_MSI.assign_to (i 1),
      B_MSI.assign_to (i 2),
      PA_MSI.assign_to (A_MSI.borrowed Mut),
      PB_MSI.assign_to (B_MSI.borrowed Mut),
      PX_MSI.assign_to (PA_MSI.borrowed Mut),
      call U_MSI "swap_inner" [PX_MSI.moved, PB_MSI.moved],
      PA_MSI.deref.assign_to (i 10),
      C1_MSI.assign_to (A_MSI.copied.eq (i 1)),
      assert_ C1_MSI.copied,
      C2_MSI.assign_to (B_MSI.copied.eq (i 10)),
      assert_ C2_MSI.copied,
      RET_MSI.assign_to (A_MSI.copied.add B_MSI.copied),
      ret
    ] }

def swapInnerProg : LLBCSharp.SafeProg := [swapInnerDecl, LLBCSharp.SafeFunDecl.ofDecl mainSwapInnerDecl]

#compile_llbc_prog swapInnerProg

#print swap_inner
#print main_swap_inner

section SwapInnerWP

theorem wp_swap_inner {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (swap_inner (x, y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun y' => iprop(⌜y' = y⌝)) ∗
        wpPure ⊤ (res.2.2.1 10) (fun rem => iprop(⌜rem = 10⌝)) ∗
        wpPure ⊤ (res.2.2.2 10) (fun out => iprop(⌜out = (10, x)⌝)))) := by
  dsimp only [swap_inner]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_swap_inner {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_swap_inner ()) (fun r => iprop(⌜r = 11⌝)) := by
  dsimp only [main_swap_inner]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
    wpPure ⊤ (res.2.1 ()) (fun y' => iprop(⌜y' = 2⌝)) ∗
    wpPure ⊤ (res.2.2.1 10) (fun rem => iprop(⌜rem = 10⌝)) ∗
    wpPure ⊤ (res.2.2.2 10) (fun out => iprop(⌜out = (10, 1)⌝)))))
  · iintro %res ⟨%hres, Hback, Hrem, Hout⟩
    rcases res with ⟨_, back, back_1, back_2⟩
    wp_bind
    iapply wpWith_wand $$ [Hrem Hout] Hback
    iintro %_ %_
    wp_bind
    iapply wpWith_wand $$ [Hout] Hrem
    iintro %x %hx
    subst hx
    wp_bind
    iapply wpWith_wand $$ [] Hout
    iintro %p' %hp'
    subst hp'
    simp only [↓reduceIte]
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_swap_inner 1 2)

end SwapInnerWP

end SwapInner

/-! ## Section 2: `rebor_pair_set` & `main_rebor_pair_set` -/

section ReborPairSet

def PairRefInt : Ty := .pair (.refMut rA .int) .int

def S_RPS   : TypedVar := Var.of "s" (.refMut rB PairRefInt)
def Y_RPS   : TypedVar := Var.of "y" (.refMut rA .int)
def RET_RPS : TypedVar := Var.of "ret" .unit

/-- Safe nested pair update: LLBC# forbids `move (*s).0` (`ResolvePlaceIn.derefMutBorrow`),
    so `rebor_pair_set` updates `(*s).0 := move y` (`remSlotTys := [(rA, [.int])]`). -/
def reborPairSetDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "rebor_pair_set"
        regions := [rB, rA]
        params := [S_RPS.decl, Y_RPS.decl]
        locals := []
        retVar := RET_RPS
        retTy := .unit
        body := seq [
          (S_RPS.deref.field Fst).assign_to Y_RPS.moved,
          RET_RPS.assign_to u,
          ret
        ] }
    remSlotTys := [(rA, [.int])] }

def A_MRPS   : TypedVar := Var.of "a" .int
def B_MRPS   : TypedVar := Var.of "b" .int
def PA_MRPS  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MRPS  : TypedVar := Var.of "pb" (.refMut rA .int)
def S_MRPS   : TypedVar := Var.of "s" PairRefInt
def PS_MRPS  : TypedVar := Var.of "ps" (.refMut rB PairRefInt)
def U_MRPS   : TypedVar := Var.of "_u" .unit
def C1_MRPS  : TypedVar := Var.of "c1" .bool
def C2_MRPS  : TypedVar := Var.of "c2" .bool
def C3_MRPS  : TypedVar := Var.of "c3" .bool
def T1_MRPS  : TypedVar := Var.of "t1" .int
def RET_MRPS : TypedVar := Var.of "ret" .int

def mainReborPairSetDecl : LLBC.FunDecl :=
  { name := "main_rebor_pair_set"
    regions := [rB, rA]
    params := []
    locals := [A_MRPS.decl, B_MRPS.decl, PA_MRPS.decl, PB_MRPS.decl, S_MRPS.decl,
      PS_MRPS.decl, U_MRPS.decl, C1_MRPS.decl, C2_MRPS.decl, C3_MRPS.decl, T1_MRPS.decl]
    retVar := RET_MRPS
    retTy := .int
    body := seq [
      A_MRPS.assign_to (i 1),
      B_MRPS.assign_to (i 2),
      PA_MRPS.assign_to (A_MRPS.borrowed Mut),
      S_MRPS.assign_to (p PA_MRPS.moved (i 99)),
      PB_MRPS.assign_to (B_MRPS.borrowed Mut),
      PS_MRPS.assign_to (S_MRPS.borrowed Mut),
      call U_MRPS "rebor_pair_set" [PS_MRPS.moved, PB_MRPS.moved],
      (S_MRPS.field Fst).deref.assign_to (i 20),
      C1_MRPS.assign_to (A_MRPS.copied.eq (i 1)),
      assert_ C1_MRPS.copied,
      C2_MRPS.assign_to (B_MRPS.copied.eq (i 20)),
      assert_ C2_MRPS.copied,
      C3_MRPS.assign_to ((S_MRPS.field Snd).copied.eq (i 99)),
      assert_ C3_MRPS.copied,
      T1_MRPS.assign_to (A_MRPS.copied.add B_MRPS.copied),
      RET_MRPS.assign_to (T1_MRPS.copied.add (S_MRPS.field Snd).copied),
      ret
    ] }

def reborPairSetProg : LLBCSharp.SafeProg := [reborPairSetDecl, LLBCSharp.SafeFunDecl.ofDecl mainReborPairSetDecl]

#compile_llbc_prog reborPairSetProg

#print rebor_pair_set
#print main_rebor_pair_set

section ReborPairSetWP

theorem wp_rebor_pair_set {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (s0 s1 y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_pair_set ((s0, s1), y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun p' => iprop(⌜p' = (y, s1)⌝)) ∗
        wpPure ⊤ (res.2.2.1 20) (fun rem => iprop(⌜rem = 20⌝)) ∗
        wpPure ⊤ (res.2.2.2 20) (fun out => iprop(⌜out = (20, s0)⌝)))) := by
  dsimp only [rebor_pair_set]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (erw [wpPure_ret]; ipureintro; rfl)
  erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_rebor_pair_set {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_pair_set ()) (fun r => iprop(⌜r = 120⌝)) := by
  dsimp only [main_rebor_pair_set]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
    wpPure ⊤ (res.2.1 ()) (fun p' => iprop(⌜p' = (2, 99)⌝)) ∗
    wpPure ⊤ (res.2.2.1 20) (fun rem => iprop(⌜rem = 20⌝)) ∗
    wpPure ⊤ (res.2.2.2 20) (fun out => iprop(⌜out = (20, 1)⌝)))))
  · iintro %res ⟨%hres, Hback, Hrem, Hout⟩
    rcases res with ⟨_, back, back_1, back_2⟩
    wp_bind
    iapply wpWith_wand $$ [Hrem Hout] Hback
    iintro %p' %hp'
    subst hp'
    wp_bind
    iapply wpWith_wand $$ [Hout] Hrem
    iintro %x_1 %hx1
    subst hx1
    wp_bind
    iapply wpWith_wand $$ [] Hout
    iintro %p2' %hp2'
    subst hp2'
    simp only [↓reduceIte]
    erw [wpPure_ret]; ipureintro; rfl
  · iapply (wp_rebor_pair_set 1 99 2)

end ReborPairSetWP

end ReborPairSet

/-! ## Section 2b: Canonical Safe `rebor_pair_swap` (`&'b mut (&'a mut Int, &'a mut Int)`) -/

section ReborPairSwap

def PairMutMut : Ty := .pair (.refMut rA .int) (.refMut rA .int)

def S_RPSW   : TypedVar := Var.of "s" (.refMut rB PairMutMut)
def Y_RPSW   : TypedVar := Var.of "y" (.refMut rA .int)
def RET_RPSW : TypedVar := Var.of "ret" (.refMut rB (.refMut rA .int))

/-- Canonical safe Rust `rebor_pair_swap`: overwrites `(*s).1 := move y` and returns
    `&'b mut (*s).0`, avoiding Rust E0507 (`move (*s).0`). -/
def reborPairSwapDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "rebor_pair_swap"
        regions := [rB, rA]
        params := [S_RPSW.decl, Y_RPSW.decl]
        locals := []
        retVar := RET_RPSW
        retTy := .refMut rB (.refMut rA .int)
        body := seq [
          (S_RPSW.deref.field Snd).assign_to Y_RPSW.moved,
          RET_RPSW.assign_to ((S_RPSW.deref.field Fst).borrowed Mut),
          ret
        ] }
    remSlotTys := [(rA, [.int])] }

def A_MRPSW   : TypedVar := Var.of "a" .int
def B_MRPSW   : TypedVar := Var.of "b" .int
def C_MRPSW   : TypedVar := Var.of "c" .int
def PA_MRPSW  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MRPSW  : TypedVar := Var.of "pb" (.refMut rA .int)
def PC_MRPSW  : TypedVar := Var.of "pc" (.refMut rA .int)
def S_MRPSW   : TypedVar := Var.of "s" PairMutMut
def PS_MRPSW  : TypedVar := Var.of "ps" (.refMut rB PairMutMut)
def R_MRPSW   : TypedVar := Var.of "r" (.refMut rB (.refMut rA .int))
def C1_MRPSW  : TypedVar := Var.of "c1" .bool
def C2_MRPSW  : TypedVar := Var.of "c2" .bool
def C3_MRPSW  : TypedVar := Var.of "c3" .bool
def T1_MRPSW  : TypedVar := Var.of "t1" .int
def RET_MRPSW : TypedVar := Var.of "ret" .int

def mainReborPairSwapDecl : LLBC.FunDecl :=
  { name := "main_rebor_pair_swap"
    regions := [rB, rA]
    params := []
    locals := [A_MRPSW.decl, B_MRPSW.decl, C_MRPSW.decl,
      PA_MRPSW.decl, PB_MRPSW.decl, PC_MRPSW.decl,
      S_MRPSW.decl, PS_MRPSW.decl, R_MRPSW.decl,
      C1_MRPSW.decl, C2_MRPSW.decl, C3_MRPSW.decl, T1_MRPSW.decl]
    retVar := RET_MRPSW
    retTy := .int
    body := seq [
      A_MRPSW.assign_to (i 1),
      B_MRPSW.assign_to (i 2),
      C_MRPSW.assign_to (i 3),
      PA_MRPSW.assign_to (A_MRPSW.borrowed Mut),
      PB_MRPSW.assign_to (B_MRPSW.borrowed Mut),
      S_MRPSW.assign_to (p PA_MRPSW.moved PB_MRPSW.moved),
      PC_MRPSW.assign_to (C_MRPSW.borrowed Mut),
      PS_MRPSW.assign_to (S_MRPSW.borrowed Mut),
      call R_MRPSW "rebor_pair_swap" [PS_MRPSW.moved, PC_MRPSW.moved],
      R_MRPSW.deref.deref.assign_to (i 10),
      (S_MRPSW.field Snd).deref.assign_to (i 20),
      C1_MRPSW.assign_to (A_MRPSW.copied.eq (i 10)),
      assert_ C1_MRPSW.copied,
      C2_MRPSW.assign_to (B_MRPSW.copied.eq (i 2)),
      assert_ C2_MRPSW.copied,
      C3_MRPSW.assign_to (C_MRPSW.copied.eq (i 20)),
      assert_ C3_MRPSW.copied,
      T1_MRPSW.assign_to (A_MRPSW.copied.add B_MRPSW.copied),
      RET_MRPSW.assign_to (T1_MRPSW.copied.add C_MRPSW.copied),
      ret
    ] }

def reborPairSwapProg : LLBCSharp.SafeProg := [reborPairSwapDecl, LLBCSharp.SafeFunDecl.ofDecl mainReborPairSwapDecl]

#compile_llbc_prog reborPairSwapProg

#print rebor_pair_swap
#print main_rebor_pair_swap

section ReborPairSwapWP

theorem wp_rebor_pair_swap {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (s0 s1 y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_pair_swap ((s0, s1), y))
      (fun res => iprop(⌜res.1 = s0⌝ ∗
        □ (∀ z, wpPure ⊤ (res.2.1 z) (fun p' => iprop(⌜p' = ((z, y), z)⌝))) ∗
        □ (∀ q, wpPure ⊤ (res.2.2.1 q) (fun rem => iprop(⌜rem = (q.1.1, q.1.2)⌝))) ∗
        □ (∀ p, wpPure ⊤ (res.2.2.2 p) (fun out => iprop(⌜out = (p.2, p.1, s1)⌝))))) := by
  dsimp only [rebor_pair_swap]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %q; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %p; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_rebor_pair_swap {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_pair_swap ()) (fun r => iprop(⌜r = 32⌝)) := by
  dsimp only [main_rebor_pair_swap]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = 1⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun p' => iprop(⌜p' = ((z, 3), z)⌝))) ∗
      □ (∀ q, wpPure ⊤ (res.2.2.1 q) (fun rem => iprop(⌜rem = (q.1.1, q.1.2)⌝))) ∗
      □ (∀ p, wpPure ⊤ (res.2.2.2 p) (fun out => iprop(⌜out = (p.2, p.1, 2)⌝))))))
  · iintro %res ⟨%hres, #Hback, #Hrem, #Hout⟩
    rcases res with ⟨_, back, back_1, back_2⟩
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun p' => iprop(⌜p' = ((10, 3), 10)⌝)))
    · iintro %p₁ %hp₁
      rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun rem => iprop(⌜rem = (((a₁, (20 : Int)), c₁).1.1, ((a₁, (20 : Int)), c₁).1.2)⌝)))
      · iintro %q₁ %hq₁
        rcases q₁ with ⟨x₁, x₂⟩
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun out => iprop(⌜out = ((x₁, x₂).2, (x₁, x₂).1, 2)⌝)))
        · iintro %o₁ %ho₁; dsimp only at ho₁; subst ho₁
          rcases Prod.mk.inj hp₁ with ⟨hp₁', rfl⟩
          rcases Prod.mk.inj hp₁' with ⟨rfl, rfl⟩
          dsimp only at hq₁
          rcases Prod.mk.inj hq₁ with ⟨rfl, rfl⟩
          simp only [↓reduceIte]
          erw [wpPure_ret]; ipureintro; rfl
        · ispecialize Hout $$ %(x₁, x₂)
          change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_2 (x₁, x₂)) _)
          iexact Hout
      · ispecialize Hrem $$ %((a₁, (20 : Int)), c₁)
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_1 ((a₁, (20 : Int)), c₁)) _)
        iexact Hrem
    · ispecialize Hback $$ %10; iexact Hback
  · iapply (wp_rebor_pair_swap 1 2 3)

end ReborPairSwapWP

end ReborPairSwap

/-! ## Section 3: `join_nested_mut_deref`, `join_nested_mut_replace`, `main_join_nested_mut` -/

section JoinNestedMut

def C_JN   : TypedVar := Var.of "c" .bool
def X_JN   : TypedVar := Var.of "x" (.refMut 0 .int)
def Y_JN   : TypedVar := Var.of "y" (.refMut 0 .int)
def Z_JN   : TypedVar := Var.of "z" (.refMut 0 .int)
def PX_JN  : TypedVar := Var.of "px" (.refMut 1 (.refMut 0 .int))
def PY_JN  : TypedVar := Var.of "py" (.refMut 1 (.refMut 0 .int))
def PP_JN  : TypedVar := Var.of "pp" (.refMut 1 (.refMut 0 .int))
def RET_JN : TypedVar := Var.of "ret" .unit

def joinNestedMutDerefDecl : LLBC.FunDecl :=
  { name := "join_nested_mut_deref"
    regions := [0]
    params := [C_JN.decl, X_JN.decl, Y_JN.decl]
    locals := [PX_JN.decl, PY_JN.decl, PP_JN.decl]
    retVar := RET_JN
    retTy := .unit
    body := seq [
      PX_JN.assign_to (X_JN.borrowed Mut),
      PY_JN.assign_to (Y_JN.borrowed Mut),
      ifthen C_JN.copied
        (PP_JN.assign_to PX_JN.moved)
        (PP_JN.assign_to PY_JN.moved),
      PP_JN.deref.deref.assign_to (i 10),
      RET_JN.assign_to u,
      ret
    ] }

def joinNestedMutReplaceDecl : LLBC.FunDecl :=
  { name := "join_nested_mut_replace"
    regions := [0]
    params := [C_JN.decl, X_JN.decl, Y_JN.decl, Z_JN.decl]
    locals := [PX_JN.decl, PY_JN.decl, PP_JN.decl]
    retVar := RET_JN
    retTy := .unit
    body := seq [
      PX_JN.assign_to (X_JN.borrowed Mut),
      PY_JN.assign_to (Y_JN.borrowed Mut),
      ifthen C_JN.copied
        (PP_JN.assign_to PX_JN.moved)
        (PP_JN.assign_to PY_JN.moved),
      PP_JN.deref.assign_to Z_JN.moved,
      PP_JN.deref.deref.assign_to (i 20),
      RET_JN.assign_to u,
      ret
    ] }

def C_MJN   : TypedVar := Var.of "c" .bool
def A_MJN   : TypedVar := Var.of "a" .int
def B_MJN   : TypedVar := Var.of "b" .int
def D_MJN   : TypedVar := Var.of "d" .int
def PA_MJN  : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB_MJN  : TypedVar := Var.of "pb" (.refMut 0 .int)
def PD_MJN  : TypedVar := Var.of "pd" (.refMut 0 .int)
def U1_MJN  : TypedVar := Var.of "u1" .unit
def U2_MJN  : TypedVar := Var.of "u2" .unit
def CA_MJN  : TypedVar := Var.of "ca" .bool
def CB_MJN  : TypedVar := Var.of "cb" .bool
def CD_MJN  : TypedVar := Var.of "cd" .bool
def RET_MJN : TypedVar := Var.of "ret" .int

def mainJoinNestedMutDecl : LLBC.FunDecl :=
  { name := "main_join_nested_mut"
    regions := []
    params := [C_MJN.decl]
    locals := [A_MJN.decl, B_MJN.decl, D_MJN.decl, PA_MJN.decl, PB_MJN.decl, PD_MJN.decl,
      U1_MJN.decl, U2_MJN.decl, CA_MJN.decl, CB_MJN.decl, CD_MJN.decl]
    retVar := RET_MJN
    retTy := .int
    body := seq [
      A_MJN.assign_to (i 1),
      B_MJN.assign_to (i 2),
      D_MJN.assign_to (i 3),
      PA_MJN.assign_to (A_MJN.borrowed Mut),
      PB_MJN.assign_to (B_MJN.borrowed Mut),
      call U1_MJN "join_nested_mut_deref" [C_MJN.copied, PA_MJN.moved, PB_MJN.moved],
      ifthen C_MJN.copied
        (seq [
          CA_MJN.assign_to (A_MJN.copied.eq (i 10)),
          assert_ CA_MJN.copied,
          CB_MJN.assign_to (B_MJN.copied.eq (i 2)),
          assert_ CB_MJN.copied
        ])
        (seq [
          CA_MJN.assign_to (A_MJN.copied.eq (i 1)),
          assert_ CA_MJN.copied,
          CB_MJN.assign_to (B_MJN.copied.eq (i 10)),
          assert_ CB_MJN.copied
        ]),
      PA_MJN.assign_to (A_MJN.borrowed Mut),
      PB_MJN.assign_to (B_MJN.borrowed Mut),
      PD_MJN.assign_to (D_MJN.borrowed Mut),
      call U2_MJN "join_nested_mut_replace" [C_MJN.copied, PA_MJN.moved, PB_MJN.moved, PD_MJN.moved],
      CD_MJN.assign_to (D_MJN.copied.eq (i 20)),
      assert_ CD_MJN.copied,
      RET_MJN.assign_to D_MJN.copied,
      ret
    ] }

def joinNestedMutProg : LLBCSharp.SafeProg :=
  [LLBCSharp.SafeFunDecl.ofDecl joinNestedMutDerefDecl,
   LLBCSharp.SafeFunDecl.ofDecl joinNestedMutReplaceDecl,
   LLBCSharp.SafeFunDecl.ofDecl mainJoinNestedMutDecl]

#compile_llbc_prog joinNestedMutProg

#print join_nested_mut_deref
#print join_nested_mut_replace
#print main_join_nested_mut

section JoinNestedMutWP

theorem wp_join_nested_mut_deref {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (join_nested_mut_deref (c, x, y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun p' =>
          iprop(⌜p' = if c then (10, y) else (x, 10)⌝)))) := by
  dsimp only [join_nested_mut_deref]
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> erw [wpPure_ret] <;>
    imodintro <;> isplitr
  · ipureintro; trivial
  · erw [wpPure_ret]; ipureintro; rfl
  · ipureintro; trivial
  · erw [wpPure_ret]; ipureintro; rfl

theorem wp_join_nested_mut_replace {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) (x y z : Int) :
    ⊢@{IProp GF} wpPure ⊤ (join_nested_mut_replace (c, x, y, z))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun p' => iprop(⌜p' = (x, y, 20)⌝)))) := by
  dsimp only [join_nested_mut_replace]
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> erw [wpPure_ret] <;>
    imodintro <;> isplitr
  · ipureintro; trivial
  · erw [wpPure_ret]; ipureintro; rfl
  · ipureintro; trivial
  · erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_join_nested_mut {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (main_join_nested_mut c) (fun r => iprop(⌜r = 20⌝)) := by
  dsimp only [main_join_nested_mut]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
    wpPure ⊤ (res.2 ()) (fun p' => iprop(⌜p' = if c then (10, 2) else (1, 10)⌝)))))
  · iintro %res ⟨%hres, Hback⟩
    rcases res with ⟨_, back⟩
    cases c with
    | true =>
      simp only [↓reduceIte]
      wp_bind
      iapply wpWith_wand $$ [] Hback
      iintro %p' %hp'
      subst hp'
      simp only [↓reduceIte]
      wp_step_later
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun res2 => iprop(⌜res2.1 = ()⌝ ∗
        wpPure ⊤ (res2.2 ()) (fun p2' => iprop(⌜p2' = (10, 2, 20)⌝)))))
      · iintro %res2 ⟨%hres2, Hback2⟩
        rcases res2 with ⟨_, back2⟩
        wp_bind
        iapply wpWith_wand $$ [] Hback2
        iintro %p2' %hp2'
        subst hp2'
        simp only [↓reduceIte]
        erw [wpPure_ret]; ipureintro; rfl
      · change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (join_nested_mut_replace (true, 10, 2, 3)) _)
        iapply (wp_join_nested_mut_replace true 10 2 3)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_bind
      iapply wpWith_wand $$ [] Hback
      iintro %p' %hp'
      subst hp'
      simp only [↓reduceIte]
      wp_step_later
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun res2 => iprop(⌜res2.1 = ()⌝ ∗
        wpPure ⊤ (res2.2 ()) (fun p2' => iprop(⌜p2' = (1, 10, 20)⌝)))))
      · iintro %res2 ⟨%hres2, Hback2⟩
        rcases res2 with ⟨_, back2⟩
        wp_bind
        iapply wpWith_wand $$ [] Hback2
        iintro %p2' %hp2'
        subst hp2'
        simp only [↓reduceIte]
        erw [wpPure_ret]; ipureintro; rfl
      · change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (join_nested_mut_replace (false, 1, 10, 3)) _)
        iapply (wp_join_nested_mut_replace false 1 10 3)
  · iapply (wp_join_nested_mut_deref c 1 2)

end JoinNestedMutWP

end JoinNestedMut

/-! ## Section 4: `get` & `main_get_unchanged` / `main_get_replaced` -/

section GetNested

def S_GET   : TypedVar := Var.of "s" (.refMut rB (.refMut rA .int))
def R_GET   : TypedVar := Var.of "r" (.refMut rB .int)
def RET_GET : TypedVar := Var.of "ret" (.refMut rB .int)

def getDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "get"
        regions := [rB, rA]
        params := [S_GET.decl]
        locals := [R_GET.decl]
        retVar := RET_GET
        retTy := .refMut rB .int
        body := seq [
          R_GET.assign_to (S_GET.deref.deref.borrowed Mut),
          RET_GET.assign_to R_GET.moved,
          ret
        ] }
    remSlotTys := [(rA, [.int])] }

def A_MG  : TypedVar := Var.of "a" .int
def B_MG  : TypedVar := Var.of "b" .int
def PA_MG : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MG : TypedVar := Var.of "pb" (.refMut rA .int)
def PS_MG : TypedVar := Var.of "ps" (.refMut rB (.refMut rA .int))
def R_MG  : TypedVar := Var.of "r" (.refMut rB .int)
def C1_MG : TypedVar := Var.of "c1" .bool
def C2_MG : TypedVar := Var.of "c2" .bool
def RET_MG : TypedVar := Var.of "ret" .int

def mainGetUnchangedDecl : LLBC.FunDecl :=
  { name := "main_get_unchanged"
    regions := [rB, rA]
    params := []
    locals := [A_MG.decl, PA_MG.decl, PS_MG.decl, R_MG.decl, C1_MG.decl]
    retVar := RET_MG
    retTy := .int
    body := seq [
      A_MG.assign_to (i 1),
      PA_MG.assign_to (A_MG.borrowed Mut),
      PS_MG.assign_to (PA_MG.borrowed Mut),
      call R_MG "get" [PS_MG.moved],
      PA_MG.deref.assign_to (i 20),
      C1_MG.assign_to (A_MG.copied.eq (i 20)),
      assert_ C1_MG.copied,
      RET_MG.assign_to A_MG.copied,
      ret
    ] }

def mainGetReplacedDecl : LLBC.FunDecl :=
  { name := "main_get_replaced"
    regions := [rB, rA]
    params := []
    locals := [A_MG.decl, B_MG.decl, PA_MG.decl, PS_MG.decl, R_MG.decl, C1_MG.decl, C2_MG.decl]
    retVar := RET_MG
    retTy := .int
    body := seq [
      A_MG.assign_to (i 1),
      B_MG.assign_to (i 2),
      PA_MG.assign_to (A_MG.borrowed Mut),
      PS_MG.assign_to (PA_MG.borrowed Mut),
      call R_MG "get" [PS_MG.moved],
      R_MG.deref.assign_to (i 10),
      PA_MG.assign_to (B_MG.borrowed Mut),
      C1_MG.assign_to (A_MG.copied.eq (i 10)),
      assert_ C1_MG.copied,
      C2_MG.assign_to (B_MG.copied.eq (i 2)),
      assert_ C2_MG.copied,
      RET_MG.assign_to (A_MG.copied.add B_MG.copied),
      ret
    ] }

def getProg : LLBCSharp.SafeProg :=
  [getDecl, LLBCSharp.SafeFunDecl.ofDecl mainGetUnchangedDecl, LLBCSharp.SafeFunDecl.ofDecl mainGetReplacedDecl]

#compile_llbc_prog getProg

#print get
#print main_get_unchanged
#print main_get_replaced

section GetNestedWP

theorem wp_get {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (get x)
      (fun res => iprop(⌜res.1 = x⌝ ∗
        □ (∀ y, wpPure ⊤ (res.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
        □ (∀ y, wpPure ⊤ (res.2.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
        □ (∀ y, wpPure ⊤ (res.2.2.2 y) (fun r => iprop(⌜r = y⌝))))) := by
  dsimp only [get]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_get_unchanged {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_get_unchanged ()) (fun r => iprop(⌜r = 20⌝)) := by
  dsimp only [main_get_unchanged]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = 1⌝ ∗
    □ (∀ y, wpPure ⊤ (res.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
    □ (∀ y, wpPure ⊤ (res.2.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
    □ (∀ y, wpPure ⊤ (res.2.2.2 y) (fun r => iprop(⌜r = y⌝))))))
  · iintro %res ⟨%hres, #Hback, #Hback1, #Hback2⟩
    rcases res with ⟨r0, back, back_1, back_2⟩
    subst hres
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 1⌝)))
    · iintro %_ %_
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 20⌝)))
      · iintro %x %hx
        subst hx
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 20⌝)))
        · iintro %x' %hx'
          subst hx'
          simp only [↓reduceIte]
          erw [wpPure_ret]; ipureintro; rfl
        · iapply Hback2
      · iapply Hback1
    · iapply Hback
  · iapply (wp_get 1)

theorem wp_main_get_replaced {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_get_replaced ()) (fun r => iprop(⌜r = 12⌝)) := by
  dsimp only [main_get_replaced]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = 1⌝ ∗
    □ (∀ y, wpPure ⊤ (res.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
    □ (∀ y, wpPure ⊤ (res.2.2.1 y) (fun r => iprop(⌜r = y⌝))) ∗
    □ (∀ y, wpPure ⊤ (res.2.2.2 y) (fun r => iprop(⌜r = y⌝))))))
  · iintro %res ⟨%hres, #Hback, #Hback1, #Hback2⟩
    rcases res with ⟨r0, back, back_1, back_2⟩
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 10⌝)))
    · iintro %x %hx
      subst hx
      wp_bind
      iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 10⌝)))
      · iintro %x1 %hx1
        subst hx1
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 10⌝)))
        · iintro %x2 %hx2
          subst hx2
          simp only [↓reduceIte]
          erw [wpPure_ret]; ipureintro; rfl
        · iapply Hback2
      · iapply Hback1
    · iapply Hback
  · iapply (wp_get 1)

end GetNestedWP

end GetNested

/-! ## Section 5: `box_leak_mut` Callers (`main_leak`, `main_leak_direct`) -/

section BoxLeakMut

def boxLeakMutSig : LLBC.FunSig :=
  { name := "box_leak_mut"
    regions := [rB, rA]
    params := [("y", .refMut rA .int)]
    retTy := .refMut rB (.refMut rA .int) }

/-- Verified pure `ITree` semantic model matching `wrapFnToSemNested boxLeakMutSig.toSymbolicStub`:
    `eraseTyData (toSymbolicTy (.refMut rB (.refMut rA .int))) = .unit`.
    In `BoxLeakMut.lean` / `BoxLeakMutNested.lean`, the low-level `PL` forward call allocates
    a ghost heap cell and `back_b` / `pipe_a` / `main_a` pipe `gb_p` to the caller's `'a` slot. -/
def boxLeakMutStub :
    Int → ITree (BaseE ⊕ₑ SpecE) (Int × (Int → ITree (BaseE ⊕ₑ SpecE) Int) ×
      (Int → ITree (BaseE ⊕ₑ SpecE) Int) × (Int → ITree (BaseE ⊕ₑ SpecE) Int)) :=
  fun y => pure (y, (fun x => pure x), (fun x => pure x), (fun x => pure x))

def boxLeakExternEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("box_leak_mut", LLBCSharp.wrapFnToSemNested boxLeakMutSig.toSymbolicStub boxLeakMutStub)]
    fun _ => none

def A_ML  : TypedVar := Var.of "a" .int
def B_ML  : TypedVar := Var.of "b" .int
def PA_ML : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_ML : TypedVar := Var.of "pb" (.refMut rA .int)
def P_ML  : TypedVar := Var.of "p" (.refMut rB (.refMut rA .int))
def C1_ML : TypedVar := Var.of "c1" .bool
def C2_ML : TypedVar := Var.of "c2" .bool
def RET_ML : TypedVar := Var.of "ret" .int

def mainLeakDecl : LLBC.FunDecl :=
  { name := "main_leak"
    regions := [rB, rA]
    params := []
    locals := [A_ML.decl, B_ML.decl, PA_ML.decl, PB_ML.decl, P_ML.decl, C1_ML.decl, C2_ML.decl]
    retVar := RET_ML
    retTy := .int
    body := seq [
      A_ML.assign_to (i 1),
      B_ML.assign_to (i 2),
      PA_ML.assign_to (A_ML.borrowed Mut),
      call P_ML "box_leak_mut" [PA_ML.moved],
      PB_ML.assign_to (B_ML.borrowed Mut),
      P_ML.deref.assign_to PB_ML.moved,
      P_ML.deref.deref.assign_to (i 10),
      C1_ML.assign_to (A_ML.copied.eq (i 1)),
      assert_ C1_ML.copied,
      C2_ML.assign_to (B_ML.copied.eq (i 10)),
      assert_ C2_ML.copied,
      RET_ML.assign_to (A_ML.copied.add B_ML.copied),
      ret
    ] }

def mainLeakDirectDecl : LLBC.FunDecl :=
  { name := "main_leak_direct"
    regions := [rB, rA]
    params := []
    locals := [A_ML.decl, PA_ML.decl, P_ML.decl, C1_ML.decl]
    retVar := RET_ML
    retTy := .int
    body := seq [
      A_ML.assign_to (i 1),
      PA_ML.assign_to (A_ML.borrowed Mut),
      call P_ML "box_leak_mut" [PA_ML.moved],
      P_ML.deref.deref.assign_to (i 10),
      C1_ML.assign_to (A_ML.copied.eq (i 10)),
      assert_ C1_ML.copied,
      RET_ML.assign_to A_ML.copied,
      ret
    ] }

def leakSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mainLeakDecl, mainLeakDirectDecl] ++ [boxLeakMutSig.toSymbolicStub]

#compile_llbc (eff := SpecE) (fnEnv := boxLeakExternEnv)
  leakSymProg (LLBCSharp.toSymbolicFunDecl mainLeakDecl)

#compile_llbc (eff := SpecE) (fnEnv := boxLeakExternEnv)
  leakSymProg (LLBCSharp.toSymbolicFunDecl mainLeakDirectDecl)

#print main_leak
#print main_leak_direct

section BoxLeakMutWP

theorem wp_main_leak {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [HasMagicSpecs GF SpecE] :
    ⊢@{IProp GF} wpM ⊤ (main_leak ()) (fun r => iprop(⌜r = 11⌝)) := by
  dsimp only [main_leak, boxLeakMutStub]
  wp_step_later
  simp only [Int.reduceAdd, ↓reduceIte]
  dsimp only [wpM]; erw [wp_ret]; ipureintro; rfl

theorem wp_main_leak_direct {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [HasMagicSpecs GF SpecE] :
    ⊢@{IProp GF} wpM ⊤ (main_leak_direct ()) (fun r => iprop(⌜r = 10⌝)) := by
  dsimp only [main_leak_direct]
  wp_step_later
  simp only [↓reduceIte]
  dsimp only [wpM]; erw [wp_ret]; ipureintro; rfl

end BoxLeakMutWP

end BoxLeakMut

/-! ## Section 6: `id_nested<'b, 'a>` & `main_id_nested` -/

section IdNested

def X_IDN   : TypedVar := Var.of "x" (.refMut rB (.refMut rA .int))
def RET_IDN : TypedVar := Var.of "ret" (.refMut rB (.refMut rA .int))

def idNestedDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "id_nested"
        regions := [rB, rA]
        params := [X_IDN.decl]
        locals := []
        retVar := RET_IDN
        retTy := .refMut rB (.refMut rA .int)
        body := seq [
          RET_IDN.assign_to X_IDN.moved,
          ret
        ] }
    remSlotTys := [] }

def A_MIDN   : TypedVar := Var.of "a" .int
def B_MIDN   : TypedVar := Var.of "b" .int
def PA_MIDN  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MIDN  : TypedVar := Var.of "pb" (.refMut rA .int)
def PX_MIDN  : TypedVar := Var.of "px" (.refMut rB (.refMut rA .int))
def R_MIDN   : TypedVar := Var.of "r" (.refMut rB (.refMut rA .int))
def C1_MIDN  : TypedVar := Var.of "c1" .bool
def C2_MIDN  : TypedVar := Var.of "c2" .bool
def RET_MIDN : TypedVar := Var.of "ret" .int

def mainIdNestedDecl : LLBC.FunDecl :=
  { name := "main_id_nested"
    regions := [rB, rA]
    params := []
    locals := [A_MIDN.decl, B_MIDN.decl, PA_MIDN.decl, PB_MIDN.decl, PX_MIDN.decl,
      R_MIDN.decl, C1_MIDN.decl, C2_MIDN.decl]
    retVar := RET_MIDN
    retTy := .int
    body := seq [
      A_MIDN.assign_to (i 10),
      B_MIDN.assign_to (i 20),
      PA_MIDN.assign_to (A_MIDN.borrowed Mut),
      PB_MIDN.assign_to (B_MIDN.borrowed Mut),
      PX_MIDN.assign_to (PA_MIDN.borrowed Mut),
      call R_MIDN "id_nested" [PX_MIDN.moved],
      R_MIDN.deref.assign_to PB_MIDN.moved,
      R_MIDN.deref.deref.assign_to (i 30),
      C1_MIDN.assign_to (A_MIDN.copied.eq (i 10)),
      assert_ C1_MIDN.copied,
      C2_MIDN.assign_to (B_MIDN.copied.eq (i 30)),
      assert_ C2_MIDN.copied,
      RET_MIDN.assign_to (A_MIDN.copied.add B_MIDN.copied),
      ret
    ] }

def idNestedProg : LLBCSharp.SafeProg := [idNestedDecl, LLBCSharp.SafeFunDecl.ofDecl mainIdNestedDecl]

#compile_llbc_prog idNestedProg

#print id_nested
#print main_id_nested

section IdNestedWP

theorem wp_id_nested {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_nested x)
      (fun res => iprop(⌜res.1 = x⌝ ∗
        □ (∀ y, wpPure ⊤ (res.2.1 y) (fun r => iprop(⌜r = (y, y)⌝))) ∗
        □ (∀ p, wpPure ⊤ (res.2.2.1 p) (fun r => iprop(⌜r = p.1⌝))) ∗
        □ (∀ y, wpPure ⊤ (res.2.2.2 y) (fun r => iprop(⌜r = y⌝))))) := by
  dsimp only [id_nested]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %p; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %y; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_id_nested {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_id_nested ()) (fun r => iprop(⌜r = 40⌝)) := by
  dsimp only [main_id_nested]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = 10⌝ ∗
      □ (∀ y, wpPure ⊤ (res.2.1 y) (fun r => iprop(⌜r = (y, y)⌝))) ∗
      □ (∀ p, wpPure ⊤ (res.2.2.1 p) (fun r => iprop(⌜r = p.1⌝))) ∗
      □ (∀ y, wpPure ⊤ (res.2.2.2 y) (fun r => iprop(⌜r = y⌝))))))
  · iintro %res ⟨%hres, #Hback, #Hrem, #Hout⟩
    rcases res with ⟨r₀, back, back_1, back_2⟩
    dsimp only at hres
    subst hres
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun r => iprop(⌜r = (30, 30)⌝)))
    · iintro %p₁ %hp₁
      rcases p₁ with ⟨a₁, b₁⟩
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun r => iprop(⌜r = (a₁, b₁).fst⌝)))
      · iintro %x₁ %hx₁; dsimp only at hx₁; subst hx₁
        rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun r => iprop(⌜r = 10⌝)))
        · iintro %x₂ %hx₂; subst hx₂
          simp only [↓reduceIte]
          erw [wpPure_ret]; ipureintro; rfl
        · ispecialize Hout $$ %10; iexact Hout
      · ispecialize Hrem $$ %(a₁, b₁)
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_1 (a₁, b₁)) _)
        iexact Hrem
    · ispecialize Hback $$ %30; iexact Hback
  · iapply (wp_id_nested 10)

end IdNestedWP

end IdNested

/-! ## Section 7: `rebor_pair_swap_tuple<'b, 'a>` & `main_rebor_pair_swap_tuple` -/

section ReborPairSwapTuple

def TupleRefRef : Ty := .pair (.refMut rB (.refMut rA .int)) (.refMut rB (.refMut rA .int))

def S_RPST   : TypedVar := Var.of "s" TupleRefRef
def Y_RPST   : TypedVar := Var.of "y" (.refMut rA .int)
def RET_RPST : TypedVar := Var.of "ret" (.refMut rB (.refMut rA .int))

def reborPairSwapTupleDecl : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := "rebor_pair_swap_tuple"
        regions := [rB, rA]
        params := [S_RPST.decl, Y_RPST.decl]
        locals := []
        retVar := RET_RPST
        retTy := .refMut rB (.refMut rA .int)
        body := seq [
          (S_RPST.field Snd).deref.assign_to Y_RPST.moved,
          RET_RPST.assign_to ((S_RPST.field Fst).deref.borrowed Mut),
          ret
        ] }
    remSlotTys := [(rA, [.int])] }

def A_MRPST   : TypedVar := Var.of "a" .int
def B_MRPST   : TypedVar := Var.of "b" .int
def C_MRPST   : TypedVar := Var.of "c" .int
def PA_MRPST  : TypedVar := Var.of "pa" (.refMut rA .int)
def PB_MRPST  : TypedVar := Var.of "pb" (.refMut rA .int)
def PC_MRPST  : TypedVar := Var.of "pc" (.refMut rA .int)
def P1_MRPST  : TypedVar := Var.of "p1" (.refMut rB (.refMut rA .int))
def P2_MRPST  : TypedVar := Var.of "p2" (.refMut rB (.refMut rA .int))
def S_MRPST   : TypedVar := Var.of "s" TupleRefRef
def R_MRPST   : TypedVar := Var.of "r" (.refMut rB (.refMut rA .int))
def C1_MRPST  : TypedVar := Var.of "c1" .bool
def C2_MRPST  : TypedVar := Var.of "c2" .bool
def C3_MRPST  : TypedVar := Var.of "c3" .bool
def T1_MRPST  : TypedVar := Var.of "t1" .int
def RET_MRPST : TypedVar := Var.of "ret" .int

def mainReborPairSwapTupleDecl : LLBC.FunDecl :=
  { name := "main_rebor_pair_swap_tuple"
    regions := [rB, rA]
    params := []
    locals := [A_MRPST.decl, B_MRPST.decl, C_MRPST.decl,
      PA_MRPST.decl, PB_MRPST.decl, PC_MRPST.decl,
      P1_MRPST.decl, P2_MRPST.decl, S_MRPST.decl, R_MRPST.decl,
      C1_MRPST.decl, C2_MRPST.decl, C3_MRPST.decl, T1_MRPST.decl]
    retVar := RET_MRPST
    retTy := .int
    body := seq [
      A_MRPST.assign_to (i 1),
      B_MRPST.assign_to (i 2),
      C_MRPST.assign_to (i 3),
      PA_MRPST.assign_to (A_MRPST.borrowed Mut),
      PB_MRPST.assign_to (B_MRPST.borrowed Mut),
      PC_MRPST.assign_to (C_MRPST.borrowed Mut),
      P1_MRPST.assign_to (PA_MRPST.borrowed Mut),
      P2_MRPST.assign_to (PB_MRPST.borrowed Mut),
      S_MRPST.assign_to (p P1_MRPST.moved P2_MRPST.moved),
      call R_MRPST "rebor_pair_swap_tuple" [S_MRPST.moved, PC_MRPST.moved],
      R_MRPST.deref.deref.assign_to (i 10),
      PB_MRPST.deref.assign_to (i 20),
      C1_MRPST.assign_to (A_MRPST.copied.eq (i 10)),
      assert_ C1_MRPST.copied,
      C2_MRPST.assign_to (B_MRPST.copied.eq (i 2)),
      assert_ C2_MRPST.copied,
      C3_MRPST.assign_to (C_MRPST.copied.eq (i 20)),
      assert_ C3_MRPST.copied,
      T1_MRPST.assign_to (A_MRPST.copied.add B_MRPST.copied),
      RET_MRPST.assign_to (T1_MRPST.copied.add C_MRPST.copied),
      ret
    ] }

def reborPairSwapTupleProg : LLBCSharp.SafeProg :=
  [reborPairSwapTupleDecl, LLBCSharp.SafeFunDecl.ofDecl mainReborPairSwapTupleDecl]

#compile_llbc_prog reborPairSwapTupleProg

#print rebor_pair_swap_tuple
#print main_rebor_pair_swap_tuple

section ReborPairSwapTupleWP

theorem wp_rebor_pair_swap_tuple {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (s0 s1 y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_pair_swap_tuple ((s0, s1), y))
      (fun res => iprop(⌜res.1 = s0⌝ ∗
        □ (∀ z, wpPure ⊤ (res.2.1 z) (fun p' => iprop(⌜p' = (z, y, z)⌝))) ∗
        □ (∀ q, wpPure ⊤ (res.2.2.1 q) (fun rem => iprop(⌜rem = (q.1, q.2.1)⌝))) ∗
        □ (∀ p, wpPure ⊤ (res.2.2.2 p) (fun out => iprop(⌜out = (p.2, p.1, s1)⌝))))) := by
  dsimp only [rebor_pair_swap_tuple]
  erw [wpPure_ret]
  imodintro
  isplitr; · ipureintro; rfl
  isplitr; · (imodintro; iintro %z; erw [wpPure_ret]; ipureintro; rfl)
  isplitr; · (imodintro; iintro %q; erw [wpPure_ret]; ipureintro; rfl)
  imodintro; iintro %p; erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_rebor_pair_swap_tuple {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_pair_swap_tuple ()) (fun r => iprop(⌜r = 32⌝)) := by
  dsimp only [main_rebor_pair_swap_tuple]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => iprop(⌜res.1 = 1⌝ ∗
      □ (∀ z, wpPure ⊤ (res.2.1 z) (fun p' => iprop(⌜p' = (z, 3, z)⌝))) ∗
      □ (∀ q, wpPure ⊤ (res.2.2.1 q) (fun rem => iprop(⌜rem = (q.1, q.2.1)⌝))) ∗
      □ (∀ p, wpPure ⊤ (res.2.2.2 p) (fun out => iprop(⌜out = (p.2, p.1, 2)⌝))))))
  · iintro %res ⟨%hres, #Hback, #Hrem, #Hout⟩
    rcases res with ⟨_, back, back_1, back_2⟩
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun p' => iprop(⌜p' = (10, 3, 10)⌝)))
    · iintro %p₁ %hp₁
      rcases p₁ with ⟨a₁, b₁, c₁⟩
      wp_bind
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun rem => iprop(⌜rem = ((a₁, (20 : Int), c₁).fst, (a₁, (20 : Int), c₁).snd.fst)⌝)))
      · iintro %q₁ %hq₁
        rcases q₁ with ⟨x₁, x₂⟩
        wp_bind
        iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
          (Φ₁ := fun out => iprop(⌜out = ((x₁, x₂).snd, (x₁, x₂).fst, 2)⌝)))
        · iintro %o₁ %ho₁; dsimp only at ho₁; subst ho₁
          rcases Prod.mk.inj hp₁ with ⟨rfl, hp₁'⟩
          rcases Prod.mk.inj hp₁' with ⟨rfl, rfl⟩
          dsimp only at hq₁
          rcases Prod.mk.inj hq₁ with ⟨rfl, rfl⟩
          simp only [↓reduceIte]
          erw [wpPure_ret]; ipureintro; rfl
        · ispecialize Hout $$ %(x₁, x₂)
          change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_2 (x₁, x₂)) _)
          iexact Hout
      · ispecialize Hrem $$ %(a₁, (20 : Int), c₁)
        change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back_1 (a₁, (20 : Int), c₁)) _)
        iexact Hrem
    · ispecialize Hback $$ %10; iexact Hback
  · iapply (wp_rebor_pair_swap_tuple 1 2 3)

end ReborPairSwapTupleWP

end ReborPairSwapTuple

end LeanDev.LLBC.NestedMutSwap
