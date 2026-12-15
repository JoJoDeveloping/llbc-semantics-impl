import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.Aoc2018Day03Part2Spec
import LeanDev.ITree.Iris.Tactics

/-!
# Advent of Code 2018 Day 03 Part 2 (`part2`) on Generic `Vec<Rect>`

End-to-end imperative `LLBC` implementation, universal `wpPure` correctness and OOB/panic-freedom
theorem (`wp_part2`), worked-example verification (`wp_main`), and closed `PL.Iris` `.NotStuck`
adequacy theorem (`main_aoc2018_day03_part2_adequate`) for Advent of Code 2018 Day 03 Part 2
(non-overlapping axis-aligned integer rectangle search) backed by the type-parametric heap-allocated
`VecLib` (`Vec<Rect>`, `Rect = Int × (Int × (Int × Int))`).
-/

namespace LeanDev.LLBC.Aoc2018Day03

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. `Vec<Rect>` Container & Extern Setup -/

section ExternSetup

/-- `LLBC` right-nested 4-tuple type `(Int, (Int, (Int, Int)))` representing `(x, y, w, h)`. -/
abbrev rectTy : LLBC.Ty := .pair .int (.pair .int (.pair .int .int))

/-- `LLBC` dynamic vector type `Vec<Rect>` instantiated from `VecLib.vecSpec`. -/
abbrev vecRectTy : LLBC.Ty := .adt (VecLib.vecSpec rectTy)

theorem validVecElem_rectTy : VecLib.ValidVecElem rectTy = Bool.true := rfl

theorem eraseTy_rectTy_eq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy rectTy) = Rect := rfl

theorem tyModel_rectTy_leanTy_eq :
    (VecLib.tyModel rectTy).LeanTy = Rect := rfl

theorem eraseTy_vecRectTy_eq :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecRectTy) = List Rect := rfl

@[simp]
theorem elemToModel_rectTy (r : Rect) : VecLib.elemToModel rectTy r = r := rfl

@[simp]
theorem modelToElem_rectTy (r : Rect) : VecLib.modelToElem rectTy r = r := rfl

@[simp]
theorem vecNewFnOf_rectTy (u_arg : Unit) :
    VecLib.vecNewFnOf rectTy "vec_new" u_arg = .ret ([] : List Rect) := rfl

@[simp]
theorem vecLenFnOf_rectTy (xs : List Rect) :
    VecLib.vecLenFnOf rectTy "vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  simp only [validVecElem_rectTy, ↓reduceDIte]
  rfl

@[simp]
theorem vecPushFnOf_rectTy (args : List Rect × Rect) :
    VecLib.vecPushFnOf rectTy "vec_push" args =
      .ret ((), fun _ : Unit => .ret (args.1 ++ [args.2])) := by
  rcases args with ⟨xs, r⟩
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  simp only [validVecElem_rectTy, ↓reduceDIte]
  rfl

@[simp]
theorem vecIndexFnOf_rectTy (args : List Rect × Int) :
    VecLib.vecIndexFnOf rectTy "vec_index" args =
      (if args.2 < 0 then ITree.unwind
       else match args.1[args.2.toNat]? with
         | none => ITree.unwind
         | some r => .ret r) := by
  rcases args with ⟨xs, idx⟩
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  simp only [validVecElem_rectTy, ↓reduceDIte]
  erw [cast_eq]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]; rfl
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? <;> rfl

@[simp]
theorem vecFreeFnOf_rectTy (xs : List Rect) :
    VecLib.vecFreeFnOf rectTy "vec_free" xs = .ret () := rfl

def vecNewRectFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Rect) :=
  fun _ => .ret []

def vecLenRectFn : List Rect → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def vecPushRectFn :
    List Rect × Rect →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Rect))) :=
  fun (xs, r) => .ret ((), fun _ => .ret (xs ++ [r]))

def vecIndexRectFn : List Rect × Int → ITree (BaseE ⊕ₑ EmptyE) Rect :=
  fun (xs, idx) =>
    if idx < 0 then ITree.unwind
    else Option.casesOn xs[idx.toNat]? ITree.unwind (fun r => .ret r)

def vecFreeRectFn : List Rect → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem vecNewFnOf_rectTy_eq : VecLib.vecNewFnOf rectTy "vec_new" = vecNewRectFn :=
  funext vecNewFnOf_rectTy

theorem vecLenFnOf_rectTy_eq : VecLib.vecLenFnOf rectTy "vec_len" = vecLenRectFn :=
  funext vecLenFnOf_rectTy

theorem vecPushFnOf_rectTy_eq : VecLib.vecPushFnOf rectTy "vec_push" = vecPushRectFn :=
  funext vecPushFnOf_rectTy

theorem vecIndexFnOf_rectTy_eq :
    VecLib.vecIndexFnOf rectTy "vec_index" = vecIndexRectFn := by
  funext args
  refine (vecIndexFnOf_rectTy args).trans ?_
  let xs : List Rect := args.1
  let idx : Int := args.2
  change (if idx < 0 then ITree.unwind
       else match xs[idx.toNat]? with
         | none => ITree.unwind
         | some r => .ret r) = vecIndexRectFn (xs, idx)
  dsimp only [vecIndexRectFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? <;> rfl

theorem vecFreeFnOf_rectTy_eq : VecLib.vecFreeFnOf rectTy "vec_free" = vecFreeRectFn :=
  funext vecFreeFnOf_rectTy

/-- External `Vec<Rect>` operations linked with `part2` and `main`. -/
abbrev externFuns : List (ExternFun EmptyE) :=
  [VecLib.vecNewExternOf rectTy,
   VecLib.vecLenExternOf rectTy,
   VecLib.vecPushExternOf rectTy,
   VecLib.vecIndexExternOf rectTy,
   VecLib.vecFreeExternOf rectTy]

end ExternSetup

/-! ## 2. Safe Borrow-Checked `LLBC` Declarations (`part2Decl` & `mainDecl`) -/

section Declarations

private abbrev rectX (pl : Place) : Operand := (pl.field Fst).copied
private abbrev rectY (pl : Place) : Operand := ((pl.field Snd).field Fst).copied
private abbrev rectW (pl : Place) : Operand := (((pl.field Snd).field Snd).field Fst).copied
private abbrev rectH (pl : Place) : Operand := (((pl.field Snd).field Snd).field Snd).copied

private abbrev rectLit (x y w h : Int) : Operand :=
  p (i x) (p (i y) (p (i w) (i h)))

private def RECTANGLES_VAR : TypedVar := Var.of "rectangles" (.ref 0 vecRectTy)
private def R_TMP_VAR : TypedVar := Var.of "r_tmp" (.ref 0 vecRectTy)
private def ELEM_REF_VAR : TypedVar := Var.of "elem_ref" (.ref 0 rectTy)
private def N_VAR : TypedVar := Var.of "n" .int
private def I_VAR : TypedVar := Var.of "i" .int
private def J_VAR : TypedVar := Var.of "j" .int
private def A_VAR : TypedVar := Var.of "a" rectTy
private def B_VAR : TypedVar := Var.of "b" rectTy
private def GOOD_VAR : TypedVar := Var.of "good" .bool
private def FOUND_VAR : TypedVar := Var.of "found" .bool
private def C_VAR : TypedVar := Var.of "c" .bool
private def END_VAR : TypedVar := Var.of "end_coord" .int
private def ID_VAR : TypedVar := Var.of "claim_id" .int
private def RET_PART2 : TypedVar := Var.of "ret" (.sum .unit .int)

/-- Faithful imperative `LLBC` translation of Rust `part2` (`2018/day03/src/main.rs:65-87`):
    searches `rectangles : &'0 Vec<Rect>` for the first claim `i` disjoint from all `j ≠ i`,
    returning `Right (i + 1)` (`Some(i + 1)`) if found, or `Left ()` (`None`) otherwise. -/
def part2Decl : LLBC.FunDecl := {
  name := "part2"
  regions := [0]
  params := [RECTANGLES_VAR.decl]
  locals := [R_TMP_VAR.decl, ELEM_REF_VAR.decl, N_VAR.decl,
             I_VAR.decl, J_VAR.decl, A_VAR.decl, B_VAR.decl, GOOD_VAR.decl,
             FOUND_VAR.decl, C_VAR.decl, END_VAR.decl, ID_VAR.decl]
  retVar := RET_PART2
  retTy := .sum .unit .int
  body := seq [
    R_TMP_VAR.assign_to (RECTANGLES_VAR.deref.borrowed Shr),
    call N_VAR "vec_len" [R_TMP_VAR.moved],
    FOUND_VAR.assign_to (b false),
    I_VAR.assign_to (i 0),
    looping (seq [
      C_VAR.assign_to (N_VAR.copied.le I_VAR.copied),
      ifthen C_VAR.copied
        (break_n 0)
        (seq [
          R_TMP_VAR.assign_to (RECTANGLES_VAR.deref.borrowed Shr),
          call ELEM_REF_VAR "vec_index" [R_TMP_VAR.moved, I_VAR.copied],
          A_VAR.assign_to ELEM_REF_VAR.deref.copied,
          GOOD_VAR.assign_to (b true),
          J_VAR.assign_to (i 0),
          looping (seq [
            C_VAR.assign_to (N_VAR.copied.le J_VAR.copied),
            ifthen C_VAR.copied
              (break_n 0)
              (seq [
                C_VAR.assign_to (I_VAR.copied.eq J_VAR.copied),
                ifthen C_VAR.copied
                  (seq [
                    J_VAR.assign_to (J_VAR.copied.add (i 1)),
                    continue_n 0
                  ])
                  (seq [
                    R_TMP_VAR.assign_to (RECTANGLES_VAR.deref.borrowed Shr),
                    call ELEM_REF_VAR "vec_index" [R_TMP_VAR.moved, J_VAR.copied],
                    B_VAR.assign_to ELEM_REF_VAR.deref.copied,
                    END_VAR.assign_to ((rectX A_VAR).add (rectW A_VAR)),
                    C_VAR.assign_to (END_VAR.copied.le (rectX B_VAR)),
                    ifthen C_VAR.copied
                      (seq [J_VAR.assign_to (J_VAR.copied.add (i 1)), continue_n 0])
                      (seq [
                        END_VAR.assign_to ((rectX B_VAR).add (rectW B_VAR)),
                        C_VAR.assign_to (END_VAR.copied.le (rectX A_VAR)),
                        ifthen C_VAR.copied
                          (seq [J_VAR.assign_to (J_VAR.copied.add (i 1)), continue_n 0])
                          (seq [
                            END_VAR.assign_to ((rectY A_VAR).add (rectH A_VAR)),
                            C_VAR.assign_to (END_VAR.copied.le (rectY B_VAR)),
                            ifthen C_VAR.copied
                              (seq [J_VAR.assign_to (J_VAR.copied.add (i 1)), continue_n 0])
                              (seq [
                                END_VAR.assign_to ((rectY B_VAR).add (rectH B_VAR)),
                                C_VAR.assign_to (END_VAR.copied.le (rectY A_VAR)),
                                ifthen C_VAR.copied
                                  (seq [J_VAR.assign_to (J_VAR.copied.add (i 1)), continue_n 0])
                                  (seq [GOOD_VAR.assign_to (b false), break_n 0])
                              ])
                          ])
                      ])
                  ])
              ])
          ]),
          ifthen GOOD_VAR.copied
            (seq [
              ID_VAR.assign_to (I_VAR.copied.add (i 1)),
              RET_PART2.assign_to (r ID_VAR.moved .unit),
              FOUND_VAR.assign_to (b true),
              break_n 0
            ])
            (seq [
              I_VAR.assign_to (I_VAR.copied.add (i 1)),
              continue_n 0
            ])
        ])
    ]),
    ifthen FOUND_VAR.copied
      ret
      (seq [
        RET_PART2.assign_to (l u .int),
        ret
      ])
  ]
}

private def RECTS_MAIN : TypedVar := Var.of "rects" vecRectTy
private def M_MAIN : TypedVar := Var.of "m" (.refMut 0 vecRectTy)
private def S_MAIN : TypedVar := Var.of "s" (.ref 0 vecRectTy)
private def U_MAIN : TypedVar := Var.of "u_tmp" .unit
private def ANS_MAIN : TypedVar := Var.of "ans" (.sum .unit .int)
private def ID_MAIN : TypedVar := Var.of "id" .int
private def C_MAIN : TypedVar := Var.of "c" .bool
private def RET_MAIN : TypedVar := Var.of "ret" .unit

/-- Closed AoC 2018 Day 03 Part 2 worked-example driver:
    allocates `Vec<Rect>`, pushes `#1 @ 1,3: 4x4`, `#2 @ 3,1: 4x4`, `#3 @ 5,5: 2x2`,
    calls `part2(&rects)`, verifies `Some(3)` via `.matchSum`, frees `rects`, and returns `()`. -/
def mainDecl : LLBC.FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [RECTS_MAIN.decl, M_MAIN.decl, S_MAIN.decl, U_MAIN.decl,
             ANS_MAIN.decl, ID_MAIN.decl, C_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RECTS_MAIN "vec_new" [],
    M_MAIN.assign_to (RECTS_MAIN.borrowed Mut),
    call U_MAIN "vec_push" [M_MAIN.moved, rectLit 1 3 4 4],
    M_MAIN.assign_to (RECTS_MAIN.borrowed Mut),
    call U_MAIN "vec_push" [M_MAIN.moved, rectLit 3 1 4 4],
    M_MAIN.assign_to (RECTS_MAIN.borrowed Mut),
    call U_MAIN "vec_push" [M_MAIN.moved, rectLit 5 5 2 2],
    S_MAIN.assign_to (RECTS_MAIN.borrowed Shr),
    call ANS_MAIN "part2" [S_MAIN.moved],
    matchon ANS_MAIN.toPlace
      panic
      (seq [
        ID_MAIN.assign_to (ANS_MAIN.field Right |>.copied),
        C_MAIN.assign_to (ID_MAIN.copied.eq (i 3)),
        assert_ C_MAIN.copied
      ]),
    call U_MAIN "vec_free" [RECTS_MAIN.moved],
    RET_MAIN.assign_to u,
    ret
  ]
}

abbrev safeFuns : LLBC.Prog := [part2Decl, mainDecl]

abbrev symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

set_option maxRecDepth 2048 in
set_option synthInstance.maxSize 2048 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf rectTy).toSymbolicStub vecLenRectFn),
      ("vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf rectTy).toSymbolicStub vecIndexRectFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl part2Decl)

set_option maxRecDepth 2048 in
set_option synthInstance.maxSize 2048 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("part2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2Decl) part2),
      ("vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf rectTy).toSymbolicStub vecNewRectFn),
      ("vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf rectTy).toSymbolicStub vecPushRectFn),
      ("vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf rectTy).toSymbolicStub vecFreeRectFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("part2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2Decl) part2),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    fun _ => none

def linkedProg : LinkedProg EmptyE := {
  externFuns := externFuns
  safeFuns := safeFuns
  safeFnEnv := safeFnEnv
  adtEnv := fun {_ _ _} => VecLib.vecAdtEnv
  adtEnv_wf := fun {_ _ _} => VecLib.vecAdtEnv_wf
}

end Declarations

/-! ## 3. Universal Algorithmic & Panic-Freedom Proofs (`wp_part2` & `wp_main`) -/

section WPSpecs

private theorem ite_pos_head {α : Type _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · contradiction

private theorem ite_neg_head {α : Type _} {c : Prop} [Decidable c] (hc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  split
  · contradiction
  · rfl

private theorem bind_ret_head {A B : Type} (x : A)
    (k : A → ITree (BaseE ⊕ₑ EmptyE) B) :
    ITree.bind (ITree.ret x) k = k x :=
  ITree.bind_ret x k

private theorem bind_ret_sum_rec_inl {A B R : Type}
    (x : A) (fl : A → ITree (BaseE ⊕ₑ EmptyE) R) (fr : B → ITree (BaseE ⊕ₑ EmptyE) R) :
    ITree.bind (ITree.ret (Sum.inl x : A ⊕ B))
      (fun s => Sum.rec (motive := fun _ => ITree (BaseE ⊕ₑ EmptyE) R) fl fr s) = fl x :=
  ITree.bind_ret (Sum.inl x) _

private theorem vecLenRectFn_eq_ret (rects : List Rect) :
    vecLenRectFn rects = ITree.ret (rects.length : Int) := rfl

private theorem vecIndexRectFn_catchUnwind_ok (rects : List Rect) {idx : Int}
    (h0 : 0 ≤ idx) (hlt : idx < (rects.length : Int)) :
    (vecIndexRectFn (rects, idx)).catchUnwind =
      .ret (.inl (rects[idx.toNat]'(int_toNat_lt_of_lt h0 hlt))) := by
  dsimp only [vecIndexRectFn]
  have hnot_neg : ¬ (idx < 0) := by omega
  have hlt_nat : idx.toNat < rects.length := int_toNat_lt_of_lt h0 hlt
  simp only [hnot_neg, ↓reduceIte, List.getElem?_eq_getElem hlt_nat]
  exact LeanDev.ITree.catchUnwind_ret _

private theorem wp_pure_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (v : R) (Φ : R → IProp GF) :
    Φ v ⊢ ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ (pure v) Φ := by
  change Φ v ⊢ ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ (ITree.ret v) Φ
  erw [ITree.Iris.wp_ret]
  iintro H; imodintro; iexact H

private theorem wp_return_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (v : R) (Φ : R → IProp GF) :
    Φ v ⊢ ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ (do return v) Φ :=
  wp_pure_ret v Φ

private theorem wp_ite_pos {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} {c : Prop} [Decidable c] (hc : c)
    (t e : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ t Φ ⊢
      ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ (if c then t else e) Φ := by
  rw [ite_pos_head hc]

private theorem wp_ite_neg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} {c : Prop} [Decidable c] (hc : ¬ c)
    (t e : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ e Φ ⊢
      ITree.Iris.wp (E := EmptyE) MagicSpecs.empty ⊤ (if c then t else e) Φ := by
  rw [ite_neg_head hc]

private theorem wpPure_later_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]; imodintro; inext; exact h

private theorem wpPure_catchUnwind {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {α : Type} (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
    (ht : ⊢@{IProp GF} wpPure ⊤ t (fun x => iprop(⌜Q x⌝)))
    (Φ : α ⊕ PUnit → IProp GF) :
    (∀ x, ⌜Q x⌝ -∗ Φ (.inl x)) ⊢ wpPure ⊤ t.catchUnwind Φ := by
  dsimp only [wpPure, ITree.Iris.wp, ITree.Iris.wpWith] at ht ⊢
  rw [ITree.Iris.wpWithAbort_catchUnwind_eq]
  iintro HΦ
  ihave Ht := ht
  iapply (ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [HΦ] Ht
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro %x %hx; imodintro; iapply HΦ; ipureintro; exact hx

private theorem wp_loop_inv_apply {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ ITree.Iris.wp MagicSpecs.empty ⊤ (body a)
      (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) :
    ⊢ ITree.Iris.wp MagicSpecs.empty ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

private abbrev OuterSt : Type :=
  (Bool × Int × Int × List Rect × Int × Int × List Rect) × LLBCSharp.BackClosure EmptyE

/-- Universal correctness and OOB/panic-freedom theorem for `part2`:
    for every list `rects : List Rect` of valid rectangles (`0 < w` and `0 < h`),
    `part2 rects` never panics or accesses out-of-bounds indices and returns `part2Spec rects`. -/
theorem wp_part2 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (rects : List Rect) (hvalid : ∀ r ∈ rects, ValidRect r) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (part2 rects)
      (fun res => iprop(⌜res = part2Spec rects⌝)) := by
  unfold part2 ITree.Iris.wpPure
  rw [ITree.Iris.wp_later]; imodintro; iintro !>
  rw [vecLenRectFn_eq_ret, bind_ret_head]
  iapply ITree.Iris.wp_bind
  let I_outer : OuterSt → IProp GF := fun a =>
    iprop(⌜a.1.1 = false ∧
      0 ≤ a.1.2.1 ∧ a.1.2.1 ≤ (rects.length : Int) ∧
      a.1.2.2.1 = (rects.length : Int) ∧
      a.1.2.2.2.1 = rects ∧
      a.1.2.2.2.2.2.2 = rects ∧
      (∀ i' < a.1.2.1.toNat, ¬ IsNonOverlappingClaim rects i')⌝)
  iapply (ITree.Iris.wp_wand (Φ₁ := fun b =>
    iprop(⌜match b with
      | .inl _ => False
      | .inr (.inl val) => val.1.2.2.2.2.2.2.2.2.2.1 = part2Spec rects
      | .inr (.inr (.inl _)) => False
      | .inr (.inr (.inr _)) => part2Spec rects = .inl ()⌝)))
  · iintro %b %hb
    rcases b with b1 | b2 | b3 | b4
    · exact False.elim hb
    · dsimp only at hb ⊢
      erw [ITree.Iris.wp_ret]; imodintro; ipureintro; exact hb
    · exact False.elim hb
    · dsimp only at hb ⊢
      erw [ITree.Iris.wp_ret]; imodintro; ipureintro; exact hb.symm
  · istop
    refine wp_loop_inv_apply I_outer _ _ _ ?_ ?_
    · iintro %a ⟨%hfound, %hi0, %hile, %hn, %hr1, %hr2, %hinv_i⟩
      by_cases hcond : a.1.2.2.1 ≤ a.1.2.1
      · rw [ite_pos_head hcond]
        iapply wp_pure_ret; ipureintro
        have hi_eq : a.1.2.1.toNat = rects.length := by omega
        rw [hi_eq] at hinv_i
        exact outerLoop_done_eq_part2Spec rects hvalid hinv_i
      · rw [ite_neg_head hcond, ITree.Iris.wp_later]; imodintro; iintro !>
        have hi_lt : a.1.2.1 < (rects.length : Int) := by omega
        have hi_nat : a.1.2.1.toNat < rects.length := int_toNat_lt_of_lt hi0 hi_lt
        rw [hr1, vecIndexRectFn_catchUnwind_ok rects hi0 hi_lt, bind_ret_sum_rec_inl]
        iapply ITree.Iris.wp_bind
        istop
        refine wp_loop_inv_apply
          (fun s => iprop(⌜s.1.1 = (rects[a.1.2.1.toNat]'hi_nat) ∧
            s.1.2.2.2.1 = false ∧
            s.1.2.2.2.2.2.1 = a.1.2.1 ∧
            0 ≤ s.1.2.2.2.2.2.2.1 ∧ s.1.2.2.2.2.2.2.1 ≤ (rects.length : Int) ∧
            s.1.2.2.2.2.2.2.2.1 = (rects.length : Int) ∧
            s.1.2.2.2.2.2.2.2.2.1 = rects ∧
            s.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = rects ∧
            (∀ j' (hj'_len : j' < rects.length), j' < s.1.2.2.2.2.2.2.1.toNat →
              j' ≠ a.1.2.1.toNat →
              rectsDisjoint (rects[a.1.2.1.toNat]'hi_nat) (rects[j']'hj'_len))⌝))
          _ _ _ ?_ ?_
        · iintro %s ⟨%hs_a, %hs_fd, %hs_i, %hs_j0, %hs_jle, %hs_n, %hs_r1, %hs_r2, %hs_inv⟩
          by_cases hj_cond : s.1.2.2.2.2.2.2.2.1 ≤ s.1.2.2.2.2.2.2.1
          · rw [ite_pos_head hj_cond]
            iapply wp_pure_ret
            iapply wp_pure_ret
            ipureintro
            have hj_eq : s.1.2.2.2.2.2.2.1.toNat = rects.length := by omega
            have hinv_done : ∀ j' (hj' : j' < rects.length), j' ≠ a.1.2.1.toNat →
                rectsDisjoint (rects[a.1.2.1.toNat]'hi_nat) (rects[j']'hj') :=
              fun j' hj' hne => hs_inv j' hj' (by omega) hne
            have hclaim : IsNonOverlappingClaim rects a.1.2.1.toNat :=
              innerLoop_done_claim rects hi_nat hinv_done
            have hspec := outerLoop_found_eq_part2Spec rects hvalid hinv_i hclaim
            rw [natCast_toNat_eq hi0, ← hs_i] at hspec
            exact hspec.symm
          · rw [ite_neg_head hj_cond]
            have hj_lt : s.1.2.2.2.2.2.2.1 < (rects.length : Int) := by omega
            have hj_nat : s.1.2.2.2.2.2.2.1.toNat < rects.length :=
              int_toNat_lt_of_lt hs_j0 hj_lt
            have hj1_0 : 0 ≤ s.1.2.2.2.2.2.2.1 + 1 := by omega
            have hj1_le : s.1.2.2.2.2.2.2.1 + 1 ≤ (rects.length : Int) := by omega
            have hs_inv_j : ∀ j' (hj' : j' < s.1.2.2.2.2.2.2.1.toNat), j' ≠ a.1.2.1.toNat →
                rectsDisjoint (rects[a.1.2.1.toNat]'hi_nat) (rects[j']'(by omega)) :=
              fun j' hj' hne => hs_inv j' (by omega) hj' hne
            have step_sep :
                sepAxisBool (rects[a.1.2.1.toNat]'hi_nat)
                  (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat) = true →
                ∀ j' (hj'_len : j' < rects.length), j' < (s.1.2.2.2.2.2.2.1 + 1).toNat →
                  j' ≠ a.1.2.1.toNat →
                  rectsDisjoint (rects[a.1.2.1.toNat]'hi_nat) (rects[j']'hj'_len) := by
              intro hsep j' _ hj' hne
              rw [toNat_add_one hs_j0] at hj'
              exact innerLoop_step_sepAxis_true rects hi_nat hj_nat hs_inv_j hsep j' hj' hne
            by_cases hij_eq : s.1.2.2.2.2.2.1 = s.1.2.2.2.2.2.2.1
            · rw [ite_pos_head hij_eq]
              iapply wp_pure_ret; inext; ipureintro
              refine ⟨hs_a, hs_fd, hs_i, hj1_0, hj1_le, hs_n, hs_r1, hs_r2, ?_⟩
              change ∀ j' (hj'_len : j' < rects.length), j' < (s.1.2.2.2.2.2.2.1 + 1).toNat →
                j' ≠ a.1.2.1.toNat →
                rectsDisjoint (rects[a.1.2.1.toNat]'hi_nat) (rects[j']'hj'_len)
              intro j' _ hj' hne
              rw [toNat_add_one hs_j0] at hj'
              have hji_nat : s.1.2.2.2.2.2.2.1.toNat = a.1.2.1.toNat := by omega
              exact innerLoop_step_eq rects hi_nat hj_nat hs_inv_j hji_nat j' hj' hne
            · rw [ite_neg_head hij_eq, ITree.Iris.wp_later]; imodintro; iintro !>
              rw [hs_r1, vecIndexRectFn_catchUnwind_ok rects hs_j0 hj_lt, bind_ret_sum_rec_inl]
              by_cases hax1 : s.1.1.1 + s.1.1.2.2.1 ≤ (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).1
              · iapply (wp_ite_pos hax1)
                iapply wp_pure_ret; inext; ipureintro
                refine ⟨hs_a, hs_fd, hs_i, hj1_0, hj1_le, hs_n, rfl, hs_r2,
                  step_sep (sepAxisBool_eq_true_of_axis1 ?_)⟩
                dsimp only [Rect.x, Rect.w]; rw [← hs_a]; exact hax1
              · iapply (wp_ite_neg hax1)
                by_cases hax2 : (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).1 +
                    (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).2.2.1 ≤ s.1.1.1
                · iapply (wp_ite_pos hax2)
                  iapply wp_pure_ret; inext; ipureintro
                  refine ⟨hs_a, hs_fd, hs_i, hj1_0, hj1_le, hs_n, rfl, hs_r2,
                    step_sep (sepAxisBool_eq_true_of_axis2 ?_)⟩
                  dsimp only [Rect.x, Rect.w]; rw [← hs_a]; exact hax2
                · iapply (wp_ite_neg hax2)
                  by_cases hax3 : s.1.1.2.1 + s.1.1.2.2.2 ≤
                      (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).2.1
                  · iapply (wp_ite_pos hax3)
                    iapply wp_pure_ret; inext; ipureintro
                    refine ⟨hs_a, hs_fd, hs_i, hj1_0, hj1_le, hs_n, rfl, hs_r2,
                      step_sep (sepAxisBool_eq_true_of_axis3 ?_)⟩
                    dsimp only [Rect.y, Rect.h]; rw [← hs_a]; exact hax3
                  · iapply (wp_ite_neg hax3)
                    by_cases hax4 : (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).2.1 +
                        (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat).2.2.2 ≤ s.1.1.2.1
                    · iapply (wp_ite_pos hax4)
                      iapply wp_pure_ret; inext; ipureintro
                      refine ⟨hs_a, hs_fd, hs_i, hj1_0, hj1_le, hs_n, rfl, hs_r2,
                        step_sep (sepAxisBool_eq_true_of_axis4 ?_)⟩
                      dsimp only [Rect.y, Rect.h]; rw [← hs_a]; exact hax4
                    · iapply (wp_ite_neg hax4)
                      iapply wp_pure_ret
                      repeat (iapply ITree.Iris.wp_bind; first | iapply wp_pure_ret | iapply wp_return_ret)
                      first | iapply wp_pure_ret | iapply wp_return_ret
                      inext; ipureintro
                      have hi1_0 : 0 ≤ s.1.2.2.2.2.2.1 + 1 := by omega
                      have hi1_le : s.1.2.2.2.2.2.1 + 1 ≤ (rects.length : Int) := by omega
                      refine ⟨by first | exact rfl | exact hs_fd, hi1_0, hi1_le,
                        by first | exact rfl | exact hs_n,
                        by first | exact rfl | exact hs_r1,
                        by first | exact rfl | exact hs_r2, ?_⟩
                      change ∀ i' < (s.1.2.2.2.2.2.1 + 1).toNat, ¬ IsNonOverlappingClaim rects i'
                      rw [hs_i, toNat_add_one hi0]
                      have hne_ji : s.1.2.2.2.2.2.2.1.toNat ≠ a.1.2.1.toNat :=
                        (toNat_ne_of_ne hi0 hs_j0 (by omega)).symm
                      have hsep_false :
                          sepAxisBool (rects[a.1.2.1.toNat]'hi_nat)
                            (rects[s.1.2.2.2.2.2.2.1.toNat]'hj_nat) = false := by
                        apply sepAxisBool_eq_false_of_not_axes
                        · dsimp only [Rect.x, Rect.w]; rw [← hs_a]; exact hax1
                        · dsimp only [Rect.x, Rect.w]; rw [← hs_a]; exact hax2
                        · dsimp only [Rect.y, Rect.h]; rw [← hs_a]; exact hax3
                        · dsimp only [Rect.y, Rect.h]; rw [← hs_a]; exact hax4
                      have hnot_claim : ¬ IsNonOverlappingClaim rects a.1.2.1.toNat :=
                        innerLoop_break_not_claim rects hvalid hi_nat hj_nat hne_ji hsep_false
                      exact outerLoop_step_not_claim rects hinv_i hnot_claim
        · ipureintro
          exact ⟨rfl, hfound, rfl, Int.le_refl 0, Int.natCast_nonneg _, hn, rfl, hr2,
            fun j' _ hj' _ => absurd hj' (Nat.not_lt_zero j')⟩
    · ipureintro
      exact ⟨rfl, Int.le_refl 0, Int.natCast_nonneg _, rfl, rfl, rfl, outerLoop_inv_zero rects⟩

/-- Worked-example corollary: executing `main ()` on the AoC 2018 Day 03 example claims
    (`#1 @ 1,3: 4x4`, `#2 @ 3,1: 4x4`, `#3 @ 5,5: 2x2`) computes `part2(&rects) = Some(3)`,
    passes the assertion, frees `rects`, and returns `()`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, vecNewRectFn, vecPushRectFn, vecFreeRectFn]
  apply wpPure_later_intro
  erw [ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret]; dsimp only; erw [ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret]; dsimp only; erw [ITree.bind_ret]
  apply wpPure_later_intro
  erw [ITree.bind_ret]; dsimp only; erw [ITree.bind_ret]
  apply wpPure_later_intro
  rw [show (([] : List Rect) ++ [(1, (3, (4, 4)))] ++ [(3, (1, (4, 4)))] ++ [(5, (5, (2, 2)))]) =
      exampleRects from rfl]
  iapply ITree.Iris.wp_bind
  iapply (wpPure_catchUnwind _ _ (wp_part2 exampleRects exampleRects_valid))
  iintro %ans %hans
  rw [part2Spec_exampleRects] at hans
  subst hans
  dsimp only
  simp only [↓reduceIte]
  apply wpPure_later_intro
  erw [ITree.bind_ret, wpPure_ret]
  imodintro; ipureintro; trivial

end WPSpecs

/-! ## 4. Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

private theorem linkedProg_toSymbolicProg_eq :
    linkedProg.toSymbolicProg = symProg := rfl

theorem part2_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl part2Decl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part2Decl) part2) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine (part2_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part2Decl).body.calledFuns,
      f = "vec_len" ∨ f = "vec_index" := by decide
  rcases hc fn hmem with rfl | rfl
  · change some (VecLib.vecLenExternOf rectTy).fSem = _
    dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]
    rw [vecLenFnOf_rectTy_eq]; rfl
  · change some (VecLib.vecIndexExternOf rectTy).fSem = _
    dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]
    rw [vecIndexFnOf_rectTy_eq]; rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine (main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      f = "vec_new" ∨ f = "vec_push" ∨ f = "part2" ∨ f = "vec_free" := by decide
  rcases hc fn hmem with rfl | rfl | rfl | rfl
  · change some (VecLib.vecNewExternOf rectTy).fSem = _
    dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]
    rw [vecNewFnOf_rectTy_eq]; rfl
  · change some (VecLib.vecPushExternOf rectTy).fSem = _
    dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]
    rw [vecPushFnOf_rectTy_eq]; rfl
  · rfl
  · change some (VecLib.vecFreeExternOf rectTy).fSem = _
    dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]
    rw [vecFreeFnOf_rectTy_eq]; rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns,
      ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
          (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, part2_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2018 Day 03 Part 2:
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` never panics, never gets stuck
    or accesses out-of-bounds memory, frees its dynamic `Vec<Rect>` allocation, verifies claim ID `3`
    on the canonical worked example, and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2018_day03_part2_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    (by decide) ?_ safe_borrowChecksSem ?_
    (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl)
      (f_main := main) rfl rfl rfl HEq.rfl)
    wp_main
  · intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl
    · exact VecLib.vecNew_wellFormed rectTy
    · exact VecLib.vecLen_wellFormed rectTy
    · exact VecLib.vecPush_wellFormed rectTy
    · exact VecLib.vecIndex_wellFormed rectTy
    · exact VecLib.vecFree_wellFormed rectTy
  · intro _ ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl
    · exact VecLib.vecNew_externFnBodySound rectTy validVecElem_rectTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecLen_externFnBodySound rectTy validVecElem_rectTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecPush_externFnBodySound rectTy validVecElem_rectTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecIndex_externFnBodySound rectTy validVecElem_rectTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecFree_externFnBodySound rectTy validVecElem_rectTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def example_aoc2018_day03_part2 : IO Unit := do
  IO.println "=== aoc_2018_day03_part2 ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{safeFuns.toStr}\n"
  IO.println s!"Worked example result: {repr (part2Spec exampleRects)}"

end Adequacy

end LeanDev.LLBC.Aoc2018Day03
