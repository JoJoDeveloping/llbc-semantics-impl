import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.Examples.Lib.VecSound
import LeanDev.Examples.Aoc.IntArith
import LeanDev.Examples.Aoc.Aoc2024Day09Part1Spec

/-!
# Advent of Code 2024 Day 09 Part 1 (`part1`) in Safe Borrow-Checked `LLBC`

End-to-end verified `LLBC` implementation of AoC 2024 Day 09 Part 1 (`2024/day09/src/main.rs`)
over the generic dynamic vector `Vec<Item>` (`Item = Int × Int`, `VecLib.vecSpec (.pair .int .int)`):
1. **Container & Extern Setup**: `itemTy`, `vecItemTy`, `externFuns := VecLib.vecExternFunsOf itemTy`,
   and concrete unfolding `@[simp]` lemmas for all used `Vec<Item>` extern models.
2. **Safe Borrow-Checked `LLBC` Program**: `Aoc.IntArith.intArithDecls ++ [pushRunDecl, part1Decl, mainDecl]`,
   implementing the inward two-pointer free-space compaction checksum with in-place mutation
   `disk[j].len -= 1` via `vec_index_mut(&mut disk, j)` and clean heap deallocation via `vec_free(disk)`.
3. **Universal `wpPure` Correctness & Panic-Freedom (`wp_part1`)**: For every `disk : List Item`
   satisfying `ValidDisk disk`, `part1 disk` never panics or accesses out-of-bounds and returns
   `(flatChecksum 0 (compactBlocks (expandDisk disk)) : Int)`.
4. **Closed End-to-End `PL.Iris` `.NotStuck` Adequacy (`main_aoc2024_day09_part1_adequate`)**:
   Constructs the 19-item worked example `"2333133121414131402"` on the `PL` heap, runs `part1`,
   asserts the checksum equals `1928`, frees all heap memory, and proves `.NotStuck` adequacy.
-/

namespace LeanDev.LLBC.Aoc2024Day09

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `Vec<Item>` Container & Extern Setup -/

section ContainerSetup

/-- `LLBC` type for `struct Item { pos: Int, len: Int }`. -/
abbrev itemTy : LLBC.Ty := .pair .int .int

/-- `LLBC` type for `Vec<Item>` via the parametric `VecLib.vecSpec` library. -/
abbrev vecItemTy : LLBC.Ty := .adt (VecLib.vecSpec itemTy)

theorem eraseTy_vecItemTy :
    LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy vecItemTy) = List Item := rfl

theorem validVecElem_itemTy :
    VecLib.ValidVecElem itemTy = Bool.true := rfl

/-- The 7 parametric `Vec<Item>` low-level `PL` externs (`vec_new`, `vec_len`, `vec_push`,
    `vec_pop`, `vec_index`, `vec_index_mut`, `vec_free`). -/
def externFuns : List (ExternFun EmptyE) :=
  VecLib.vecExternFunsOf itemTy

@[simp]
theorem elemToModel_itemTy (x : Item) :
    VecLib.elemToModel itemTy x = x := rfl

@[simp]
theorem modelToElem_itemTy (x : Item) :
    VecLib.modelToElem itemTy x = x := rfl

def vecNewItemFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item) :=
  fun _ => .ret []

def vecLenItemFn : List Item → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def vecPushItemFn :
    List Item × Item →
      ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def vecIndexItemFn : List Item × Int → ITree (BaseE ⊕ₑ EmptyE) Item :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def vecIndexMutItemFn :
    List Item × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Item × (Item → ITree (BaseE ⊕ₑ EmptyE) (List Item))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

def vecFreeItemFn : List Item → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

theorem vecNewItemFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind vecNewItemFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem vecLenItemFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind vecLenItemFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem vecPushItemFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind vecPushItemFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem vecIndexMutItemFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind vecIndexMutItemFn := by
  intro ⟨xs, idx⟩
  dsimp only [vecIndexMutItemFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨⟨trivial, trivial⟩, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem vecFreeItemFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind vecFreeItemFn :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

@[simp]
theorem vecNewFnOf_itemTy (u : Unit) :
    VecLib.vecNewFnOf itemTy "vec_new" u = .ret ([] : List Item) := by
  dsimp only [VecLib.vecNewFnOf, VecLib.vecNewCore]
  exact cast_eq _ _

theorem vecNewFnOf_itemTy_eq :
    VecLib.vecNewFnOf itemTy "vec_new" = vecNewItemFn := by
  funext u; exact vecNewFnOf_itemTy u

@[simp]
theorem vecLenFnOf_itemTy (xs : List Item) :
    VecLib.vecLenFnOf itemTy "vec_len" xs = .ret (xs.length : Int) := by
  dsimp only [VecLib.vecLenFnOf, VecLib.vecLenCore]
  rw [dite_eq_left validVecElem_itemTy]
  exact cast_eq _ _

theorem vecLenFnOf_itemTy_eq :
    VecLib.vecLenFnOf itemTy "vec_len" = vecLenItemFn := by
  funext xs; exact vecLenFnOf_itemTy xs

@[simp]
theorem vecPushFnOf_itemTy (xs : List Item) (x : Item) :
    VecLib.vecPushFnOf itemTy "vec_push" (xs, x) =
      .ret ((), fun _ => .ret (xs ++ [x])) := by
  dsimp only [VecLib.vecPushFnOf, VecLib.vecPushCore]
  rw [dite_eq_left validVecElem_itemTy]
  exact cast_eq _ _

theorem vecPushFnOf_itemTy_eq :
    VecLib.vecPushFnOf itemTy "vec_push" = vecPushItemFn := by
  funext ⟨xs, x⟩; exact vecPushFnOf_itemTy xs x

@[simp]
theorem vecIndexFnOf_itemTy (xs : List Item) (idx : Int) :
    VecLib.vecIndexFnOf itemTy "vec_index" (xs, idx) =
      if idx < 0 then ITree.unwind
      else Option.casesOn xs[idx.toNat]? ITree.unwind (fun x => .ret x) := by
  dsimp only [VecLib.vecIndexFnOf, VecLib.vecIndexCore]
  rw [dite_eq_left validVecElem_itemTy]
  exact cast_eq _ _

theorem vecIndexFnOf_itemTy_eq :
    VecLib.vecIndexFnOf itemTy "vec_index" = vecIndexItemFn := by
  funext ⟨xs, idx⟩; exact vecIndexFnOf_itemTy xs idx

@[simp]
theorem vecIndexMutFnOf_itemTy (xs : List Item) (idx : Int) :
    VecLib.vecIndexMutFnOf itemTy "vec_index_mut" (xs, idx) =
      if idx < 0 then .ret (.inr (fun _ => .ret xs))
      else
        Option.casesOn xs[idx.toNat]?
          (.ret (.inr (fun _ => .ret xs)))
          (fun x => .ret (.inl (x, fun x' => .ret (xs.set idx.toNat x')))) := by
  dsimp only [VecLib.vecIndexMutFnOf, VecLib.vecIndexMutCore]
  rw [dite_eq_left validVecElem_itemTy]
  exact cast_eq _ _

theorem vecIndexMutFnOf_itemTy_eq :
    VecLib.vecIndexMutFnOf itemTy "vec_index_mut" = vecIndexMutItemFn := by
  funext ⟨xs, idx⟩; exact vecIndexMutFnOf_itemTy xs idx

@[simp]
theorem vecFreeFnOf_itemTy (xs : List Item) :
    VecLib.vecFreeFnOf itemTy "vec_free" xs = .ret () := by
  dsimp only [VecLib.vecFreeFnOf, VecLib.vecFreeCore]
  exact cast_eq _ _

theorem vecFreeFnOf_itemTy_eq :
    VecLib.vecFreeFnOf itemTy "vec_free" = vecFreeItemFn := by
  funext xs; exact vecFreeFnOf_itemTy xs

end ContainerSetup

/-! ## Section 2: Safe Borrow-Checked `LLBC` Declarations & Compilation -/

section Declarations

-- `push_run` variables
private def DISK_PR : TypedVar := Var.of "disk" (.refMut 0 vecItemTy)
private def POS_PR : TypedVar := Var.of "pos" .int
private def LEN_PR : TypedVar := Var.of "len" .int
private def M_DISK_PR : TypedVar := Var.of "m_disk" (.refMut 0 vecItemTy)
private def IT_PR : TypedVar := Var.of "it" itemTy
private def U_PR : TypedVar := Var.of "u_tmp" .unit
private def RET_PR : TypedVar := Var.of "ret" .int

/-- Helper `fn push_run<'0>(disk: &'0 mut Vec<Item>, pos: Int, len: Int) -> Int`:
    pushes `(pos, len)` onto `disk` and returns `pos + len`. -/
def pushRunDecl : LLBC.FunDecl := {
  name := "push_run"
  regions := [0]
  params := [DISK_PR.decl, POS_PR.decl, LEN_PR.decl]
  locals := [M_DISK_PR.decl, IT_PR.decl, U_PR.decl]
  retVar := RET_PR
  retTy := .int
  body := seq [
    M_DISK_PR.assign_to (DISK_PR.deref.borrowed Mut),
    IT_PR.assign_to (p POS_PR.copied LEN_PR.copied),
    call U_PR "vec_push" [M_DISK_PR.moved, IT_PR.moved],
    RET_PR.assign_to (POS_PR.copied.add LEN_PR.copied),
    ret
  ]
}

-- `part1` variables
private def DISK_P1 : TypedVar := Var.of "disk" vecItemTy
private def DISK_TMP_P1 : TypedVar := Var.of "disk_tmp" vecItemTy
private def R_DISK_P1 : TypedVar := Var.of "r_disk" (.ref 0 vecItemTy)
private def M_DISK_P1 : TypedVar := Var.of "m_disk" (.refMut 0 vecItemTy)
private def RESULT_P1 : TypedVar := Var.of "result" .int
private def I_P1 : TypedVar := Var.of "i" .int
private def J_P1 : TypedVar := Var.of "j" .int
private def C_P1 : TypedVar := Var.of "c" .bool
private def REF_I_P1 : TypedVar := Var.of "ref_i" (.ref 0 itemTy)
private def IT_I_P1 : TypedVar := Var.of "it_i" itemTy
private def K_P1 : TypedVar := Var.of "k" .int
private def TERM_P1 : TypedVar := Var.of "term" .int
private def REF_J_P1 : TypedVar := Var.of "ref_j" (.refMut 0 itemTy)
private def U_P1 : TypedVar := Var.of "u_tmp" .unit
private def RET_P1 : TypedVar := Var.of "ret" .int

/-- Imperative translation of `fn part1(mut disk: Vec<Item>) -> usize`
    from `adventofcode-rust/2024/day09/src/main.rs:9-38`. -/
def part1Decl : LLBC.FunDecl := {
  name := "part1"
  regions := []
  params := [DISK_P1.decl]
  locals := [DISK_TMP_P1.decl, R_DISK_P1.decl, M_DISK_P1.decl, RESULT_P1.decl,
             I_P1.decl, J_P1.decl, C_P1.decl, REF_I_P1.decl,
             IT_I_P1.decl, K_P1.decl, TERM_P1.decl, REF_J_P1.decl, U_P1.decl]
  retVar := RET_P1
  retTy := .int
  body := seq [
    R_DISK_P1.assign_to (DISK_P1.borrowed Shr),
    call J_P1 "vec_len" [R_DISK_P1.moved],
    DISK_TMP_P1.assign_to DISK_P1.moved,
    DISK_P1.assign_to DISK_TMP_P1.moved,
    RESULT_P1.assign_to (i 0),
    I_P1.assign_to (i 0),
    J_P1.assign_to (J_P1.copied.sub (i 1)),
    looping (seq [
      C_P1.assign_to (I_P1.copied.le J_P1.copied),
      ifthen C_P1.copied
        (seq [
          call TERM_P1 "mod2" [I_P1.copied],
          C_P1.assign_to (TERM_P1.copied.eq (i 0)),
          ifthen C_P1.copied
            (seq [
              R_DISK_P1.assign_to (DISK_P1.borrowed Shr),
              call REF_I_P1 "vec_index" [R_DISK_P1.moved, I_P1.copied],
              IT_I_P1.assign_to (REF_I_P1.deref.copied),
              DISK_TMP_P1.assign_to DISK_P1.moved,
              DISK_P1.assign_to DISK_TMP_P1.moved,
              K_P1.assign_to (i 0),
              looping (seq [
                C_P1.assign_to (((IT_I_P1.field Snd).copied).le K_P1.copied),
                ifthen C_P1.copied
                  (break_n 0)
                  (seq [
                    TERM_P1.assign_to (((IT_I_P1.field Fst).copied).add K_P1.copied),
                    TERM_P1.assign_to (TERM_P1.copied.mul I_P1.copied),
                    call TERM_P1 "div2" [TERM_P1.moved],
                    RESULT_P1.assign_to (RESULT_P1.copied.add TERM_P1.moved),
                    K_P1.assign_to (K_P1.copied.add (i 1)),
                    continue_n 0
                  ])
              ]),
              I_P1.assign_to (I_P1.copied.add (i 1)),
              continue_n 0
            ])
            (seq [
              R_DISK_P1.assign_to (DISK_P1.borrowed Shr),
              call REF_I_P1 "vec_index" [R_DISK_P1.moved, I_P1.copied],
              IT_I_P1.assign_to (REF_I_P1.deref.copied),
              DISK_TMP_P1.assign_to DISK_P1.moved,
              DISK_P1.assign_to DISK_TMP_P1.moved,
              K_P1.assign_to (i 0),
              looping (seq [
                C_P1.assign_to (((IT_I_P1.field Snd).copied).le K_P1.copied),
                ifthen C_P1.copied
                  (break_n 0)
                  (seq [
                    TERM_P1.assign_to (((IT_I_P1.field Fst).copied).add K_P1.copied),
                    TERM_P1.assign_to (TERM_P1.copied.mul J_P1.copied),
                    call TERM_P1 "div2" [TERM_P1.moved],
                    RESULT_P1.assign_to (RESULT_P1.copied.add TERM_P1.moved),
                    M_DISK_P1.assign_to (DISK_P1.borrowed Mut),
                    call REF_J_P1 "vec_index_mut" [M_DISK_P1.moved, J_P1.copied],
                    TERM_P1.assign_to ((REF_J_P1.deref.field Snd).copied),
                    TERM_P1.assign_to (TERM_P1.copied.sub (i 1)),
                    (REF_J_P1.deref.field Snd).assign_to TERM_P1.copied,
                    DISK_TMP_P1.assign_to DISK_P1.moved,
                    DISK_P1.assign_to DISK_TMP_P1.moved,
                    C_P1.assign_to (TERM_P1.copied.eq (i 0)),
                    ifthen C_P1.copied
                      (seq [
                        J_P1.assign_to (J_P1.copied.sub (i 2)),
                        C_P1.assign_to (I_P1.copied.le J_P1.copied),
                        ifthen C_P1.copied
                          (seq [
                            K_P1.assign_to (K_P1.copied.add (i 1)),
                            continue_n 0
                          ])
                          (break_n 0)
                      ])
                      (seq [
                        K_P1.assign_to (K_P1.copied.add (i 1)),
                        continue_n 0
                      ])
                  ])
              ]),
              I_P1.assign_to (I_P1.copied.add (i 1)),
              continue_n 0
            ])
        ])
        (break_n 0)
    ]),
    call U_P1 "vec_free" [DISK_P1.moved],
    RET_P1.assign_to RESULT_P1.copied,
    ret
  ]
}

-- `main` variables
private def DISK_M : TypedVar := Var.of "disk" vecItemTy
private def M_DISK_M : TypedVar := Var.of "m_disk" (.refMut 0 vecItemTy)
private def POS_M : TypedVar := Var.of "pos" .int
private def ANS_M : TypedVar := Var.of "ans" .int
private def C_M : TypedVar := Var.of "c" .bool
private def RET_M : TypedVar := Var.of "ret" .unit

private def pushDigitStmt (d : Int) : LLBC.Stmt :=
  seq [
    M_DISK_M.assign_to (DISK_M.borrowed Mut),
    call POS_M "push_run" [M_DISK_M.moved, POS_M.copied, i d]
  ]

/-- Entry point constructing `exampleDisk2024Day09` (`"2333133121414131402"`, 19 digits)
    on the `PL` heap, running `part1` (which frees `disk`), and asserting `ans == 1928`. -/
def mainDecl : LLBC.FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [DISK_M.decl, M_DISK_M.decl, POS_M.decl, ANS_M.decl, C_M.decl]
  retVar := RET_M
  retTy := .unit
  body := seq ([
    call DISK_M "vec_new" [],
    POS_M.assign_to (i 0)
  ] ++ (exampleLengths2024Day09.map pushDigitStmt) ++ [
    call ANS_M "part1" [DISK_M.moved],
    C_M.assign_to (ANS_M.copied.eq (i 1928)),
    assert_ C_M.copied,
    RET_M.assign_to u,
    ret
  ])
}

def safeFuns : LLBC.Prog :=
  Aoc.IntArith.intArithDecls ++ [pushRunDecl, part1Decl, mainDecl]

def symExternStubs : LLBCSharp.Prog :=
  [ (VecLib.vecNewSigOf itemTy).toSymbolicStub,
    (VecLib.vecLenSigOf itemTy).toSymbolicStub,
    (VecLib.vecPushSigOf itemTy).toSymbolicStub,
    (VecLib.vecPopSigOf itemTy).toSymbolicStub,
    (VecLib.vecIndexSigOf itemTy).toSymbolicStub,
    (VecLib.vecIndexMutSigOf itemTy).toSymbolicStub,
    (VecLib.vecFreeSigOf itemTy).toSymbolicStub ]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ symExternStubs

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("vec_push", LLBCSharp.wrapFnToSem (VecLib.vecPushSigOf itemTy).toSymbolicStub vecPushItemFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl pushRunDecl)

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("mod2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.mod2Decl) Aoc.IntArith.mod2),
      ("div2", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl Aoc.IntArith.div2Decl) Aoc.IntArith.div2),
      ("vec_len", LLBCSharp.wrapFnToSem (VecLib.vecLenSigOf itemTy).toSymbolicStub vecLenItemFn),
      ("vec_index", LLBCSharp.wrapFnToSem (VecLib.vecIndexSigOf itemTy).toSymbolicStub vecIndexItemFn),
      ("vec_index_mut", LLBCSharp.wrapFnToSemPanic (VecLib.vecIndexMutSigOf itemTy).toSymbolicStub vecIndexMutItemFn),
      ("vec_free", LLBCSharp.wrapFnToSem (VecLib.vecFreeSigOf itemTy).toSymbolicStub vecFreeItemFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl part1Decl)

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 8192 in
#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("vec_new", LLBCSharp.wrapFnToSem (VecLib.vecNewSigOf itemTy).toSymbolicStub vecNewItemFn),
      ("push_run", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run),
      ("part1", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1Decl) part1) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

end Declarations

/-! ## Section 3: Universal `wpPure` Correctness & Panic-Freedom (`wp_part1` & `wp_main`) -/

section WPSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

private theorem wpPure_later_intro {R : Type}
    {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]
  imodintro
  inext
  exact h

private theorem wpPure_catchUnwind {α : Type}
    (t : ITree (BaseE ⊕ₑ EmptyE) α) (Q : α → Prop)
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

private theorem wp_loop_inv_apply {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ EmptyE) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF)
    (hstep : ⊢ ∀ a, I a -∗ wpPure ⊤ (body a)
      (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : ⊢ I a₀) :
    ⊢ wpPure ⊤ (ITree.loop body a₀) Φ := by
  iapply (ITree.Iris.wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I body a₀ Φ)
  · iintro !>; istop; exact hstep
  · iapply hinit

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) (n : Nat)
    (h : n < xs.length) :
    xs.getD n d = xs[n]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem vecIndexItemFn_ok {xs : List Item} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    vecIndexItemFn (xs, idx) = .ret (xs[idx.toNat]'hlt) := by
  simp [vecIndexItemFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem vecIndexMutItemFn_ok {xs : List Item} {idx : Int}
    (hnn : 0 ≤ idx) (hlt : idx.toNat < xs.length) :
    vecIndexMutItemFn (xs, idx) =
      .ret (.inl (xs[idx.toNat]'hlt, fun x' => .ret (xs.set idx.toNat x'))) := by
  simp [vecIndexMutItemFn, show ¬ (idx < 0) by omega, List.getElem?_eq_getElem hlt]

theorem wp_part1 (disk : List Item) (hv : ValidDisk disk) :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (part1 disk)
      (fun r => iprop(⌜r = (flatChecksum 0 (compactBlocks (expandDisk disk)) : Int)⌝)) := by
  unfold part1
  apply wpPure_later_intro
  dsimp only [vecLenItemFn]
  erw [ITree.bind_ret]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun
    | .inl val => iprop(⌜val.2.2.2.2.1 = (flatChecksum 0 (compactBlocks (expandDisk disk)) : Int)⌝)
    | .inr _ => iprop(False)))
  · iintro %b Hb
    rcases b with val | _
    · dsimp only
      irevert Hb; iintro %hres
      apply wpPure_later_intro
      dsimp only [vecFreeItemFn]
      erw [ITree.bind_ret, wpPure_ret]
      imodintro; ipureintro; exact hres
    · iexfalso; iexact Hb
  · istop
    refine wp_loop_inv_apply
      (fun a => iprop(⌜Part1OuterInv disk a.1 a.2.1 a.2.2.1 a.2.2.2.1⌝)) _ _ _ ?_ ?_
    · iintro %a %hinv
      by_cases hij : a.2.1 ≤ a.2.2.1
      · have hb := part1OuterInv_bounds hinv hij
        have hi0 : 0 ≤ a.2.1 := hb.2.1
        have hi_lt : a.2.1.toNat < a.1.length := hb.2.2.2.1
        simp only [hij, ↓reduceIte]
        iapply wpPure_later_intro
        wp_bind
        iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_mod2 a.2.1 hi0))
        iintro %rem %hrem
        dsimp only
        by_cases heven : rem = 0
        · have hi_even : a.2.1 % 2 = 0 := by omega
          simp only [heven, ↓reduceIte]
          iapply wpPure_later_intro
          rw [vecIndexItemFn_ok hi0 hi_lt, LeanDev.ITree.catchUnwind_ret]
          erw [ITree.bind_ret]
          dsimp only
          wp_bind
          let disk_cur := a.1
          let i_cur := a.2.1
          let j_cur := a.2.2.1
          iapply (wpWith_wand (Φ₁ := fun
            | .inl _ => iprop(False)
            | .inr val =>
              iprop(⌜Part1OuterInv disk val.2.1 (val.2.2.1 + 1) val.2.2.2.2.1 val.2.2.2.2.2.2.1⌝)))
          · iintro %x Hx
            rcases x with _ | val
            · iexfalso; iexact Hx
            · dsimp only
              irevert Hx; iintro %hnext
              erw [wpPure_ret]
              imodintro; inext; ipureintro; exact hnext
          · istop
            refine wp_loop_inv_apply
              (fun s => iprop(⌜s.2.1 = disk_cur ∧ s.2.2.1 = i_cur ∧
                s.2.2.2.1 = (disk_cur[i_cur.toNat]'hi_lt) ∧ s.2.2.2.2.1 = j_cur ∧
                Part1EvenInnerInv disk disk_cur i_cur j_cur s.2.2.2.2.2.1 s.2.2.2.2.2.2.1⌝))
              _ _ _ ?_ ?_
            · iintro %s ⟨%hs_disk, %hs_i, %hs_it, %hs_j, %hsinv⟩
              by_cases hk_exit : s.2.2.2.1.2 ≤ s.2.2.2.2.2.1
              · simp only [hk_exit, ↓reduceIte]
                erw [wpPure_ret]
                imodintro; ipureintro
                dsimp only
                rw [hs_disk, hs_i, hs_j]
                have hexit : ¬ (s.2.2.2.2.2.1 < (disk_cur[i_cur.toNat]'hi_lt).2) := by
                  rw [← hs_it]; omega
                exact part1EvenInnerInv_exit hsinv hexit
              · have hk_lt : s.2.2.2.2.2.1 < (disk_cur[i_cur.toNat]'hi_lt).2 := by
                  rw [← hs_it]; omega
                have hsb := part1EvenInnerInv_bounds hsinv
                have hget_i : disk_cur.getD i_cur.toNat defaultItem = disk_cur[i_cur.toNat]'hi_lt :=
                  list_getD_eq_getElem disk_cur defaultItem i_cur.toNat hi_lt
                have hpos_nn : 0 ≤ s.2.2.2.1.1 := by
                  have h1 := hsb.2.2.2.2.2
                  rw [hget_i, ← hs_it] at h1
                  exact h1
                have hk_nn : 0 ≤ s.2.2.2.2.2.1 := hsb.2.2.2.1
                have hprod_nn : 0 ≤ (s.2.2.2.1.1 + s.2.2.2.2.2.1) * s.2.2.1 := by
                  rw [hs_i]
                  exact Int.mul_nonneg (by omega) hi0
                simp only [hk_exit, ↓reduceIte]
                iapply wpPure_later_intro
                wp_bind
                iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_div2 _ hprod_nn))
                iintro %term %hterm
                dsimp only
                erw [wpPure_ret]
                imodintro; inext; ipureintro
                dsimp only
                refine ⟨hs_disk, hs_i, hs_it, hs_j, ?_⟩
                rw [hterm, hs_it, hs_i]
                exact part1EvenInnerInv_step hsinv hk_lt
            · ipureintro
              dsimp only
              exact ⟨rfl, rfl, rfl, rfl, part1EvenInnerInv_init hinv hij hi_even⟩
        · have hi_odd : a.2.1 % 2 ≠ 0 := by omega
          simp only [heven, ↓reduceIte]
          iapply wpPure_later_intro
          rw [vecIndexItemFn_ok hi0 hi_lt, LeanDev.ITree.catchUnwind_ret]
          erw [ITree.bind_ret]
          dsimp only
          wp_bind
          let i_cur := a.2.1
          let iterEnd := (a.1[i_cur.toNat]'hi_lt).2
          iapply (wpWith_wand (Φ₁ := fun
            | .inl val =>
              iprop(⌜Part1OuterInv disk val.2.1 (val.2.2.1 + 1) val.2.2.2.2.1 val.2.2.2.2.2.2.1⌝)
            | .inr (.inl _) => iprop(False)
            | .inr (.inr (.inl _)) => iprop(False)
            | .inr (.inr (.inr val)) =>
              iprop(⌜Part1OuterInv disk val.2.1 (val.2.2.1 + 1) val.2.2.2.2.1 val.2.2.2.2.2.2.1⌝)))
          · iintro %x Hx
            rcases x with val | (_ | (_ | val))
            · dsimp only
              irevert Hx; iintro %hnext
              erw [wpPure_ret]
              imodintro; inext; ipureintro; exact hnext
            · iexfalso; iexact Hx
            · iexfalso; iexact Hx
            · dsimp only
              irevert Hx; iintro %hnext
              erw [wpPure_ret]
              imodintro; inext; ipureintro; exact hnext
          · istop
            refine wp_loop_inv_apply
              (fun s => iprop(⌜s.2.2.1 = i_cur ∧
                s.2.2.2.1.1 = (disk.getD i_cur.toNat defaultItem).1 ∧
                s.2.2.2.1.2 = iterEnd ∧
                Part1OddInnerInv disk s.2.1 i_cur s.2.2.2.2.1 s.2.2.2.2.2.1 iterEnd s.2.2.2.2.2.2.1⌝))
              _ _ _ ?_ ?_
            · iintro %s ⟨%hs_i, %hs_it1, %hs_it2, %hsinv⟩
              by_cases hk_exit : s.2.2.2.1.2 ≤ s.2.2.2.2.2.1
              · simp only [hk_exit, ↓reduceIte]
                erw [wpPure_ret]
                imodintro; ipureintro
                dsimp only
                rw [hs_i]
                have hexit : ¬ (s.2.2.2.2.2.1 < iterEnd) := by
                  rw [← hs_it2]; omega
                exact part1OddInnerInv_exit_normal hsinv hexit
              · have hk_lt : s.2.2.2.2.2.1 < iterEnd := by
                  rw [← hs_it2]; omega
                have hsb := part1OddInnerInv_bounds hsinv
                have hi_lt_s : i_cur.toNat < s.2.1.length := hsb.2.2.2.2.1
                have hj_lt_s : s.2.2.2.2.1.toNat < s.2.1.length := hsb.2.2.2.2.2.1
                have hj_nn : 0 ≤ s.2.2.2.2.1 := by
                  have := hsb.2.2.2.1; omega
                have hk_nn : 0 ≤ s.2.2.2.2.2.1 := hsb.2.2.2.2.2.2.2.2.1
                have hget_i_s : s.2.1.getD i_cur.toNat defaultItem = s.2.1[i_cur.toNat]'hi_lt_s :=
                  list_getD_eq_getElem s.2.1 defaultItem i_cur.toNat hi_lt_s
                have hs_pos_eq : s.2.2.2.1.1 = (s.2.1[i_cur.toNat]'hi_lt_s).1 := by
                  rw [hs_it1, ← part1OddInnerInv_pos_eq_orig hsinv i_cur.toNat, hget_i_s]
                have hpos_nn : 0 ≤ s.2.2.2.1.1 := by
                  have h1 := hsb.2.2.2.2.2.2.2.2.2.2.2.1
                  rwa [hget_i_s, ← hs_pos_eq] at h1
                have hprod_nn : 0 ≤ (s.2.2.2.1.1 + s.2.2.2.2.2.1) * s.2.2.2.2.1 :=
                  Int.mul_nonneg (by omega) hj_nn
                simp only [hk_exit, ↓reduceIte]
                iapply wpPure_later_intro
                wp_bind
                iapply (wpPure_catchUnwind _ _ (Aoc.IntArith.wp_div2 _ hprod_nn))
                iintro %term %hterm
                dsimp only
                iapply wpPure_later_intro
                dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
                rw [vecIndexMutItemFn_ok hj_nn hj_lt_s, ITree.bind_ret]
                dsimp only
                rw [ITree.bind_ret]
                by_cases hz : (s.2.1[s.2.2.2.2.1.toNat]'hj_lt_s).2 - 1 = 0
                · rw [ite_eq_left hz]
                  by_cases hle : s.2.2.1 ≤ s.2.2.2.2.1 - 2
                  · rw [ite_eq_left hle]
                    erw [wpPure_ret]
                    imodintro; inext; ipureintro
                    dsimp only
                    refine ⟨hs_i, hs_it1, hs_it2, ?_⟩
                    have hnot_gt : ¬ (i_cur > s.2.2.2.2.1 - 2) := by omega
                    rw [hterm, hs_pos_eq]
                    exact part1OddInnerInv_step_dec_j_continue hsinv hk_lt hz hnot_gt
                  · rw [ite_eq_right hle]
                    erw [wpPure_ret]
                    imodintro; ipureintro
                    have hgt : i_cur > s.2.2.2.2.1 - 2 := by omega
                    rw [hs_i, hterm, hs_pos_eq]
                    exact (part1OddInnerInv_step_dec_j_break hsinv hk_lt hz hgt).1
                · rw [ite_eq_right hz]
                  erw [wpPure_ret]
                  imodintro; inext; ipureintro
                  dsimp only
                  refine ⟨hs_i, hs_it1, hs_it2, ?_⟩
                  rw [hterm, hs_pos_eq]
                  exact part1OddInnerInv_step_keep_j hsinv hk_lt hz
            · ipureintro
              dsimp only
              have hget_a : a.1.getD i_cur.toNat defaultItem = a.1[i_cur.toNat]'hi_lt :=
                list_getD_eq_getElem a.1 defaultItem i_cur.toNat hi_lt
              have hpos_orig : (a.1[i_cur.toNat]'hi_lt).1 = (disk.getD i_cur.toNat defaultItem).1 := by
                rw [← hget_a]
                exact part1OuterInv_pos_eq_orig hinv i_cur.toNat
              exact ⟨rfl, hpos_orig, rfl, part1OddInnerInv_init hinv hij hi_odd⟩
      · simp only [hij, ↓reduceIte]
        erw [wpPure_ret]
        imodintro; ipureintro
        exact part1OuterInv_exit hinv hij
    · ipureintro
      exact part1OuterInv_init hv

theorem wp_push_run (xs : List Item) (pos len : Int)
    (Φ : Int × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item)) → IProp GF) :
    (∀ back : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Item),
      ITree.Iris.wpPure ⊤ (back ()) (fun ys => iprop(⌜ys = xs ++ [(pos, len)]⌝)) -∗
      Φ (pos + len, back)) ⊢
      ITree.Iris.wpPure ⊤ (push_run (xs, pos, len)) Φ := by
  dsimp only [push_run, vecPushItemFn]
  iintro HΦ
  itree_steps
  iapply HΦ
  itree_steps

theorem wp_main :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, push_run, vecNewItemFn, vecPushItemFn,
    LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  itree_steps
  wp_bind
  change ⊢ ITree.Iris.wp MagicSpecs.empty ⊤ (part1 exampleDisk2024Day09) _
  iapply (wpWith_wand (Φ₁ := fun ans =>
    iprop(⌜ans = (flatChecksum 0 (compactBlocks (expandDisk exampleDisk2024Day09)) : Int)⌝)))
  · iintro %ans %hans
    rw [exampleDisk2024Day09_flatChecksum] at hans
    subst hans
    simp only [↓reduceIte]
    itree_steps
  · exact wp_part1 exampleDisk2024Day09 exampleDisk2024Day09_valid

end WPSpecs

/-! ## Section 4: Linking & Closed End-to-End `PL.Iris` `.NotStuck` Adequacy -/

section Adequacy

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("push_run", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run),
      ("part1", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1Decl) part1),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    Aoc.IntArith.intArithDecls_fnEnv

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv
    adtEnv := fun {_ _ _} => VecLib.vecAdtEnv
    adtEnv_wf := fun {_ _ _} => VecLib.vecAdtEnv_wf }

private theorem linkedProg_toSymbolicProg_eq :
    linkedProg.toSymbolicProg = symProg := rfl

theorem pushRun_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl pushRunDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl pushRunDecl) push_run) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine (push_run_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : (LLBCSharp.toSymbolicFunDecl pushRunDecl).body.calledFuns = ["vec_push"] := by decide
  rw [hc] at hmem
  rcases List.mem_singleton.mp hmem with rfl
  change some (VecLib.vecPushExternOf itemTy).fSem = _
  dsimp only [VecLib.vecPushExternOf, ExternFun.ofFnLean]
  rw [vecPushFnOf_itemTy_eq]
  rfl

theorem part1_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl part1Decl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl part1Decl) part1) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine (part1_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl part1Decl).body.calledFuns,
      f = "vec_len" ∨ f = "mod2" ∨ f = "vec_index" ∨ f = "div2" ∨
      f = "vec_index_mut" ∨ f = "vec_free" := by decide
  rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · change some (VecLib.vecLenExternOf itemTy).fSem = _
    dsimp only [VecLib.vecLenExternOf, ExternFun.ofFnLean]
    rw [vecLenFnOf_itemTy_eq]; rfl
  · rfl
  · change some (VecLib.vecIndexExternOf itemTy).fSem = _
    dsimp only [VecLib.vecIndexExternOf, ExternFun.ofFnLean]
    rw [vecIndexFnOf_itemTy_eq]; rfl
  · rfl
  · change some (VecLib.vecIndexMutExternOf itemTy).fSem = _
    dsimp only [VecLib.vecIndexMutExternOf, ExternFun.ofFnLeanPanic]
    rw [vecIndexMutFnOf_itemTy_eq]; rfl
  · change some (VecLib.vecFreeExternOf itemTy).fSem = _
    dsimp only [VecLib.vecFreeExternOf, ExternFun.ofFnLean]
    rw [vecFreeFnOf_itemTy_eq]; rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine (main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      f = "vec_new" ∨ f = "push_run" ∨ f = "part1" := by decide
  rcases hc fn hmem with rfl | rfl | rfl
  · change some (VecLib.vecNewExternOf itemTy).fSem = _
    dsimp only [VecLib.vecNewExternOf, ExternFun.ofFnLean]
    rw [vecNewFnOf_itemTy_eq]; rfl
  · rfl
  · rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns,
      ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
          (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_append, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with hlib | rfl | rfl | rfl
  · exact Aoc.IntArith.intArithDecls_borrowChecksSem_of_extends
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
          _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by
        intro fn hfn
        simp only [Aoc.IntArith.intArithFnNames, List.mem_cons, List.not_mem_nil,
          _root_.or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (LLBCSharp.toSymbolicFunDecl fd) (List.mem_map_of_mem hlib)
  · exact ⟨_, rfl, pushRun_borrowChecksSem⟩
  · exact ⟨_, rfl, part1_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

/-- Closed end-to-end `PL.Iris` `.NotStuck` adequacy theorem for AoC 2024 Day 09 Part 1:
    executing `main()` from `initPLProgRtState linkedProg.toPLProg` never panics, never gets stuck
    or accesses out-of-bounds memory, frees its dynamic `Vec<Item>` allocation, verifies checksum
    `1928` on `"2333133121414131402"`, and terminates only at `.val [.lit .unit]`. -/
theorem main_aoc2024_day09_part1_adequate :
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
    simp only [linkedProg, externFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact VecLib.vecNew_wellFormed itemTy
    · exact VecLib.vecLen_wellFormed itemTy
    · exact VecLib.vecPush_wellFormed itemTy
    · exact VecLib.vecPop_wellFormed itemTy
    · exact VecLib.vecIndex_wellFormed itemTy
    · exact VecLib.vecIndexMut_wellFormed itemTy
    · exact VecLib.vecFree_wellFormed itemTy
  · intro _ ef hef
    simp only [linkedProg, externFuns, VecLib.vecExternFunsOf, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact VecLib.vecNew_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecLen_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecPush_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecPop_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecIndex_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecIndexMut_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl
    · exact VecLib.vecFree_externFnBodySound itemTy validVecElem_itemTy
        VecLib.vecAdtEnv_hasVecAdtEnv rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def aoc2024Day09Part1Decls : LLBC.Prog :=
  [pushRunDecl, part1Decl, mainDecl]

def example_aoc2024_day09_part1 : IO Unit := do
  IO.println "=== aoc_2024_day09_part1 ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{aoc2024Day09Part1Decls.toStr}\n"
  IO.println s!"Worked example checksum: {flatChecksum 0 (compactBlocks (expandDisk exampleDisk2024Day09))}"

end LeanDev.LLBC.Aoc2024Day09
