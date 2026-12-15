import LeanDev.LLBCSharp.Generic.Syntax
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.MutexGuardSpecs

/-!
# Flagship Generic Function Declarations & Concrete `ValidTySubst` Witnesses (`Generic/Decls.lean`)

Defines the 5 flagship generic `GFunDecl`s, generic `MutexGuard` extern signatures,
ADT/`GFunSig` lowering equality theorems against `CellLib` and `MutexGuardLib`, and
decidable `ValidTySubst` witnesses for concrete monomorphizations:
- `id<T>` (`idGenDecl`)
- `swap<'0, T>` (`swapGenDecl`)
- `choose<'0, T>` (`chooseGenDecl`)
- `f_mut2<'0, '1, T>` (`fMut2GenDecl`)
- `swap_via_guards<'0, T: Send + NoBorrows>` (`swapViaGuardsGenDecl`)
-/

namespace LeanDev.LLBCSharp.Generic.Decls

open LeanDev.LLBCSharp.Generic

/-! ## Section 1: ADT Lowering Equalities (`Cell`, `Mutex`, `MutexGuard`) -/

theorem substGAdtSpec_gCellSpec (θ : TySubst) :
    substGAdtSpec θ (gCellSpec (.tvar 0)) = LLBC.CellLib.cellSpec (θ 0) :=
  rfl

theorem substGAdtSpec_gMutexSpec (θ : TySubst) :
    substGAdtSpec θ (gMutexSpec (.tvar 0)) = LLBC.MutexGuardLib.mutexSpec (θ 0) :=
  rfl

theorem substGAdtSpec_gMutexGuardSpec (ρ : LLBC.RegionVar) (θ : TySubst) :
    substGAdtSpec θ (gMutexGuardSpec ρ (.tvar 0)) =
      LLBC.MutexGuardLib.mutexGuardSpec ρ (θ 0) :=
  rfl

/-! ## Section 2: Generic `MutexGuard` Extern Signatures & Lowering Equalities -/

/-- Generic `GFunSig` for `mutex_lock<'0, T: Send + NoBorrows>(m : &'0 Mutex<T>) -> MutexGuard<'0, T>`. -/
def gMutexLockSig : GFunSig :=
  { name := "mutex_lock"
    tyParams := [{ id := 0, isSend := true, noBorrows := true }]
    regions := [0]
    params := [("m", .ref 0 (.adt (gMutexSpec (.tvar 0))))]
    retTy := .adt (gMutexGuardSpec 0 (.tvar 0))
    emitBack := false
    noUnwind := true }

/-- Generic `GFunSig` for `guard_deref_mut<'1, '0, T: Send + NoBorrows>(g : &'1 mut MutexGuard<'0, T>) -> &'1 mut T`. -/
def gGuardDerefMutSig : GFunSig :=
  { name := "guard_deref_mut"
    tyParams := [{ id := 0, isSend := true, noBorrows := true }]
    regions := [1, 0]
    params := [("g", .refMut 1 (.adt (gMutexGuardSpec 0 (.tvar 0))))]
    retTy := .refMut 1 (.tvar 0)
    emitBack := true
    noUnwind := true }

/-- Generic `GFunSig` for `guard_drop<'0, T: Send + NoBorrows>(g : MutexGuard<'0, T>) -> ()`. -/
def gGuardDropSig : GFunSig :=
  { name := "guard_drop"
    tyParams := [{ id := 0, isSend := true, noBorrows := true }]
    regions := [0]
    params := [("g", .adt (gMutexGuardSpec 0 (.tvar 0)))]
    retTy := .unit
    emitBack := false
    noUnwind := true }

/-- Generic `GFunSig` for `mem_swap<'0, '1, T>(a : &'0 mut T, b : &'1 mut T) -> ()`. -/
def gMemSwapSig : GFunSig :=
  { name := "mem_swap"
    tyParams := [{ id := 0 }]
    regions := [0, 1]
    params := [("a", .refMut 0 (.tvar 0)), ("b", .refMut 1 (.tvar 0))]
    retTy := .unit
    emitBack := false
    noUnwind := true }

/-- Generic extern signatures (`mutex_lock`, `guard_deref_mut`, `guard_drop`, `mem_swap`)
    used by `swap_via_guards`. -/
def gMutexGuardExternSigs : List GFunSig :=
  [gMutexLockSig, gGuardDerefMutSig, gGuardDropSig, gMemSwapSig]

mutual
private theorem llbcTyList_allRegions_eq_nil :
    ∀ τs : LLBC.TyList, τs.hasBorrows = false → τs.allRegions = []
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions,
      llbcTy_allRegions_eq_nil hd h.1, llbcTyList_allRegions_eq_nil tl h.2]

private theorem llbcAdtSpec_allRegions_eq_nil :
    ∀ s : LLBC.AdtSpec, s.hasBorrows = false → s.allRegions = []
  | .mk _ args _ _ _ rs _, h => by
    simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    simp [LLBC.AdtSpec.allRegions, h.1, llbcTyList_allRegions_eq_nil args h.2]

private theorem llbcTy_allRegions_eq_nil :
    ∀ τ : LLBC.Ty, τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions,
      llbcTy_allRegions_eq_nil τ₀ h.1, llbcTy_allRegions_eq_nil τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by
    simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBC.Ty.allRegions] using llbcTy_allRegions_eq_nil τ h
  | .adt s, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBC.Ty.allRegions] using llbcAdtSpec_allRegions_eq_nil s h
end

theorem allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false :
    ∀ τ : LLBC.Ty, τ.hasBorrows = false →
      (LLBCSharp.toSymbolicTy τ).allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ₀ h.1,
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by
    simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions] using
      allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ h
  | .adt s, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions] using
      llbcAdtSpec_allRegions_eq_nil s h

theorem substGFunSig_gMutexLockSig_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    substGFunSig (fun _ => τ) gMutexLockSig = LLBC.MutexGuardLib.mutexLockSigOf τ := by
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  simp [substGFunSig, gMutexLockSig, instRegions, instOutlives, dedupRegionsAux,
    LLBCSharp.Ty.nonStaticRegions, har,
    substGTy, substGAdtSpec_gMutexSpec, substGAdtSpec_gMutexGuardSpec,
    LLBC.MutexGuardLib.mutexLockSigOf]

theorem substGFunSig_gGuardDerefMutSig_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    substGFunSig (fun _ => τ) gGuardDerefMutSig = LLBC.MutexGuardLib.guardDerefMutSigOf τ := by
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  simp [substGFunSig, gGuardDerefMutSig, instRegions, instOutlives, dedupRegionsAux,
    LLBCSharp.Ty.nonStaticRegions, har,
    substGTy, substGAdtSpec_gMutexGuardSpec, LLBC.MutexGuardLib.guardDerefMutSigOf]

theorem substGFunSig_gGuardDropSig_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    substGFunSig (fun _ => τ) gGuardDropSig = LLBC.MutexGuardLib.guardDropSigOf τ := by
  have har := allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  simp [substGFunSig, gGuardDropSig, instRegions, instOutlives, dedupRegionsAux,
    LLBCSharp.Ty.nonStaticRegions, har,
    substGTy, substGAdtSpec_gMutexGuardSpec, LLBC.MutexGuardLib.guardDropSigOf]

/-! ## Section 3: The 5 Flagship Generic `GFunDecl`s -/

/-- `fn id<T>(x : T) -> T { ret := move x; return }` -/
def idGenDecl : GFunDecl :=
  { name := "id"
    tyParams := [{ id := 0, implicitRegion := some 10 }]
    regions := []
    params := [("x", .tvar 0)]
    locals := []
    retVar := "ret"
    retTy := .tvar 0
    body := .seq (.assign (.var "ret" (.tvar 0)) (.op (.move (.var "x" (.tvar 0))))) .ret }

/-- `fn swap<'0, T>(x : &'0 mut T, y : &'0 mut T) -> (&'0 mut T, &'0 mut T)` -/
def swapGenDecl : GFunDecl :=
  { name := "swap"
    tyParams := [{ id := 0, implicitRegion := some 10, outlivesRegions := [0] }]
    regions := [0]
    params := [("x", .refMut 0 (.tvar 0)), ("y", .refMut 0 (.tvar 0))]
    locals := []
    retVar := "ret"
    retTy := .pair (.refMut 0 (.tvar 0)) (.refMut 0 (.tvar 0))
    body :=
      .seq
        (.assign (.var "ret" (.pair (.refMut 0 (.tvar 0)) (.refMut 0 (.tvar 0))))
          (.op (.pair (.move (.var "y" (.refMut 0 (.tvar 0))))
                      (.move (.var "x" (.refMut 0 (.tvar 0)))))))
        .ret }

/-- `fn choose<'0, T>(b : bool, x : &'0 mut T, y : &'0 mut T) -> &'0 mut T` -/
def chooseGenDecl : GFunDecl :=
  { name := "choose"
    tyParams := [{ id := 0, implicitRegion := some 10, outlivesRegions := [0] }]
    regions := [0]
    params := [("b", .bool), ("x", .refMut 0 (.tvar 0)), ("y", .refMut 0 (.tvar 0))]
    locals := []
    retVar := "ret"
    retTy := .refMut 0 (.tvar 0)
    body :=
      .seq
        (.ite (.copy (.var "b" .bool))
          (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "x" (.refMut 0 (.tvar 0))))))
          (.assign (.var "ret" (.refMut 0 (.tvar 0))) (.op (.move (.var "y" (.refMut 0 (.tvar 0)))))))
        .ret }

/-- `fn f_mut2<'0, '1, T>(x : &'0 mut T, y : &'1 mut T) -> (&'0 mut T, &'1 mut T)` -/
def fMut2GenDecl : GFunDecl :=
  { name := "f_mut2"
    tyParams := [{ id := 0, implicitRegion := some 10, outlivesRegions := [0, 1] }]
    regions := [0, 1]
    params := [("x", .refMut 0 (.tvar 0)), ("y", .refMut 1 (.tvar 0))]
    locals := []
    retVar := "ret"
    retTy := .pair (.refMut 0 (.tvar 0)) (.refMut 1 (.tvar 0))
    body :=
      .seq
        (.assign (.var "ret" (.pair (.refMut 0 (.tvar 0)) (.refMut 1 (.tvar 0))))
          (.op (.pair (.move (.var "x" (.refMut 0 (.tvar 0))))
                      (.move (.var "y" (.refMut 1 (.tvar 0)))))))
        .ret }

/-- `fn swap_via_guards<'0, T: Send + NoBorrows>(m1 : &'0 Mutex<T>, m2 : &'0 Mutex<T>) -> ()`:
    acquires both guards via `mutex_lock`, obtains `&'1 mut T` and `&'2 mut T` via
    `guard_deref_mut` on local guard borrows `'1` and `'2`, swaps via `mem_swap(move p1, move p2)`,
    and drops both guards via `guard_drop` before exit (matching `MutexIncr.lean` so
    `guard_deref_mut`'s `emitBack = true` abstractions end cleanly before returning, preserving
    `RegionAbs.noPureShr` / `pureShrOk = true`). -/
def swapViaGuardsGenDecl : GFunDecl :=
  let gTy : GTy := .adt (gMutexGuardSpec 0 (.tvar 0))
  let mTy : GTy := .ref 0 (.adt (gMutexSpec (.tvar 0)))
  let gm1Ty : GTy := .refMut 1 gTy
  let gm2Ty : GTy := .refMut 2 gTy
  let p1Ty : GTy := .refMut 1 (.tvar 0)
  let p2Ty : GTy := .refMut 2 (.tvar 0)
  { name := "swap_via_guards"
    tyParams := [{ id := 0, isSend := true, noBorrows := true }]
    regions := [0]
    params := [("m1", mTy), ("m2", mTy)]
    locals :=
      [ ("g1", gTy), ("g2", gTy),
        ("gm1", gm1Ty), ("gm2", gm2Ty),
        ("p1", p1Ty), ("p2", p2Ty),
        ("u3", .unit), ("u1", .unit), ("u2", .unit) ]
    retVar := "ret"
    retTy := .unit
    body :=
      .seq (.call (.var "g1" gTy) "mutex_lock" [.move (.var "m1" mTy)])
        (.seq (.call (.var "g2" gTy) "mutex_lock" [.move (.var "m2" mTy)])
          (.seq (.assign (.var "gm1" gm1Ty) (.mutBorrow (.var "g1" gTy)))
            (.seq (.call (.var "p1" p1Ty) "guard_deref_mut" [.move (.var "gm1" gm1Ty)])
              (.seq (.assign (.var "gm2" gm2Ty) (.mutBorrow (.var "g2" gTy)))
                (.seq (.call (.var "p2" p2Ty) "guard_deref_mut" [.move (.var "gm2" gm2Ty)])
                  (.seq (.call (.var "u3" .unit) "mem_swap" [.move (.var "p1" p1Ty), .move (.var "p2" p2Ty)])
                    (.seq (.call (.var "u1" .unit) "guard_drop" [.move (.var "g1" gTy)])
                      (.seq (.call (.var "u2" .unit) "guard_drop" [.move (.var "g2" gTy)])
                        (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret))))))))) }

/-- List of all 5 flagship generic function declarations. -/
def flagshipGProg : GProg :=
  [idGenDecl, swapGenDecl, chooseGenDecl, fMut2GenDecl, swapViaGuardsGenDecl]

/-! ## Section 4: Concrete Substitutions & `ValidTySubst` Witnesses -/

def θ_int : TySubst := fun _ => .int

def θ_mutInt (c : LLBC.RegionVar) : TySubst := fun _ => .refMut c .int

def θ_shrInt (c : LLBC.RegionVar) : TySubst := fun _ => .ref c .int

def θ_cellInt : TySubst := fun _ => .adt (LLBC.CellLib.cellSpec .int)

def θ_mutexInt : TySubst := fun _ => .adt (LLBC.MutexGuardLib.mutexSpec .int)

def θ_mutexGuardInt (c : LLBC.RegionVar) : TySubst :=
  fun _ => .adt (LLBC.MutexGuardLib.mutexGuardSpec c .int)

/-! ### `id<T>` (`idGenDecl`) -/

theorem validTySubst_id_int :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_id_mutInt :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions (θ_mutInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_id_shrInt :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions (θ_shrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_id_cellInt :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_id_mutexInt :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions θ_mutexInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_id_mutexGuardInt :
    ValidTySubst idGenDecl.tyParams idGenDecl.regions (θ_mutexGuardInt 2) :=
  validTySubstBool_sound (by decide)

/-! ### `swap<'0, T>` (`swapGenDecl`) -/

theorem validTySubst_swap_int :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swap_mutInt :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions (θ_mutInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swap_cellInt :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swap_mutexInt :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions θ_mutexInt :=
  validTySubstBool_sound (by decide)

/-! ### `choose<'0, T>` (`chooseGenDecl`) -/

theorem validTySubst_choose_int :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_choose_mutInt :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions (θ_mutInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_choose_cellInt :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_choose_mutexInt :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions θ_mutexInt :=
  validTySubstBool_sound (by decide)

/-! ### `f_mut2<'0, '1, T>` (`fMut2GenDecl`) -/

theorem validTySubst_fMut2_int :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_fMut2_mutInt :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions (θ_mutInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_fMut2_cellInt :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_fMut2_mutexInt :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions θ_mutexInt :=
  validTySubstBool_sound (by decide)

/-! ### Shared-Borrow & `MutexGuard<'2, Int>` `ValidTySubst` Witnesses (`&'2 Int`, `MutexGuard<'2, Int>`) -/

/-- `MutexGuard<'2, Int>` has `regionBackModels := [none]`, so `hasShrBorrows = true`. -/
theorem mutexGuardInt_hasShrBorrows :
    (LLBCSharp.toSymbolicTy (θ_mutexGuardInt 2 0)).hasShrBorrows = true := by
  decide

theorem validTySubst_swap_shrInt :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions (θ_shrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_choose_shrInt :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions (θ_shrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_fMut2_shrInt :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions (θ_shrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swap_mutexGuardInt :
    ValidTySubst swapGenDecl.tyParams swapGenDecl.regions (θ_mutexGuardInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_choose_mutexGuardInt :
    ValidTySubst chooseGenDecl.tyParams chooseGenDecl.regions (θ_mutexGuardInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_fMut2_mutexGuardInt :
    ValidTySubst fMut2GenDecl.tyParams fMut2GenDecl.regions (θ_mutexGuardInt 2) :=
  validTySubstBool_sound (by decide)

/-! ### `swap_via_guards<'0, T: Send + NoBorrows>` (`swapViaGuardsGenDecl`) -/

theorem validTySubst_swapViaGuards_int :
    ValidTySubst swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swapViaGuards_cellInt :
    ValidTySubst swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_swapViaGuards_mutexInt :
    ValidTySubst swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions θ_mutexInt :=
  validTySubstBool_sound (by decide)

end LeanDev.LLBCSharp.Generic.Decls
