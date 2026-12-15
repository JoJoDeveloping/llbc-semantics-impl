import LeanDev.Examples.Lib.MemSwap
import LeanDev.LinkedProgNested
import LeanDev.AdequacyNested

/-!
# Borrow-Generalizing `core::mem::swap<T>` (`LeanDev/Examples/Lib/MemSwapBorrow.lean`)

Stage 3b-2 companion to `LeanDev/Examples/Lib/MemSwap.lean` lifting `τ.hasBorrows = false`
to borrow-bearing mutable-reference payloads `τ = &'b mut τ_in` (`τ_in` borrow-free,
specialized to `τ = &'b mut Int`), while `Examples/Lib/MemSwapShrBorrow.lean` covers
shared-reference payloads `τ = &'b τ_in` (`τ_in` borrow-free, specialized to `τ = &'b Int`),
keeping all of `LLBC/*` and `MemSwap.lean` untouched:
1. `memSwapBorrowSigOf τ name`: `fn name<'0, '1, ...>(a : &'0 mut τ, b : &'1 mut τ) -> ()`
   with `regions := [0, 1] ++ memSwapBorrowInnerRegs τ` and `outlives := []`
   (matching `substGFunSig (fun _ => τ) gMemSwapSig` in `Generic/Decls.lean`).
2. `memSwapBorrowRemSlotTys τ`: `[(c, [dt, dt])]` pipe→main residual slots when `τ` has a
   mutable give-back on `c`.
3. `memSwapBorrowSem τ`: Stage 1a/2b DAG `FnSem` returning `[b_main0, b_main1]` plus
   `[b_pipe_c, b_main_c]` per `c ∈ memSwapBorrowInnerRegs τ` (`ins.reverse` in `pipe_c`,
   `ins` in `main_c`).
4. `memSwapBorrowExternOf`, `memSwapBorrowExternOf_wellFormed_flat` /
   `memSwapBorrowExternOf_wellFormedDag_refMut`, and
   `memSwapBorrowExternOf_externFnBodySound_flat` /
   `memSwapBorrowExternOf_externFnBodySound_refMut` /
   `memSwapBorrowExternOf_externFnBodySound_refMutInt` against `ExternFnBodySoundNested`
   for borrow-free `τ` and mutable-reference payloads `τ = &'b mut τ_in` (`τ = &'b mut Int`).
-/

namespace LeanDev.LLBC.MemSwapLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Signature, Residual Slots, `ITree` Semantics, & Packager -/

section Defs

/-- Deduplicated borrow regions inside `τ` disjoint from the outer reference regions `0, 1`. -/
@[reducible] def memSwapBorrowInnerRegs (τ : LLBC.Ty) : List LLBC.RegionVar :=
  ((LLBCSharp.toSymbolicTy τ).allRegions.filter (fun c => c != 0 && c != 1)).eraseDups

/-- Stage 2b DAG-compatible signature for `core::mem::swap<T>` over `τ`. -/
@[reducible] def memSwapBorrowSigOf (τ : LLBC.Ty) (name : String := "mem_swap") : LLBC.FunSig :=
  let inner := memSwapBorrowInnerRegs τ
  { name := name
    regions := [0, 1] ++ inner
    params := [("a", .refMut 0 τ), ("b", .refMut 1 τ)]
    retTy := .unit
    emitBack := Bool.false
    outlives := [] }

/-- Semantic `ITree` model for `mem_swap`: swaps outer give-backs `[hv_b], [hv_a]` and, for each
    inner region `c`, swaps pipe give-backs (`ins.reverse`) and forwards them in `main_c`. -/
def memSwapBorrowSem (τ : LLBC.Ty) {Eff : LeanDev.ITree.Effect} : LLBCSharp.FnSem Eff
  | [hv_a, hv_b] =>
    let b0 : LLBCSharp.BackClosure Eff := fun _ => ITree.ret [hv_b]
    let b1 : LLBCSharp.BackClosure Eff := fun _ => ITree.ret [hv_a]
    let innerBacks : List (LLBCSharp.BackClosure Eff) :=
      (memSwapBorrowInnerRegs τ).flatMap fun _ =>
        [(fun ins => ITree.ret ins.reverse : LLBCSharp.BackClosure Eff),
         (fun ins => ITree.ret ins : LLBCSharp.BackClosure Eff)]
    ITree.ret (.inl (.lit .unit, [b0, b1] ++ innerBacks))
  | _ => ITree.ub

/-- Package `mem_swap` for borrow-bearing `τ` as an `ExternFunNested Eff`. -/
@[reducible] def memSwapBorrowExternOf {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap") : ExternFunNested Eff :=
  { sig := memSwapBorrowSigOf τ name
    plDecl := memSwapPLDeclOf τ name
    fSem := memSwapBorrowSem τ }

end Defs

/-! ## 2. Signature & Well-Formedness (`WellFormed` / `WellFormedDag`) -/

section WellFormedness

theorem memSwapBorrowExternOf_matchesLLBCSig {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap") :
    (memSwapBorrowExternOf (Eff := Eff) τ name).plDecl.MatchesLLBCSig
      (memSwapBorrowExternOf (Eff := Eff) τ name).sig :=
  ⟨rfl, rfl, rfl, by
    dsimp only [memSwapBorrowExternOf, memSwapPLDeclOf, List.map, List.cons_append]
    decide⟩

private theorem memSwapBorrowInnerRegs_mem_ne {τ : LLBC.Ty} {c : LLBC.RegionVar}
    (hc : c ∈ memSwapBorrowInnerRegs τ) : c ≠ 0 ∧ c ≠ 1 := by
  dsimp only [memSwapBorrowInnerRegs] at hc
  rw [List.mem_eraseDups] at hc
  simp only [List.mem_filter, bne_iff_ne, ne_eq, Bool.and_eq_true] at hc
  exact hc.2

private theorem nodup_eraseDupsBy_loop_local {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) xs acc).Nodup
  | [], acc, hacc =>
    (List.Perm.nodup_iff (List.reverse_perm acc)).mpr (by simpa [List.eraseDupsBy.loop] using hacc)
  | x :: xs, acc, hacc => by
    dsimp only [List.eraseDupsBy.loop]
    split
    · exact nodup_eraseDupsBy_loop_local xs acc hacc
    · rename_i hne
      refine nodup_eraseDupsBy_loop_local xs (x :: acc) (List.nodup_cons.mpr ⟨?_, hacc⟩)
      intro hx
      simp only [List.any_eq_false] at hne
      exact hne x hx (beq_self_eq_true x)

private theorem nodup_eraseDups_local {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop_local xs [] List.nodup_nil

theorem memSwapBorrowExternOf_regions_nodup {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap") :
    (memSwapBorrowExternOf (Eff := Eff) τ name).sig.regions.Nodup := by
  dsimp only [memSwapBorrowExternOf, memSwapBorrowSigOf]
  have hnd : (memSwapBorrowInnerRegs τ).Nodup := nodup_eraseDups_local _
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
  · change ¬ (0 ∈ [1] ++ memSwapBorrowInnerRegs τ)
    rw [List.mem_append]
    rintro (h0 | hc)
    · exact absurd h0 (by decide)
    · exact (memSwapBorrowInnerRegs_mem_ne hc).1 rfl
  · intro hc; exact (memSwapBorrowInnerRegs_mem_ne hc).2 rfl

theorem memSwapBorrowInnerRegs_eq_nil_of_noRegions {τ : LLBC.Ty}
    (hregs : (LLBCSharp.toSymbolicTy τ).allRegions = []) :
    memSwapBorrowInnerRegs τ = [] := by
  simp [memSwapBorrowInnerRegs, hregs]

theorem memSwapBorrowInnerRegs_refMut {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hregs : (LLBCSharp.toSymbolicTy τ_in).allRegions = []) :
    memSwapBorrowInnerRegs (.refMut b τ_in) = [b] := by
  have hb0' : (b != 0) = true := bne_iff_ne.mpr hb0
  have hb1' : (b != 1) = true := bne_iff_ne.mpr hb1
  simp only [memSwapBorrowInnerRegs, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
    hregs, List.filter_cons, hb0', hb1', Bool.and_self, ↓reduceIte, List.filter_nil]
  rfl

theorem memSwapBorrowSigOf_eq_flat (τ : LLBC.Ty) (name : String := "mem_swap")
    (hinner : memSwapBorrowInnerRegs τ = []) :
    memSwapBorrowSigOf τ name = memSwapSigOf τ name := by
  simp [memSwapBorrowSigOf, memSwapSigOf, hinner]

private theorem hasBorrows_false_noRefInRef :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.noRefInRef = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_noRefInRef τ₀ h
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, hasBorrows_false_noRefInRef τ₀ h.1,
      hasBorrows_false_noRefInRef τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, hasBorrows_false_noRefInRef τ₀ h.1,
      hasBorrows_false_noRefInRef τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

private theorem hasBorrows_false_hasSelfNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.hasSelfNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_hasSelfNestedMut_false τ₀ h
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, hasBorrows_false_hasSelfNestedMut_false τ₀ h.1,
      hasBorrows_false_hasSelfNestedMut_false τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, hasBorrows_false_hasSelfNestedMut_false τ₀ h.1,
      hasBorrows_false_hasSelfNestedMut_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

private theorem hasBorrows_false_collectNestedOuterRegions_nil (ρ : LLBCSharp.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.collectNestedOuterRegions ρ = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_collectNestedOuterRegions_nil ρ τ₀ h
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      hasBorrows_false_collectNestedOuterRegions_nil ρ τ₀ h.1,
      hasBorrows_false_collectNestedOuterRegions_nil ρ τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      hasBorrows_false_collectNestedOuterRegions_nil ρ τ₀ h.1,
      hasBorrows_false_collectNestedOuterRegions_nil ρ τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

mutual
private theorem llbc_allRegions_nil_containsRegion_false (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.allRegions = [] → τ.containsRegion ρ = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .unsafeCell τ₀, hr => llbc_allRegions_nil_containsRegion_false ρ τ₀ hr
  | .pair τ₀ τ₁, hr | .sum τ₀ τ₁, hr => by
    simp only [LLBC.Ty.allRegions, List.append_eq_nil_iff] at hr
    simp [LLBC.Ty.containsRegion,
      llbc_allRegions_nil_containsRegion_false ρ τ₀ hr.1,
      llbc_allRegions_nil_containsRegion_false ρ τ₁ hr.2]
  | .adt (.mk _ args _ _ _ rs _), hr => by
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.append_eq_nil_iff] at hr
    simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, hr.1,
      llbc_allRegions_nil_containsRegion_false_list ρ args hr.2]
  | .ref _ _, hr | .refMut _ _, hr => by simp [LLBC.Ty.allRegions] at hr
termination_by τ => sizeOf τ

private theorem llbc_allRegions_nil_containsRegion_false_list (ρ : LLBC.RegionVar) :
    ∀ (ts : LLBC.TyList), ts.allRegions = [] → ts.containsRegion ρ = Bool.false
  | .nil, _ => rfl
  | .cons τ ts, hr => by
    simp only [LLBC.TyList.allRegions, List.append_eq_nil_iff] at hr
    simp [LLBC.TyList.containsRegion,
      llbc_allRegions_nil_containsRegion_false ρ τ hr.1,
      llbc_allRegions_nil_containsRegion_false_list ρ ts hr.2]
termination_by ts => sizeOf ts
end

private theorem allRegions_nil_containsRegion_false (ρ : LLBCSharp.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.allRegions = [] → τ.containsRegion ρ = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .unsafeCell τ₀, hr => allRegions_nil_containsRegion_false ρ τ₀ hr
  | .pair τ₀ τ₁, hr | .sum τ₀ τ₁, hr => by
    simp only [LLBCSharp.Ty.allRegions, List.append_eq_nil_iff] at hr
    simp [LLBCSharp.Ty.containsRegion,
      allRegions_nil_containsRegion_false ρ τ₀ hr.1,
      allRegions_nil_containsRegion_false ρ τ₁ hr.2]
  | .adt s, hr => by
    dsimp only [LLBCSharp.Ty.allRegions] at hr
    rw [LLBC.AdtSpec.allRegions_eq, List.append_eq_nil_iff] at hr
    simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hr.1,
      llbc_allRegions_nil_containsRegion_false_list ρ s.typeArgs hr.2]
  | .ref _ _, hr | .refMut _ _, hr => by simp [LLBCSharp.Ty.allRegions] at hr

private theorem mem_allRegions_zero_or_one_of_inner_nil {τ : LLBC.Ty}
    (hinner : memSwapBorrowInnerRegs τ = []) :
    ∀ x ∈ (LLBCSharp.toSymbolicTy τ).allRegions, x = 0 ∨ x = 1 := by
  intro x hx
  by_cases hx0 : x = 0
  · exact .inl hx0
  · by_cases hx1 : x = 1
    · exact .inr hx1
    · exfalso
      have hmem : x ∈ memSwapBorrowInnerRegs τ := by
        dsimp only [memSwapBorrowInnerRegs]
        rw [List.mem_eraseDups]
        exact List.mem_filter.mpr ⟨hx, by simp [hx0, hx1]⟩
      rw [hinner] at hmem
      cases hmem

private theorem hasBorrows_false_collectNestedOuterRegionsDag_nil (ρ : LLBCSharp.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.collectNestedOuterRegionsDag ρ = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasBorrows_false_collectNestedOuterRegionsDag_nil ρ τ₀ h
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      hasBorrows_false_collectNestedOuterRegionsDag_nil ρ τ₀ h.1,
      hasBorrows_false_collectNestedOuterRegionsDag_nil ρ τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      hasBorrows_false_collectNestedOuterRegionsDag_nil ρ τ₀ h.1,
      hasBorrows_false_collectNestedOuterRegionsDag_nil ρ τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

theorem memSwapBorrowExternOf_wellFormed_flat {Eff : LeanDev.ITree.Effect}
    (τ : LLBC.Ty) (name : String := "mem_swap")
    (hnb : τ.hasBorrows = Bool.false)
    (hinner : memSwapBorrowInnerRegs τ = []) :
    (memSwapBorrowExternOf (Eff := Eff) τ name).WellFormed := by
  have hsig : memSwapBorrowSigOf τ name = memSwapSigOf τ name :=
    memSwapBorrowSigOf_eq_flat τ name hinner
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hall := mem_allRegions_zero_or_one_of_inner_nil hinner
  have hself := hasBorrows_false_hasSelfNestedMut_false _ hnb_sym
  have hcol0 := hasBorrows_false_collectNestedOuterRegions_nil 0 _ hnb_sym
  have hcol1 := hasBorrows_false_collectNestedOuterRegions_nil 1 _ hnb_sym
  have heq_stub : (memSwapBorrowExternOf (Eff := Eff) τ name).toSymbolicStub =
      (memSwapSigOf τ name).toSymbolicStub := by
    have hinfer : LLBCSharp.inferRemSlotTysFunSig (memSwapBorrowSigOf τ name) = [] := by
      have hn : LLBCSharp.nestedInnerRegionsDagOf (memSwapBorrowSigOf τ name).regions
          ((memSwapBorrowSigOf τ name).params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd))
          (LLBCSharp.toSymbolicTy (memSwapBorrowSigOf τ name).retTy) = [] := by
        dsimp only [memSwapBorrowSigOf, LLBCSharp.nestedInnerRegionsDagOf,
          LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag, Function.comp_def]
        rw [hinner, List.append_nil]
        refine List.filter_eq_nil_iff.mpr fun ρ hρ => ?_
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hρ
        rcases hρ with rfl | rfl
        · have hc := hasBorrows_false_collectNestedOuterRegionsDag_nil 0 _ hnb_sym
          simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegionsDag, hnb_sym, hc]
        · have hc := hasBorrows_false_collectNestedOuterRegionsDag_nil 1 _ hnb_sym
          simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegionsDag, hnb_sym, hc]
      dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig,
        memSwapBorrowSigOf] at hn ⊢
      rw [hn]; rfl
    dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf]
    rw [hinfer, hsig]; rfl
  refine ⟨memSwapBorrowExternOf_matchesLLBCSig τ name,
    memSwapBorrowExternOf_regions_nodup τ name, ?_⟩
  rw [heq_stub]
  dsimp only [funDeclNestedSigWF]
  have hcr_st : (LLBCSharp.toSymbolicTy τ).containsRegion LLBCSharp.staticRegion = Bool.false :=
    LLBCSharp.Ty.containsRegion_false_of_hasBorrows_false LLBCSharp.staticRegion hnb_sym
  have hsh_st : (LLBCSharp.toSymbolicTy τ).staticShapeOk = Bool.true :=
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb_sym
  have hns_0 :
      ∀ x ∈ (LLBCSharp.Ty.refMut 0 (LLBCSharp.toSymbolicTy τ)).nonStaticRegions, x = 0 ∨ x = 1 := by
    intro x hx
    have hx' := (LLBCSharp.Ty.mem_nonStaticRegions_iff x _).mp hx
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons] at hx'
    rcases hx'.1 with rfl | hrest
    · exact .inl rfl
    · exact hall x hrest
  have hns_1 :
      ∀ x ∈ (LLBCSharp.Ty.refMut 1 (LLBCSharp.toSymbolicTy τ)).nonStaticRegions, x = 0 ∨ x = 1 := by
    intro x hx
    have hx' := (LLBCSharp.Ty.mem_nonStaticRegions_iff x _).mp hx
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons] at hx'
    rcases hx'.1 with rfl | hrest
    · exact .inr rfl
    · exact hall x hrest
  simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.regionsStaticWF, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem, List.mem_cons,
    List.not_mem_nil, _root_.or_false, List.isEmpty_iff, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨⟨⟨⟨⟨⟨⟨by decide, .inl (by decide)⟩, fun _ hp => nomatch hp⟩, ?_⟩,
      fun _ hp => nomatch hp⟩, rfl⟩, fun _ hρ => nomatch hρ⟩, rfl⟩
    intro p hp
    simp only [List.map, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk, hcr_st, hsh_st], ?_⟩
      simpa [LLBCSharp.toSymbolicTy] using hns_0
    · refine ⟨by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk, hcr_st, hsh_st]; left; decide, ?_⟩
      simpa [LLBCSharp.toSymbolicTy] using hns_1
  · simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
    simp [LLBCSharp.wellShapedNested2Sig, LLBCSharp.nestedInnerRegionsOf,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions, hcol0, hcol1, hnb_sym]
  · simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
    simp [LLBCSharp.hasSelfNestedMut, LLBCSharp.Ty.hasSelfNestedMut, hself, hnb_sym]
  · simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
    left
    simp [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion,
      LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
      hcol0, hcol1, hnb_sym]
  · right; exact ⟨trivial, trivial⟩

theorem memSwapBorrowExternOf_funDeclDagSigWF_refMut {Eff : LeanDev.ITree.Effect}
    {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hregs : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    (name : String := "mem_swap")
    (hbs : b ≠ LLBCSharp.staticRegion := by decide) :
    funDeclDagSigWF (memSwapBorrowExternOf (Eff := Eff) (.refMut b τ_in) name).toSymbolicStub =
      Bool.true := by
  have hinner : memSwapBorrowInnerRegs (.refMut b τ_in) = [b] :=
    memSwapBorrowInnerRegs_refMut hb0 hb1 hregs
  have hnb_sym : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_in).trans hnb
  have hflat_sym : (LLBCSharp.toSymbolicTy τ_in).flatMut = Bool.true :=
    Ty.flatMut_of_hasBorrows_false hnb_sym
  have hsh_sym : (LLBCSharp.toSymbolicTy τ_in).staticShapeOk = Bool.true :=
    LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb_sym
  have hcr_st : (LLBCSharp.toSymbolicTy τ_in).containsRegion LLBCSharp.staticRegion = Bool.false :=
    allRegions_nil_containsRegion_false LLBCSharp.staticRegion _ hregs
  have hgb_b : LLBCSharp.giveBackDataTy? [b] (.refMut b (LLBCSharp.toSymbolicTy τ_in)) =
      some (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in)) := by
    simp [LLBCSharp.giveBackDataTy?]
  have hnorir_in : (LLBCSharp.toSymbolicTy τ_in).noRefInRef = Bool.true :=
    hasBorrows_false_noRefInRef _ hnb_sym
  have hself_in : (LLBCSharp.toSymbolicTy τ_in).hasSelfNestedMut = Bool.false :=
    hasBorrows_false_hasSelfNestedMut_false _ hnb_sym
  have hcr0 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 0 = Bool.false :=
    allRegions_nil_containsRegion_false 0 _ hregs
  have hcr1 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 1 = Bool.false :=
    allRegions_nil_containsRegion_false 1 _ hregs
  have hcrb : (LLBCSharp.toSymbolicTy τ_in).containsRegion b = Bool.false :=
    allRegions_nil_containsRegion_false b _ hregs
  have hcol0 := hasBorrows_false_collectNestedOuterRegions_nil 0 _ hnb_sym
  have hcol1 := hasBorrows_false_collectNestedOuterRegions_nil 1 _ hnb_sym
  have hcolb := hasBorrows_false_collectNestedOuterRegions_nil b _ hnb_sym
  have hb0_f : ((0 : LLBC.RegionVar) == b) = false := beq_false_of_ne hb0.symm
  have hb1_f : ((1 : LLBC.RegionVar) == b) = false := beq_false_of_ne hb1.symm
  have hnir_dag : LLBCSharp.nestedInnerRegionsDagOf [0, 1, b]
        [.refMut 0 (.refMut b (LLBCSharp.toSymbolicTy τ_in)),
         .refMut 1 (.refMut b (LLBCSharp.toSymbolicTy τ_in))] .unit = [b] := by
    have hhn : (LLBCSharp.toSymbolicTy τ_in).nestedMutShapeOk = Bool.true :=
      Ty.flatMut_imp_nestedMutShapeOk hflat_sym
    have hcol0_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil 0 _ hnb_sym
    have hcol1_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil 1 _ hnb_sym
    have hcolb_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil b _ hnb_sym
    simp [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
      LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag,
      LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.containsRegion,
      hnb_sym, hhn, hcr0, hcr1, hcrb, hcol0_dag, hcol1_dag, hcolb_dag,
      hb0.symm, hb1.symm]
    decide
  dsimp only [funDeclDagSigWF, ExternFunNested.toSymbolicStub, memSwapBorrowExternOf,
    memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig]
  rw [hinner]
  simp only [List.map, Function.comp_def, LLBCSharp.toSymbolicTy,
    show ([0, 1] ++ [b] : List LLBC.RegionVar) = [0, 1, b] from rfl]
  rw [hnir_dag]
  simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.FunDecl.regionsStaticWF, LLBCSharp.Ty.staticShapeOk,
    LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
    LLBCSharp.Ty.allRegions, hregs, LLBCSharp.hasSelfNestedMut,
    LLBCSharp.Ty.hasSelfNestedMut, hself_in,
    LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion,
    LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
    LLBCSharp.Ty.containsRegion, LLBCSharp.FunDecl.nestedInnerRegionsDag,
    LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.Ty.noRefInRef, hnorir_in,
    LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut,
    hnb_sym, hflat_sym, hsh_sym, hcr_st, hbs, hbs.symm,
    hcr0, hcr1, hcrb, hcol0, hcol1, hcolb, hb0_f, hb1_f, hb0.symm, hb1.symm]
  exact ⟨⟨by decide, by decide⟩, .inl (by decide)⟩

theorem memSwapBorrowExternOf_wellFormedDag_refMut {Eff : LeanDev.ITree.Effect}
    {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hregs : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    (name : String := "mem_swap")
    (hbs : b ≠ LLBCSharp.staticRegion := by decide) :
    (memSwapBorrowExternOf (Eff := Eff) (.refMut b τ_in) name).plDecl.MatchesLLBCSig
        (memSwapBorrowExternOf (Eff := Eff) (.refMut b τ_in) name).sig ∧
      (memSwapBorrowExternOf (Eff := Eff) (.refMut b τ_in) name).sig.regions.Nodup ∧
      funDeclDagSigWF (memSwapBorrowExternOf (Eff := Eff) (.refMut b τ_in) name).toSymbolicStub =
        Bool.true :=
  ⟨memSwapBorrowExternOf_matchesLLBCSig (.refMut b τ_in) name,
   memSwapBorrowExternOf_regions_nodup (.refMut b τ_in) name,
   memSwapBorrowExternOf_funDeclDagSigWF_refMut hb0 hb1 hnb hregs name hbs⟩

end WellFormedness

/-! ## 3. Flat Borrow-Free Soundness (`ExternFnBodySoundNested`) -/

section SoundnessFlat

private theorem memSwapSig_isStage1aFlatSig (τ : LLBC.Ty) (name : String)
    (hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (hinner : memSwapBorrowInnerRegs τ = []) :
    (memSwapBorrowExternOf (Eff := Eff) τ name).toSymbolicStub.isStage1aFlatSig = Bool.true := by
  have hcol0 := hasBorrows_false_collectNestedOuterRegionsDag_nil 0 _ hnb_sym
  have hcol1 := hasBorrows_false_collectNestedOuterRegionsDag_nil 1 _ hnb_sym
  dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, ExternFunNested.toSymbolicStub,
    memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub]
  rw [hinner]
  simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
  simp [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
    LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag,
    hcol0, hcol1, hnb_sym]

theorem memSwapBorrowExternOf_externFnBodySound_flat {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff} (τ : LLBC.Ty)
    (hnb : τ.hasBorrows = Bool.false)
    (hinner : memSwapBorrowInnerRegs τ = [])
    {name : String} (hfind : lp.fnEnv name = some (memSwapBorrowExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    ExternFnBodySoundNested st (GF := GF) MSpecs lp (memSwapBorrowExternOf τ name) := by
  intro _ γt E hsub i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hflat1a : i.fd.isStage1aFlatSig = Bool.true := by
    rw [hi_fd]; exact memSwapSig_isStage1aFlatSig τ name hnb_sym hinner
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog Hall
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %hmeta, Hargs, Htoks, Hwp⟩
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩
  rw [hi_fn] at hfn_eq
  dsimp only [memSwapBorrowExternOf, memSwapBorrowSigOf] at hfn_eq
  rw [hfind] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_a_ptr, vs_b_ptr, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v_a_llbc, v_b_llbc, hv_in_llbc⟩ := list_exists_2_of_len_eq (by
    rw [hi_fd] at hlen_llbc
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_a, hv_b, hhvs_eq⟩ := list_exists_2_of_len_eq (by
    rw [hi_fd] at hlen_hvs
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  rw [hflat1a, hi_fd] at htm hshr
  dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] at htm hshr
  simp only [List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, ↓reduceIte] at htm hshr
  cases htm with
  | cons htm_a htm_rest =>
    cases htm_rest with
    | cons htm_b _ =>
      obtain ⟨ℓ_a, v_a_in, rfl, hplain_a⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_sym htm_a
      obtain ⟨ℓ_b, v_b_in, rfl, hplain_b⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_sym htm_b
      have hshr_nil : i.shrArgs = [] := by
        have href : (LLBCSharp.toSymbolicTy τ).hasRef = Bool.false :=
          LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
        simp only [LLBCSharp.IrisWP.llbcShrLeaves, LLBCSharp.toSymbolicTy,
          href, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hshr
        exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b_a, b_b, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      obtain ⟨b_tmp, rfl⟩ := list_exists_1_of_len_eq hlen_lb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          [("a", b_a), ("b", b_b), ("ret", retBlock), ("tmp", b_tmp)] y := by
        intro y; simpa [memSwapBorrowExternOf, memSwapPLDeclOf] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_a⟩, Hargs⟩
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_b⟩, _⟩
      icases (ownVal_borrowMut_elim γt ℓ_a v_a_in vs_a_ptr) $$ Hown_a with ⟨%a_a, #Haddr_a, %hvsa_eq, Hcells_a⟩
      icases (ownVal_borrowMut_elim γt ℓ_b v_b_in vs_b_ptr) $$ Hown_b with ⟨%a_b, #Haddr_b, %hvsb_eq, Hcells_b⟩
      subst hvsa_eq hvsb_eq
      icases (ownValCells_extract_slice γt a_a v_a_in hplain_a.to_ownPlainVal.hasOuterLoan_false) $$ Hcells_a
        with ⟨%vs_a, %hlen_va, Hsl_a, Hown_va⟩
      icases (ownValCells_extract_slice γt a_b v_b_in hplain_b.to_ownPlainVal.hasOuterLoan_false) $$ Hcells_b
        with ⟨%vs_b, %hlen_vb, Hsl_b, Hown_vb⟩
      have hsz_a : vs_a.length = τ.sizeof :=
        hlen_va.trans (hplain_a.sizeof_eq.trans (sizeof_toSymbolicTy τ))
      have hsz_b : vs_b.length = τ.sizeof :=
        hlen_vb.trans (hplain_b.sizeof_eq.trans (sizeof_toSymbolicTy τ))
      have hsz_pos : 0 < τ.sizeof := τ.sizeof_pos
      irevert Hblocks
      dsimp only [memSwapBorrowExternOf, memSwapPLDeclOf]
      simp only [List.cons_append, List.nil_append, List.map,
        List.zip_cons_cons, List.zip_nil_left, PL.Iris.ownBlocks_cons]
      iintro ⟨Hba_sz, Hba_sl, Hbb_sz, Hbb_sl, Hbt_sz, Hbt_sl, _⟩
      irevert Hwp
      rw [hhvs_eq]
      dsimp only [memSwapBorrowExternOf, memSwapBorrowSem]
      rw [hinner, List.flatMap_nil, List.append_nil]
      dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
      rw [LeanDev.ITree.Iris.wpWithAbort_ret]
      iintro HΨ_fupd
      have ha_lu : calleeEnv "a" = some b_a := by
        simpa [PL.Iris.lookupVarBlock] using henv' "a"
      have hb_lu : calleeEnv "b" = some b_b := by
        simpa [PL.Iris.lookupVarBlock] using henv' "b"
      have htmp_lu : calleeEnv "tmp" = some b_tmp := by
        simpa [PL.Iris.lookupVarBlock] using henv' "tmp"
      have hret_lu : calleeEnv "ret" = some retBlock := by
        simpa [PL.Iris.lookupVarBlock] using henv' "ret"
      simp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, ha_lu, hb_lu, htmp_lu, hret_lu]
      have hne_a : vs_a ≠ [] := by intro h; rw [h, List.length_nil] at hsz_a; omega
      have hne_b : vs_b ≠ [] := by intro h; rw [h, List.length_nil] at hsz_b; omega
      have hne_tmp : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
        intro h; have hl := congrArg List.length h; simp at hl; omega
      pl_steps <;>
        first
        | exact absurd ‹vs_a = []› hne_a
        | exact absurd ‹vs_b = []› hne_b
        | exact absurd ‹List.replicate τ.sizeof PL.Cell.bot = []› hne_tmp
        | skip
      have hbt_len : (List.replicate τ.sizeof PL.Cell.bot).length = vs_a.length := by
        rw [List.length_replicate, hsz_a]
      irevert Hbt_sz
      rw [hbt_len]
      iintro Hbt_sz
      ihave Hbvs : PL.Iris.ownBlocks [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, vs_a)] $$
          [Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl]
      · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
        iframe Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl
      iapply (PL.Iris.wp_callWrap_ret
        [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, vs_a)]
        (localBlocks := [b_a, b_b, b_tmp])
        (retBlock := retBlock) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl)
        $$ Hbvs Hret_sz Hret_sl
      iapply _root_.Iris.BI.later_intro
      ihave Hcells_a_new : LLBC.Iris.ownValCells γt a_a v_b_in $$ [Hsl_a Hown_vb]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_b.to_ownPlainVal.hasOuterLoan_false).mpr
        iexists vs_b; iframe Hsl_a Hown_vb
      ihave Hcells_b_new : LLBC.Iris.ownValCells γt a_b v_a_in $$ [Hsl_b Hown_va]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_a.to_ownPlainVal.hasOuterLoan_false).mpr
        iexists vs_a; iframe Hsl_b Hown_va
      have hi_fd_proj : i.fd.hasProjSig = Bool.false := by
        rw [hi_fd]
        simpa [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig, LLBCSharp.Ty.hasProjTy,
          LLBCSharp.toSymbolicTy] using hnb_sym
      have hi_fd_mut : i.fd.hasNonStaticMutSignature = Bool.true := by
        rw [hi_fd]
        simp [ExternFunNested.toSymbolicStub, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
          LLBCSharp.toSymbolicTy]
      unfold LLBCSharp.IrisWP.funSpecPostNested
      rw [hflat1a]
      simp only [hi_fd_proj, hi_fd_mut, Bool.false_eq_true, ↓reduceIte]
      rw [hi_fd]
      dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
      rw [hinner, List.append_nil]
      iexists (.lit .unit), (.lit .unit), [fun _ => ITree.ret [hv_b], fun _ => ITree.ret [hv_a]], []
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, .nil⟩
      isplitl []
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []; ipureintro; rfl; ipureintro; trivial
      isplitl []
      · dsimp only [rawShrTokBag, List.map]; ipureintro; trivial
      isplitl [HΨ_fupd]
      · iexact HΨ_fupd
      dsimp only [List.zip, List.map, List.filter]
      rw [hv_in_llbc]
      have hlo_01 : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy (.refMut 1 τ))
          (.borrowMut ℓ_b v_b_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_10 : LLBCSharp.IrisWP.llbcLoansAt 1 (LLBCSharp.toSymbolicTy (.refMut 0 τ))
          (.borrowMut ℓ_a v_a_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_00 : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy (.refMut 0 τ))
          (.borrowMut ℓ_a v_a_in) = [(ℓ_a, LLBCSharp.toSymbolicTy τ)] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      have hlo_11 : LLBCSharp.IrisWP.llbcLoansAt 1 (LLBCSharp.toSymbolicTy (.refMut 1 τ))
          (.borrowMut ℓ_b v_b_in) = [(ℓ_b, LLBCSharp.toSymbolicTy τ)] := by
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.toSymbolicTy]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hshr_nil, List.map]
      rw [BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_singleton.to_eq]
      simp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        hlo_00, hlo_01, hlo_10, hlo_11, List.nil_append, List.append_nil,
        List.filter_nil, List.map_nil, Bool.not_false]
      isplitl [Hcells_a_new]
      · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
        isplit
        · iintro _ Hraw; imodintro; iexact Hraw
        iintro %loanHVs %Φ_p %Ψ_p %hlen_l Hwp_b _ Hraw
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil
        irevert Hwp_b
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
        rw [LeanDev.ITree.Iris.wpWithAbort_ret]
        iintro Hwp_b
        imod Hwp_b with HΨ_p
        imodintro
        iexists [hv_b]
        isplitl []; · ipureintro; rfl
        iframe HΨ_p Hraw
        dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
        isplitl [Hcells_a_new]
        · iexists v_b_in
          isplitl [Hcells_a_new]
          · unfold LLBC.Iris.mutLoanTok; iexists a_a; iframe Haddr_a Hcells_a_new
          · ipureintro; exact hplain_b
        · ipureintro; trivial
      · dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
        isplit
        · iintro _ Hraw; imodintro; iexact Hraw
        iintro %loanHVs %Φ_p %Ψ_p %hlen_l Hwp_a _ Hraw
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil
        irevert Hwp_a
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
        rw [LeanDev.ITree.Iris.wpWithAbort_ret]
        iintro Hwp_a
        imod Hwp_a with HΨ_p
        imodintro
        iexists [hv_a]
        isplitl []; · ipureintro; rfl
        iframe HΨ_p Hraw
        dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
        isplitl [Hcells_b_new]
        · iexists v_a_in
          isplitl [Hcells_b_new]
          · unfold LLBC.Iris.mutLoanTok; iexists a_b; iframe Haddr_b Hcells_b_new
          · ipureintro; exact hplain_a
        · ipureintro; trivial

end SoundnessFlat

/-! ## 4. Borrow-Bearing `refMut` Soundness (`ExternFnBodySoundNested`, Branch 3 DAG) -/

section SoundnessBorrow

private theorem symTyMatchesOwn_refMut_plain_inv {b : RegionVar} {τ_in : LLBCSharp.Ty}
    {v : LLBC.Val} {hv : DataVal}
    (hsym : LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut b τ_in) v hv) :
    ∃ (ℓ_in : LLBC.Loan) (v_inner : LLBC.Val), v = .borrowMut ℓ_in v_inner := by
  cases hsym with
  | refMut _ _ _ _ _ _ _ => exact ⟨_, _, rfl⟩

private theorem tyMatchesDag_mutProj_refMut_inv {ρ_out b : RegionVar} {τ_in : LLBCSharp.Ty}
    {v : LLBC.Val} {hv : DataVal}
    (htm : LLBCSharp.IrisWP.TyMatchesLLBCDag (.refMut ρ_out (.refMut b τ_in)) v hv) :
    ∃ (ℓ_out ℓ_in : LLBC.Loan) (v_inner : LLBC.Val),
      v = .borrowMut ℓ_out (.borrowMut ℓ_in v_inner) ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut b τ_in) (.borrowMut ℓ_in v_inner) hv := by
  cases htm with
  | plain hnb_bad _ => simp [LLBCSharp.Ty.hasBorrows] at hnb_bad
  | «mut» hnb_bad _ => simp [LLBCSharp.Ty.hasBorrows] at hnb_bad
  | mutProj _ _ hsym =>
    obtain ⟨ℓ_in, v_inner, h_eq⟩ := symTyMatchesOwn_refMut_plain_inv hsym
    subst h_eq
    exact ⟨_, _, _, rfl, hsym⟩

private theorem projResMut_refMut_borrowMut_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b : RegionVar} {τ_in : LLBCSharp.Ty} (hnb : τ_in.hasBorrows = Bool.false)
    {ℓ : LLBC.Loan} {v_in : LLBC.Val} {hv : DataVal} :
    LLBCSharp.IrisWP.ProjResMut (GF := GF) γt [b] (.refMut b τ_in) (.borrowMut ℓ v_in) hv ⊢
      ∃ v_out : LLBC.Val, (ℓ ↦mut[γt] v_out) ∗ ⌜OwnPlainValTy τ_in v_out hv⌝ := by
  dsimp only [LLBCSharp.IrisWP.ProjResMut]
  simp [hnb]
  iintro ⟨%v_out, Htok, Hplain⟩
  iexists v_out; iframe Htok Hplain

private theorem projResMut_refMut_borrowMut_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {b : RegionVar} {τ_in : LLBCSharp.Ty} (hnb : τ_in.hasBorrows = Bool.false)
    {ℓ : LLBC.Loan} {v_in : LLBC.Val} {hv : DataVal} :
    (∃ v_out : LLBC.Val, (ℓ ↦mut[γt] v_out) ∗ ⌜OwnPlainValTy τ_in v_out hv⌝) ⊢
      LLBCSharp.IrisWP.ProjResMut (GF := GF) γt [b] (.refMut b τ_in) (.borrowMut ℓ v_in) hv := by
  dsimp only [LLBCSharp.IrisWP.ProjResMut]
  simp [hnb]
  iintro ⟨%v_out, Htok, Hplain⟩
  iexists v_out; iframe Htok Hplain

private theorem ownVal_borrowMut_reconstruct {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ℓ_in : LLBC.Loan} {a_in : PL.Addr} {v_in : LLBC.Val} :
    LLBC.Iris.loanAddrTok (GF := GF) ℓ_in a_in ∗
      LLBC.Iris.ownValCells (GF := GF) γt a_in v_in ⊢
      LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_in v_in) [.ptr a_in] := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨#Htok, Hcells⟩
  isplitl []
  · iexists a_in; iframe Htok; ipureintro; rfl
  · iexists a_in; iframe Htok Hcells

private theorem loanAddrTok_slice_ne {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {ℓ_a ℓ_b : LLBC.Loan} {a_a a_b : PL.Addr} {va vb : PL.Cell} :
    LLBC.Iris.loanAddrTok (GF := GF) ℓ_a a_a ∗
      LLBC.Iris.loanAddrTok (GF := GF) ℓ_b a_b ∗
      PL.Iris.pointsToSlice (GF := GF) a_a (.own 1) [va] ∗
      PL.Iris.pointsToSlice (GF := GF) a_b (.own 1) [vb] ⊢@{IProp GF} ⌜ℓ_a ≠ ℓ_b⌝ := by
  iintro ⟨#Ha, #Hb, Hsla, Hslb⟩
  by_cases hℓ : ℓ_a = ℓ_b
  · subst hℓ
    ihave %ha_eq : ⌜a_a = a_b⌝ $$ []
    · iapply (LLBC.Iris.loanAddrTok_agree (ℓ := ℓ_a) (a₁ := a_a) (a₂ := a_b))
      iframe Ha Hb
    subst ha_eq
    rw [(PL.Iris.pointsToSlice_singleton a_a (.own 1) va).to_eq,
      (PL.Iris.pointsToSlice_singleton a_a (.own 1) vb).to_eq]
    icases (PL.Iris.pointsToCell_valid_2 (addr := a_a) (dq₁ := .own 1) (dq₂ := .own 1)
        (c₁ := va) (c₂ := vb)) $$ [Hsla Hslb] with ⟨%hval, _⟩
    · iframe Hsla Hslb
    exfalso; have hlt := _root_.Iris.DFrac.valid_own_op hval; simp at hlt
  · ipureintro; exact hℓ

theorem memSwapBorrowExternOf_externFnBodySound_refMut {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff} {b : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hnb : τ_in.hasBorrows = Bool.false)
    (hregs : (LLBCSharp.toSymbolicTy τ_in).allRegions = [])
    {name : String} (hfind : lp.fnEnv name = some (memSwapBorrowExternOf (.refMut b τ_in) name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    ExternFnBodySoundNested st (GF := GF) MSpecs lp (memSwapBorrowExternOf (.refMut b τ_in) name) := by
  intro _ γt E hsub i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hinner : memSwapBorrowInnerRegs (.refMut b τ_in) = [b] :=
    memSwapBorrowInnerRegs_refMut hb0 hb1 hregs
  have hnb_sym : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_in).trans hnb
  have hflat_sym : (LLBCSharp.toSymbolicTy τ_in).flatMut = Bool.true :=
    Ty.flatMut_of_hasBorrows_false hnb_sym
  have hnest_sym : (LLBCSharp.toSymbolicTy τ_in).nestedMutShapeOk = Bool.true :=
    Ty.flatMut_imp_nestedMutShapeOk hflat_sym
  have hcr0 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 0 = Bool.false :=
    allRegions_nil_containsRegion_false 0 _ hregs
  have hcr1 : (LLBCSharp.toSymbolicTy τ_in).containsRegion 1 = Bool.false :=
    allRegions_nil_containsRegion_false 1 _ hregs
  have hcrb : (LLBCSharp.toSymbolicTy τ_in).containsRegion b = Bool.false :=
    allRegions_nil_containsRegion_false b _ hregs
  have hcol0 := hasBorrows_false_collectNestedOuterRegions_nil 0 _ hnb_sym
  have hcol1 := hasBorrows_false_collectNestedOuterRegions_nil 1 _ hnb_sym
  have hcolb := hasBorrows_false_collectNestedOuterRegions_nil b _ hnb_sym
  have hcol0_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil 0 _ hnb_sym
  have hcol1_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil 1 _ hnb_sym
  have hcolb_dag := hasBorrows_false_collectNestedOuterRegionsDag_nil b _ hnb_sym
  have hb0_f : ((0 : LLBC.RegionVar) == b) = false := beq_false_of_ne hb0.symm
  have hb1_f : ((1 : LLBC.RegionVar) == b) = false := beq_false_of_ne hb1.symm
  have hgb_b : LLBCSharp.giveBackDataTy? [b] (.refMut b (LLBCSharp.toSymbolicTy τ_in)) =
      some (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in)) := by
    simp [LLBCSharp.giveBackDataTy?]
  have hflat1a_f : i.fd.isStage1aFlatSig = Bool.false := by
    rw [hi_fd]
    dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, ExternFunNested.toSymbolicStub,
      memSwapBorrowExternOf, ExternFunNested.inferOf, memSwapBorrowSigOf,
      LLBC.FunSig.toSymbolicStub]
    rw [hinner]
    simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
    simp [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
      LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag,
      LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.containsRegion,
      hnb_sym, hnest_sym, hcr0, hcr1, hcrb, hcol0_dag, hcol1_dag, hcolb_dag,
      hb0.symm, hb1.symm]
    decide
  have hn2_f : i.fd.isStage1bNested2Sig = Bool.false := by
    rw [hi_fd]
    dsimp only [LLBCSharp.FunDecl.isStage1bNested2Sig, ExternFunNested.toSymbolicStub,
      memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub]
    rw [hinner]
    simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy, Bool.and_eq_false_iff]
    left; right
    dsimp only [LLBCSharp.wellShapedNested2Sig]
    have hnir_eq :
        LLBCSharp.nestedInnerRegionsOf [0, 1, b]
          [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in)),
           LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in))]
          LLBCSharp.Ty.unit = [b] := by
      simp [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion,
        LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion,
        hnb_sym, hflat_sym, hcr0, hcr1, hcrb, hcol0, hcol1, hcolb, hb0.symm, hb1.symm]
      decide
    have hout_eq :
        LLBCSharp.outerRegionsOfInnerTys
          [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in)),
           LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in))]
          LLBCSharp.Ty.unit b = [0, 1] := by
      simp [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
        LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut,
        LLBCSharp.Ty.containsRegion, hnb_sym, hflat_sym, hcrb, hcolb, hb0.symm, hb1.symm]
      decide
    change (if _ then true else _) = false
    rw [show ([0, 1] ++ [b] : List LLBCSharp.RegionVar) = [0, 1, b] from rfl, hnir_eq]
    simp [hout_eq]
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog Hall
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %hmeta, Hargs, Htoks, Hwp⟩
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩
  rw [hi_fn] at hfn_eq
  dsimp only [memSwapBorrowExternOf, memSwapBorrowSigOf] at hfn_eq
  rw [hfind] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_a_ptr, vs_b_ptr, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v_a_llbc, v_b_llbc, hv_in_llbc⟩ := list_exists_2_of_len_eq (by
    rw [hi_fd] at hlen_llbc
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_a, hv_b, hhvs_eq⟩ := list_exists_2_of_len_eq (by
    rw [hi_fd] at hlen_hvs
    simpa [memSwapBorrowExternOf, memSwapBorrowSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  rw [hflat1a_f, hn2_f, hi_fd] at htm hshr
  dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] at htm hshr
  simp only [Bool.false_eq_true, ↓reduceIte, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm_a htm_rest =>
    cases htm_rest with
    | cons htm_b _ =>
      obtain ⟨ℓ_a, ℓ_a2, v_a2, rfl, hsym_a⟩ := tyMatchesDag_mutProj_refMut_inv htm_a
      obtain ⟨ℓ_b, ℓ_b2, v_b2, rfl, hsym_b⟩ := tyMatchesDag_mutProj_refMut_inv htm_b
      have hshr_nil : i.shrArgs = [] := by
        have href_in : (LLBCSharp.toSymbolicTy τ_in).hasRef = Bool.false :=
          LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym
        simp only [LLBCSharp.IrisWP.llbcShrLeavesDag,
          LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasRef, href_in,
          Bool.false_eq_true, ↓reduceIte, List.nil_append] at hshr
        exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b_a, b_b, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      obtain ⟨b_tmp, rfl⟩ := list_exists_1_of_len_eq hlen_lb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          [("a", b_a), ("b", b_b), ("ret", retBlock), ("tmp", b_tmp)] y := by
        intro y; simpa [memSwapBorrowExternOf, memSwapPLDeclOf] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_a⟩, Hargs⟩
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_b⟩, _⟩
      icases (ownVal_borrowMut_elim γt ℓ_a (.borrowMut ℓ_a2 v_a2) vs_a_ptr) $$ Hown_a with
        ⟨%a_a, #Haddr_a, %hvsa_eq, Hcells_a⟩
      icases (ownVal_borrowMut_elim γt ℓ_b (.borrowMut ℓ_b2 v_b2) vs_b_ptr) $$ Hown_b with
        ⟨%a_b, #Haddr_b, %hvsb_eq, Hcells_b⟩
      subst hvsa_eq hvsb_eq
      icases (ownValCells_extract_slice γt a_a (.borrowMut ℓ_a2 v_a2) rfl) $$ Hcells_a with
        ⟨%vs_a, %hlen_va, Hsl_a, Hown_va⟩
      icases (ownValCells_extract_slice γt a_b (.borrowMut ℓ_b2 v_b2) rfl) $$ Hcells_b with
        ⟨%vs_b, %hlen_vb, Hsl_b, Hown_vb⟩
      icases (ownVal_borrowMut_elim γt ℓ_a2 v_a2 vs_a) $$ Hown_va with
        ⟨%a_a2, #Haddr_a2, %hvs_a2, Hcells_a2⟩
      icases (ownVal_borrowMut_elim γt ℓ_b2 v_b2 vs_b) $$ Hown_vb with
        ⟨%a_b2, #Haddr_b2, %hvs_b2, Hcells_b2⟩
      subst hvs_a2 hvs_b2
      ihave %hℓ_ne : ⌜ℓ_a ≠ ℓ_b⌝ $$ [Hsl_a Hsl_b]
      · iapply (loanAddrTok_slice_ne (ℓ_a := ℓ_a) (ℓ_b := ℓ_b)
          (a_a := a_a) (a_b := a_b) (va := .ptr a_a2) (vb := .ptr a_b2))
        iframe Haddr_a Haddr_b Hsl_a Hsl_b
      irevert Hblocks
      dsimp only [memSwapBorrowExternOf, memSwapPLDeclOf, LLBC.Ty.sizeof]
      simp only [List.cons_append, List.nil_append, List.map,
        List.zip_cons_cons, List.zip_nil_left, PL.Iris.ownBlocks_cons]
      iintro ⟨Hba_sz, Hba_sl, Hbb_sz, Hbb_sl, Hbt_sz, Hbt_sl, _⟩
      irevert Hwp
      rw [hhvs_eq]
      dsimp only [memSwapBorrowExternOf, memSwapBorrowSem]
      rw [hinner]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
      rw [LeanDev.ITree.Iris.wpWithAbort_ret]
      iintro HΨ_fupd
      have ha_lu : calleeEnv "a" = some b_a := by
        simpa [PL.Iris.lookupVarBlock] using henv' "a"
      have hb_lu : calleeEnv "b" = some b_b := by
        simpa [PL.Iris.lookupVarBlock] using henv' "b"
      have htmp_lu : calleeEnv "tmp" = some b_tmp := by
        simpa [PL.Iris.lookupVarBlock] using henv' "tmp"
      have hret_lu : calleeEnv "ret" = some retBlock := by
        simpa [PL.Iris.lookupVarBlock] using henv' "ret"
      simp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimePlace, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, ha_lu, hb_lu, htmp_lu, hret_lu]
      pl_steps
      have hlen_bt : (List.replicate 1 PL.Cell.bot).length = ([PL.Cell.ptr a_a2] : List PL.Cell).length := rfl
      irevert Hbt_sz; rw [hlen_bt]; iintro Hbt_sz
      ihave Hbvs : PL.Iris.ownBlocks
          [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, [.ptr a_a2])] $$
          [Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl]
      · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
        iframe Hba_sz Hba_sl Hbb_sz Hbb_sl Hbt_sz Hbt_sl
      iapply (PL.Iris.wp_callWrap_ret
        [(b_a, [.ptr a_a]), (b_b, [.ptr a_b]), (b_tmp, [.ptr a_a2])]
        (localBlocks := [b_a, b_b, b_tmp])
        (retBlock := retBlock) (retSz := 1) (v_ret := [.lit .unit]) rfl rfl)
        $$ Hbvs Hret_sz Hret_sl
      iapply _root_.Iris.BI.later_intro
      ihave Hown_vb_new : LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_b2 v_b2) [.ptr a_b2] $$
          [Hcells_b2]
      · iapply ownVal_borrowMut_reconstruct; iframe Haddr_b2 Hcells_b2
      ihave Hown_va_new : LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_a2 v_a2) [.ptr a_a2] $$
          [Hcells_a2]
      · iapply ownVal_borrowMut_reconstruct; iframe Haddr_a2 Hcells_a2
      ihave Hcells_a_new : LLBC.Iris.ownValCells γt a_a (.borrowMut ℓ_b2 v_b2) $$ [Hsl_a Hown_vb_new]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .borrowMut ℓ_b2 v_b2) rfl).mpr
        iexists [.ptr a_b2]; iframe Hsl_a Hown_vb_new
      ihave Hcells_b_new : LLBC.Iris.ownValCells γt a_b (.borrowMut ℓ_a2 v_a2) $$ [Hsl_b Hown_va_new]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal (v := .borrowMut ℓ_a2 v_a2) rfl).mpr
        iexists [.ptr a_a2]; iframe Hsl_b Hown_va_new
      let v_out_a : LLBC.Val := .borrowMut ℓ_b2 v_b2
      let v_out_b : LLBC.Val := .borrowMut ℓ_a2 v_a2
      let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ v_new shr_new =>
        iprop(⌜shr_new = [] ∧
          ((ℓ = ℓ_a → ∃ v', v_new = .borrowMut ℓ_b2 v') ∧
           (ℓ = ℓ_b → ∃ v', v_new = .borrowMut ℓ_a2 v'))⌝)
      let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
        fun _ _ _ _ => iprop(emp)
      let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
        if r == b then
          match hvs with
          | [hv₀, hv₁] =>
            iprop((∃ v₀ : LLBC.Val, (ℓ_a2 ↦mut[γt] v₀) ∗
                    ⌜OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v₀ hv₀⌝) ∗
                  (∃ v₁ : LLBC.Val, (ℓ_b2 ↦mut[γt] v₁) ∗
                    ⌜OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v₁ hv₁⌝))
          | _ => iprop(False)
        else iprop(emp)
      let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
        fun _ _ _ => iprop(emp)
      let outlEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
        fun _ _ _ => iprop(emp)
      let remAbsShr : RegionVar → IProp GF := fun _ => iprop(emp)
      let outerChildEdgeShr : RegionVar → RegionVar → IProp GF := fun _ _ => iprop(emp)
      let outlEdgeShr : RegionVar → RegionVar → IProp GF := fun _ _ => iprop(emp)
      let b0 : LLBCSharp.BackClosure Eff := fun _ => ITree.ret [hv_b]
      let b1 : LLBCSharp.BackClosure Eff := fun _ => ITree.ret [hv_a]
      let bp : LLBCSharp.BackClosure Eff := fun ins => ITree.ret ins.reverse
      let bm : LLBCSharp.BackClosure Eff := fun ins => ITree.ret ins
      have hhasmut : i.fd.hasNonStaticMutSignature = Bool.true := by
        rw [hi_fd]
        simp [ExternFunNested.toSymbolicStub, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
          LLBCSharp.toSymbolicTy]
      have hemit : i.fd.emitBack = Bool.false := by
        rw [hi_fd]; rfl
      have hnest_dag : i.fd.nestedInnerRegionsDag = [b] := by
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.nestedInnerRegionsDag,
          LLBCSharp.nestedInnerRegionsDagOf]
        rw [hinner]
        simp only [List.map_cons, List.map_nil, LLBCSharp.toSymbolicTy]
        simp [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag,
          LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.containsRegion,
          hnb_sym, hnest_sym, hcr0, hcr1, hcrb, hcol0_dag, hcol1_dag, hcolb_dag,
          hb0.symm, hb1.symm]
        decide
      have houter_b : i.fd.outerRegionsOfInnerDag b = [0, 1] := by
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.outerRegionsOfInnerDag,
          LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDagTys]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, LLBCSharp.toSymbolicTy]
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.containsRegion, hnb_sym, hnest_sym, hcrb, hcolb_dag, hb0.symm, hb1.symm]
        decide
      have houter_0 : i.fd.outerRegionsOfInnerDag 0 = [] := by
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.outerRegionsOfInnerDag,
          LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDagTys]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, LLBCSharp.toSymbolicTy]
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.containsRegion, hnb_sym, hnest_sym, hcr0, hcol0_dag, hb0_f]
      have houter_1 : i.fd.outerRegionsOfInnerDag 1 = [] := by
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.outerRegionsOfInnerDag,
          LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDagTys]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, LLBCSharp.toSymbolicTy]
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.containsRegion, hnb_sym, hnest_sym, hcr1, hcol1_dag, hb1_f]
      have hrem_b : (i.fd.remSlotTysFor b).length = 2 := by
        have hnir_dag : LLBCSharp.nestedInnerRegionsDagOf [0, 1, b]
            [.refMut 0 (.refMut b (LLBCSharp.toSymbolicTy τ_in)),
             .refMut 1 (.refMut b (LLBCSharp.toSymbolicTy τ_in))] .unit = [b] := by
          simp [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
            LLBCSharp.outerRegionsOfInnerDag, LLBCSharp.Ty.collectNestedOuterRegionsDag,
            LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.containsRegion,
            hnb_sym, hnest_sym, hcr0, hcr1, hcrb, hcol0_dag, hcol1_dag, hcolb_dag,
            hb0.symm, hb1.symm]
          decide
        have hparam_b :
            List.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag b)
              [.refMut 0 (.refMut b (LLBCSharp.toSymbolicTy τ_in)),
               .refMut 1 (.refMut b (LLBCSharp.toSymbolicTy τ_in))] =
              [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in),
               LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in)] := by
          simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, LLBCSharp.Ty.hasBorrows,
            LLBCSharp.Ty.containsRegion, hnest_sym, hb0.symm, hb1.symm, hgb_b]
        have hinfer_b : LLBCSharp.inferRemSlotTysFunSig (memSwapBorrowSigOf (.refMut b τ_in) name) =
            [(b, [LLBCSharp.dataTyToDummyLLBCTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in)),
                  LLBCSharp.dataTyToDummyLLBCTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ_in))])] := by
          dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig,
            memSwapBorrowSigOf, List.map, Function.comp_def, LLBCSharp.toSymbolicTy]
          rw [hinner]
          dsimp only [List.cons_append, List.nil_append]
          rw [hnir_dag, List.filterMap_cons, List.filterMap_nil, hparam_b]
          rfl
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig, memSwapBorrowExternOf]
        rw [hinfer_b]
        simp [LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys]
      have hregs_eq : i.fd.regions = [0, 1, b] := by
        rw [hi_fd]
        dsimp only [ExternFunNested.toSymbolicStub, memSwapBorrowExternOf, memSwapBorrowSigOf,
          LLBC.FunSig.toSymbolicStub]
        rw [hinner]; rfl
      have houtl_eq : i.fd.outlives = [] := by rw [hi_fd]; rfl
      have hret_eq : i.fd.retTy = .unit := by rw [hi_fd]; rfl
      have hpar_eq : i.fd.params =
          [("a", .refMut 0 (.refMut b (LLBCSharp.toSymbolicTy τ_in))),
           ("b", .refMut 1 (.refMut b (LLBCSharp.toSymbolicTy τ_in)))] := by
        rw [hi_fd]; rfl
      have houterT_b : LLBCSharp.outerRegionsOfInnerDagTys
          [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in)),
           LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in))]
          LLBCSharp.Ty.unit b = [0, 1] := by
        have h := houter_b
        dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDag] at h
        rw [hpar_eq, hret_eq] at h
        exact h
      have houterT_0 : LLBCSharp.outerRegionsOfInnerDagTys
          [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in)),
           LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in))]
          LLBCSharp.Ty.unit 0 = [] := by
        have h := houter_0
        dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDag] at h
        rw [hpar_eq, hret_eq] at h
        exact h
      have houterT_1 : LLBCSharp.outerRegionsOfInnerDagTys
          [LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in)),
           LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b (LLBCSharp.toSymbolicTy τ_in))]
          LLBCSharp.Ty.unit 1 = [] := by
        have h := houter_1
        dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDag] at h
        rw [hpar_eq, hret_eq] at h
        exact h
      have h10 : ((1 : RegionVar) == 0) = false := rfl
      have h01 : ((0 : RegionVar) == 1) = false := rfl
      have hb0_ne : ((0 : RegionVar) != b) = true := by simp [hb0.symm]
      have hb1_ne : ((1 : RegionVar) != b) = true := by simp [hb1.symm]
      have houtl_zero : ∀ f r, LLBCSharp.outlivesChildrenFor [0, 1, b] [b] f [] r = [] :=
        fun _ _ => by simp [LLBCSharp.outlivesChildrenFor]
      have hnir_eq : LLBCSharp.nestedInnerRegionsDagOf [0, 1, b]
          (List.map Prod.snd
            [("a", LLBCSharp.Ty.refMut 0 (.refMut b (LLBCSharp.toSymbolicTy τ_in))),
             ("b", LLBCSharp.Ty.refMut 1 (.refMut b (LLBCSharp.toSymbolicTy τ_in)))])
          LLBCSharp.Ty.unit = [b] := by
        rw [← hregs_eq, ← hpar_eq, ← hret_eq]; exact hnest_dag
      unfold LLBCSharp.IrisWP.funSpecPostNested
      rw [hflat1a_f, hn2_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hhasmut, hemit,
        Bool.not_true, Bool.not_false, Bool.and_false]
      iexists (.lit .unit), (.lit .unit), [b0, b1, bp, bm], [],
        resBor, resLoan, remAbs, outerChildEdge, outlEdge, remAbsShr, outerChildEdgeShr, outlEdgeShr
      isplitl []
      · rw [hret_eq, hregs_eq, hpar_eq, hnir_eq]
        ipureintro
        refine ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, .nil, ?_, ?_, ?_⟩
        · intro _ _ _ _ _; exact BI.entails_refl
        · intro ℓ v shr; dsimp only [resBor]
          iintro %h; isplitl [] <;> ipureintro <;> exact h
        · intro ℓ v shr hv; dsimp only [resLoan]
          iintro _; isplitl [] <;> ipureintro <;> trivial
      isplitl []
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []; ipureintro; rfl; ipureintro; trivial
      isplitl []
      · dsimp only [rawShrTokBag, List.map]; ipureintro; trivial
      isplitl [HΨ_fupd]
      · iexact HΨ_fupd
      rw [hregs_eq, hret_eq, hpar_eq, hnir_eq]
      dsimp only [LLBCSharp.IrisWP.pairRegionsWithDagBacks]
      simp only [List.contains_eq_mem, List.mem_singleton, hb0.symm, hb1.symm,
        ↓reduceIte, _root_.decide_false, _root_.decide_true, Bool.false_eq_true]
      rw [BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_cons.to_eq,
        BI.BigSepL.bigSepL_singleton.to_eq]
      rw [hv_in_llbc]
      simp only [List.map_cons, List.map_nil, hret_eq, houtl_eq, hrem_b,
        houterT_b, houtl_zero, hshr_nil,
        LLBCSharp.IrisWP.shrTokAt, List.filter_nil, List.map_nil,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
        LLBCSharp.IrisWP.llbcDagRetMutProjSlotsAt, LLBCSharp.IrisWP.llbcDagParamMutSlotsAt,
        LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcDagAdtShrSlotsAt,
        LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested,
        LLBCSharp.IrisWP.llbcDagPendingLoansListAt, LLBCSharp.IrisWP.llbcDagPendingLoansAt,
        LLBCSharp.IrisWP.llbcDagPendingBorrowsAt,
        LLBCSharp.FunDecl.dagOuterEdgeDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag,
        List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil,
        List.mem_cons, List.not_mem_nil,
        _root_.or_false, _root_.true_or, _root_.decide_true, _root_.decide_false,
        h10, h01, hb0_f, hb1_f, hb0_ne, hb1_ne, beq_self_eq_true, hb0, hb1, hb0.symm, hb1.symm,
        Bool.and_true, Bool.or_false,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk, LLBCSharp.Ty.containsRegion,
        hnest_sym, hcrb, hgb_b, Option.isSome_some, ↓reduceIte, Bool.false_eq_true,
        List.length_nil]
      isplitl [Hcells_a_new]
      · -- `main_0` (`r = 0`, `isInner = false`)
        dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]
        isplit
        · iintro %hf; exact absurd hf Bool.false_ne_true
        · iintro %mainIns %nestedIns %Φ_m %Ψ_m %hlen_m Hwp_m Hloans _Hpmut _Hrem _Hrem_shr _Houtl _Houtl_shr _Hshr _Hpshr
          cases nestedIns with
          | cons _ _ =>
              iexfalso
              irevert Hloans
              simp [LLBCSharp.IrisWP.absMutLoanInputsNested]
              iintro %hf; exact hf.elim
          | nil =>
              have hmnil : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
              subst hmnil
              irevert Hwp_m; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, b0]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]
              iintro Hwp_m; imod Hwp_m with HΨ_m; imodintro
              iexists [hv_b]
              isplitl []; · ipureintro; rfl
              iframe HΨ_m
              isplitl [Hcells_a_new]
              · simp only [List.length_cons, List.length_nil, List.take,
                  LLBCSharp.IrisWP.concreteAbsMutOutputsDag,
                  LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
                  LLBCSharp.Ty.nestedMutShapeOk, hnest_sym, Bool.and_self, ↓reduceIte]
                isplitl [Hcells_a_new]
                · iexists v_out_a, []
                  isplitl [Hcells_a_new]
                  · unfold LLBC.Iris.mutLoanTok; iexists a_a; iframe Haddr_a Hcells_a_new
                  isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                  isplitl []
                  · dsimp only [resBor]; ipureintro
                    exact ⟨rfl, fun _ => ⟨v_b2, rfl⟩, fun h => absurd h hℓ_ne⟩
                  · ipureintro
                    refine ⟨hsym_b, ?_⟩
                    dsimp only [v_out_a]
                    simp [LLBCSharp.IrisWP.symShrLeaves,
                      LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym]
                · ipureintro; trivial
              · simp [LLBCSharp.IrisWP.concreteProjMut, LLBCSharp.IrisWP.absNestedLoanResiduals,
                  LLBCSharp.IrisWP.concreteChildEdgesOut, outerChildEdge, outerChildEdgeShr,
                  LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.concreteProjShr]
                ipureintro; trivial
      isplitl [Hcells_b_new]
      · -- `main_1` (`r = 1`, `isInner = false`)
        dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]
        isplit
        · iintro %hf; exact absurd hf Bool.false_ne_true
        · iintro %mainIns %nestedIns %Φ_m %Ψ_m %hlen_m Hwp_m Hloans _Hpmut _Hrem _Hrem_shr _Houtl _Houtl_shr _Hshr _Hpshr
          cases nestedIns with
          | cons _ _ =>
              iexfalso
              irevert Hloans
              simp [LLBCSharp.IrisWP.absMutLoanInputsNested]
              iintro %hf; exact hf.elim
          | nil =>
              have hmnil : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
              subst hmnil
              irevert Hwp_m; dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, b1]; rw [LeanDev.ITree.Iris.wpWithAbort_ret]
              iintro Hwp_m; imod Hwp_m with HΨ_m; imodintro
              iexists [hv_a]
              isplitl []; · ipureintro; rfl
              iframe HΨ_m
              isplitl [Hcells_b_new]
              · simp only [List.length_cons, List.length_nil, List.take,
                  LLBCSharp.IrisWP.concreteAbsMutOutputsDag,
                  LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
                  LLBCSharp.Ty.nestedMutShapeOk, hnest_sym, Bool.and_self, ↓reduceIte]
                isplitl [Hcells_b_new]
                · iexists v_out_b, []
                  isplitl [Hcells_b_new]
                  · unfold LLBC.Iris.mutLoanTok; iexists a_b; iframe Haddr_b Hcells_b_new
                  isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                  isplitl []
                  · dsimp only [resBor]; ipureintro
                    exact ⟨rfl, fun h => absurd h.symm hℓ_ne, fun _ => ⟨v_a2, rfl⟩⟩
                  · ipureintro
                    refine ⟨hsym_a, ?_⟩
                    dsimp only [v_out_b]
                    simp [LLBCSharp.IrisWP.symShrLeaves,
                      LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym]
                · ipureintro; trivial
              · simp [LLBCSharp.IrisWP.concreteProjMut, LLBCSharp.IrisWP.absNestedLoanResiduals,
                  LLBCSharp.IrisWP.concreteChildEdgesOut, outerChildEdge, outerChildEdgeShr,
                  LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.concreteProjShr]
                ipureintro; trivial
      · -- `(pipe_b, main_b)` (`r = b`, `isInner = true`)
        isplitl []
        · -- `pipe_b`
          dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagPipeG]
          isplit
          · iintro %hf; exact absurd hf Bool.false_ne_true
          · iintro %pipeIns %Φ_p %Ψ_p %hlen_p Hwp_p Hpend _Hchild _Hchild_shr
            have hpin_len : pipeIns.length = 2 := by
              simpa [hgb_b] using hlen_p
            rcases pipeIns with _ | ⟨hv_pa, _ | ⟨hv_pb, _ | _⟩⟩ <;>
              try (simp at hpin_len; done)
            irevert Hwp_p
            dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, bp, List.reverse, List.reverseAux]
            rw [LeanDev.ITree.Iris.wpWithAbort_ret]
            iintro Hwp_p; imod Hwp_p with HΨ_p
            irevert Hpend
            simp only [List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
              List.length_cons, List.length_nil, List.take,
              LLBCSharp.IrisWP.concreteDagPendingProjInputs, hgb_b,
              LLBCSharp.IrisWP.pendingProjLoanAtom, LLBCSharp.IrisWP.mkConcreteDagResCtx]
            iintro ⟨⟨%v_na, %shr_na, Hrb_a, _Hps_a, Hpm_a⟩, ⟨%v_nb, %shr_nb, Hrb_b, _Hps_b, Hpm_b⟩, _⟩
            icases Hrb_a with ⟨%hsa_nil, ⟨%hva_eq, _⟩⟩
            icases Hrb_b with ⟨%hsb_nil, ⟨_, %hvb_eq⟩⟩
            obtain ⟨v_na', rfl⟩ := hva_eq rfl
            obtain ⟨v_nb', rfl⟩ := hvb_eq rfl
            icases (projResMut_refMut_borrowMut_elim hnb_sym) $$ Hpm_a with ⟨%v_out_b2, Htok_b2, %hpl_b2⟩
            icases (projResMut_refMut_borrowMut_elim hnb_sym) $$ Hpm_b with ⟨%v_out_a2, Htok_a2, %hpl_a2⟩
            imodintro
            iexists [hv_pb, hv_pa]
            isplitl []; · ipureintro; simp
            iframe HΨ_p
            isplitl []
            · simp only [List.drop, LLBCSharp.IrisWP.concreteDagPendingProjOutputs]
              ipureintro; trivial
            isplitl [Htok_a2 Htok_b2]
            · simp only [List.drop, remAbs, beq_self_eq_true, ↓reduceIte]
              isplitl [Htok_a2]
              · iexists v_out_a2; iframe Htok_a2; ipureintro; exact hpl_a2
              · iexists v_out_b2; iframe Htok_b2; ipureintro; exact hpl_b2
            · dsimp only [remAbsShr]; ipureintro; trivial
        · -- `main_b`
          dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpDagMainG]
          isplit
          · iintro %hf; exact absurd hf Bool.false_ne_true
          · iintro %mainIns %nestedIns %Φ_m %Ψ_m %hlen_m Hwp_m Hloans _Hpmut Hrem _Hrem_shr _Houtl _Houtl_shr _Hshr _Hpshr
            cases nestedIns with
            | cons _ _ =>
                iexfalso
                irevert Hloans
                simp [LLBCSharp.IrisWP.absMutLoanInputsNested]
                iintro %hf; exact hf.elim
            | nil =>
                have hmin_len : mainIns.length = 2 := by simpa using hlen_m
                rcases mainIns with _ | ⟨hv_ma, _ | ⟨hv_mb, _ | _⟩⟩ <;>
                  try (simp at hmin_len; done)
                irevert Hwp_m
                dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, bm]
                rw [LeanDev.ITree.Iris.wpWithAbort_ret]
                iintro Hwp_m; imod Hwp_m with HΨ_m
                irevert Hrem
                simp only [List.length_nil, Nat.add_zero, List.drop, List.take, remAbs,
                  beq_self_eq_true, ↓reduceIte]
                iintro ⟨⟨%v₀, Htok₀, %hpl₀⟩, ⟨%v₁, Htok₁, %hpl₁⟩⟩
                imodintro
                iexists [hv_ma, hv_mb]
                isplitl []; · ipureintro; rfl
                iframe HΨ_m
                isplitl []; · simp [LLBCSharp.IrisWP.concreteAbsMutOutputsDag]; ipureintro; trivial
                isplitl [Htok₀ Htok₁]
                · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
                    List.take, LLBCSharp.IrisWP.concreteProjMut]
                  isplitl [Htok₀]
                  · iapply (projResMut_refMut_borrowMut_intro hnb_sym)
                    iexists v₀; iframe Htok₀; ipureintro; exact hpl₀
                  isplitl [Htok₁]
                  · iapply (projResMut_refMut_borrowMut_intro hnb_sym)
                    iexists v₁; iframe Htok₁; ipureintro; exact hpl₁
                  · ipureintro; trivial
                · simp [LLBCSharp.IrisWP.absNestedLoanResiduals, LLBCSharp.IrisWP.concreteChildEdgesOut,
                    LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.concreteProjShr]
                  ipureintro; trivial

theorem memSwapBorrowExternOf_externFnBodySound_refMutInt {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff} (b : LLBC.RegionVar)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    {name : String} (hfind : lp.fnEnv name = some (memSwapBorrowExternOf (.refMut b .int) name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    ExternFnBodySoundNested st (GF := GF) MSpecs lp (memSwapBorrowExternOf (.refMut b .int) name) :=
  memSwapBorrowExternOf_externFnBodySound_refMut MSpecs hb0 hb1 rfl rfl hfind

end SoundnessBorrow

end LeanDev.LLBC.MemSwapLib
