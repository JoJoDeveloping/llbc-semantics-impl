import LeanDev.LLBCSharp.Generic.BorrowCheck
import LeanDev.LinkedProgNested

/-!
# Substitution Preservation for `InitSymGen` and `FinalSymGen` (`Generic/SubstInitFinal.lean`)

Proves substitution lowering from generic `ProjOutputGen`, `InitExternGen`, `InitSymGen`, and
`FinalSymGen` (in `Generic/BorrowCheck.lean`) under `ValidTySubst` into concrete:
- Stage 1a flat `InitSym.mk` / `FinalSym.mk` (covering `id<Int>`, `id<Cell<Int>>`,
  `id<Mutex<Int>>`, `id<MutexGuard<'2, Int>>`, `id<&'2 mut Int>` via `expandRefMut = true`,
  and `swap`/`choose`/`f_mut2`/`swap_via_guards` when all instantiated `tyParams` have `allRegions = []`);
- Stage 2b general-DAG `InitSymDag.mk` / `FinalSymDag.mk` (covering `swap<&'2 mut Int>`,
  `choose<&'2 mut Int>`, `f_mut2<&'2 mut Int>` where `outlivesRegions` instantiates to non-empty
  `fd.outlives`, proving `fd.isStage1bNested2Sig = false`);
- plus region-containment helpers, `remSlotTysForSubst`, and `BorrowChecksSafeNested`
  assembly helpers for `SubstTop.lean`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

/-! ## Section 1: Pure Substitution, Region, `allRegions`, `hasBorrows`, & `ValidTySubst` Helpers -/

section PureSubstHelpers

private theorem toSymbolicTy_hasShrBorrows (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasShrBorrows = τ.hasShrBorrows := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.hasShrBorrows, LLBC.Ty.hasShrBorrows, *]

private theorem toSymbolicTy_allRegions (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.allRegions, LLBC.Ty.allRegions, *]

private theorem toSymbolicTy_containsRegion (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).containsRegion ρ = τ.containsRegion ρ := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, Ty.containsRegion, LLBC.Ty.containsRegion, *]

mutual
def tvarInList (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => tvarIn tps τ && tvarInList tps τs

def tvarInAdt (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => tvarInList tps args

def tvarIn (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarIn tps τ₀ && tvarIn tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => tvarIn tps τ
  | .adt s => tvarInAdt tps s
  | .tvar α => tps.any (fun tp => tp.id == α)
end

mutual
def explicitRegsInList (regs : List LLBC.RegionVar) : GTyList → Bool
  | .nil => true
  | .cons τ τs => explicitRegsIn regs τ && explicitRegsInList regs τs

def explicitRegsInAdt (regs : List LLBC.RegionVar) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => rs.all regs.contains && explicitRegsInList regs args

def explicitRegsIn (regs : List LLBC.RegionVar) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => explicitRegsIn regs τ₀ && explicitRegsIn regs τ₁
  | .ref ρ τ | .refMut ρ τ => (ρ == LLBCSharp.staticRegion || regs.contains ρ) && explicitRegsIn regs τ
  | .unsafeCell τ => explicitRegsIn regs τ
  | .adt s => explicitRegsInAdt regs s
end

private theorem explicitRegsInAdt_regionArgs {regs : List LLBC.RegionVar} {s : GAdtSpec}
    (h : explicitRegsInAdt regs s = true) : ∀ ρ ∈ s.regionArgs, ρ ∈ regs := by
  cases s; simp only [explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h; exact h.1

mutual
private theorem explicitRegsInList_iff {regs : List LLBC.RegionVar} :
    ∀ {τs : GTyList}, explicitRegsInList regs τs = true →
      ∀ ρ ∈ τs.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs
  | .nil, _, _, h => by cases h
  | .cons τ τs, h, ρ, hρ => by
    simp only [explicitRegsInList, Bool.and_eq_true] at h
    rcases List.mem_append.mp hρ with h₀ | h₁
    · exact explicitRegsIn_iff h.1 ρ h₀
    · exact explicitRegsInList_iff h.2 ρ h₁

private theorem explicitRegsInAdt_iff {regs : List LLBC.RegionVar} :
    ∀ {s : GAdtSpec}, explicitRegsInAdt regs s = true →
      ∀ ρ ∈ s.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs
  | .mk nm args szm1 m fr se sy cp rs bms, h, ρ, hρ => by
    simp only [explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    rcases List.mem_append.mp hρ with h₀ | h₁
    · exact .inr (h.1 ρ h₀)
    · exact explicitRegsInList_iff h.2 ρ h₁

private theorem explicitRegsIn_iff {regs : List LLBC.RegionVar} :
    ∀ {τ : GTy}, explicitRegsIn regs τ = true →
      ∀ ρ ∈ τ.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h | .tvar _, _, _, h => by cases h
  | .pair τ₀ τ₁, h, ρ, hρ | .sum τ₀ τ₁, h, ρ, hρ => by
    simp only [explicitRegsIn, Bool.and_eq_true] at h
    rcases List.mem_append.mp hρ with h₀ | h₁
    · exact explicitRegsIn_iff h.1 ρ h₀
    · exact explicitRegsIn_iff h.2 ρ h₁
  | .ref ρ₀ τ, h, ρ, hρ | .refMut ρ₀ τ, h, ρ, hρ => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases List.mem_cons.mp hρ with rfl | htl
    · exact h.1
    · exact explicitRegsIn_iff h.2 ρ htl
  | .unsafeCell τ, h, ρ, hρ => explicitRegsIn_iff (τ := τ) h ρ hρ
  | .adt s, h, ρ, hρ => explicitRegsInAdt_iff (s := s) h ρ hρ
end

mutual
private theorem allRegions_llbcTyList_eq_nil_of_hasBorrows_false :
    ∀ {args : LLBC.TyList}, args.hasBorrows = false → args.allRegions = []
  | .nil, _ => rfl
  | .cons a tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, allRegions_llbcTy_eq_nil_of_hasBorrows_false h.1,
      allRegions_llbcTyList_eq_nil_of_hasBorrows_false h.2]

private theorem allRegions_llbcTy_eq_nil_of_hasBorrows_false :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, allRegions_llbcTy_eq_nil_of_hasBorrows_false h.1,
      allRegions_llbcTy_eq_nil_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    simp only [LLBC.Ty.hasBorrows] at h
    simpa [LLBC.Ty.allRegions] using allRegions_llbcTy_eq_nil_of_hasBorrows_false h
  | .adt s, h => by
    rcases s with ⟨nm, args, szm1, m, fl, rs, bms⟩
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff] at h
    cases rs with
    | nil =>
      simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions_eq,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        allRegions_llbcTyList_eq_nil_of_hasBorrows_false h.2]
    | cons _ _ => simp at h
end

private theorem allRegions_ty_eq_nil_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = false) : τ.allRegions = [] := by
  have h1 : (LLBCSharp.ofSymbolicTy τ).hasBorrows = false := by
    rw [← LLBCSharp.toSymbolicTy_hasBorrows (LLBCSharp.ofSymbolicTy τ),
      LLBCSharp.toSymbolicTy_ofSymbolicTy]
    exact h
  have h2 := allRegions_llbcTy_eq_nil_of_hasBorrows_false h1
  rw [← toSymbolicTy_allRegions (LLBCSharp.ofSymbolicTy τ),
    LLBCSharp.toSymbolicTy_ofSymbolicTy] at h2
  exact h2

private theorem hasBorrows_eq_false_of_allRegions_nil :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.isFlatSymForget = true →
      τ.allRegions = [] → τ.hasBorrows = false
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .pair τ₀ τ₁, hflat, hfg, hregs => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfg
    simp only [Ty.allRegions, List.append_eq_nil_iff] at hregs
    simp [Ty.hasBorrows, hasBorrows_eq_false_of_allRegions_nil hflat.1 hfg.1 hregs.1,
      hasBorrows_eq_false_of_allRegions_nil hflat.2 hfg.2 hregs.2]
  | .sum τ₀ τ₁, hflat, hfg, hregs => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfg
    simp only [Ty.allRegions, List.append_eq_nil_iff] at hregs
    simp [Ty.hasBorrows, hasBorrows_eq_false_of_allRegions_nil hflat.1 hfg.1 hregs.1,
      hasBorrows_eq_false_of_allRegions_nil hflat.2 hfg.2 hregs.2]
  | .ref _ _, _, _, hregs | .refMut _ _, _, _, hregs => by
    simp [Ty.allRegions] at hregs
  | .unsafeCell τ, hflat, _, _ => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp [Ty.hasBorrows, hflat]
  | .adt s, _, hfg, hregs => by
    simp only [Ty.isFlatSymForget, Bool.not_eq_true'] at hfg
    simp only [Ty.allRegions, LLBC.AdtSpec.allRegions_eq, List.append_eq_nil_iff] at hregs
    simp [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hregs.1, hfg]

private theorem allRegions_len_le_one_cases {τ : LLBCSharp.Ty} (hlen : τ.allRegions.length ≤ 1)
    (hflat : τ.flatMut = true) (hfg : τ.isFlatSymForget = true) :
    (τ.hasBorrows = false ∧ τ.allRegions = []) ∨
    (∃ c, τ.hasBorrows = true ∧ τ.allRegions = [c]) := by
  cases hregs : τ.allRegions with
  | nil => exact .inl ⟨hasBorrows_eq_false_of_allRegions_nil hflat hfg hregs, rfl⟩
  | cons c tl =>
    rw [hregs] at hlen
    cases tl with
    | nil =>
      refine .inr ⟨c, ?_, rfl⟩
      cases hb : τ.hasBorrows with
      | true => rfl
      | false =>
        have hnil := allRegions_ty_eq_nil_of_hasBorrows_false hb
        rw [hnil] at hregs
        cases hregs
    | cons _ _ => simp at hlen

private theorem flatMut_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.flatMut = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, flatMut_of_hasBorrows_false h.1, flatMut_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.flatMut, h]
  | .adt s, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem noRefInRef_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.noRefInRef = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h.1, noRefInRef_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.noRefInRef, noRefInRef_of_hasBorrows_false h]

private theorem hasTopRef_false_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasTopRef, hasTopRef_false_of_hasBorrows_false h.1,
      hasTopRef_false_of_hasBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h

mutual
private theorem containsRegion_llbcTyList_iff_mem_allRegions (ρ : LLBC.RegionVar) :
    ∀ (args : LLBC.TyList), args.containsRegion ρ = true ↔ ρ ∈ args.allRegions
  | .nil => by simp [LLBC.TyList.containsRegion, LLBC.TyList.allRegions]
  | .cons a tl => by
    simp only [LLBC.TyList.containsRegion, LLBC.TyList.allRegions, Bool.or_eq_true, List.mem_append]
    rw [containsRegion_llbcTy_iff_mem_allRegions ρ a,
      containsRegion_llbcTyList_iff_mem_allRegions ρ tl]
  termination_by args => sizeOf args

private theorem containsRegion_llbcTy_iff_mem_allRegions (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.containsRegion ρ = true ↔ ρ ∈ τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => by simp [LLBC.Ty.containsRegion, LLBC.Ty.allRegions]
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, Bool.or_eq_true, List.mem_append]
    rw [containsRegion_llbcTy_iff_mem_allRegions ρ τ₀,
      containsRegion_llbcTy_iff_mem_allRegions ρ τ₁]
  | .ref ρ₀ τ | .refMut ρ₀ τ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    rw [containsRegion_llbcTy_iff_mem_allRegions ρ τ]
  | .unsafeCell τ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions]
    exact containsRegion_llbcTy_iff_mem_allRegions ρ τ
  | .adt s => by
    rcases s with ⟨nm, args, szm1, m, fl, rs, bms⟩
    simp only [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, LLBC.Ty.allRegions,
      LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_true, List.contains_iff_mem, List.mem_append]
    rw [containsRegion_llbcTyList_iff_mem_allRegions ρ args]
  termination_by τ => sizeOf τ
end

private theorem containsRegion_iff_mem_allRegions (ρ : LLBC.RegionVar) (τ : LLBCSharp.Ty) :
    τ.containsRegion ρ = true ↔ ρ ∈ τ.allRegions := by
  have h := containsRegion_llbcTy_iff_mem_allRegions ρ (LLBCSharp.ofSymbolicTy τ)
  rw [← toSymbolicTy_containsRegion ρ (LLBCSharp.ofSymbolicTy τ),
    ← toSymbolicTy_allRegions (LLBCSharp.ofSymbolicTy τ),
    LLBCSharp.toSymbolicTy_ofSymbolicTy] at h
  exact h

private theorem find?_id_some {tps : List TyParamDecl} {α : TyVar} {tp' : TyParamDecl}
    (h : tps.find? (fun tp => tp.id == α) = some tp') : tp' ∈ tps ∧ tp'.id = α := by
  induction tps with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases ha : (a.id == α)
    · simp only [ha] at h; exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    · simp only [ha] at h; cases h; exact ⟨List.mem_cons_self, beq_iff_eq.mp ha⟩

private theorem find?_eq_some_of_nodup_id {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) {tp : TyParamDecl} (htp : tp ∈ tps) :
    tps.find? (fun tp' => tp'.id == tp.id) = some tp := by
  induction tps with
  | nil => cases htp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp htp with rfl | hrest
    · simp
    · have hne : (a.id == tp.id) = false := beq_false_of_ne (fun h => hnd.1 ⟨tp, hrest, h.symm⟩)
      simp only [List.find?_cons, hne]
      exact ih hnd.2 hrest

private theorem exists_of_any_id {tps : List TyParamDecl} {α : TyVar}
    (hany : tps.any (fun tp => tp.id == α) = true) :
    ∃ tp ∈ tps, tp.id = α := by
  obtain ⟨tp, htp, heq⟩ := List.any_eq_true.mp hany
  exact ⟨tp, htp, beq_iff_eq.mp heq⟩

mutual
private theorem hasBorrows_substGTyList_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τs : GTyList}, tvarInList tps τs = true → τs.hasBorrowsOf tps = false →
      (substGTyList θ τs).hasBorrows = false
  | .nil, _, _ => rfl
  | .cons τ τs, htv, hnb => by
    simp only [tvarInList, Bool.and_eq_true] at htv
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at hnb
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    have h1 : (substGTy θ τ).hasBorrows = false := by
      rw [← LLBCSharp.toSymbolicTy_hasBorrows]
      exact hasBorrows_substGTySym_false hval htv.1 hnb.1
    exact ⟨h1, hasBorrows_substGTyList_false hval htv.2 hnb.2⟩

private theorem hasBorrows_substGAdtSpec_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {s : GAdtSpec}, tvarInAdt tps s = true → s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).hasBorrows = false
  | .mk nm args szm1 m fr se sy cp rs bms, htv, hnb => by
    simp only [tvarInAdt] at htv
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at hnb
    cases rs with
    | nil =>
      simp only [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, Bool.or_eq_false_iff]
      exact ⟨rfl, hasBorrows_substGTyList_false hval htv hnb.2⟩
    | cons _ _ => simp at hnb

private theorem hasBorrows_substGTySym_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, tvarIn tps τ = true → τ.hasBorrowsOf tps = false →
      (substGTySym θ τ).hasBorrows = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hnb | .sum τ₀ τ₁, htv, hnb => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hnb
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows, Bool.or_eq_false_iff]
    exact ⟨hasBorrows_substGTySym_false hval htv.1 hnb.1,
      hasBorrows_substGTySym_false hval htv.2 hnb.2⟩
  | .ref _ _, _, hnb | .refMut _ _, _, hnb => by simp [GTy.hasBorrowsOf] at hnb
  | .unsafeCell τ, htv, hnb => by
    simp only [tvarIn] at htv
    simp only [GTy.hasBorrowsOf] at hnb
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows] using
      hasBorrows_substGTySym_false hval htv hnb
  | .adt s, htv, hnb => by
    simp only [tvarIn] at htv
    simp only [GTy.hasBorrowsOf] at hnb
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows] using
      hasBorrows_substGAdtSpec_false hval htv hnb
  | .tvar α, _, hnb => by
    obtain ⟨tp, htp, rfl⟩ := exists_of_any_id ‹_›
    simp only [GTy.hasBorrowsOf] at hnb
    cases hfind : tps.find? (·.id == tp.id) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind tp htp
      simp at hnone
    | some tp' =>
      rw [hfind] at hnb
      obtain ⟨hmem', hid'⟩ := find?_id_some hfind
      have htp'_nb : tp'.noBorrows = true := by simpa using hnb
      have hres := (hval tp' hmem').2.2.2.2.2.2.2.2.2.1 htp'_nb
      simpa [substGTySym, substGTy, hid'] using hres
end

mutual
private theorem mem_allRegions_substGTyList {tps : List TyParamDecl} {θ : TySubst} :
    ∀ (τs : GTyList) {ρ : LLBC.RegionVar},
      tvarInList tps τs = true →
      ρ ∈ (substGTyList θ τs).allRegions →
      ρ ∈ τs.allExplicitRegions ∨
        ∃ tp ∈ tps, ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
  | .nil, _, _, h => by simp [substGTyList, LLBC.TyList.allRegions] at h
  | .cons τ τs, _, htv, h => by
    simp only [tvarInList, Bool.and_eq_true] at htv
    simp only [substGTyList, LLBC.TyList.allRegions, List.mem_append] at h
    rcases h with h₁ | h₂
    · rw [← toSymbolicTy_allRegions] at h₁
      rcases mem_allRegions_substGTySym τ htv.1 h₁ with hτ | htp
      · exact .inl (List.mem_append_left _ hτ)
      · exact .inr htp
    · rcases mem_allRegions_substGTyList τs htv.2 h₂ with hτs | htp
      · exact .inl (List.mem_append_right _ hτs)
      · exact .inr htp
  termination_by τs => sizeOf τs

private theorem mem_allRegions_substGAdtSpec {tps : List TyParamDecl} {θ : TySubst} :
    ∀ (s : GAdtSpec) {ρ : LLBC.RegionVar},
      tvarInAdt tps s = true →
      ρ ∈ (substGAdtSpec θ s).allRegions →
      ρ ∈ s.allExplicitRegions ∨
        ∃ tp ∈ tps, ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
  | .mk nm args szm1 m fr se sy cp rs bms, _, htv, h => by
    simp only [tvarInAdt] at htv
    simp only [substGAdtSpec, LLBC.AdtSpec.allRegions_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.mem_append] at h
    rcases h with hrs | hargs
    · exact .inl (List.mem_append_left _ hrs)
    · rcases mem_allRegions_substGTyList args htv hargs with he | htp
      · exact .inl (List.mem_append_right _ he)
      · exact .inr htp
  termination_by s => sizeOf s

private theorem mem_allRegions_substGTySym {tps : List TyParamDecl} {θ : TySubst} :
    ∀ (τ : GTy) {ρ : LLBC.RegionVar},
      tvarIn tps τ = true →
      ρ ∈ (substGTySym θ τ).allRegions →
      ρ ∈ τ.allExplicitRegions ∨
        ∃ tp ∈ tps, ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.allRegions] at h
  | .pair τ₀ τ₁, _, htv, h | .sum τ₀ τ₁, _, htv, h => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.allRegions, List.mem_append] at h
    rcases h with h₀ | h₁
    · rcases mem_allRegions_substGTySym τ₀ htv.1 h₀ with he | htp
      · exact .inl (List.mem_append_left _ he)
      · exact .inr htp
    · rcases mem_allRegions_substGTySym τ₁ htv.2 h₁ with he | htp
      · exact .inl (List.mem_append_right _ he)
      · exact .inr htp
  | .ref ρ₀ τ, _, htv, h | .refMut ρ₀ τ, _, htv, h => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.allRegions, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inl List.mem_cons_self
    · rcases mem_allRegions_substGTySym τ htv htl with he | htp
      · exact .inl (List.mem_cons_of_mem _ he)
      · exact .inr htp
  | .unsafeCell τ, _, htv, h => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.allRegions] at h
    exact mem_allRegions_substGTySym τ htv h
  | .adt s, _, htv, h => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.allRegions] at h
    exact mem_allRegions_substGAdtSpec s htv h
  | .tvar α, _, htv, h => by
    obtain ⟨tp, htp, rfl⟩ := exists_of_any_id htv
    exact .inr ⟨tp, htp, h⟩
  termination_by τ => sizeOf τ
end

mutual
private theorem containsRegion_substGTyList_explicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    ∀ (τs : GTyList), tvarInList tps τs = true →
      (substGTyList θ τs).containsRegion r = τs.containsRegion tps r
  | .nil, _ => rfl
  | .cons τ τs, htv => by
    simp only [tvarInList, Bool.and_eq_true] at htv
    simp only [substGTyList, LLBC.TyList.containsRegion, GTyList.containsRegion]
    have h₁ := containsRegion_substGTySym_explicit hval himp_disj hr τ htv.1
    dsimp only [substGTySym] at h₁
    rw [← toSymbolicTy_containsRegion r (substGTy θ τ), h₁,
      containsRegion_substGTyList_explicit hval himp_disj hr τs htv.2]
  termination_by τs => sizeOf τs

private theorem containsRegion_substGAdtSpec_explicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    ∀ (s : GAdtSpec), tvarInAdt tps s = true →
      (substGAdtSpec θ s).containsRegion r = s.containsRegion tps r
  | .mk nm args szm1 m fr se sy cp rs bms, htv => by
    simp only [tvarInAdt] at htv
    simp only [substGAdtSpec, LLBC.AdtSpec.containsRegion_eq, GAdtSpec.containsRegion,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
    rw [containsRegion_substGTyList_explicit hval himp_disj hr args htv]
  termination_by s => sizeOf s

private theorem containsRegion_substGTySym_explicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    ∀ (τ : GTy), tvarIn tps τ = true →
      (substGTySym θ τ).containsRegion r = τ.containsRegion tps r
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, htv | .sum τ₀ τ₁, htv => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    have h₀ := containsRegion_substGTySym_explicit hval himp_disj hr τ₀ htv.1
    have h₁ := containsRegion_substGTySym_explicit hval himp_disj hr τ₁ htv.2
    dsimp only [substGTySym] at h₀ h₁
    rw [h₀, h₁]
  | .ref ρ₀ τ, htv | .refMut ρ₀ τ, htv => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    have h₀ := containsRegion_substGTySym_explicit hval himp_disj hr τ htv
    dsimp only [substGTySym] at h₀
    rw [h₀]
  | .unsafeCell τ, htv => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    exact containsRegion_substGTySym_explicit hval himp_disj hr τ htv
  | .adt s, htv => by
    simp only [tvarIn] at htv
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    exact containsRegion_substGAdtSpec_explicit hval himp_disj hr s htv
  | .tvar α, htv => by
    obtain ⟨tp, htp, rfl⟩ := exists_of_any_id htv
    have hnotmem : r ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
      fun hm => (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 r hm hr
    have hlhs : (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion r = false := by
      cases hc : (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion r
      · rfl
      · exact absurd ((containsRegion_iff_mem_allRegions r _).mp hc) hnotmem
    have hrhs : (GTy.tvar tp.id).containsRegion tps r = false := by
      dsimp only [GTy.containsRegion]
      cases hfind : tps.find? (·.id == tp.id) with
      | none => rfl
      | some tp' =>
        have hmem' := (find?_id_some hfind).1
        cases himp : tp'.implicitRegion with
        | none => simp [himp]
        | some r_tp =>
          have hne : r_tp ≠ r := fun he => himp_disj tp' hmem' r_tp himp (he ▸ hr)
          simp [himp, hne]
    simp [substGTySym, substGTy, hlhs, hrhs]
  termination_by τ => sizeOf τ
end

mutual
private theorem containsRegion_substGTyList_implicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r_tp,
      tp₁.implicitRegion = some r_tp → tp₂.implicitRegion = some r_tp → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion) :
    ∀ (τs : GTyList), tvarInList tps τs = true → explicitRegsInList fnRegs τs = true →
      (substGTyList θ τs).containsRegion c = τs.containsRegion tps r_tp
  | .nil, _, _ => rfl
  | .cons τ τs, htv, hexp => by
    simp only [tvarInList, Bool.and_eq_true] at htv
    simp only [explicitRegsInList, Bool.and_eq_true] at hexp
    simp only [substGTyList, LLBC.TyList.containsRegion, GTyList.containsRegion]
    have h₁ := containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv.1 hexp.1
    dsimp only [substGTySym] at h₁
    rw [← toSymbolicTy_containsRegion c (substGTy θ τ), h₁,
      containsRegion_substGTyList_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τs htv.2 hexp.2]
  termination_by τs => sizeOf τs

private theorem containsRegion_substGAdtSpec_implicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r_tp,
      tp₁.implicitRegion = some r_tp → tp₂.implicitRegion = some r_tp → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion) :
    ∀ (s : GAdtSpec), tvarInAdt tps s = true → explicitRegsInAdt fnRegs s = true →
      (substGAdtSpec θ s).containsRegion c = s.containsRegion tps r_tp
  | .mk nm args szm1 m fr se sy cp rs bms, htv, hexp => by
    simp only [tvarInAdt] at htv
    simp only [explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
    simp only [substGAdtSpec, LLBC.AdtSpec.containsRegion_eq, GAdtSpec.containsRegion,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
    have hc_not_fn : c ∉ fnRegs := (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 c hc
    have h1 : rs.contains c = false := by
      cases h : rs.contains c
      · rfl
      · exact absurd (hexp.1 c (List.contains_iff_mem.mp h)) hc_not_fn
    have h2 : rs.contains r_tp = false := by
      cases h : rs.contains r_tp
      · rfl
      · exact absurd (hexp.1 r_tp (List.contains_iff_mem.mp h)) hr_disj
    rw [h1, h2, containsRegion_substGTyList_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st args htv hexp.2]
  termination_by s => sizeOf s

private theorem containsRegion_substGTySym_implicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r_tp,
      tp₁.implicitRegion = some r_tp → tp₂.implicitRegion = some r_tp → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion) :
    ∀ (τ : GTy), tvarIn tps τ = true → explicitRegsIn fnRegs τ = true →
      (substGTySym θ τ).containsRegion c = τ.containsRegion tps r_tp
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hexp | .sum τ₀ τ₁, htv, hexp => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    have h₀ := containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ₀ htv.1 hexp.1
    have h₁ := containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ₁ htv.2 hexp.2
    dsimp only [substGTySym] at h₀ h₁
    rw [h₀, h₁]
  | .ref ρ₀ τ, htv, hexp | .refMut ρ₀ τ, htv, hexp => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hc_not_fn : c ∉ fnRegs := (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 c hc
    have hc_ne_st : c ≠ LLBCSharp.staticRegion := fun he => by
      subst he
      have hcr := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr hc
      rw [hval.not_containsStatic htp] at hcr; cases hcr
    have hne_c : c ≠ ρ₀ := fun he => hexp.1.elim (fun h0 => hc_ne_st (he.trans h0)) (fun h0 => hc_not_fn (he ▸ h0))
    have hne_r : r_tp ≠ ρ₀ := fun he => hexp.1.elim (fun h0 => hr_ne_st (he.trans h0)) (fun h0 => hr_disj (he ▸ h0))
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion,
      beq_false_of_ne hne_c, beq_false_of_ne hne_r, Bool.false_or]
    exact containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp.2
  | .unsafeCell τ, htv, hexp => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn] at hexp
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    exact containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp
  | .adt s, htv, hexp => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn] at hexp
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.containsRegion, GTy.containsRegion]
    exact containsRegion_substGAdtSpec_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st s htv hexp
  | .tvar α, htv, _ => by
    obtain ⟨tp', htp', rfl⟩ := exists_of_any_id htv
    dsimp only [substGTySym, substGTy, GTy.containsRegion]
    rw [find?_eq_some_of_nodup_id hnd_id htp']
    dsimp only
    by_cases heq : tp'.id = tp.id
    · have htp_eq : tp' = tp := by
        have h1 := find?_eq_some_of_nodup_id hnd_id htp'
        have h2 := find?_eq_some_of_nodup_id hnd_id htp
        rw [heq, h2] at h1
        cases h1
        rfl
      have h1 : (LLBCSharp.toSymbolicTy (θ tp'.id)).containsRegion c = true := by
        rw [htp_eq]
        exact (containsRegion_iff_mem_allRegions c _).mpr hc
      have h2 : tp'.implicitRegion = some r_tp := by rw [htp_eq]; exact hreg
      rw [h1, h2]
      simp
    · have hc_not : c ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions :=
        (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.1 tp' htp' heq c hc
      have h1 : (LLBCSharp.toSymbolicTy (θ tp'.id)).containsRegion c = false := by
        cases h : (LLBCSharp.toSymbolicTy (θ tp'.id)).containsRegion c
        · rfl
        · exact absurd ((containsRegion_iff_mem_allRegions c _).mp h) hc_not
      have h2 : (tp'.implicitRegion == some r_tp) = false := by
        cases himp : tp'.implicitRegion with
        | none => rfl
        | some r' =>
          by_cases hrr : r' = r_tp
          · subst hrr; exact absurd (himp_uniq tp' htp' tp htp r' himp hreg) heq
          · simp [hrr]
      rw [h1, h2]
  termination_by τ => sizeOf τ
end

/-- Flat instantiation guard for a concrete type substituting a borrow-bearing `.tvar`:
    either borrow-free, `isSymProjHead` (`.adt`/`.sum`, e.g. `MutexGuard<'2, Int>`),
    or when `expandRefMut = true`, `.refMut _ τ_in` with `!τ_in.hasBorrows` (e.g. `&'2 mut Int`). -/
def SubstInitFinal.flatTvarShapeOk (expandRefMut : Bool) (τ : LLBCSharp.Ty) : Bool :=
  !τ.hasBorrows || τ.isSymProjHead ||
  (expandRefMut && match τ with | .refMut _ τ_in => !τ_in.hasBorrows | _ => false)

end PureSubstHelpers

/-! ## Section 2: `GFunDecl` Instantiation, Region Containment, Classifiers, & `remSlotTysForSubst` -/

section FunDeclInstHelpers

private theorem toSymbolicFunDecl_substGFunDecl_name (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.name = gfd.name := rfl

private theorem toSymbolicFunDecl_substGFunDecl_regions (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      instRegions gfd.tyParams gfd.regions θ := rfl

private theorem toSymbolicFunDecl_substGFunDecl_params (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.params =
      gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

private theorem toSymbolicFunDecl_substGFunDecl_locals (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.locals =
      gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

private theorem toSymbolicFunDecl_substGFunDecl_retVar (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retVar = gfd.retVar := rfl

private theorem toSymbolicFunDecl_substGFunDecl_retTy (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retTy = substGTySym θ gfd.retTy := rfl

private theorem toSymbolicFunDecl_substGFunDecl_outlives (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives =
      instOutlives gfd.tyParams gfd.outlives θ := rfl

private theorem toSymbolicFunDecl_substGFunDecl_isPureShrCallee (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee = true := rfl

private theorem mem_instRegions_of_explicit {tps : List TyParamDecl}
    {baseRegs : List LLBC.RegionVar} {θ : TySubst} {ρ : LLBC.RegionVar}
    (h : ρ ∈ baseRegs) : ρ ∈ instRegions tps baseRegs θ :=
  List.mem_append_left _ h

private theorem mem_instRegions_of_tp {tps : List TyParamDecl}
    {baseRegs : List LLBC.RegionVar} {θ : TySubst} {tp : TyParamDecl}
    (htp : tp ∈ tps) {ρ : LLBC.RegionVar}
    (hρ : ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions) :
    ρ ∈ instRegions tps baseRegs θ := by
  unfold instRegions
  by_cases hb : ρ ∈ baseRegs
  · exact List.mem_append_left _ hb
  · refine List.mem_append_right _ (mem_dedupRegionsAux.mpr ⟨?_, hb⟩)
    exact List.mem_flatMap.mpr ⟨tp, htp, hρ⟩

/-- Non-`'static` region containment for `fd.params` after `substGFunDecl`. -/
theorem SubstInitFinal.mem_nonStaticRegions_params_substGFunDecl
    (gfd : GFunDecl) (θ : TySubst)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) :
    ∀ p ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.params,
      ∀ ρ ∈ p.2.nonStaticRegions,
        ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.regions := by
  rw [toSymbolicFunDecl_substGFunDecl_params, toSymbolicFunDecl_substGFunDecl_regions]
  intro p hp ρ hρ
  obtain ⟨hρ_all, hne_b⟩ := List.mem_filter.mp hρ
  have hne : ρ ≠ LLBCSharp.staticRegion := bne_iff_ne.mp hne_b
  simp only [List.mem_map] at hp
  rcases hp with ⟨⟨x, τ⟩, hmem, rfl⟩
  dsimp only at hρ_all
  rcases mem_allRegions_substGTySym τ (hparamTvars (x, τ) hmem) hρ_all with hexp | ⟨tp, htp, htpρ⟩
  · exact (explicitRegsIn_iff (hparamExp (x, τ) hmem) ρ hexp).elim (fun h => absurd h hne) mem_instRegions_of_explicit
  · exact mem_instRegions_of_tp htp (List.mem_filter.mpr ⟨htpρ, hne_b⟩)

/-- Non-`'static` region containment for `fd.retTy` after `substGFunDecl`. -/
theorem SubstInitFinal.mem_nonStaticRegions_retTy_substGFunDecl
    (gfd : GFunDecl) (θ : TySubst)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true) :
    ∀ ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.nonStaticRegions,
      ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.regions := by
  rw [toSymbolicFunDecl_substGFunDecl_retTy, toSymbolicFunDecl_substGFunDecl_regions]
  intro ρ hρ
  obtain ⟨hρ_all, hne_b⟩ := List.mem_filter.mp hρ
  have hne : ρ ≠ LLBCSharp.staticRegion := bne_iff_ne.mp hne_b
  rcases mem_allRegions_substGTySym gfd.retTy hretTvars hρ_all with hexp | ⟨tp, htp, htpρ⟩
  · exact (explicitRegsIn_iff hretExp ρ hexp).elim (fun h => absurd h hne) mem_instRegions_of_explicit
  · exact mem_instRegions_of_tp htp (List.mem_filter.mpr ⟨htpρ, hne_b⟩)

/-- Turn-key `regionsStaticWF` preservation under `substGFunDecl` for any type substitution `θ`
    preserving `staticShapeOk`. -/
theorem SubstInitFinal.regionsStaticWF_substGFunDecl_of_tp
    (gfd : GFunDecl) (θ : TySubst)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (houtlStatic : gfd.outlives.all (fun p => p.1 != LLBCSharp.staticRegion && p.2 != LLBCSharp.staticRegion) = true)
    (htpOutlStatic : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamShape : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true)
    (hlocalShape : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true)
    (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true)
    (hbodyShape : gfd.body.staticShapeOkOf gfd.tyParams = true)
    (hty : ∀ (τ : GTy), τ.staticShapeOkOf gfd.tyParams = true → (substGTySym θ τ).staticShapeOk = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = true := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hno_st_fd : (!fd.regions.contains LLBCSharp.staticRegion) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hc
    have hm : LLBCSharp.staticRegion ∈ instRegions gfd.tyParams gfd.regions θ := List.contains_iff_mem.mp hc
    rcases List.mem_append.mp hm with hb | hd
    · rw [List.contains_iff_mem.mpr hb] at hnoStaticReg; cases hnoStaticReg
    · obtain ⟨tp, _, hns⟩ := List.mem_flatMap.mp (mem_dedupRegionsAux.mp hd).1
      exact (bne_iff_ne.mp (List.mem_filter.mp hns).2) rfl
  have hemit_fd : (!fd.regions.isEmpty || !fd.emitBack) = true := by
    have he : fd.emitBack = false := rfl; simp [he]
  have houtl_fd : fd.outlives.all (fun (r₁, r₂) => r₁ != LLBCSharp.staticRegion && r₂ != LLBCSharp.staticRegion) = true := by
    rw [List.all_eq_true]; intro ⟨r₁, r₂⟩ hm
    change (r₁, r₂) ∈ instOutlives gfd.tyParams gfd.outlives θ at hm
    rcases List.mem_append.mp hm with hb | ht
    · exact List.all_eq_true.mp houtlStatic (r₁, r₂) hb
    · obtain ⟨tp, htp, h1⟩ := List.mem_flatMap.mp ht
      obtain ⟨ρ_in, hρ_in, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨ρ_out, hρ_out, heq⟩ := List.mem_map.mp h2; cases heq
      have h_out := List.all_eq_true.mp (List.all_eq_true.mp htpOutlStatic tp htp) r₂ hρ_out
      have h_in := (List.mem_filter.mp (List.mem_eraseDups.mp hρ_in)).2
      simp [h_out, h_in]
  have hpar_fd : fd.params.all (fun (_, τ) => τ.staticShapeOk && τ.nonStaticRegions.all fd.regions.contains) = true := by
    rw [List.all_eq_true]; intro p hp
    have hns_p := SubstInitFinal.mem_nonStaticRegions_params_substGFunDecl gfd θ hparamExp hparamTvars p hp
    rw [toSymbolicFunDecl_substGFunDecl_params] at hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨hty gτ (hparamShape (x, gτ) hg), hns_p⟩
  have hloc_fd : fd.locals.all (fun (_, τ) => τ.staticShapeOk) = true := by
    rw [toSymbolicFunDecl_substGFunDecl_locals, List.all_eq_true]; intro p hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact hty gτ (hlocalShape (x, gτ) hg)
  have hret_st : fd.retTy.staticShapeOk = true := hty gfd.retTy hretShape
  have hret_ns : fd.retTy.nonStaticRegions.all fd.regions.contains = true := by
    rw [List.all_eq_true]; intro ρ hρ
    exact List.contains_iff_mem.mpr (SubstInitFinal.mem_nonStaticRegions_retTy_substGFunDecl gfd θ hretExp hretTvars ρ hρ)
  have hbody_st : fd.body.staticShapeOk = true :=
    toSymbolicStmt_substGStmt_staticShapeOk_of_tp gfd.tyParams θ hty gfd.body hbodyShape
  change fd.regionsStaticWF = true
  simp only [LLBCSharp.FunDecl.regionsStaticWF, hno_st_fd, hemit_fd, houtl_fd, hpar_fd, hloc_fd,
    hret_st, hret_ns, hbody_st, Bool.and_self]

theorem SubstInitFinal.regionsStaticWF_substGFunDecl
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (houtlStatic : gfd.outlives.all (fun p => p.1 != LLBCSharp.staticRegion && p.2 != LLBCSharp.staticRegion) = true)
    (htpOutlStatic : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamShape : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true)
    (hlocalShape : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true)
    (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true)
    (hbodyShape : gfd.body.staticShapeOkOf gfd.tyParams = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = true :=
  SubstInitFinal.regionsStaticWF_substGFunDecl_of_tp gfd θ hnoStaticReg houtlStatic htpOutlStatic
    hparamTvars hretTvars hparamExp hretExp hparamShape hlocalShape hretShape hbodyShape
    (fun _ h => substGTySym_staticShapeOk_of_validTySubst hval h)

/-- Decidable check ensuring no `&mut τ_in` in a generic type wraps a borrow-bearing `τ_in`. -/
def noMutAroundBorrows (tps : List TyParamDecl) (θ : TySubst) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noMutAroundBorrows tps θ τ₀ && noMutAroundBorrows tps θ τ₁
  | .ref _ τ | .unsafeCell τ => noMutAroundBorrows tps θ τ
  | .refMut _ τ_in =>
    tvarIn tps τ_in && (τ_in.hasBorrowsOf tps == false || (substGTySym θ τ_in).hasBorrows == false)

private theorem collectNestedOuterRegions_eq_nil_of_flatMut :
    ∀ (ρ : LLBC.RegionVar) {τ : LLBCSharp.Ty}, τ.flatMut = true →
      τ.collectNestedOuterRegions ρ = []
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _ | _, .adt _, _ => rfl
  | ρ, .pair τ₀ τ₁, h | ρ, .sum τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ h.1,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ h.2]
  | ρ, .ref _ τ, h => by
    simp only [Ty.flatMut] at h
    simpa [Ty.collectNestedOuterRegions] using collectNestedOuterRegions_eq_nil_of_flatMut ρ h
  | ρ, .unsafeCell τ, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simpa [Ty.collectNestedOuterRegions] using
      collectNestedOuterRegions_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h)
  | ρ, .refMut ρ' τ_in, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    have hsub := collectNestedOuterRegions_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false h)
    simp [Ty.collectNestedOuterRegions, h, hsub]

private theorem hasSelfNestedMut_eq_false_of_flatMut :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.hasSelfNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.hasSelfNestedMut, hasSelfNestedMut_eq_false_of_flatMut h.1,
      hasSelfNestedMut_eq_false_of_flatMut h.2]
  | .ref _ τ, h => by
    simp only [Ty.flatMut] at h
    simpa [Ty.hasSelfNestedMut] using hasSelfNestedMut_eq_false_of_flatMut h
  | .unsafeCell τ, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simpa [Ty.hasSelfNestedMut] using hasSelfNestedMut_eq_false_of_flatMut (flatMut_of_hasBorrows_false h)
  | .refMut _ τ_in, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    have hsub := hasSelfNestedMut_eq_false_of_flatMut (flatMut_of_hasBorrows_false h)
    simp [Ty.hasSelfNestedMut, h, hsub]

private theorem collectNestedOuterRegions_substGTySym_eq_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (ρ : LLBC.RegionVar) :
    ∀ {τ : GTy}, tvarIn tps τ = true → noMutAroundBorrows tps θ τ = true →
      (substGTySym θ τ).collectNestedOuterRegions ρ = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hnm | .sum τ₀ τ₁, htv, hnm => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [noMutAroundBorrows, Bool.and_eq_true] at hnm
    have h0 := collectNestedOuterRegions_substGTySym_eq_nil hval ρ htv.1 hnm.1
    have h1 := collectNestedOuterRegions_substGTySym_eq_nil hval ρ htv.2 hnm.2
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at h0 h1 ⊢
    simp [Ty.collectNestedOuterRegions, h0, h1]
  | .ref _ τ, htv, hnm | .unsafeCell τ, htv, hnm => by
    simp only [tvarIn] at htv
    simp only [noMutAroundBorrows] at hnm
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.collectNestedOuterRegions] using
      collectNestedOuterRegions_substGTySym_eq_nil hval ρ htv hnm
  | .refMut _ τ_in, _, hnm => by
    simp only [noMutAroundBorrows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
    have hb : (substGTySym θ τ_in).hasBorrows = false := by
      rcases hnm.2 with hnb | hb
      · exact hasBorrows_substGTySym_false hval hnm.1 hnb
      · exact hb
    have hsub := collectNestedOuterRegions_eq_nil_of_flatMut ρ (flatMut_of_hasBorrows_false hb)
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at hb hsub ⊢
    simp [Ty.collectNestedOuterRegions, hb, hsub]
  | .tvar α, htv, _ => by
    obtain ⟨tp, htp, rfl⟩ := exists_of_any_id htv
    exact collectNestedOuterRegions_eq_nil_of_flatMut ρ (hval tp htp).2.1

private theorem hasSelfNestedMut_substGTySym_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, tvarIn tps τ = true → noMutAroundBorrows tps θ τ = true →
      (substGTySym θ τ).hasSelfNestedMut = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hnm | .sum τ₀ τ₁, htv, hnm => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [noMutAroundBorrows, Bool.and_eq_true] at hnm
    have h0 := hasSelfNestedMut_substGTySym_false hval htv.1 hnm.1
    have h1 := hasSelfNestedMut_substGTySym_false hval htv.2 hnm.2
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at h0 h1 ⊢
    simp [Ty.hasSelfNestedMut, h0, h1]
  | .ref _ τ, htv, hnm | .unsafeCell τ, htv, hnm => by
    simp only [tvarIn] at htv
    simp only [noMutAroundBorrows] at hnm
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasSelfNestedMut] using
      hasSelfNestedMut_substGTySym_false hval htv hnm
  | .refMut _ τ_in, _, hnm => by
    simp only [noMutAroundBorrows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
    have hb : (substGTySym θ τ_in).hasBorrows = false := by
      rcases hnm.2 with hnb | hb
      · exact hasBorrows_substGTySym_false hval hnm.1 hnb
      · exact hb
    have hsub := hasSelfNestedMut_eq_false_of_flatMut (flatMut_of_hasBorrows_false hb)
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at hb hsub ⊢
    simp [Ty.hasSelfNestedMut, hb, hsub]
  | .tvar α, htv, _ => by
    obtain ⟨tp, htp, rfl⟩ := exists_of_any_id htv
    exact hasSelfNestedMut_eq_false_of_flatMut (hval tp htp).2.1

/-- Under `noMutAroundBorrows` on `params` and `retTy`, the instantiated `FunDecl` has
    `nestedInnerRegions = []` and `hasSelfNestedMut = false`. -/
theorem SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions = [] ∧
    LLBCSharp.hasSelfNestedMut
      (substGFunDecl θ gfd).toSymbolicFunDecl.params
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy = false := by
  have houter : ∀ ρ,
      (substGFunDecl θ gfd).toSymbolicFunDecl.outerRegionsOfInner ρ = [] := by
    intro ρ
    rw [FunDecl.outerRegionsOfInner, outerRegionsOfInner, toSymbolicFunDecl_substGFunDecl_params,
      toSymbolicFunDecl_substGFunDecl_retTy]
    have hp : (List.map (fun (x, τ) => (x, substGTySym θ τ)) gfd.params).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      simp only [List.mem_map] at hq
      rcases hq with ⟨⟨x, τ⟩, hmem, rfl⟩
      exact collectNestedOuterRegions_substGTySym_eq_nil hval ρ
        (hparamTvars (x, τ) hmem) (hparamNoMut (x, τ) hmem)
    have hr := collectNestedOuterRegions_substGTySym_eq_nil hval ρ hretTvars hretNoMut
    rw [hp, hr]
    rfl
  constructor
  · dsimp only [FunDecl.nestedInnerRegions]
    rw [List.filter_eq_nil_iff]
    intro ρ _
    dsimp only [isNestedInnerRegion]
    have ho := houter ρ
    dsimp only [FunDecl.outerRegionsOfInner] at ho
    rw [ho]
    simp
  · rw [LLBCSharp.hasSelfNestedMut, toSymbolicFunDecl_substGFunDecl_params,
      toSymbolicFunDecl_substGFunDecl_retTy, Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨q, hq, hself⟩ := List.any_eq_true.mp hany
      simp only [List.mem_map] at hq
      rcases hq with ⟨⟨x, τ⟩, hmem, rfl⟩
      have hf := hasSelfNestedMut_substGTySym_false hval
        (hparamTvars (x, τ) hmem) (hparamNoMut (x, τ) hmem)
      dsimp only at hself
      rw [hf] at hself
      cases hself
    · exact hasSelfNestedMut_substGTySym_false hval hretTvars hretNoMut

/-- Whenever instantiated `fd.outlives ≠ []`, `fd.isStage1bNested2Sig = false`. -/
theorem isStage1bNested2Sig_substGFunDecl_false_of_outlives
    (gfd : GFunDecl) (θ : TySubst)
    (hout : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives ≠ []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.isStage1bNested2Sig = false := by
  dsimp only [FunDecl.isStage1bNested2Sig]
  cases h : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives with
  | nil => exact absurd h hout
  | cons _ _ => simp

/-- Whenever `wellShapedNested2Sig = false`, `fd.isStage1bNested2Sig = false`. -/
theorem isStage1bNested2Sig_substGFunDecl_false_of_not_ws2
    (gfd : GFunDecl) (θ : TySubst)
    (hws : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = false) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.isStage1bNested2Sig = false := by
  dsimp only [FunDecl.isStage1bNested2Sig]
  dsimp only at hws
  rw [hws]
  simp

/-- Helper computing optional give-back `LLBC.Ty` for `GInternalLink` at inner region `c`. -/
def SubstInitFinal.giveBackLLBCTy? (R : List LLBC.RegionVar) : LLBC.Ty → Option LLBC.Ty
  | .refMut ρ τ_in => if R.contains ρ then some τ_in else SubstInitFinal.giveBackLLBCTy? R τ_in
  | .pair τ₀ τ₁ =>
    if !τ₀.hasBorrows && !τ₁.hasBorrows then none
    else if !τ₀.hasBorrows then SubstInitFinal.giveBackLLBCTy? R τ₁
    else if !τ₁.hasBorrows then SubstInitFinal.giveBackLLBCTy? R τ₀
    else
      match SubstInitFinal.giveBackLLBCTy? R τ₀, SubstInitFinal.giveBackLLBCTy? R τ₁ with
      | some a, some b => some (.pair a b)
      | _, _ => none
  | _ => none

/-- Lower a `GInternalLink` to its concrete residual `LLBC.Ty` (when representable as a concrete
    inner type, e.g. `T = &'c mut innerTy`, or `none` for `MutexGuard` / borrow-free types). -/
def SubstInitFinal.gLinkLLBCTy? (θ : TySubst) (c : LLBC.RegionVar) :
    GInternalLink → Option LLBC.Ty
  | .mutLoan _ τ => some (substGTy θ τ)
  | .symProj _ τ => SubstInitFinal.giveBackLLBCTy? [c] (substGTy θ τ)

/-- Lower a generic `GInternalLink` into a concrete `LLBCSharp.InternalLink`. -/
def SubstInitFinal.substGInternalLink (θ : TySubst) :
    GInternalLink → LLBCSharp.InternalLink
  | .mutLoan ℓ τ => .mutLoan ℓ (substGTySym θ τ)
  | .symProj σ τ => .symProj σ (substGTySym θ τ)

private theorem eraseTyData_giveBackLLBCTy?_eq (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty} {t : LLBC.Ty},
      SubstInitFinal.giveBackLLBCTy? R τ = some t →
      giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) = some (eraseTyData (LLBCSharp.toSymbolicTy t))
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h
  | .unsafeCell _, _, h | .ref _ _, _, h | .sum _ _, _, h | .adt _, _, h => by
    simp [SubstInitFinal.giveBackLLBCTy?] at h
  | .refMut ρ τ_in, t, h => by
    dsimp only [SubstInitFinal.giveBackLLBCTy?] at h
    by_cases hR : R.contains ρ = true
    · simp only [hR, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hmem : ρ ∈ R := List.contains_iff_mem.mp hR
      simp [LLBCSharp.toSymbolicTy, giveBackDataTy?, hmem]
    · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
      have hnmem : ρ ∉ R := fun hm => hR (List.contains_iff_mem.mpr hm)
      simp only [hRf, Bool.false_eq_true, ↓reduceIte] at h
      simpa [LLBCSharp.toSymbolicTy, giveBackDataTy?, hnmem] using
        eraseTyData_giveBackLLBCTy?_eq R h
  | .pair τ₀ τ₁, t, h => by
    dsimp only [SubstInitFinal.giveBackLLBCTy?] at h
    by_cases h₀ : τ₀.hasBorrows = false <;> by_cases h₁ : τ₁.hasBorrows = false
    · simp [h₀, h₁] at h
    · have hgb₀ : giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₀) = none :=
        giveBackDataTy?_eq_none_of_hasBorrows_false R (by rw [LLBCSharp.toSymbolicTy_hasBorrows]; exact h₀)
      simp only [h₀, h₁, Bool.not_false, Bool.not_true, ↓reduceIte] at h
      simp only [LLBCSharp.toSymbolicTy, giveBackDataTy?, hgb₀, combinePairBackTy]
      rw [eraseTyData_giveBackLLBCTy?_eq R h]
    · have hgb₁ : giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₁) = none :=
        giveBackDataTy?_eq_none_of_hasBorrows_false R (by rw [LLBCSharp.toSymbolicTy_hasBorrows]; exact h₁)
      simp only [h₀, h₁, Bool.not_false, Bool.not_true, ↓reduceIte] at h
      simp only [LLBCSharp.toSymbolicTy, giveBackDataTy?, hgb₁, combinePairBackTy]
      rw [eraseTyData_giveBackLLBCTy?_eq R h]
    · simp only [h₀, h₁, Bool.and_self] at h
      cases hs₀ : SubstInitFinal.giveBackLLBCTy? R τ₀ <;>
        cases hs₁ : SubstInitFinal.giveBackLLBCTy? R τ₁ <;>
        simp only [hs₀, hs₁] at h
      · cases h
      · cases h
      · cases h
      · cases h
        simp [LLBCSharp.toSymbolicTy, giveBackDataTy?, combinePairBackTy,
          eraseTyData_giveBackLLBCTy?_eq R hs₀, eraseTyData_giveBackLLBCTy?_eq R hs₁]

private theorem dataTy_substGInternalLink_of_gLinkLLBCTy? {θ : TySubst} {c : LLBC.RegionVar}
    {l : GInternalLink} {t : LLBC.Ty}
    (h : SubstInitFinal.gLinkLLBCTy? θ c l = some t) :
    (SubstInitFinal.substGInternalLink θ l).dataTy c =
      some (eraseTyData (LLBCSharp.toSymbolicTy t)) := by
  cases l with
  | mutLoan ℓ τ =>
    simp only [SubstInitFinal.gLinkLLBCTy?, Option.some.injEq] at h
    subst h
    rfl
  | symProj σ τ =>
    simp only [SubstInitFinal.gLinkLLBCTy?] at h
    exact eraseTyData_giveBackLLBCTy?_eq [c] h

end FunDeclInstHelpers

/-! ## Section 3: `substGStateWith` Environment, Freshness, Contains-Loan/Sym, & `mapRegion` -/

section StateSubstHelpers

def substEnv (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) : LLBCSharp.Env :=
  env.foldr (fun (id, v) m =>
      Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id (substGValWith expandRefMut loanOf θ v))
    (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))

private theorem substEnv_get?_mem (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal))
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (substEnv expandRefMut loanOf θ env) id = some v →
    ∃ g ∈ env, substGValWith expandRefMut loanOf θ g.2 = v := by
  intro h
  induction env with
  | nil =>
    dsimp only [substEnv, List.foldr_nil] at h
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) ∅ id = some v at h
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBCSharp.StateF)] at h
    cases h
  | cons p rest ih =>
    rcases p with ⟨id', v'⟩
    dsimp only [substEnv, List.foldr_cons] at h
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)] at h
    by_cases heq : id' = id
    · subst heq
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨(id', v'), List.mem_cons_self, h⟩
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨g, hg, hv⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hv⟩

private theorem substEnv_setIdent (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (id : LLBCSharp.Ident) (v : GVal) (env : List (LLBCSharp.Ident × GVal)) :
    substEnv expandRefMut loanOf θ (assocSet id v env) =
      Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (substEnv expandRefMut loanOf θ env)
        id (substGValWith expandRefMut loanOf θ v) := by
  apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := LLBCSharp.StateF)).mp
  intro k
  induction env with
  | nil =>
    simp [substEnv, assocSet]
  | cons p rest ih =>
    rcases p with ⟨id', v'⟩
    by_cases hid : (id' == id) = true
    · have hid_eq : id' = id := beq_iff_eq.mp hid
      subst hid_eq
      simp only [assocSet, hid, ↓reduceIte, substEnv, List.foldr_cons]
      rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
        Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
      by_cases hk : id' = k
      · subst hk; simp
      · simp [hk, Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    · have hne : id' ≠ id := fun h => hid (beq_iff_eq.mpr h)
      have hid_f : (id' == id) = false := Bool.eq_false_iff.mpr hid
      simp only [assocSet, hid_f, Bool.false_eq_true, ↓reduceIte, substEnv, List.foldr_cons]
      rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
        Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
      by_cases hk' : id' = k
      · subst hk'
        simp only [↓reduceIte]
        rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
        simp [hne.symm]
      · simp only [hk', ↓reduceIte]
        by_cases hk : id = k
        · subst hk
          have h1 := ih
          rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)] at h1
          simp only [↓reduceIte] at h1
          dsimp only [substEnv] at h1
          rw [h1, Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
          simp
        · have h1 := ih
          rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)] at h1
          simp only [hk, ↓reduceIte] at h1
          dsimp only [substEnv] at h1
          rw [h1, Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
          simp [hk, hk']

@[simp] private theorem GState.setIdent_abs (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    (Ω.setIdent id v).abs = Ω.abs := rfl

@[simp] private theorem GState.bindVars_abs (Ω : GState) (vars : List (LLBC.Var × GVal)) :
    (Ω.bindVars vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p rest ih => exact ih _

@[simp] private theorem GState.bindBotVars_abs (Ω : GState) (vars : List (LLBC.Var × GTy)) :
    (Ω.bindBotVars vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p rest ih => exact ih _

private theorem substEnv_bindVars (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (vars : List (LLBC.Var × GVal)) (Ω : GState)
    (Ωc : LLBCSharp.State)
    (henv : Ωc.env = substEnv expandRefMut loanOf θ Ω.env) :
    substEnv expandRefMut loanOf θ (Ω.bindVars vars).env =
      (Ωc.bindVars (vars.map (fun (x, v) => (x, substGValWith expandRefMut loanOf θ v)))).env := by
  induction vars generalizing Ω Ωc with
  | nil => simpa [GState.bindVars, State.bindVars] using henv.symm
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    simp only [GState.bindVars, List.map_cons, State.bindVars]
    refine ih (Ω.setIdent (.var x) v) (Ωc.set (.var x) (substGValWith expandRefMut loanOf θ v)) ?_
    simp only [State.set, GState.setIdent, substEnv_setIdent, henv]

private theorem substEnv_bindBotVars (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (vars : List (LLBC.Var × GTy)) (Ω : GState)
    (Ωc : LLBCSharp.State)
    (henv : Ωc.env = substEnv expandRefMut loanOf θ Ω.env) :
    substEnv expandRefMut loanOf θ (Ω.bindBotVars vars).env =
      (Ωc.bindBotVars (vars.map (fun (x, τ) => (x, substGTySym θ τ)))).env := by
  induction vars generalizing Ω Ωc with
  | nil => simpa [GState.bindBotVars, State.bindBotVars] using henv.symm
  | cons p rest ih =>
    rcases p with ⟨x, τ⟩
    simp only [GState.bindBotVars, List.map_cons, State.bindBotVars]
    refine ih (Ω.setIdent (.var x) (.bot τ)) (Ωc.set (.var x) (.bot (substGTySym θ τ))) ?_
    simp only [State.set, GState.setIdent, substEnv_setIdent, substGValWith, henv]

private theorem substGStateWith_initSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    (paramVals : List GVal) (A_in : List GRegionAbs)
    (A_in_c : List LLBCSharp.RegionAbs)
    (habs : (A_in.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
      ((A_in.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))) = A_in_c) :
    substGStateWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy) |>.pushAbsList A_in) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.initSymState
        (paramVals.map (substGValWith expandRefMut loanOf θ)) A_in_c := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hzip : (fd.params.map Prod.fst).zip (paramVals.map (substGValWith expandRefMut loanOf θ)) =
      ((gfd.params.map Prod.fst).zip paramVals).map
        (fun (x, v) => (x, substGValWith expandRefMut loanOf θ v)) := by
    have hp : fd.params.map Prod.fst = gfd.params.map Prod.fst := by
      simp [fd, substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
        LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def]
    rw [hp]
    clear hp habs
    induction gfd.params.map Prod.fst generalizing paramVals with
    | nil => simp
    | cons x xs ih =>
      cases paramVals with
      | nil => simp
      | cons v vs => simp [ih vs]
  have hloc : fd.locals = gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    toSymbolicFunDecl_substGFunDecl_locals θ gfd
  have hrv : fd.retVar = gfd.retVar := rfl
  have hrt : fd.retTy = substGTySym θ gfd.retTy := rfl
  apply State.ext
  · intro id
    show Iris.Std.PartialMap.get? (M := StateF)
        (substEnv expandRefMut loanOf θ
          (((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
            gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).env)) id =
      (fd.initSymState (paramVals.map (substGValWith expandRefMut loanOf θ)) A_in_c) id
    dsimp only [FunDecl.initSymState, State.pushAbsList_apply]
    rw [hzip, hloc, hrv, hrt]
    have hb1 := substEnv_bindVars expandRefMut loanOf θ ((gfd.params.map Prod.fst).zip paramVals)
      (GState.mk [] [] 0 0 0) State.empty rfl
    have hb2 := substEnv_bindBotVars expandRefMut loanOf θ gfd.locals
      ((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals))
      (State.empty.bindVars (((gfd.params.map Prod.fst).zip paramVals).map
        (fun (x, v) => (x, substGValWith expandRefMut loanOf θ v))))
      hb1.symm
    simp only [GState.setIdent, State.set, substEnv_setIdent, ← hb2]
    rfl
  · simpa [substGStateWith, GState.pushAbsList, GState.setIdent, GState.bindBotVars,
      GState.bindVars, FunDecl.initSymState, State.pushAbsList] using habs

private theorem substGStateWith_finalSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    (v_out : GVal) (A_sig : List GRegionAbs)
    (A_sig_c : List LLBCSharp.RegionAbs)
    (habs : (A_sig.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
      ((A_sig.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))) = A_sig_c) :
    substGStateWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out |>.pushAbsList A_sig) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.finalSymState
        (substGValWith expandRefMut loanOf θ v_out) A_sig_c := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hpar : fd.params = gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    toSymbolicFunDecl_substGFunDecl_params θ gfd
  have hloc : fd.locals = gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    toSymbolicFunDecl_substGFunDecl_locals θ gfd
  have hrv : fd.retVar = gfd.retVar := rfl
  apply State.ext
  · intro id
    show Iris.Std.PartialMap.get? (M := StateF)
        (substEnv expandRefMut loanOf θ
          (((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
            gfd.locals).setIdent (.var gfd.retVar) v_out).env)) id =
      (fd.finalSymState (substGValWith expandRefMut loanOf θ v_out) A_sig_c) id
    dsimp only [FunDecl.finalSymState, State.pushAbsList_apply]
    rw [hpar, hloc, hrv]
    have hb1 := substEnv_bindBotVars expandRefMut loanOf θ gfd.params
      (GState.mk [] [] 0 0 0) State.empty rfl
    have hb2 := substEnv_bindBotVars expandRefMut loanOf θ gfd.locals
      ((GState.mk [] [] 0 0 0).bindBotVars gfd.params)
      (State.empty.bindBotVars (gfd.params.map (fun (x, τ) => (x, substGTySym θ τ))))
      hb1.symm
    simp only [GState.setIdent, State.set, substEnv_setIdent, ← hb2]
    rfl
  · simpa [substGStateWith, GState.pushAbsList, GState.setIdent, GState.bindBotVars,
      FunDecl.finalSymState, State.pushAbsList] using habs

private theorem containsSym_substGValWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ : LLBCSharp.SymId) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).containsSym σ = v.containsSym σ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .sym _ _ => rfl
  | .symB σ' τ => by
    dsimp only [substGValWith, GVal.containsSym]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [↓reduceIte]
      cases substGTySym θ τ with
      | refMut _ τ_in =>
        dsimp only []
        cases !τ_in.hasBorrows <;> rfl
      | _ => cases LLBCSharp.Ty.hasBorrows _ <;> rfl
  | .pair v₀ v₁ => by
    simp [substGValWith, Val.containsSym, GVal.containsSym,
      containsSym_substGValWith expandRefMut loanOf θ σ v₀,
      containsSym_substGValWith expandRefMut loanOf θ σ v₁]
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => by
    simpa [substGValWith, Val.containsSym, GVal.containsSym] using
      containsSym_substGValWith expandRefMut loanOf θ σ v

private theorem containsSym_substGAbsProj? {tps : List TyParamDecl} {θ : TySubst}
    {σ : LLBCSharp.SymId} {gp : GAbsProj} {p : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ gp = some p) :
    p.containsSym σ = gp.containsSym σ := by
  cases gp with
  | projLoans σ' τ R | projBorrows σ' τ R =>
    simp only [substGAbsProj?] at h
    split at h <;> cases h
    rfl
  | pendingProjLoans ℓ τ R | pendingProjBorrows ℓ τ R =>
    simp only [substGAbsProj?] at h
    split at h <;> cases h
    rfl

private theorem containsLoan_substGAbsProj? {tps : List TyParamDecl} {θ : TySubst}
    {ℓ : LLBC.Loan} {gp : GAbsProj} {p : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ gp = some p) :
    p.containsLoan ℓ = gp.containsLoan ℓ := by
  cases gp with
  | projLoans σ' τ R | projBorrows σ' τ R =>
    simp only [substGAbsProj?] at h
    split at h <;> cases h
    rfl
  | pendingProjLoans ℓ' τ R | pendingProjBorrows ℓ' τ R =>
    simp only [substGAbsProj?] at h
    split at h <;> cases h
    rfl

private theorem containsLoan_substGValWith_false (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal, (substGValWith false loanOf θ v).containsLoan ℓ = v.containsLoan ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.containsLoan]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .pair v₀ v₁ => by
    simp [substGValWith, Val.containsLoan, GVal.containsLoan,
      containsLoan_substGValWith_false loanOf θ ℓ v₀,
      containsLoan_substGValWith_false loanOf θ ℓ v₁]
  | .left v _ | .right _ v => by
    simpa [substGValWith, Val.containsLoan, GVal.containsLoan] using
      containsLoan_substGValWith_false loanOf θ ℓ v
  | .borrowMut ℓ' v | .loanShr ℓ' v => by
    simp [substGValWith, Val.containsLoan, GVal.containsLoan,
      containsLoan_substGValWith_false loanOf θ ℓ v]

private theorem containsLoan_substGValWith_imp (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ {v : GVal}, (substGValWith expandRefMut loanOf θ v).containsLoan ℓ = true →
      v.containsLoan ℓ = true ∨ (expandRefMut = true ∧ ∃ σ, v.containsSym σ = true ∧ loanOf σ = ℓ)
  | .lit l, h => by cases l <;> simp [substGValWith, Val.containsLoan] at h
  | .unit, h | .bot _, h | .ignored _, h | .sym _ _, h => by
    simp [substGValWith, Val.containsLoan] at h
  | .loanMut ℓ' _, h | .borrowShr ℓ' _, h | .resBorrowMut ℓ' _, h => by
    simp only [substGValWith, Val.containsLoan] at h
    exact .inl h
  | .symB σ τ, h => by
    dsimp only [substGValWith] at h
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hb : (substGTySym θ τ).hasBorrows <;> simp [hb, Val.containsLoan] at h
    · simp only [↓reduceIte] at h
      cases hτ : substGTySym θ τ with
      | refMut _ τ_in =>
        simp only [hτ] at h
        cases hnb : !τ_in.hasBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Val.containsLoan] at h
        · simp only [hnb, ↓reduceIte, Val.containsLoan, Bool.or_false] at h
          exact .inr ⟨rfl, σ, by simp [GVal.containsSym], (beq_iff_eq.mp h).symm⟩
      | _ =>
        simp only [hτ] at h
        split at h <;> simp [Val.containsLoan] at h
  | .pair v₀ v₁, h => by
    simp only [substGValWith, Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ h₀ with hl | ⟨he, σ, hs, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hl])
      · exact .inr ⟨he, σ, by simp [GVal.containsSym, hs], hl⟩
    · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ h₁ with hl | ⟨he, σ, hs, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hl])
      · exact .inr ⟨he, σ, by simp [GVal.containsSym, hs], hl⟩
  | .left v _, h | .right _ v, h => by
    simp only [substGValWith, Val.containsLoan] at h
    rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ h with hl | ⟨he, σ, hs, hl⟩
    · exact .inl hl
    · exact .inr ⟨he, σ, hs, hl⟩
  | .borrowMut ℓ' v, h | .loanShr ℓ' v, h => by
    simp only [substGValWith, Val.containsLoan, Bool.or_eq_true] at h
    rcases h with heq | hv
    · exact .inl (by simp [GVal.containsLoan, heq])
    · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hv with hl | ⟨he, σ, hs, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hl])
      · exact .inr ⟨he, σ, hs, hl⟩

private theorem freshSym_substGStateWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hfresh : Ω.FreshSym σ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ := by
  intro hor
  have htrue : Ω.containsSym σ = true := by
    simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
    rcases hor with ⟨id, w, hw, hsym⟩ | ⟨A, hA, hsym⟩
    · obtain ⟨⟨id', v⟩, hv_mem, rfl⟩ := substEnv_get?_mem expandRefMut loanOf θ Ω.env hw
      refine .inl ⟨(id', v), hv_mem, ?_⟩
      rwa [← containsSym_substGValWith expandRefMut loanOf θ σ v]
    · simp only [substGStateWith, List.mem_filterMap] at hA
      obtain ⟨gA, hgA, hsub⟩ := hA
      refine .inr ⟨gA, hgA, ?_⟩
      simp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
          Bool.or_eq_true, List.any_eq_true] at hsym
        simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
        rcases hsym with ⟨w, hw, hws⟩ | ⟨p, hp, hps⟩
        · rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
            exact .inl ⟨gv, hgv, by rwa [← containsSym_substGValWith expandRefMut loanOf θ σ gv]⟩
          · exfalso
            split at hw
            · obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hw
              cases gp with
              | projBorrows σ' τ R | projLoans σ' τ R =>
                dsimp only at hopt
                split at hopt
                · split at hopt
                  · cases hopt; simp [Val.containsSym] at hws
                  · cases hopt
                · cases hopt
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hopt
            · cases hw
        · split at hp
          · simp only [List.mem_filterMap] at hp
            obtain ⟨gp, hgp, hopt⟩ := hp
            cases gp with
            | projBorrows σ' τ R | projLoans σ' τ R =>
              dsimp only at hopt
              split at hopt
              · split at hopt
                · cases hopt
                · rw [containsSym_substGAbsProj? hopt] at hps
                  exact .inr ⟨_, hgp, hps⟩
              · rw [containsSym_substGAbsProj? hopt] at hps
                exact .inr ⟨_, hgp, hps⟩
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              rw [containsSym_substGAbsProj? hopt] at hps
              exact .inr ⟨_, hgp, hps⟩
          · simp only [List.mem_filterMap] at hp
            obtain ⟨gp, hgp, hopt⟩ := hp
            rw [containsSym_substGAbsProj? hopt] at hps
            exact .inr ⟨gp, hgp, hps⟩
  rw [hfresh] at htrue
  cases htrue

private theorem freshLoan_substGStateWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hfresh : Ω.FreshLoan ℓ)
    (hnoLoanOf : expandRefMut = true → ∀ σ, Ω.containsSym σ = true → loanOf σ ≠ ℓ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ := by
  intro hor
  have htrue : Ω.containsLoan ℓ = true := by
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases hor with ⟨id, w, hw, hln⟩ | ⟨A, hA, hln⟩
    · obtain ⟨⟨id', v⟩, hv_mem, rfl⟩ := substEnv_get?_mem expandRefMut loanOf θ Ω.env hw
      rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hln with hl | ⟨he, σ, hs, hσℓ⟩
      · exact .inl ⟨(id', v), hv_mem, hl⟩
      · exact False.elim (hnoLoanOf he σ (by
          simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨(id', v), hv_mem, hs⟩) hσℓ)
    · simp only [substGStateWith, List.mem_filterMap] at hA
      obtain ⟨gA, hgA, hsub⟩ := hA
      simp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
          Bool.or_eq_true, List.any_eq_true] at hln
        rcases hln with ⟨w, hw, hwl⟩ | ⟨p, hp, hpl⟩
        · rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
            rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with hl | ⟨he, σ, hs, hσℓ⟩
            · exact .inr ⟨gA, hgA, by simp [GRegionAbs.containsLoan]; exact .inl ⟨gv, hgv, hl⟩⟩
            · exact False.elim (hnoLoanOf he σ (by
                simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨gA, hgA, by simp [GRegionAbs.containsSym]; exact .inl ⟨gv, hgv, hs⟩⟩) hσℓ)
          · exfalso
            split at hw
            · next hexp =>
              obtain ⟨gp, hgp, hopt⟩ := List.mem_filterMap.mp hw
              cases gp with
              | projBorrows σ' τ R | projLoans σ' τ R =>
                dsimp only at hopt
                split at hopt
                · split at hopt
                  · cases hopt
                    have hσℓ : loanOf σ' = ℓ := (beq_iff_eq.mp (by simpa [Val.containsLoan] using hwl)).symm
                    exact hnoLoanOf hexp σ' (by
                      simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
                      exact .inr ⟨gA, hgA, by simp [GRegionAbs.containsSym]; exact .inr ⟨_, hgp, by simp [GAbsProj.containsSym]⟩⟩) hσℓ
                  · cases hopt
                · cases hopt
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hopt
            · cases hw
        · refine .inr ⟨gA, hgA, ?_⟩
          simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
          split at hp
          · simp only [List.mem_filterMap] at hp
            obtain ⟨gp, hgp, hopt⟩ := hp
            cases gp with
            | projBorrows σ' τ R | projLoans σ' τ R =>
              dsimp only at hopt
              split at hopt
              · split at hopt
                · cases hopt
                · rw [containsLoan_substGAbsProj? hopt] at hpl; exact .inr ⟨_, hgp, hpl⟩
              · rw [containsLoan_substGAbsProj? hopt] at hpl; exact .inr ⟨_, hgp, hpl⟩
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              rw [containsLoan_substGAbsProj? hopt] at hpl; exact .inr ⟨_, hgp, hpl⟩
          · simp only [List.mem_filterMap] at hp
            obtain ⟨gp, hgp, hopt⟩ := hp
            rw [containsLoan_substGAbsProj? hopt] at hpl; exact .inr ⟨gp, hgp, hpl⟩
  rw [hfresh] at htrue
  cases htrue

end StateSubstHelpers

/-! ## Section 4: Flat Mode Lowering (`ProjOutput`, `InitExtern`, `InitSym.mk`, `FinalSym.mk`) -/

section FlatModeLowering

/-- Extract the internal-link map from a concrete `FinalSymGen` derivation. -/
def SubstInitFinal.impLinksOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ →
    LLBC.RegionVar → List GInternalLink
  | .mk (impLinks := il) .. => il

private theorem imp_uniq_of_nodup_regs :
    ∀ {tps : List TyParamDecl},
      (tps.map TyParamDecl.id).Nodup →
      (∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) →
      ((tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup →
      ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
        tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id
  | [], _, _, _, _, h1, _, _, _, _, _ => by cases h1
  | tp :: rest, hnd_id, hnone, himps, tp₁, h1, tp₂, h2, r, hr1, hr2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd_id
    have hnone_rest : ∀ t ∈ rest, t.noBorrows = true → t.implicitRegion = none :=
      fun t ht => hnone t (List.mem_cons_of_mem _ ht)
    have hmem_imps : ∀ t ∈ rest, t.implicitRegion = some r →
        r ∈ (rest.filterMap fun tp =>
          if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd := by
      intro t ht htr
      have hnb : t.noBorrows = false := by
        cases hb : t.noBorrows
        · rfl
        · rw [hnone_rest t ht hb] at htr; cases htr
      simp only [List.mem_map, List.mem_filterMap]
      exact ⟨(t, r), ⟨t, ht, by simp [hnb, htr]⟩, rfl⟩
    cases hnb : tp.noBorrows
    · cases hreg : tp.implicitRegion with
      | none =>
        have himps' : ((rest.filterMap fun tp =>
            if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup := by
          simpa [hnb, hreg] using himps
        rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
        · rfl
        · rw [hreg] at hr1; cases hr1
        · rw [hreg] at hr2; cases hr2
        · exact imp_uniq_of_nodup_regs hnd_id.2 hnone_rest himps' tp₁ h1r tp₂ h2r r hr1 hr2
      | some r₀ =>
        have himps' : r₀ ∉ ((rest.filterMap fun tp =>
            if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd) ∧
          ((rest.filterMap fun tp =>
            if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup := by
          simpa [hnb, hreg, List.nodup_cons] using himps
        rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
        · rfl
        · rw [hreg, Option.some.injEq] at hr1; subst hr1
          exact absurd (hmem_imps tp₂ h2r hr2) himps'.1
        · rw [hreg, Option.some.injEq] at hr2; subst hr2
          exact absurd (hmem_imps tp₁ h1r hr1) himps'.1
        · exact imp_uniq_of_nodup_regs hnd_id.2 hnone_rest himps'.2 tp₁ h1r tp₂ h2r r hr1 hr2
    · have himps' : ((rest.filterMap fun tp =>
          if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup := by
        simpa [hnb] using himps
      rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
      · rfl
      · rw [hnone tp₁ List.mem_cons_self hnb] at hr1; cases hr1
      · rw [hnone tp₂ List.mem_cons_self hnb] at hr2; cases hr2
      · exact imp_uniq_of_nodup_regs hnd_id.2 hnone_rest himps' tp₁ h1r tp₂ h2r r hr1 hr2

private theorem explicit_not_implicit {tps : List TyParamDecl} {baseRegs : List LLBC.RegionVar}
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodup : (baseRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r : LLBC.RegionVar} (hreg : tp.implicitRegion = some r) :
    r ∉ baseRegs := by
  intro hr_base
  have hnb : tp.noBorrows = false := by
    cases hb : tp.noBorrows
    · rfl
    · rw [hnone tp htp hb] at hreg; cases hreg
  have hmem_imp : r ∈ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd := by
    simp only [List.mem_map, List.mem_filterMap]
    exact ⟨(tp, r), ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
  exact (List.nodup_append.mp hnodup).2.2 r hr_base r hmem_imp rfl

private theorem find?_sat {α : Type _} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → a ∈ xs ∧ p a = true
  | [], _, h => by cases h
  | x :: rest, a, h => by
    simp only [List.find?_cons] at h
    cases hx : p x
    · simp only [hx] at h; exact ⟨List.mem_cons_of_mem _ (find?_sat h).1, (find?_sat h).2⟩
    · simp only [hx] at h; cases h; exact ⟨List.mem_cons_self, hx⟩

private theorem mapRegion_explicit {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (θ : TySubst)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodup : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    mapRegion tps θ r = [r] := by
  dsimp only [mapRegion]
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => rfl
  | some tp =>
    have hsat := find?_sat hfind
    exact absurd hr (explicit_not_implicit hnone hnodup hsat.1 (beq_iff_eq.mp hsat.2))

private theorem mapRegion_implicit {tps : List TyParamDecl} (θ : TySubst)
    (_hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp) :
    mapRegion tps θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
  dsimp only [mapRegion]
  have hex : ∃ tp' ∈ tps, (tp'.implicitRegion == some r_tp) = true :=
    ⟨tp, htp, beq_iff_eq.mpr hreg⟩
  cases hfind : tps.find? (fun tp' => tp'.implicitRegion == some r_tp) with
  | none =>
    exfalso
    rcases hex with ⟨tp', htp', hbeq⟩
    exact absurd hbeq (by simpa using List.find?_eq_none.mp hfind tp' htp')
  | some tp' =>
    have hsat := find?_sat hfind
    have hid_eq : tp'.id = tp.id := himp_uniq tp' hsat.1 tp htp r_tp (beq_iff_eq.mp hsat.2) hreg
    dsimp only [substGTySym, substGTy]
    rw [hid_eq]

private theorem mapRegion_static {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    mapRegion tps θ LLBCSharp.staticRegion = [LLBCSharp.staticRegion] := by
  dsimp only [mapRegion]
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some LLBCSharp.staticRegion) with
  | none => rfl
  | some tp =>
    have ⟨htp, hbeq⟩ := find?_sat hfind
    simp only [List.all_eq_true, bne_iff_ne] at hnoImpStatic
    exact absurd (beq_iff_eq.mp hbeq) (hnoImpStatic tp htp)

private theorem dedupRegionsAux_eq_self :
    ∀ (seen xs : List LLBC.RegionVar), xs.Nodup → (∀ x ∈ xs, x ∉ seen) →
      dedupRegionsAux seen xs = xs
  | _, [], _, _ => rfl
  | seen, a :: rest, hnd, hfresh => by
    rw [List.nodup_cons] at hnd
    have hna : seen.contains a = false := by
      cases hc : seen.contains a
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) (hfresh a List.mem_cons_self)
    have hfresh' : ∀ x ∈ rest, x ∉ a :: seen := by
      intro x hx hmem
      rcases List.mem_cons.mp hmem with rfl | hxs
      · exact hnd.1 hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hxs
    simp only [dedupRegionsAux, hna, Bool.false_eq_true, ↓reduceIte]
    rw [dedupRegionsAux_eq_self (a :: seen) rest hnd.2 hfresh']

private theorem allRegions_extra_nodup_and_disj :
    ∀ {tps : List TyParamDecl} {baseRegs : List LLBC.RegionVar} {θ : TySubst},
      (tps.map TyParamDecl.id).Nodup →
      ValidTySubst tps baseRegs θ →
      (tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)).Nodup ∧
      ∀ c ∈ tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions), c ∉ baseRegs
  | [], _, _, _, _ => ⟨.nil, fun _ h => by cases h⟩
  | tp :: rest, baseRegs, θ, hnd_id, hval => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_id
    have hval_tp := hval tp List.mem_cons_self
    have hval_rest : ValidTySubst rest baseRegs θ :=
      fun t ht => by
        have hv := hval t (List.mem_cons_of_mem _ ht)
        refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.2.2.2.2.1,
          fun t' ht' => hv.2.2.2.2.2.2.2.2.2.2.2.1 t' (List.mem_cons_of_mem _ ht'),
          hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have ih := allRegions_extra_nodup_and_disj hnd_id.2 hval_rest
    have hnd_tp : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.Nodup := by
      rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
          hval_tp.2.2.1 with h0 | ⟨c, h1⟩
      · rw [h0.2]; exact .nil
      · rw [h1.2]; exact by simp
    simp only [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨hnd_tp, ih.1, fun c₁ hc₁ c₂ hc₂ heq => ?_⟩, fun c hc => ?_⟩
    · subst heq
      simp only [List.mem_flatMap] at hc₂
      rcases hc₂ with ⟨tp', htp', hc'⟩
      have hne : tp'.id ≠ tp.id := fun h => hnd_id.1 ⟨tp', htp', h⟩
      exact (hval_tp.2.2.2.2.2.2.2.2.2.2.2.1 tp' (List.mem_cons_of_mem _ htp') hne c₁ hc₁) hc'
    · rcases List.mem_append.mp hc with h1 | h2
      · exact hval_tp.2.2.2.2.2.2.2.2.2.2.1 c h1
      · exact ih.2 c h2

private theorem instRegions_eq_append_flat {tps : List TyParamDecl}
    {baseRegs : List LLBC.RegionVar} {θ : TySubst}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hval : ValidTySubst tps baseRegs θ)
    (himp_complete : ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    instRegions tps baseRegs θ = baseRegs ++
      ((tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
        (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)) := by
  have hex := allRegions_extra_nodup_and_disj hnd_id hval
  have hns_eq : tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions) =
      tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
    have hpt : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions =
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
      fun tp htp => LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)
    clear hex hnd_id hval himp_complete
    induction tps with
    | nil => rfl
    | cons tp rest ih =>
      simp [List.flatMap_cons, hpt tp List.mem_cons_self,
        ih (fun t ht => hpt t (List.mem_cons_of_mem _ ht))]
  have heq : tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
      (tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
        (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions) := by
    clear hex hnd_id hns_eq
    induction tps with
    | nil => rfl
    | cons tp rest ih =>
      have hval_tp := hval tp List.mem_cons_self
      have hval_rest : ValidTySubst rest baseRegs θ :=
        fun t ht => by
          have hv := hval t (List.mem_cons_of_mem _ ht)
          refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.2.2.2.2.1,
            fun t' ht' => hv.2.2.2.2.2.2.2.2.2.2.2.1 t' (List.mem_cons_of_mem _ ht'),
            hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have himp_rest : ∀ t ∈ rest, t.noBorrows = false → t.implicitRegion.isSome = true :=
        fun t ht => himp_complete t (List.mem_cons_of_mem _ ht)
      have ih' := ih hval_rest himp_rest
      cases hnb : tp.noBorrows
      · have hsome := himp_complete tp List.mem_cons_self hnb
        cases hreg : tp.implicitRegion with
        | none => simp [hreg] at hsome
        | some r => simp [hnb, hreg, ih']
      · have hnil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
          allRegions_ty_eq_nil_of_hasBorrows_false (hval_tp.2.2.2.2.2.2.2.2.2.1 hnb)
        simp [hnb, hnil, ih']
  dsimp only [instRegions]
  rw [hns_eq, dedupRegionsAux_eq_self baseRegs _ hex.1 hex.2, heq]

mutual
def adtTyArgsNoBorrowsList (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => adtTyArgsNoBorrows tps τ && adtTyArgsNoBorrowsList tps τs

def adtTyArgsNoBorrowsAdt (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => !args.hasBorrowsOf tps && adtTyArgsNoBorrowsList tps args

def adtTyArgsNoBorrows (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => adtTyArgsNoBorrows tps τ₀ && adtTyArgsNoBorrows tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => adtTyArgsNoBorrows tps τ
  | .adt s => adtTyArgsNoBorrowsAdt tps s
  | _ => true
end

def lowerFlatAbsMap (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj) :
    LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj :=
  fun r =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp =>
        let projs := M r_tp
        let extraVals : List LLBCSharp.Val :=
          if expandRefMut then
            projs.filterMap fun
              | .projBorrows σ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
                | _ => none
              | .projLoans σ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then some (.loanMut (loanOf σ) τ_in) else none
                | _ => none
              | _ => none
          else []
        let mappedProjs : List LLBCSharp.AbsProj :=
          if expandRefMut then
            projs.filterMap fun p =>
              match p with
              | .projBorrows _ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
                | _ => substGAbsProj? tps θ p
              | .projLoans _ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
                | _ => substGAbsProj? tps θ p
              | _ => substGAbsProj? tps θ p
          else projs.filterMap (substGAbsProj? tps θ)
        (extraVals, mappedProjs)
      | none => ([], [])
    | none =>
      ((A r).1.map (substGValWith expandRefMut loanOf θ),
       (A r).2.filterMap (substGAbsProj? tps θ))

private theorem lowerFlatAbsMap_append (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj) :
    lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
        (fun r => M₀ r ++ M₁ r) =
      fun r =>
        ((lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀ r).1 ++
           (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁ r).1,
         (lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀ r).2 ++
           (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁ r).2) := by
  funext r
  dsimp only [lowerFlatAbsMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none => simp [List.map_append, List.filterMap_append]
  | some tp =>
    cases hreg : tp.implicitRegion with
    | none => simp [hreg]
    | some r_tp =>
      cases expandRefMut <;> simp [hreg, List.filterMap_append]

private theorem lowerFlatAbsMap_empty (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    lowerFlatAbsMap expandRefMut loanOf tps θ (fun _ => ([], [])) (fun _ => []) =
      fun _ => ([], []) := by
  funext r
  dsimp only [lowerFlatAbsMap]
  cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none => rfl
  | some tp =>
    cases hreg : tp.implicitRegion with
    | none => simp [hreg]
    | some _ => cases expandRefMut <;> simp [hreg]

private theorem find?_allRegions_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps) (hnb : tp.noBorrows = false) {c : LLBC.RegionVar}
    (hc : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c]) :
    tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) =
      some tp := by
  have hex : ∃ tp' ∈ tps, (!tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) = true :=
    ⟨tp, htp, by simp [hnb, hc]⟩
  cases hf : tps.find? (fun tp' =>
      !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) with
  | none =>
    exfalso; rcases hex with ⟨tp', htp', hs⟩
    exact absurd hs (by simpa using List.find?_eq_none.mp hf tp' htp')
  | some tp' =>
    have hsat := find?_sat hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    by_cases hid : tp'.id = tp.id
    · have h1 := find?_eq_some_of_nodup_id hnd_id hsat.1
      have h2 := find?_eq_some_of_nodup_id hnd_id htp
      rw [hid, h2] at h1; cases h1; rfl
    · exfalso
      exact (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.1 tp' hsat.1 hid c
        (by rw [hc]; exact List.mem_cons_self) (by rw [hsat.2.2]; exact List.mem_cons_self)

private theorem absMap_containsSym_lowerFlatAbsMap (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (P M : LLBC.RegionVar → List GAbsProj) (σ : LLBCSharp.SymId) :
    LLBCSharp.AbsMap.containsSym (lowerFlatAbsMap expandRefMut loanOf tps θ A M) σ →
    GAbsMap.containsSym A P M σ := by
  intro ⟨r, h⟩
  dsimp only [lowerFlatAbsMap] at h
  cases hfind : tps.find? (fun tp =>
      !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none =>
    simp only [hfind, List.mem_map, List.mem_filterMap] at h
    rcases h with ⟨w, ⟨gv, hgv, rfl⟩, hws⟩ | ⟨p, ⟨gp, hgp, hopt⟩, hps⟩
    · exact ⟨r, .inl (List.any_eq_true.mpr ⟨gv, hgv, by
        rwa [← containsSym_substGValWith expandRefMut loanOf θ σ gv]⟩)⟩
    · exact ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, by
        rw [← containsSym_substGAbsProj? hopt]; exact hps⟩))⟩
  | some tp =>
    simp only [hfind] at h
    cases hreg : tp.implicitRegion with
    | none => simp [hreg] at h
    | some r_tp =>
      simp only [hreg] at h
      rcases h with ⟨w, hw, hws⟩ | ⟨p, hp, hps⟩
      · exfalso
        split at hw
        · simp only [List.mem_filterMap] at hw
          obtain ⟨gp, _, hopt⟩ := hw
          cases gp with
          | projBorrows _ τ R | projLoans _ τ R =>
            dsimp only at hopt
            split at hopt
            · split at hopt
              · cases hopt; simp [Val.containsSym] at hws
              · cases hopt
            · cases hopt
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hopt
        · cases hw
      · refine ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ?_)))⟩
        split at hp
        · simp only [List.mem_filterMap] at hp
          obtain ⟨gp, hgp, hopt⟩ := hp
          cases gp with
          | projBorrows _ τ R | projLoans _ τ R =>
            dsimp only at hopt
            split at hopt
            · split at hopt
              · cases hopt
              · exact ⟨_, hgp, by rw [← containsSym_substGAbsProj? hopt]; exact hps⟩
            · exact ⟨_, hgp, by rw [← containsSym_substGAbsProj? hopt]; exact hps⟩
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ⟨_, hgp, by rw [← containsSym_substGAbsProj? hopt]; exact hps⟩
        · simp only [List.mem_filterMap] at hp
          obtain ⟨gp, hgp, hopt⟩ := hp
          exact ⟨gp, hgp, by rw [← containsSym_substGAbsProj? hopt]; exact hps⟩

private theorem absMap_containsLoan_lowerFlatAbsMap (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (P M : LLBC.RegionVar → List GAbsProj) (ℓ : LLBC.Loan) :
    LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMap expandRefMut loanOf tps θ A M) ℓ →
    GAbsMap.containsLoan A P M ℓ ∨
      (expandRefMut = true ∧ ∃ σ, GAbsMap.containsSym A P M σ ∧ loanOf σ = ℓ) := by
  intro ⟨r, h⟩
  dsimp only [lowerFlatAbsMap] at h
  cases hfind : tps.find? (fun tp =>
      !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
  | none =>
    simp only [hfind, List.mem_map, List.mem_filterMap] at h
    rcases h with ⟨w, ⟨gv, hgv, rfl⟩, hwl⟩ | ⟨p, ⟨gp, hgp, hopt⟩, hpl⟩
    · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with hl | ⟨he, σ, hs, hσℓ⟩
      · exact .inl ⟨r, .inl (List.any_eq_true.mpr ⟨gv, hgv, hl⟩)⟩
      · exact .inr ⟨he, σ, ⟨r, .inl (List.any_eq_true.mpr ⟨gv, hgv, hs⟩)⟩, hσℓ⟩
    · exact .inl ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨gp, hgp, by
        rw [← containsLoan_substGAbsProj? hopt]; exact hpl⟩))⟩
  | some tp =>
    simp only [hfind] at h
    cases hreg : tp.implicitRegion with
    | none => simp [hreg] at h
    | some r_tp =>
      simp only [hreg] at h
      rcases h with ⟨w, hw, hwl⟩ | ⟨p, hp, hpl⟩
      · split at hw
        · next hexp =>
          simp only [List.mem_filterMap] at hw
          obtain ⟨gp, hgp, hopt⟩ := hw
          cases gp with
          | projBorrows σ' τ R | projLoans σ' τ R =>
            dsimp only at hopt
            split at hopt
            · split at hopt
              · cases hopt
                have hσℓ : loanOf σ' = ℓ := (beq_iff_eq.mp (by simpa [Val.containsLoan] using hwl)).symm
                exact .inr ⟨hexp, σ', ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr
                  ⟨_, hgp, by simp [GAbsProj.containsSym]⟩)))⟩, hσℓ⟩
              · cases hopt
            · cases hopt
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hopt
        · cases hw
      · refine .inl ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ?_)))⟩
        split at hp
        · simp only [List.mem_filterMap] at hp
          obtain ⟨gp, hgp, hopt⟩ := hp
          cases gp with
          | projBorrows _ τ R | projLoans _ τ R =>
            dsimp only at hopt
            split at hopt
            · split at hopt
              · cases hopt
              · exact ⟨_, hgp, by rw [← containsLoan_substGAbsProj? hopt]; exact hpl⟩
            · exact ⟨_, hgp, by rw [← containsLoan_substGAbsProj? hopt]; exact hpl⟩
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ⟨_, hgp, by rw [← containsLoan_substGAbsProj? hopt]; exact hpl⟩
        · simp only [List.mem_filterMap] at hp
          obtain ⟨gp, hgp, hopt⟩ := hp
          exact ⟨gp, hgp, by rw [← containsLoan_substGAbsProj? hopt]; exact hpl⟩

private theorem disjProjOutput_lowerFlat (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {v₀ v₁ : GVal}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    (hnoLoan₀ : expandRefMut = true → ∀ σ ℓ,
      (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) → loanOf σ ≠ ℓ)
    (hnoLoan₁ : expandRefMut = true → ∀ σ ℓ,
      (v₁.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) → loanOf σ ≠ ℓ) :
    LLBCSharp.DisjProjOutput
      (substGValWith expandRefMut loanOf θ v₀) (lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀)
      (substGValWith expandRefMut loanOf θ v₁) (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁) := by
  refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
  · have h_sy : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
      rcases h with hv | ha
      · have heq := containsSym_substGValWith expandRefMut loanOf θ σ v₀
        rw [heq] at hv
        exact .inl hv
      · exact .inr (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A₀ P₀ M₀ σ ha)
    have hd := hdisj.2 σ h_sy
    constructor
    · cases hv1 : (substGValWith expandRefMut loanOf θ v₁).containsSym σ
      · rfl
      · rw [containsSym_substGValWith] at hv1
        simp [hd.1] at hv1
    · intro ha1
      exact hd.2 (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ σ ha1)
  · have h_or : (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) ∨
        (expandRefMut = true ∧ ∃ σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) ∧ loanOf σ = ℓ) := by
      rcases h with hv | ha
      · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hv with hl | ⟨he, σ, hs, hσ⟩
        · exact .inl (.inl hl)
        · exact .inr ⟨he, σ, .inl hs, hσ⟩
      · rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₀ P₀ M₀ ℓ ha with hl | ⟨he, σ, hs, hσ⟩
        · exact .inl (.inr hl)
        · exact .inr ⟨he, σ, .inr hs, hσ⟩
    rcases h_or with h_ex | ⟨he, σ, h_sy, hσℓ⟩
    · have hd := hdisj.1 ℓ h_ex
      constructor
      · cases hv1 : (substGValWith expandRefMut loanOf θ v₁).containsLoan ℓ
        · rfl
        · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hv1 with hl | ⟨he, σ, _, hσℓ⟩
          · exact absurd hl (by simp [hd.1])
          · exact absurd hσℓ (hnoLoan₀ he σ ℓ h_ex)
      · intro ha1
        rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ ℓ ha1 with hl | ⟨he, σ, _, hσℓ⟩
        · exact hd.2 hl
        · exact hnoLoan₀ he σ ℓ h_ex hσℓ
    · have hd := hdisj.2 σ h_sy
      constructor
      · cases hv1 : (substGValWith expandRefMut loanOf θ v₁).containsLoan ℓ
        · rfl
        · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hv1 with hl | ⟨_, σ', hs', hσ'⟩
          · exact absurd hσℓ (hnoLoan₁ he σ ℓ (.inl hl))
          · have heq := hinj he (hσ'.trans hσℓ.symm)
            subst heq
            exact absurd hs' (by simp [hd.1])
      · intro ha1
        rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ ℓ ha1 with hl | ⟨_, σ', hs', hσ'⟩
        · exact hnoLoan₁ he σ ℓ (.inr hl) hσℓ
        · have heq := hinj he (hσ'.trans hσℓ.symm)
          subst heq
          exact hd.2 hs'

private theorem disjAbsLoan_lowerFlat (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisjLoan : DisjGAbsLoan A₀ P₀ M₀ A₁ P₁ M₁)
    (hdisjSym : DisjGAbsSym A₀ P₀ M₀ A₁ P₁ M₁)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    (hnoLoan₀ : expandRefMut = true → ∀ σ ℓ, GAbsMap.containsLoan A₀ P₀ M₀ ℓ → loanOf σ ≠ ℓ)
    (hnoLoan₁ : expandRefMut = true → ∀ σ ℓ, GAbsMap.containsLoan A₁ P₁ M₁ ℓ → loanOf σ ≠ ℓ) :
    LLBCSharp.DisjAbsLoan
      (lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀)
      (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁) := by
  intro ℓ ha0 ha1
  rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₀ P₀ M₀ ℓ ha0 with h0 | ⟨he, σ0, hs0, hσ0⟩
  · rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ ℓ ha1 with h1 | ⟨he, σ1, _, hσ1⟩
    · exact hdisjLoan ℓ h0 h1
    · exact hnoLoan₀ he σ1 ℓ h0 hσ1
  · rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ ℓ ha1 with h1 | ⟨_, σ1, hs1, hσ1⟩
    · exact hnoLoan₁ he σ0 ℓ h1 hσ0
    · have hσeq := hinj he (hσ1.trans hσ0.symm)
      rw [hσeq] at hs1
      exact hdisjSym σ0 hs0 hs1

private theorem disjAbsSym_lowerFlat (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisjSym : DisjGAbsSym A₀ P₀ M₀ A₁ P₁ M₁) :
    LLBCSharp.DisjAbsSym
      (lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀)
      (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁) := by
  intro σ ha0 ha1
  exact hdisjSym σ
    (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A₀ P₀ M₀ σ ha0)
    (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A₁ P₁ M₁ σ ha1)

private theorem projOutputGen_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hpo : ProjOutputGen tps Ω τ v A P M)
    (htv : tvarIn tps τ = true)
    (hexp : explicitRegsIn fnRegs τ = true)
    (hnm : noMutAroundBorrows tps θ τ = true)
    (hadt : adtTyArgsNoBorrows tps τ = true)
    (hfreshLoanOf : expandRefMut = true → ∀ σ, Ω.FreshLoan (loanOf σ))
    (hnoLoanOf : expandRefMut = true → ∀ σ ℓ,
      (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A P M ℓ) → loanOf σ ≠ ℓ) :
    LLBCSharp.ProjOutput (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGTySym θ τ) (substGValWith expandRefMut loanOf θ v)
      (lowerFlatAbsMap expandRefMut loanOf tps θ A M) := by
  have himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id :=
    imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs :=
    fun tp htp r_tp hreg => explicit_not_implicit hnone hnodupRegs htp hreg
  induction hpo with
  | symbolic hnoBor hfreshSym =>
    rename_i τ σ
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    have hf : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hv : substGValWith expandRefMut loanOf θ (.sym σ τ) = .sym σ (substGTySym θ τ) := rfl
    rw [hv, lowerFlatAbsMap_empty]
    exact .symbolic hb hf
  | pair h₀ h₁ hdisj ih₀ ih₁ =>
    rename_i τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ M₀ M₁
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutAroundBorrows, Bool.and_eq_true] at hnm
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    have ih0 := ih₀ htv.1 hexp.1 hnm.1 hadt.1 (fun he σ ℓ hl =>
      hnoLoanOf he σ ℓ (by
        rcases hl with hl | hl
        · exact .inl (by simp [GVal.containsLoan, hl])
        · obtain ⟨r, hr⟩ := hl
          rcases hr with hr | hr | hr | hr
          · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
          · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
          · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
          · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩))
    have ih1 := ih₁ htv.2 hexp.2 hnm.2 hadt.2 (fun he σ ℓ hl =>
      hnoLoanOf he σ ℓ (by
        rcases hl with hl | hl
        · exact .inl (by simp [GVal.containsLoan, hl])
        · obtain ⟨r, hr⟩ := hl
          rcases hr with hr | hr | hr | hr
          · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)⟩
          · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))⟩
          · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩
          · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩))
    have hdisj_c : LLBCSharp.DisjProjOutput
        (substGValWith expandRefMut loanOf θ v₀) (lowerFlatAbsMap expandRefMut loanOf tps θ A₀ M₀)
        (substGValWith expandRefMut loanOf θ v₁) (lowerFlatAbsMap expandRefMut loanOf tps θ A₁ M₁) :=
      disjProjOutput_lowerFlat expandRefMut loanOf tps θ hdisj hinj
        (fun he σ ℓ hl => hnoLoanOf he σ ℓ (by
          rcases hl with hl | ⟨r, hr⟩
          · exact .inl (by simp [GVal.containsLoan, hl])
          · rcases hr with hr | hr | hr | hr
            · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
            · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
            · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
            · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩))
        (fun he σ ℓ hl => hnoLoanOf he σ ℓ (by
          rcases hl with hl | ⟨r, hr⟩
          · exact .inl (by simp [GVal.containsLoan, hl])
          · rcases hr with hr | hr | hr | hr
            · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)⟩
            · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))⟩
            · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩
            · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩))
    rw [lowerFlatAbsMap_append]
    exact .pair ih0 ih1 hdisj_c
  | shared hnoBor hfreshSym hfreshLoan =>
    rename_i ρ τ σ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    have hfl := flatMut_of_hasBorrows_false hb
    have hnrr := noRefInRef_of_hasBorrows_false hb
    have htr := hasTopRef_false_of_hasBorrows_false hb
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ' _ =>
        (hnoLoanOf he σ' ℓ (.inr ⟨ρ, .inl (by simp [GVal.containsLoan])⟩)))
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanShr ℓ (LLBCSharp.Val.mkSym σ (substGTySym θ τ))] else [], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : r == ρ
        · simp [hr, substGValWith, LLBCSharp.Val.mkSym, hb]
        · simp [hr]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        rw [hne]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp [hreg]
    rw [hA]
    exact .shared hfl hfs hfln hnrr htr
  | mutPlain hnoBor hfreshSym hfreshLoan =>
    rename_i ρ τ σ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ' _ =>
        hnoLoanOf he σ' ℓ (.inr ⟨ρ, .inl (by simp [GVal.containsLoan])⟩))
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hr : r == ρ <;> simp [hr, substGValWith]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        rw [hne]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp [hreg]
    rw [hA]
    exact .mut hb hfs hfln
  | mutNestedTvar htp hnb hreg hnoSelf hfreshSym hfreshLoan =>
    rename_i ρ tp r_tp ℓ σ
    simp only [noMutAroundBorrows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ (.tvar tp.id)).hasBorrows = false := by
      rcases hnm.2 with hnb_of | hb0
      · exact hasBorrows_substGTySym_false hval hnm.1 hnb_of
      · exact hb0
    have hregs_nil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] := by
      apply allRegions_ty_eq_nil_of_hasBorrows_false
      simpa [substGTySym, substGTy, find?_eq_some_of_nodup_id hnd_id htp] using hb
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ' _ =>
        hnoLoanOf he σ' ℓ (.inr ⟨ρ, .inl (by simp [GVal.containsLoan])⟩))
    have hv : substGValWith expandRefMut loanOf θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) =
        .borrowMut ℓ (.sym σ (substGTySym θ (.tvar tp.id))) := by
      dsimp only [substGValWith]
      cases expandRefMut
      · simp [hb]
      · cases hτ : substGTySym θ (.tvar tp.id) with
        | refMut ρ' τ_in =>
          have hb' := hb; rw [hτ] at hb'; simp [Ty.hasBorrows] at hb'
        | _ =>
          have hb' := hb; rw [hτ] at hb'
          simp [hb']
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
        (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
        fun r => (if r == ρ then [.loanMut ℓ (substGTySym θ (.tvar tp.id))] else [], []) := by
      funext r
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
      | none =>
        by_cases hr : r == ρ <;> simp [hr, substGValWith]
      | some tp' =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne_rho : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp' hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        have hne_id : tp'.id ≠ tp.id := fun h => by
          rw [h, hregs_nil] at hsat; cases hsat.2.2
        rw [hne_rho]
        cases hreg' : tp'.implicitRegion with
        | none => simp [hreg']
        | some r_tp' =>
          have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
          cases expandRefMut <;> simp [hreg', hne_r]
    rw [hv, hA]
    exact .mut hb hfs hfln
  | symProjTvar htp hnb hreg hfreshSym =>
    rename_i tp r_tp σ
    let τ' := substGTySym θ (.tvar tp.id)
    have hτ'_eq : τ' = LLBCSharp.toSymbolicTy (θ tp.id) := by
      dsimp only [τ', substGTySym, substGTy]
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hval_tp := hval tp htp
    cases hb : τ'.hasBorrows
    · have hregs_nil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
        allRegions_ty_eq_nil_of_hasBorrows_false (hτ'_eq ▸ hb)
      have hv : substGValWith expandRefMut loanOf θ (.symB σ (.tvar tp.id)) = .sym σ τ' := by
        dsimp only [substGValWith]
        cases expandRefMut
        · simp [τ', hb]
        · cases hτ : substGTySym θ (.tvar tp.id) with
          | refMut ρ' τ_in =>
            have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := hb
            rw [hτ] at hb'; simp [Ty.hasBorrows] at hb'
          | _ =>
            have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := hb
            rw [hτ] at hb'
            simp [τ', hb', hτ]
      have hA : lowerFlatAbsMap expandRefMut loanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r
        dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            cases expandRefMut <;> simp [hreg', hne_r]
      rw [hv, hA]
      exact .symbolic hb hfs
    · have hft := hflatTvar tp htp hnb
      rw [← hτ'_eq] at hft
      simp only [SubstInitFinal.flatTvarShapeOk, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true] at hft
      rcases hft with hhead | ⟨hexp_t, hmatch⟩
      · obtain ⟨c, hc⟩ : ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
          rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
              hval_tp.2.2.1 with h0 | ⟨c, hc⟩
          · exfalso
            rw [← hτ'_eq, hb] at h0; cases h0.1
          · exact ⟨c, hc.2⟩
        have hnot_rm : ∀ ρ_r τ_r, τ' ≠ .refMut ρ_r τ_r := fun ρ_r τ_r h => by
          rw [h] at hhead; simp [Ty.isSymProjHead] at hhead
        have hv : substGValWith expandRefMut loanOf θ (.symB σ (.tvar tp.id)) = .symB σ τ' := by
          dsimp only [substGValWith]
          cases expandRefMut
          · simp [τ', hb]
          · cases hτ : substGTySym θ (.tvar tp.id) with
            | refMut ρ_r τ_r => exact absurd hτ (hnot_rm ρ_r τ_r)
            | _ =>
              have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = true := hb
              rw [hτ] at hb'
              simp [τ', hb', hτ]
        have hmap_r : mapRegion tps θ r_tp = [c] := by
          rw [mapRegion_implicit θ hnd_id himp_uniq htp hreg, hc]
        have hA : lowerFlatAbsMap expandRefMut loanOf tps θ (fun _ => ([], []))
            (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
            fun r => if τ'.containsRegion r then ([], [.projLoans σ τ' [r]]) else ([], []) := by
          funext r
          have hcr : τ'.containsRegion r = (r == c) := by
            cases hcb : τ'.containsRegion r
            · symm; apply beq_false_of_ne
              intro heq; subst heq
              have hm := (containsRegion_iff_mem_allRegions r τ').mpr (by rw [hτ'_eq, hc]; exact List.mem_cons_self)
              rw [hm] at hcb; cases hcb
            · have hm := (containsRegion_iff_mem_allRegions r τ').mp hcb
              rw [hτ'_eq, hc, List.mem_singleton] at hm
              exact (beq_iff_eq.mpr hm).symm
          rw [hcr]
          dsimp only [lowerFlatAbsMap]
          by_cases hrc : r = c
          · subst hrc
            rw [find?_allRegions_eq hval hnd_id htp hnb hc]
            dsimp only
            rw [hreg]
            cases expandRefMut
            · simp [substGAbsProj?, hmap_r, τ']
            · cases hτ : substGTySym θ (.tvar tp.id) with
              | refMut ρ_r τ_r => exact absurd hτ (hnot_rm ρ_r τ_r)
              | _ => simp [substGAbsProj?, hmap_r, τ', hτ]
          · have hrc_b : (r == c) = false := beq_false_of_ne hrc
            rw [hrc_b]
            cases hfind : tps.find? (fun tp' =>
                !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
            | none => rfl
            | some tp' =>
              have hsat := find?_sat hfind
              simp only [Bool.and_eq_true, beq_iff_eq] at hsat
              have hne_id : tp'.id ≠ tp.id := fun h => by
                rw [h, hc, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
              cases hreg' : tp'.implicitRegion with
              | none => simp [hreg']
              | some r_tp' =>
                have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                  hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
                cases expandRefMut <;> simp [hreg', hne_r]
        rw [hv, hA]
        exact .symProj hb (by change τ'.flatMut = true; rw [hτ'_eq]; exact hval_tp.2.1) hfs hhead
          (by change τ'.noRefInRef = true; rw [hτ'_eq]; exact hval_tp.1)
      · subst hexp_t
        cases hτ : τ' with
        | refMut c τ_in =>
          rw [hτ] at hmatch
          simp only [Bool.not_eq_true'] at hmatch
          have hregs_in : τ_in.allRegions = [] := allRegions_ty_eq_nil_of_hasBorrows_false hmatch
          have hregs_c : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
            rw [← hτ'_eq, hτ]
            simp [Ty.allRegions, hregs_in]
          have hmap_r : mapRegion tps θ r_tp = [c] := by
            rw [mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
          have hv : substGValWith true loanOf θ (.symB σ (.tvar tp.id)) =
              .borrowMut (loanOf σ) (.sym σ τ_in) := by
            dsimp only [substGValWith]
            have hτ' : substGTySym θ (.tvar tp.id) = .refMut c τ_in := hτ
            rw [hτ']; simp [hmatch]
          have hfln : (substGStateWith true loanOf tps θ Ω).FreshLoan (loanOf σ) := by
            refine freshLoan_substGStateWith true loanOf tps θ (hfreshLoanOf rfl σ) (fun _ σ' hsym heq => ?_)
            have hne : σ' ≠ σ := fun h => by subst h; rw [hfreshSym] at hsym; cases hsym
            exact hne (hinj rfl heq)
          have hA : lowerFlatAbsMap true loanOf tps θ (fun _ => ([], []))
              (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
              fun r => (if r == c then [.loanMut (loanOf σ) τ_in] else [], []) := by
            funext r
            dsimp only [lowerFlatAbsMap]
            by_cases hrc : r = c
            · subst hrc
              rw [find?_allRegions_eq hval hnd_id htp hnb hregs_c]
              dsimp only
              rw [hreg]
              have hτ' : substGTySym θ (.tvar tp.id) = .refMut r τ_in := hτ
              simp [hmap_r, hτ', hmatch]
            · have hrc_b : (r == c) = false := beq_false_of_ne hrc
              rw [hrc_b]
              cases hfind : tps.find? (fun tp' =>
                  !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
              | none => rfl
              | some tp' =>
                have hsat := find?_sat hfind
                simp only [Bool.and_eq_true, beq_iff_eq] at hsat
                have hne_id : tp'.id ≠ tp.id := fun h => by
                  rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
                cases hreg' : tp'.implicitRegion with
                | none => simp [hreg']
                | some r_tp' =>
                  have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                    hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
                  simp [hreg', hne_r]
          have hτ_goal : substGTySym θ (.tvar tp.id) = .refMut c τ_in := hτ
          rw [hτ_goal, hv, hA]
          exact .mut hmatch hfs hfln
        | _ => simp [hτ] at hmatch
  | symProjAdt hbor hregs hfreshSym =>
    rename_i s σ
    have htv_args : tvarInList tps s.typeArgs = true := by cases s; exact htv
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := explicitRegsInAdt_regionArgs hexp
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s
      simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      hasBorrows_substGTyList_false hval htv_args hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := (containsRegion_llbcTyList_iff_mem_allRegions r _).mp hc
          have heq := allRegions_llbcTyList_eq_nil_of_hasBorrows_false hargs_nb
          rw [heq] at hm; cases hm
      simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hv : substGValWith expandRefMut loanOf θ (.symB σ (.adt s)) = .symB σ (.adt s') := by
      have hb' : (substGTySym θ (.adt s)).hasBorrows = true := hb
      dsimp only [substGValWith]
      cases expandRefMut
      · simp [hb']; rfl
      · simp [hb']; rfl
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projLoans σ (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projLoans σ (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hc : s.regionArgs.contains r = true
        · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hc
          have hr_fn : r ∈ fnRegs := hexp_rs r hm
          have hmap : mapRegion tps θ r = [r] := mapRegion_explicit θ hnone hnodupRegs hr_fn
          simp [hm, substGAbsProj?, hmap, substGTySym, substGTy, LLBCSharp.toSymbolicTy, s']
        · have hm : r ∉ s.regionArgs := fun h => hc (List.contains_iff_mem.mpr h)
          simp [hm]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hc_f : s.regionArgs.contains r = false := by
          cases hc : s.regionArgs.contains r
          · rfl
          · exfalso
            have hr_fn : r ∈ fnRegs := hexp_rs r (List.contains_iff_mem.mp hc)
            exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r (by rw [hsat.2.2]; exact List.mem_cons_self) hr_fn
        simp only [hc_f, ↓reduceIte, Bool.false_eq_true]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp
    rw [hv, hA]
    exact .symProj hb hfl hfs rfl rfl

private theorem projOutputGenList_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hpol : ProjOutputGenList tps Ω τs vs A P M)
    (htv : ∀ τ ∈ τs, tvarIn tps τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true)
    (hnm : ∀ τ ∈ τs, noMutAroundBorrows tps θ τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true)
    (hfreshLoanOf : expandRefMut = true → ∀ σ, Ω.FreshLoan (loanOf σ))
    (hnoLoanOf : expandRefMut = true → ∀ σ ℓ,
      (vs.any (GVal.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A P M ℓ) → loanOf σ ≠ ℓ) :
    LLBCSharp.ProjOutputList (substGStateWith expandRefMut loanOf tps θ Ω)
      (τs.map (substGTySym θ)) (vs.map (substGValWith expandRefMut loanOf θ))
      (lowerFlatAbsMap expandRefMut loanOf tps θ A M) := by
  induction hpol with
  | nil =>
    rw [lowerFlatAbsMap_empty]
    exact .nil
  | cons hh ht hdisj ih =>
    rename_i τ τs v vs A_h A_t P_h P_t M_h M_t
    have hh_c := projOutputGen_subst_flat expandRefMut loanOf tps fnRegs θ hval hnd_id hnone hnodupRegs
      hflatTvar hinj hh (htv τ List.mem_cons_self) (hexp τ List.mem_cons_self)
      (hnm τ List.mem_cons_self) (hadt τ List.mem_cons_self) hfreshLoanOf (fun he σ ℓ hl =>
        hnoLoanOf he σ ℓ (by
          rcases hl with hl | ⟨r, hr⟩
          · exact .inl (by simp [hl])
          · rcases hr with hr | hr | hr | hr
            · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
            · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
            · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
            · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩))
    have ht_c := ih (fun t h => htv t (List.mem_cons_of_mem _ h))
      (fun t h => hexp t (List.mem_cons_of_mem _ h))
      (fun t h => hnm t (List.mem_cons_of_mem _ h))
      (fun t h => hadt t (List.mem_cons_of_mem _ h)) (fun he σ ℓ hl =>
        hnoLoanOf he σ ℓ (by
          rcases hl with hl | ⟨r, hr⟩
          · exact .inl (by simp [hl])
          · rcases hr with hr | hr | hr | hr
            · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)⟩
            · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))⟩
            · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩
            · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩))
    have hdisj_c : LLBCSharp.DisjProjOutputList
        (substGValWith expandRefMut loanOf θ v) (lowerFlatAbsMap expandRefMut loanOf tps θ A_h M_h)
        (vs.map (substGValWith expandRefMut loanOf θ)) (lowerFlatAbsMap expandRefMut loanOf tps θ A_t M_t) := by
      refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
      · have h_sy : v.containsSym σ = true ∨ GAbsMap.containsSym A_h P_h M_h σ := by
          rcases h with hv | ha
          · have heq := containsSym_substGValWith expandRefMut loanOf θ σ v
            rw [heq] at hv
            exact .inl hv
          · exact .inr (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A_h P_h M_h σ ha)
        have hd := hdisj.2 σ h_sy
        constructor
        · rw [Bool.eq_false_iff]
          intro hany
          obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
          obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
          rw [containsSym_substGValWith] at hws
          have hbt : vs.any (GVal.containsSym σ) = true := List.any_eq_true.mpr ⟨gv, hgv, hws⟩
          rw [hd.1] at hbt; cases hbt
        · intro ha1
          exact hd.2 (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf tps θ A_t P_t M_t σ ha1)
      · have h_or : (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_h P_h M_h ℓ) ∨
            (expandRefMut = true ∧ ∃ σ, (v.containsSym σ = true ∨ GAbsMap.containsSym A_h P_h M_h σ) ∧ loanOf σ = ℓ) := by
          rcases h with hv | ha
          · rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hv with hl | ⟨he, σ, hs, hσ⟩
            · exact .inl (.inl hl)
            · exact .inr ⟨he, σ, .inl hs, hσ⟩
          · rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A_h P_h M_h ℓ ha with hl | ⟨he, σ, hs, hσ⟩
            · exact .inl (.inr hl)
            · exact .inr ⟨he, σ, .inr hs, hσ⟩
        rcases h_or with h_ex | ⟨he, σ, h_sy, hσℓ⟩
        · have hd := hdisj.1 ℓ h_ex
          constructor
          · rw [Bool.eq_false_iff]
            intro hany
            obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
            obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
            rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with hl | ⟨he, σ, _, hσℓ⟩
            · have hbt : vs.any (GVal.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨gv, hgv, hl⟩
              rw [hd.1] at hbt; cases hbt
            · exact hnoLoanOf he σ ℓ (by
                rcases h_ex with h_ex | ⟨r, hr⟩
                · exact .inl (by simp [h_ex])
                · rcases hr with hr | hr | hr | hr
                  · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
                  · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
                  · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
                  · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩) hσℓ
          · intro ha1
            rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A_t P_t M_t ℓ ha1 with hl | ⟨he, σ, _, hσℓ⟩
            · exact hd.2 hl
            · exact hnoLoanOf he σ ℓ (by
                rcases h_ex with h_ex | ⟨r, hr⟩
                · exact .inl (by simp [h_ex])
                · rcases hr with hr | hr | hr | hr
                  · exact .inr ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
                  · exact .inr ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
                  · exact .inr ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
                  · exact .inr ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩) hσℓ
        · have hd := hdisj.2 σ h_sy
          constructor
          · rw [Bool.eq_false_iff]
            intro hany
            obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
            obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
            rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with hl | ⟨_, σ', hs', hσ'⟩
            · exact hnoLoanOf he σ ℓ (.inl (by simp [List.any_eq_true.mpr ⟨gv, hgv, hl⟩])) hσℓ
            · have heq := hinj he (hσ'.trans hσℓ.symm)
              subst heq
              have hbt : vs.any (GVal.containsSym σ') = true := List.any_eq_true.mpr ⟨gv, hgv, hs'⟩
              rw [hd.1] at hbt; cases hbt
          · intro ha1
            rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf tps θ A_t P_t M_t ℓ ha1 with hl | ⟨_, σ', hs', hσ'⟩
            · obtain ⟨r, hr⟩ := hl
              exact hnoLoanOf he σ ℓ (.inr ⟨r, by
                rcases hr with hr | hr | hr | hr
                · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)
                · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))
                · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))
                · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩) hσℓ
            · have heq := hinj he (hσ'.trans hσℓ.symm)
              subst heq
              exact hd.2 hs'
    rw [lowerFlatAbsMap_append]
    exact .cons hh_c ht_c hdisj_c

private theorem initExternGen_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hie : InitExternGen tps Ω τ A P M)
    (htv : tvarIn tps τ = true)
    (hexp : explicitRegsIn fnRegs τ = true)
    (hnm : noMutAroundBorrows tps θ τ = true)
    (hadt : adtTyArgsNoBorrows tps τ = true)
    (hfreshLoanOf : expandRefMut = true → ∀ σ, Ω.FreshLoan (loanOf σ))
    (hnoLoanOf : expandRefMut = true → ∀ σ ℓ, GAbsMap.containsLoan A P M ℓ → loanOf σ ≠ ℓ) :
    LLBCSharp.InitExtern (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGTySym θ τ) (lowerFlatAbsMap expandRefMut loanOf tps θ A M) := by
  have himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id :=
    imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs :=
    fun tp htp r_tp hreg => explicit_not_implicit hnone hnodupRegs htp hreg
  induction hie with
  | symbolic hnoBor =>
    rename_i τ
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    rw [lowerFlatAbsMap_empty]
    exact .symbolic hb
  | pair h₀ h₁ hdisjLoan hdisjSym ih₀ ih₁ =>
    rename_i τ₀ τ₁ A₀ A₁ P₀ P₁ M₀ M₁
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutAroundBorrows, Bool.and_eq_true] at hnm
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    have ih0 := ih₀ htv.1 hexp.1 hnm.1 hadt.1 (fun he σ ℓ ⟨r, hr⟩ =>
      hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩)
    have ih1 := ih₁ htv.2 hexp.2 hnm.2 hadt.2 (fun he σ ℓ ⟨r, hr⟩ =>
      hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩)
    have hdl := disjAbsLoan_lowerFlat expandRefMut loanOf tps θ hdisjLoan hdisjSym hinj
      (fun he σ ℓ ⟨r, hr⟩ => hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩)
      (fun he σ ℓ ⟨r, hr⟩ => hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩)
    have hds := disjAbsSym_lowerFlat expandRefMut loanOf tps θ hdisjSym
    rw [lowerFlatAbsMap_append]
    exact .pair ih0 ih1 hdl hds
  | shared hnoBor hfreshLoan =>
    rename_i ρ τ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ _ =>
        hnoLoanOf he σ ℓ ⟨ρ, .inl (by simp [GVal.containsLoan])⟩)
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowShr ℓ (substGTySym θ τ)], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none => by_cases hr : r == ρ <;> simp [hr, substGValWith]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        rw [hne]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp [hreg]
    rw [hA]
    exact .shared hb hfln
  | mutPlain hnoBor hfreshLoan =>
    rename_i ρ τ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ τ).hasBorrows = false :=
      hasBorrows_substGTySym_false hval htv hnoBor
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ _ =>
        hnoLoanOf he σ ℓ ⟨ρ, .inl (by simp [GVal.containsLoan])⟩)
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowMut ℓ (.ignored (substGTySym θ τ))], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none => by_cases hr : r == ρ <;> simp [hr, substGValWith]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        rw [hne]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp [hreg]
    rw [hA]
    exact .mut hb hfln
  | mutNestedTvar htp hnb hreg hnoSelf hfreshLoan hfreshSym =>
    rename_i ρ tp r_tp ℓ_ext σ_ext
    simp only [noMutAroundBorrows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    have hb : (substGTySym θ (.tvar tp.id)).hasBorrows = false := by
      rcases hnm.2 with hnb_of | hb0
      · exact hasBorrows_substGTySym_false hval hnm.1 hnb_of
      · exact hb0
    have hregs_nil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] := by
      apply allRegions_ty_eq_nil_of_hasBorrows_false
      simpa [substGTySym, substGTy, find?_eq_some_of_nodup_id hnd_id htp] using hb
    have hfln : (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ_ext :=
      freshLoan_substGStateWith expandRefMut loanOf tps θ hfreshLoan (fun he σ _ =>
        hnoLoanOf he σ ℓ_ext ⟨ρ, .inl (by simp [GVal.containsLoan])⟩)
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
        (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
        fun r => if r == ρ then ([.borrowMut ℓ_ext (.ignored (substGTySym θ (.tvar tp.id)))], []) else ([], []) := by
      funext r; dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
      | none => by_cases hr : r == ρ <;> simp [hr, substGValWith]
      | some tp' =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hr_in : r ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions := by rw [hsat.2.2]; exact List.mem_cons_self
        have hne_rho : (r == ρ) = false := beq_false_of_ne fun h => hexp.1.elim
          (fun h0 => by have hc := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr ((h.trans h0) ▸ hr_in); rw [hval.not_containsStatic hsat.1] at hc; cases hc)
          (fun h0 => (hval tp' hsat.1).2.2.2.2.2.2.2.2.2.2.1 r hr_in (h ▸ h0))
        have hne_id : tp'.id ≠ tp.id := fun h => by
          rw [h, hregs_nil] at hsat; cases hsat.2.2
        rw [hne_rho]
        cases hreg' : tp'.implicitRegion with
        | none => simp [hreg']
        | some r_tp' =>
          have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
          cases expandRefMut <;> simp [hreg', hne_r]
    rw [hA]
    exact .mut hb hfln
  | symProjTvar htp hnb hreg hfreshSym =>
    rename_i tp r_tp σ_ext
    let τ' := substGTySym θ (.tvar tp.id)
    have hτ'_eq : τ' = LLBCSharp.toSymbolicTy (θ tp.id) := by
      dsimp only [τ', substGTySym, substGTy]
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ_ext :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hval_tp := hval tp htp
    cases hb : τ'.hasBorrows
    · have hregs_nil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
        allRegions_ty_eq_nil_of_hasBorrows_false (hτ'_eq ▸ hb)
      have hA : lowerFlatAbsMap expandRefMut loanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r; dsimp only [lowerFlatAbsMap]
        cases hfind : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
        | none => rfl
        | some tp' =>
          have hsat := find?_sat hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hsat
          have hne_id : tp'.id ≠ tp.id := fun h => by
            rw [h, hregs_nil] at hsat; cases hsat.2.2
          cases hreg' : tp'.implicitRegion with
          | none => simp [hreg']
          | some r_tp' =>
            have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
            cases expandRefMut <;> simp [hreg', hne_r]
      rw [hA]
      exact .symbolic hb
    · have hft := hflatTvar tp htp hnb
      rw [← hτ'_eq] at hft
      simp only [SubstInitFinal.flatTvarShapeOk, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true] at hft
      rcases hft with hhead | ⟨hexp_t, hmatch⟩
      · obtain ⟨c, hc⟩ : ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
          rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
              hval_tp.2.2.1 with h0 | ⟨c, hc⟩
          · exfalso
            rw [← hτ'_eq, hb] at h0; cases h0.1
          · exact ⟨c, hc.2⟩
        have hnot_rm : ∀ ρ_r τ_r, τ' ≠ .refMut ρ_r τ_r := fun ρ_r τ_r h => by
          rw [h] at hhead; simp [Ty.isSymProjHead] at hhead
        have hmap_r : mapRegion tps θ r_tp = [c] := by
          rw [mapRegion_implicit θ hnd_id himp_uniq htp hreg, hc]
        have hA : lowerFlatAbsMap expandRefMut loanOf tps θ (fun _ => ([], []))
            (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
            fun r => if τ'.containsRegion r then ([], [.projBorrows σ_ext τ' [r]]) else ([], []) := by
          funext r
          have hcr : τ'.containsRegion r = (r == c) := by
            cases hcb : τ'.containsRegion r
            · symm; apply beq_false_of_ne
              intro heq; subst heq
              have hm := (containsRegion_iff_mem_allRegions r τ').mpr (by rw [hτ'_eq, hc]; exact List.mem_cons_self)
              rw [hm] at hcb; cases hcb
            · have hm := (containsRegion_iff_mem_allRegions r τ').mp hcb
              rw [hτ'_eq, hc, List.mem_singleton] at hm
              exact (beq_iff_eq.mpr hm).symm
          rw [hcr]
          dsimp only [lowerFlatAbsMap]
          by_cases hrc : r = c
          · subst hrc
            rw [find?_allRegions_eq hval hnd_id htp hnb hc]
            dsimp only
            rw [hreg]
            cases expandRefMut
            · simp [substGAbsProj?, hmap_r, τ']
            · cases hτ : substGTySym θ (.tvar tp.id) with
              | refMut ρ_r τ_r => exact absurd hτ (hnot_rm ρ_r τ_r)
              | _ => simp [substGAbsProj?, hmap_r, τ', hτ]
          · have hrc_b : (r == c) = false := beq_false_of_ne hrc
            rw [hrc_b]
            cases hfind : tps.find? (fun tp' =>
                !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
            | none => rfl
            | some tp' =>
              have hsat := find?_sat hfind
              simp only [Bool.and_eq_true, beq_iff_eq] at hsat
              have hne_id : tp'.id ≠ tp.id := fun h => by
                rw [h, hc, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
              cases hreg' : tp'.implicitRegion with
              | none => simp [hreg']
              | some r_tp' =>
                have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                  hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
                cases expandRefMut <;> simp [hreg', hne_r]
        rw [hA]
        exact .symProj hb (by change τ'.flatMut = true; rw [hτ'_eq]; exact hval_tp.2.1) hfs hhead
          (by change τ'.noRefInRef = true; rw [hτ'_eq]; exact hval_tp.1)
      · subst hexp_t
        cases hτ : τ' with
        | refMut c τ_in =>
          rw [hτ] at hmatch
          simp only [Bool.not_eq_true'] at hmatch
          have hregs_in : τ_in.allRegions = [] := allRegions_ty_eq_nil_of_hasBorrows_false hmatch
          have hregs_c : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
            rw [← hτ'_eq, hτ]
            simp [Ty.allRegions, hregs_in]
          have hmap_r : mapRegion tps θ r_tp = [c] := by
            rw [mapRegion_implicit θ hnd_id himp_uniq htp hreg, hregs_c]
          have hfln : (substGStateWith true loanOf tps θ Ω).FreshLoan (loanOf σ_ext) := by
            refine freshLoan_substGStateWith true loanOf tps θ (hfreshLoanOf rfl σ_ext) (fun _ σ' hsym heq => ?_)
            have hne : σ' ≠ σ_ext := fun h => by subst h; rw [hfreshSym] at hsym; cases hsym
            exact hne (hinj rfl heq)
          have hA : lowerFlatAbsMap true loanOf tps θ (fun _ => ([], []))
              (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
              fun r => if r == c then ([.borrowMut (loanOf σ_ext) (.ignored τ_in)], []) else ([], []) := by
            funext r; dsimp only [lowerFlatAbsMap]
            by_cases hrc : r = c
            · subst hrc
              rw [find?_allRegions_eq hval hnd_id htp hnb hregs_c]
              dsimp only
              rw [hreg]
              have hτ' : substGTySym θ (.tvar tp.id) = .refMut r τ_in := hτ
              simp [hmap_r, hτ', hmatch]
            · have hrc_b : (r == c) = false := beq_false_of_ne hrc
              rw [hrc_b]
              cases hfind : tps.find? (fun tp' =>
                  !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [r]) with
              | none => rfl
              | some tp' =>
                have hsat := find?_sat hfind
                simp only [Bool.and_eq_true, beq_iff_eq] at hsat
                have hne_id : tp'.id ≠ tp.id := fun h => by
                  rw [h, hregs_c, List.singleton_inj] at hsat; exact hrc hsat.2.2.symm
                cases hreg' : tp'.implicitRegion with
                | none => simp [hreg']
                | some r_tp' =>
                  have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
                    hne_id (himp_uniq tp' hsat.1 tp htp r_tp (h ▸ hreg') hreg))
                  simp [hreg', hne_r]
          have hτ_goal : substGTySym θ (.tvar tp.id) = .refMut c τ_in := hτ
          rw [hτ_goal, hA]
          exact .mut hmatch hfln
        | _ => simp [hτ] at hmatch
  | symProjAdt hbor hregs hfreshSym =>
    rename_i s σ_ext
    have htv_args : tvarInList tps s.typeArgs = true := by cases s; exact htv
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := explicitRegsInAdt_regionArgs hexp
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s
      simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      hasBorrows_substGTyList_false hval htv_args hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := (containsRegion_llbcTyList_iff_mem_allRegions r _).mp hc
          have heq := allRegions_llbcTyList_eq_nil_of_hasBorrows_false hargs_nb
          rw [heq] at hm; cases hm
      simp [Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ_ext :=
      freshSym_substGStateWith expandRefMut loanOf tps θ hfreshSym
    have hA : lowerFlatAbsMap expandRefMut loanOf tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projBorrows σ_ext (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projBorrows σ_ext (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFlatAbsMap]
      cases hfind : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
      | none =>
        by_cases hc : s.regionArgs.contains r = true
        · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hc
          have hr_fn : r ∈ fnRegs := hexp_rs r hm
          have hmap : mapRegion tps θ r = [r] := mapRegion_explicit θ hnone hnodupRegs hr_fn
          simp [hm, substGAbsProj?, hmap, substGTySym, substGTy, LLBCSharp.toSymbolicTy, s']
        · have hm : r ∉ s.regionArgs := fun h => hc (List.contains_iff_mem.mpr h)
          simp [hm]
      | some tp =>
        have hsat := find?_sat hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        have hc_f : s.regionArgs.contains r = false := by
          cases hc : s.regionArgs.contains r
          · rfl
          · exfalso
            have hr_fn : r ∈ fnRegs := hexp_rs r (List.contains_iff_mem.mp hc)
            exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 r (by rw [hsat.2.2]; exact List.mem_cons_self) hr_fn
        simp only [hc_f, ↓reduceIte, Bool.false_eq_true]
        cases hreg : tp.implicitRegion <;> cases expandRefMut <;> simp
    rw [hA]
    exact .symProj hb hfl hfs rfl rfl

private theorem initExternGenList_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : expandRefMut = true → Function.Injective loanOf)
    {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hiel : InitExternGenList tps Ω τs A P M)
    (htv : ∀ τ ∈ τs, tvarIn tps τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true)
    (hnm : ∀ τ ∈ τs, noMutAroundBorrows tps θ τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true)
    (hfreshLoanOf : expandRefMut = true → ∀ σ, Ω.FreshLoan (loanOf σ))
    (hnoLoanOf : expandRefMut = true → ∀ σ ℓ, GAbsMap.containsLoan A P M ℓ → loanOf σ ≠ ℓ) :
    LLBCSharp.InitExternList (substGStateWith expandRefMut loanOf tps θ Ω)
      (τs.map (substGTySym θ)) (lowerFlatAbsMap expandRefMut loanOf tps θ A M) := by
  induction hiel with
  | nil =>
    rw [lowerFlatAbsMap_empty]
    exact .nil
  | cons hh ht hdisjLoan hdisjSym ih =>
    rename_i τ τs A_h A_t P_h P_t M_h M_t
    have hh_c := initExternGen_subst_flat expandRefMut loanOf tps fnRegs θ hval hnd_id hnone hnodupRegs
      hflatTvar hinj hh (htv τ List.mem_cons_self) (hexp τ List.mem_cons_self)
      (hnm τ List.mem_cons_self) (hadt τ List.mem_cons_self) hfreshLoanOf (fun he σ ℓ ⟨r, hr⟩ =>
        hnoLoanOf he σ ℓ ⟨r, by
          rcases hr with hr | hr | hr | hr
          · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)
          · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))
          · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))
          · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩)
    have ht_c := ih (fun t h => htv t (List.mem_cons_of_mem _ h))
      (fun t h => hexp t (List.mem_cons_of_mem _ h))
      (fun t h => hnm t (List.mem_cons_of_mem _ h))
      (fun t h => hadt t (List.mem_cons_of_mem _ h)) (fun he σ ℓ ⟨r, hr⟩ =>
        hnoLoanOf he σ ℓ ⟨r, by
          rcases hr with hr | hr | hr | hr
          · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)
          · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))
          · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))
          · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩)
    have hdl := disjAbsLoan_lowerFlat expandRefMut loanOf tps θ hdisjLoan hdisjSym hinj
      (fun he σ ℓ ⟨r, hr⟩ => hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩)
      (fun he σ ℓ ⟨r, hr⟩ => hnoLoanOf he σ ℓ ⟨r, by
        rcases hr with hr | hr | hr | hr
        · exact .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)
        · exact .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))
        · exact .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))
        · exact .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩)
    have hds := disjAbsSym_lowerFlat expandRefMut loanOf tps θ hdisjSym
    rw [lowerFlatAbsMap_append]
    exact .cons hh_c ht_c hdl hds

private theorem outlives_substGFunDecl_eq_nil (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives = [] := by
  rw [toSymbolicFunDecl_substGFunDecl_outlives, instOutlives, hout, List.nil_append, List.flatMap_eq_nil_iff]
  intro tp htp
  rw [List.flatMap_eq_nil_iff]
  intro ρ_in hρ_in
  have hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true := by
    rw [LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)] at hρ_in
    cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · rw [allRegions_ty_eq_nil_of_hasBorrows_false hb] at hρ_in; cases hρ_in
    · rfl
  have hnb : tp.noBorrows = false := by
    cases h : tp.noBorrows
    · rfl
    · rw [(hval tp htp).2.2.2.2.2.2.2.2.2.1 h] at hbor; cases hbor
  rw [htpOut tp htp hnb hbor]
  rfl

private theorem eraseDups_eq_nil_iff {α : Type _} [BEq α] [LawfulBEq α] {xs : List α} :
    xs.eraseDups = [] ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons a tl =>
    constructor
    · intro h
      have hm : a ∈ (a :: tl).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
      rw [h] at hm; cases hm
    · intro h; cases h

private theorem collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) :
    ∀ (τ : GTy), tvarIn tps τ = true → explicitRegsIn fnRegs τ = true →
      (substGTySym θ τ).hasBorrows = false → τ.collectOuterOfImplicit r_tp tps = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _
  | .rawPtr _, _, _, _ | .adt _, _, _, _ | .tvar _, _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hexp, hb | .sum τ₀ τ₁, htv, hexp, hb => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hb' : (substGTySym θ τ₀).hasBorrows = false ∧ (substGTySym θ τ₁).hasBorrows = false := by
      simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows, Bool.or_eq_false_iff] using hb
    have h0 := collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false hval hnd_id himp_uniq htp hreg hc hr_disj
      τ₀ htv.1 hexp.1 hb'.1
    have h1 := collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false hval hnd_id himp_uniq htp hreg hc hr_disj
      τ₁ htv.2 hexp.2 hb'.2
    simp [GTy.collectOuterOfImplicit, h0, h1]
  | .ref _ _, _, _, hb | .refMut _ _, _, _, hb => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows] at hb
  | .unsafeCell τ, htv, hexp, hb => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn] at hexp
    have hb' : (substGTySym θ τ).hasBorrows = false := by
      simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, Ty.hasBorrows] using hb
    exact collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false hval hnd_id himp_uniq htp hreg hc hr_disj
      τ htv hexp hb'
  termination_by τ _ _ _ => sizeOf τ

private theorem collectOuterOfImplicit_eq_nil_of_hasBorrows
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion) :
    ∀ (τ : GTy), tvarIn tps τ = true → explicitRegsIn fnRegs τ = true →
      noMutAroundBorrows tps θ τ = true → τ.collectOuterOfImplicit r_tp tps = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _
  | .rawPtr _, _, _, _ | .adt _, _, _, _ | .tvar _, _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hexp, hnm | .sum τ₀ τ₁, htv, hexp, hnm => by
    simp only [tvarIn, Bool.and_eq_true] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutAroundBorrows, Bool.and_eq_true] at hnm
    have h0 := collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
      τ₀ htv.1 hexp.1 hnm.1
    have h1 := collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
      τ₁ htv.2 hexp.2 hnm.2
    simp [GTy.collectOuterOfImplicit, h0, h1]
  | .ref _ τ, htv, hexp, hnm => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutAroundBorrows] at hnm
    exact collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp.2 hnm
  | .unsafeCell τ, htv, hexp, hnm => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn] at hexp
    simp only [noMutAroundBorrows] at hnm
    exact collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp hnm
  | .refMut ρ τ_in, htv, hexp, hnm => by
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutAroundBorrows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
    have hb : (substGTySym θ τ_in).hasBorrows = false := by
      rcases hnm.2 with hnb | hb
      · exact hasBorrows_substGTySym_false hval hnm.1 hnb
      · exact hb
    have hrest := collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false
      hval hnd_id himp_uniq htp hreg hc hr_disj τ_in htv hexp.2 hb
    have hcr_f : τ_in.containsRegion tps r_tp = false := by
      have hcr := containsRegion_substGTySym_implicit hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st
        τ_in htv hexp.2
      have hcf : (substGTySym θ τ_in).containsRegion c = false := by
        cases h : (substGTySym θ τ_in).containsRegion c
        · rfl
        · have hm := (containsRegion_iff_mem_allRegions c _).mp h
          rw [allRegions_ty_eq_nil_of_hasBorrows_false hb] at hm; cases hm
      rw [← hcr, hcf]
    simp [GTy.collectOuterOfImplicit, hrest, hcr_f]
  termination_by τ _ _ _ => sizeOf τ

private theorem outerRegionsOfImplicit_eq_nil_of_hasBorrows
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    {tp : TyParamDecl} (htp : tp ∈ gfd.tyParams) {r_tp : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true) :
    gfd.outerRegionsOfImplicit r_tp = [] := by
  have hval_tp := hval tp htp
  obtain ⟨c, hc⟩ : ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
    rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
        hval_tp.2.2.1 with h0 | ⟨c, hc⟩
    · rw [h0.1] at hbor; cases hbor
    · exact ⟨c, hc.2⟩
  have hr_disj : r_tp ∉ gfd.regions := explicit_not_implicit hnone hnodupRegs htp hreg
  have hr_ne_st : r_tp ≠ LLBCSharp.staticRegion := fun he => by
    subst he; simp only [List.all_eq_true, bne_iff_ne] at hnoImpStatic; exact hnoImpStatic tp htp hreg
  have hp_nil : gfd.params.flatMap (fun (_, τ) => τ.collectOuterOfImplicit r_tp gfd.tyParams) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    exact collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg
      (by rw [hc]; exact List.mem_cons_self) hr_disj hr_ne_st p.2 (hparamTvars p hp) (hparamExp p hp) (hparamNoMut p hp)
  have hr_nil := collectOuterOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq htp hreg
    (by rw [hc]; exact List.mem_cons_self) hr_disj hr_ne_st gfd.retTy hretTvars hretExp hretNoMut
  simp [GFunDecl.outerRegionsOfImplicit, hp_nil, hr_nil]

def noRefMutProj (p : GAbsProj) : Prop :=
  match p with
  | .projLoans _ τ _ | .projBorrows _ τ _ => ∃ s, τ = .adt s
  | _ => True

private theorem noRefMutProj_projOutputGen {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      ∀ r p, p ∈ (A r).2 → noRefMutProj p
  | _, _, _, _, _, .symbolic _ _, _, _, h => by cases h
  | _, _, _, _, _, .pair h₀ h₁ _, r, p, h => by
    rcases List.mem_append.mp h with h0 | h1
    · exact noRefMutProj_projOutputGen h₀ r p h0
    · exact noRefMutProj_projOutputGen h₁ r p h1
  | _, _, _, _, _, .shared _ _ _, _, _, h => by cases h
  | _, _, _, _, _, .mutPlain _ _ _, _, _, h => by cases h
  | _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _, _, _, h => by cases h
  | _, _, _, _, _, .symProjTvar _ _ _ _, _, _, h => by cases h
  | _, _, _, _, _, .symProjAdt _ _ _, r, p, h => by
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; exact ⟨_, rfl⟩
    · cases h

private theorem noRefMutProj_projOutputGenList {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      ∀ r p, p ∈ (A r).2 → noRefMutProj p
  | _, _, _, _, _, .nil, _, _, h => by cases h
  | _, _, _, _, _, .cons hh ht _, r, p, h => by
    rcases List.mem_append.mp h with h0 | h1
    · exact noRefMutProj_projOutputGen hh r p h0
    · exact noRefMutProj_projOutputGenList ht r p h1

private theorem noRefMutProj_initExternGen {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      ∀ r p, p ∈ (A r).2 → noRefMutProj p
  | _, _, _, _, .symbolic _, _, _, h => by cases h
  | _, _, _, _, .pair h₀ h₁ _ _, r, p, h => by
    rcases List.mem_append.mp h with h0 | h1
    · exact noRefMutProj_initExternGen h₀ r p h0
    · exact noRefMutProj_initExternGen h₁ r p h1
  | _, _, _, _, .shared _ _, _, _, h => by cases h
  | _, _, _, _, .mutPlain _ _, _, _, h => by cases h
  | _, _, _, _, .mutNestedTvar _ _ _ _ _ _, _, _, h => by cases h
  | _, _, _, _, .symProjTvar _ _ _ _, _, _, h => by cases h
  | _, _, _, _, .symProjAdt _ _ _, r, p, h => by
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; exact ⟨_, rfl⟩
    · cases h

private theorem noRefMutProj_initExternGenList {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      ∀ r p, p ∈ (A r).2 → noRefMutProj p
  | _, _, _, _, .nil, _, _, h => by cases h
  | _, _, _, _, .cons hh ht _ _, r, p, h => by
    rcases List.mem_append.mp h with h0 | h1
    · exact noRefMutProj_initExternGen hh r p h0
    · exact noRefMutProj_initExternGenList ht r p h1

private theorem gabsProj_filterMap_subst_eq {tps : List TyParamDecl} {θ : TySubst}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (projs : List GAbsProj) (hno : ∀ p ∈ projs, noRefMutProj p) :
    (if expandRefMut then
        projs.filterMap fun p =>
          match p with
          | .projBorrows σ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then
                some (LLBCSharp.Val.borrowMut (loanOf σ) (.ignored τ_in))
              else none
            | _ => none
          | .projLoans σ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then
                some (LLBCSharp.Val.loanMut (loanOf σ) τ_in)
              else none
            | _ => none
          | _ => none
      else []) = [] ∧
    (if expandRefMut then
        projs.filterMap fun p =>
          match p with
          | .projBorrows _ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none
              else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | .projLoans _ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none
              else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | _ => substGAbsProj? tps θ p
      else projs.filterMap (substGAbsProj? tps θ)) = projs.filterMap (substGAbsProj? tps θ) := by
  constructor
  · cases expandRefMut
    · rfl
    · simp only [↓reduceIte, List.filterMap_eq_nil_iff]
      intro p hp
      have hn := hno p hp
      cases p with
      | projBorrows _ τ _ | projLoans _ τ _ =>
        rcases hn with ⟨s, rfl⟩
        simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy]
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
  · cases expandRefMut
    · rfl
    · simp only [↓reduceIte]
      induction projs with
      | nil => rfl
      | cons p rest ih =>
        have hp : noRefMutProj p := hno p List.mem_cons_self
        have ih' := ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
        rw [List.filterMap_cons, List.filterMap_cons]
        cases p with
        | projBorrows σ τ R =>
          rcases hp with ⟨s, rfl⟩
          have hhd : (match substGTySym θ (.adt s) with
              | .refMut _ τ_in =>
                if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none
                else substGAbsProj? tps θ (.projBorrows σ (.adt s) R)
              | _ => substGAbsProj? tps θ (.projBorrows σ (.adt s) R)) =
              substGAbsProj? tps θ (.projBorrows σ (.adt s) R) := by
            simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy]
          simp only [hhd]
          cases hopt : substGAbsProj? tps θ (.projBorrows σ (.adt s) R) <;> simp only [ih']
        | projLoans σ τ R =>
          rcases hp with ⟨s, rfl⟩
          have hhd : (match substGTySym θ (.adt s) with
              | .refMut _ τ_in =>
                if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none
                else substGAbsProj? tps θ (.projLoans σ (.adt s) R)
              | _ => substGAbsProj? tps θ (.projLoans σ (.adt s) R)) =
              substGAbsProj? tps θ (.projLoans σ (.adt s) R) := by
            simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy]
          simp only [hhd]
          cases hopt : substGAbsProj? tps θ (.projLoans σ (.adt s) R) <;> simp only [ih']
        | pendingProjLoans ℓ τ R =>
          cases hopt : substGAbsProj? tps θ (.pendingProjLoans ℓ τ R) <;> simp only [ih']
        | pendingProjBorrows ℓ τ R =>
          cases hopt : substGAbsProj? tps θ (.pendingProjBorrows ℓ τ R) <;> simp only [ih']

private theorem initExternGen_loans_in_vals {tps : List TyParamDecl} :
    ∀ {Ω : GState} {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true
  | _, _, _, _, _, .symbolic _, _, ⟨_, hr⟩ => by rcases hr with h | h | h | h <;> cases h
  | _, _, _, _, _, .pair h₀ h₁ _ _, ℓ, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h <;> rw [List.any_append, Bool.or_eq_true] at h
    · exact h.elim (fun h => ⟨r, by simp [List.any_append, h]⟩) (fun h => ⟨r, by simp [List.any_append, h]⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
  | _, _, _, _, _, .shared _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h; exact ⟨r, h⟩; cases h; cases h; cases h
  | _, _, _, _, _, .mutPlain _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h; exact ⟨r, h⟩; cases h; cases h; cases h
  | _, _, _, _, _, .mutNestedTvar (ρ := ρ') _ _ _ _ _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h
    · exact ⟨r, h⟩
    · cases h
    · dsimp only at h; split at h
      · simp only [List.any_cons, List.any_nil, Bool.or_false, GAbsProj.containsLoan, beq_iff_eq] at h
        exact ⟨ρ', by simp [GVal.containsLoan, h]⟩
      · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
  | _, _, _, _, _, .symProjTvar _ _ _ _, _, ⟨_, hr⟩ => by
    rcases hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
  | _, _, _, _, _, .symProjAdt _ _ _, _, ⟨_, hr⟩ => by
    rcases hr with h | h | h | h
    · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
    · cases h
    · cases h

private theorem initExternGenList_loans_in_vals {tps : List TyParamDecl} :
    ∀ {Ω : GState} {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true
  | _, _, _, _, _, .nil, _, ⟨_, hr⟩ => by rcases hr with h | h | h | h <;> cases h
  | _, _, _, _, _, .cons hh ht _ _, ℓ, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h <;> rw [List.any_append, Bool.or_eq_true] at h
    · exact h.elim (fun h => ⟨r, by simp [List.any_append, h]⟩) (fun h => ⟨r, by simp [List.any_append, h]⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals hh ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGenList_loans_in_vals ht ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals hh ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGenList_loans_in_vals ht ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := initExternGen_loans_in_vals hh ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := initExternGenList_loans_in_vals ht ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)

private theorem projOutputGen_loans_in_vals {tps : List TyParamDecl} :
    ∀ {Ω : GState} {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true
  | _, _, _, _, _, _, .symbolic _ _, _, ⟨_, hr⟩ => by rcases hr with h | h | h | h <;> cases h
  | _, _, _, _, _, _, .pair h₀ h₁ _, ℓ, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h <;> rw [List.any_append, Bool.or_eq_true] at h
    · exact h.elim (fun h => ⟨r, by simp [List.any_append, h]⟩) (fun h => ⟨r, by simp [List.any_append, h]⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₀ ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals h₁ ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
  | _, _, _, _, _, _, .shared _ _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h; exact ⟨r, h⟩; cases h; cases h; cases h
  | _, _, _, _, _, _, .mutPlain _ _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h; exact ⟨r, h⟩; cases h; cases h; cases h
  | _, _, _, _, _, _, .mutNestedTvar (ρ := ρ') _ _ _ _ _ _, _, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h
    · exact ⟨r, h⟩
    · cases h
    · dsimp only at h; split at h
      · simp only [List.any_cons, List.any_nil, Bool.or_false, GAbsProj.containsLoan, beq_iff_eq] at h
        exact ⟨ρ', by simp [GVal.containsLoan, h]⟩
      · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
  | _, _, _, _, _, _, .symProjTvar _ _ _ _, _, ⟨_, hr⟩ => by
    rcases hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
  | _, _, _, _, _, _, .symProjAdt _ _ _, _, ⟨_, hr⟩ => by
    rcases hr with h | h | h | h
    · cases h
    · dsimp only at h; split at h <;> simp [GAbsProj.containsLoan] at h
    · cases h
    · cases h

private theorem projOutputGenList_loans_in_vals {tps : List TyParamDecl} :
    ∀ {Ω : GState} {τs : List GTy} {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true
  | _, _, _, _, _, _, .nil, _, ⟨_, hr⟩ => by rcases hr with h | h | h | h <;> cases h
  | _, _, _, _, _, _, .cons hh ht _, ℓ, ⟨r, hr⟩ => by
    rcases hr with h | h | h | h <;> rw [List.any_append, Bool.or_eq_true] at h
    · exact h.elim (fun h => ⟨r, by simp [List.any_append, h]⟩) (fun h => ⟨r, by simp [List.any_append, h]⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals hh ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGenList_loans_in_vals ht ℓ ⟨r, .inr (.inl h)⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals hh ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGenList_loans_in_vals ht ℓ ⟨r, .inr (.inr (.inl h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
    · exact h.elim (fun h => by obtain ⟨r', hr'⟩ := projOutputGen_loans_in_vals hh ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)
        (fun h => by obtain ⟨r', hr'⟩ := projOutputGenList_loans_in_vals ht ℓ ⟨r, .inr (.inr (.inr h))⟩; exact ⟨r', by simp [List.any_append, hr']⟩)

private theorem initExternGen_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {τ : GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      explicitRegsIn fnRegs τ = true →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        τ.collectOuterOfImplicit r tps ≠ []) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r)
  | _, _, _, _, _, .symbolic _, _ =>
    ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | _, _, _, _, _, .pair (τ₀ := τ₀) (τ₁ := τ₁) (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁)
      (M₀ := M₀) (M₁ := M₁) h₀ h₁ _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have ih0 := initExternGen_support hnd_id h₀ hexp.1
    have ih1 := initExternGen_support hnd_id h₁ hexp.2
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with h | h
      · cases h0 : (A₀ r).1 <;> cases h1 : (A₁ r).1
        · simp [h0, h1] at h
        · exact ih1.1 r (.inl (by simp [h1]))
        · exact ih0.1 r (.inl (by simp [h0]))
        · exact ih0.1 r (.inl (by simp [h0]))
      · cases h0 : (A₀ r).2 <;> cases h1 : (A₁ r).2
        · simp [h0, h1] at h
        · exact ih1.1 r (.inr (by simp [h1]))
        · exact ih0.1 r (.inr (by simp [h0]))
        · exact ih0.1 r (.inr (by simp [h0]))
    · cases h0 : P₀ r
      · simp only [h0, List.nil_append] at hr
        obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ih1.2.1 r hr
        exact ⟨tp, htp, hnb, hreg, fun he => hcol (by
          simp only [GTy.collectOuterOfImplicit, eraseDups_eq_nil_iff, List.append_eq_nil_iff] at he
          exact he.2)⟩
      · obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ih0.2.1 r (by simp [h0])
        exact ⟨tp, htp, hnb, hreg, fun he => hcol (by
          simp only [GTy.collectOuterOfImplicit, eraseDups_eq_nil_iff, List.append_eq_nil_iff] at he
          exact he.1)⟩
    · cases h0 : M₀ r
      · simp only [h0, List.nil_append] at hr; exact ih1.2.2 r hr
      · exact ih0.2.2 r (by simp [h0])
  | _, _, _, _, _, .shared (ρ := ρ) _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases hrr : r == ρ
    · rw [beq_iff_eq.mp hrr]; exact hexp.1
    · simp [hrr] at hr
  | _, _, _, _, _, .mutPlain (ρ := ρ) _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases hrr : r == ρ
    · rw [beq_iff_eq.mp hrr]; exact hexp.1
    · simp [hrr] at hr
  | _, _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) htp hnb hreg hnoSelf _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · by_cases hrr : r == ρ
      · rw [beq_iff_eq.mp hrr]; exact hexp.1
      · simp [hrr] at hr
    · by_cases hrr : r == r_tp
      · have heq := beq_iff_eq.mp hrr; subst heq
        refine ⟨tp, htp, hnb, hreg, ?_⟩
        have hcr : (GTy.tvar tp.id).containsRegion tps r = true := by
          simp [GTy.containsRegion, find?_eq_some_of_nodup_id hnd_id htp, hreg]
        have hne_b : (ρ != r) = true := bne_iff_ne.mpr hnoSelf.symm
        simp [GTy.collectOuterOfImplicit, hne_b, hcr, eraseDups_eq_nil_iff]
      · simp [hrr] at hr
    · by_cases hrr : r == r_tp
      · have heq := beq_iff_eq.mp hrr; subst heq; exact ⟨tp, htp, hnb, hreg⟩
      · simp [hrr] at hr
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) htp hnb hreg _, _ => by
    refine ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun r hr => ?_⟩
    by_cases hrr : r == r_tp
    · have heq := beq_iff_eq.mp hrr; subst heq; exact ⟨tp, htp, hnb, hreg⟩
    · simp [hrr] at hr
  | _, _, _, _, _, .symProjAdt (s := s) _ _ _, hexp => by
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    rcases hr with h | h
    · cases h rfl
    · by_cases hc : s.regionArgs.contains r
      · exact .inr (explicitRegsInAdt_regionArgs hexp r (List.contains_iff_mem.mp hc))
      · have hm : r ∉ s.regionArgs := fun hmem => hc (List.contains_iff_mem.mpr hmem)
        simp [hm] at h

private theorem initExternGenList_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {τs : List GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      (∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r)
  | _, _, _, _, _, .nil, _ =>
    ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | _, _, _, _, _, .cons (τ := τ) (τs := τs) (A_h := A_h) (A_t := A_t)
      (P_h := P_h) (P_t := P_t) (M_h := M_h) (M_t := M_t) hh ht _ _, hexp => by
    have ihh := initExternGen_support hnd_id hh (hexp τ List.mem_cons_self)
    have iht := initExternGenList_support hnd_id ht (fun t ht => hexp t (List.mem_cons_of_mem _ ht))
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with h | h
      · cases h0 : (A_h r).1 <;> cases h1 : (A_t r).1
        · simp [h0, h1] at h
        · exact iht.1 r (.inl (by simp [h1]))
        · exact ihh.1 r (.inl (by simp [h0]))
        · exact ihh.1 r (.inl (by simp [h0]))
      · cases h0 : (A_h r).2 <;> cases h1 : (A_t r).2
        · simp [h0, h1] at h
        · exact iht.1 r (.inr (by simp [h1]))
        · exact ihh.1 r (.inr (by simp [h0]))
        · exact ihh.1 r (.inr (by simp [h0]))
    · cases h0 : P_h r
      · simp only [h0, List.nil_append] at hr
        obtain ⟨tp, htp, hnb, hreg, τ', hτ', hcol⟩ := iht.2.1 r hr
        exact ⟨tp, htp, hnb, hreg, τ', List.mem_cons_of_mem _ hτ', hcol⟩
      · obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ihh.2.1 r (by simp [h0])
        exact ⟨tp, htp, hnb, hreg, τ, List.mem_cons_self, hcol⟩
    · cases h0 : M_h r
      · simp only [h0, List.nil_append] at hr; exact iht.2.2 r hr
      · exact ihh.2.2 r (by simp [h0])

private theorem projOutputGen_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      explicitRegsIn fnRegs τ = true →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        τ.collectOuterOfImplicit r tps ≠ []) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r)
  | _, _, _, _, _, _, .symbolic _ _, _ =>
    ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | _, _, _, _, _, _, .pair (τ₀ := τ₀) (τ₁ := τ₁) (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁)
      (M₀ := M₀) (M₁ := M₁) h₀ h₁ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have ih0 := projOutputGen_support hnd_id h₀ hexp.1
    have ih1 := projOutputGen_support hnd_id h₁ hexp.2
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with h | h
      · cases h0 : (A₀ r).1 <;> cases h1 : (A₁ r).1
        · simp [h0, h1] at h
        · exact ih1.1 r (.inl (by simp [h1]))
        · exact ih0.1 r (.inl (by simp [h0]))
        · exact ih0.1 r (.inl (by simp [h0]))
      · cases h0 : (A₀ r).2 <;> cases h1 : (A₁ r).2
        · simp [h0, h1] at h
        · exact ih1.1 r (.inr (by simp [h1]))
        · exact ih0.1 r (.inr (by simp [h0]))
        · exact ih0.1 r (.inr (by simp [h0]))
    · cases h0 : P₀ r
      · simp only [h0, List.nil_append] at hr
        obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ih1.2.1 r hr
        exact ⟨tp, htp, hnb, hreg, fun he => hcol (by
          simp only [GTy.collectOuterOfImplicit, eraseDups_eq_nil_iff, List.append_eq_nil_iff] at he
          exact he.2)⟩
      · obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ih0.2.1 r (by simp [h0])
        exact ⟨tp, htp, hnb, hreg, fun he => hcol (by
          simp only [GTy.collectOuterOfImplicit, eraseDups_eq_nil_iff, List.append_eq_nil_iff] at he
          exact he.1)⟩
    · cases h0 : M₀ r
      · simp only [h0, List.nil_append] at hr; exact ih1.2.2 r hr
      · exact ih0.2.2 r (by simp [h0])
  | _, _, _, _, _, _, .shared (ρ := ρ) _ _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases hrr : r == ρ
    · rw [beq_iff_eq.mp hrr]; exact hexp.1
    · simp [hrr] at hr
  | _, _, _, _, _, _, .mutPlain (ρ := ρ) _ _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases hrr : r == ρ
    · rw [beq_iff_eq.mp hrr]; exact hexp.1
    · simp [hrr] at hr
  | _, _, _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) htp hnb hreg hnoSelf _ _, hexp => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · by_cases hrr : r == ρ
      · rw [beq_iff_eq.mp hrr]; exact hexp.1
      · simp [hrr] at hr
    · by_cases hrr : r == r_tp
      · have heq := beq_iff_eq.mp hrr; subst heq
        refine ⟨tp, htp, hnb, hreg, ?_⟩
        have hcr : (GTy.tvar tp.id).containsRegion tps r = true := by
          simp [GTy.containsRegion, find?_eq_some_of_nodup_id hnd_id htp, hreg]
        have hne_b : (ρ != r) = true := bne_iff_ne.mpr hnoSelf.symm
        simp [GTy.collectOuterOfImplicit, hne_b, hcr, eraseDups_eq_nil_iff]
      · simp [hrr] at hr
    · by_cases hrr : r == r_tp
      · have heq := beq_iff_eq.mp hrr; subst heq; exact ⟨tp, htp, hnb, hreg⟩
      · simp [hrr] at hr
  | _, _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) htp hnb hreg _, _ => by
    refine ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun r hr => ?_⟩
    by_cases hrr : r == r_tp
    · have heq := beq_iff_eq.mp hrr; subst heq; exact ⟨tp, htp, hnb, hreg⟩
    · simp [hrr] at hr
  | _, _, _, _, _, _, .symProjAdt (s := s) _ _ _, hexp => by
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    rcases hr with h | h
    · cases h rfl
    · by_cases hc : s.regionArgs.contains r
      · exact .inr (explicitRegsInAdt_regionArgs hexp r (List.contains_iff_mem.mp hc))
      · have hm : r ∉ s.regionArgs := fun hmem => hc (List.contains_iff_mem.mpr hmem)
        simp [hm] at h

private theorem projOutputGenList_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {τs : List GTy} {vs : List GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      (∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r)
  | _, _, _, _, _, _, .nil, _ =>
    ⟨fun _ h => by simp at h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | _, _, _, _, _, _, .cons (τ := τ) (τs := τs) (A_h := A_h) (A_t := A_t)
      (P_h := P_h) (P_t := P_t) (M_h := M_h) (M_t := M_t) hh ht _, hexp => by
    have ihh := projOutputGen_support hnd_id hh (hexp τ List.mem_cons_self)
    have iht := projOutputGenList_support hnd_id ht (fun t ht => hexp t (List.mem_cons_of_mem _ ht))
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with h | h
      · cases h0 : (A_h r).1 <;> cases h1 : (A_t r).1
        · simp [h0, h1] at h
        · exact iht.1 r (.inl (by simp [h1]))
        · exact ihh.1 r (.inl (by simp [h0]))
        · exact ihh.1 r (.inl (by simp [h0]))
      · cases h0 : (A_h r).2 <;> cases h1 : (A_t r).2
        · simp [h0, h1] at h
        · exact iht.1 r (.inr (by simp [h1]))
        · exact ihh.1 r (.inr (by simp [h0]))
        · exact ihh.1 r (.inr (by simp [h0]))
    · cases h0 : P_h r
      · simp only [h0, List.nil_append] at hr
        obtain ⟨tp, htp, hnb, hreg, τ', hτ', hcol⟩ := iht.2.1 r hr
        exact ⟨tp, htp, hnb, hreg, τ', List.mem_cons_of_mem _ hτ', hcol⟩
      · obtain ⟨tp, htp, hnb, hreg, hcol⟩ := ihh.2.1 r (by simp [h0])
        exact ⟨tp, htp, hnb, hreg, τ, List.mem_cons_self, hcol⟩
    · cases h0 : M_h r
      · simp only [h0, List.nil_append] at hr; exact iht.2.2 r hr
      · exact ihh.2.2 r (by simp [h0])

private theorem mem_assocSet_preserved {k v id' v'} {env : List (LLBCSharp.Ident × GVal)}
    (hne : k ≠ id') (hmem : (k, v) ∈ env) : (k, v) ∈ assocSet id' v' env := by
  induction env with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [assocSet]
    by_cases ha : (a == id') = true
    · have ha_eq := beq_iff_eq.mp ha; subst ha_eq
      rcases List.mem_cons.mp hmem with he | hrest
      · exfalso; cases he; exact hne rfl
      · simp [List.mem_cons_of_mem _ hrest]
    · have ha_f : (a == id') = false := Bool.eq_false_iff.mpr ha
      simp only [ha_f, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with he | hrest
      · cases he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

private theorem mem_bindBotVars_preserved {k v} {vars : List (LLBC.Var × GTy)} {Ω : GState}
    (hmem : (LLBCSharp.Ident.var k, v) ∈ Ω.env) (hnot : k ∉ vars.map Prod.fst) :
    (LLBCSharp.Ident.var k, v) ∈ (Ω.bindBotVars vars).env := by
  induction vars generalizing Ω with
  | nil => exact hmem
  | cons p rest ih =>
    rcases p with ⟨x, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    refine ih (mem_assocSet_preserved (fun h => by cases h; exact hnot.1 rfl) hmem) hnot.2

private theorem mem_setIdent_self (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    (id, v) ∈ (Ω.setIdent id v).env := by
  dsimp only [GState.setIdent]
  induction Ω.env with
  | nil => simp [assocSet]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : (a == id) = true
    · simp [assocSet, ha]
    · simp [assocSet, ha, ih]

private theorem mem_bindVars_of_nodup {xs : List LLBC.Var} {vs : List GVal} {Ω : GState}
    (hlen : xs.length = vs.length) (hnd : xs.Nodup) :
    ∀ v ∈ vs, ∃ x ∈ xs, (.var x, v) ∈ (Ω.bindVars (xs.zip vs)).env := by
  induction xs generalizing vs Ω with
  | nil => intro v hv; cases vs <;> simp at hlen hv
  | cons x rest ih =>
    cases vs with
    | nil => cases hlen
    | cons v₀ restv =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hrv
      · refine ⟨x, List.mem_cons_self, ?_⟩
        have hstep : ∀ (pairs : List (LLBC.Var × GVal)) (Ω' : GState),
            (∀ p ∈ pairs, p.1 ≠ x) → (.var x, v) ∈ Ω'.env →
            (.var x, v) ∈ (Ω'.bindVars pairs).env := by
          intro pairs Ω' hne_p hm
          induction pairs generalizing Ω' with
          | nil => exact hm
          | cons p ps ih_p =>
            refine ih_p _ (fun q hq => hne_p q (List.mem_cons_of_mem _ hq))
              (mem_assocSet_preserved (fun he => by cases he; exact hne_p p List.mem_cons_self rfl) hm)
        exact hstep (rest.zip restv) _ (fun p hp he => by
          have hm1 := List.of_mem_zip hp
          rw [he] at hm1; exact hnd.1 hm1.1) (mem_setIdent_self Ω (.var x) v)
      · obtain ⟨y, hy, hmem⟩ := ih hlen hnd.2 (Ω := Ω.setIdent (.var x) v₀) v hrv
        exact ⟨y, List.mem_cons_of_mem _ hy, hmem⟩

private theorem mem_explicitAbs_buildGenAbsList {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {pipeVals : LLBC.RegionVar → List GVal}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (hlenAbs : absIds.length = gfd.regions.length)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      A.regions = [ρ] ∧ A.vals = (A_main ρ).1 ∧ A.projs = (A_main ρ).2 := by
  have hz : ∃ id, (id, ρ) ∈ absIds.zip gfd.regions := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    exact ⟨absIds[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by simp [hlenAbs, hi], by simp⟩⟩
  rcases hz with ⟨id, hzip⟩
  refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨(id, ρ), hzip, rfl⟩), rfl, rfl, rfl⟩

private theorem find?_impPair_eq_of_nodup {α : Type _} {xs : List α} {rs : List LLBC.RegionVar}
    (hlen : xs.length = rs.length) (hnd : rs.Nodup) :
    ∀ {x : α} {r : LLBC.RegionVar}, (x, r) ∈ xs.zip rs →
      ((xs.zip rs).find? (fun p => p.2 == r)).map Prod.fst = some x := by
  induction xs generalizing rs with
  | nil => intro x r h; cases rs <;> cases h
  | cons a rest ih =>
    cases rs with
    | nil => cases hlen
    | cons r₀ restr =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      intro x r h
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with he | hrest
      · cases he; simp
      · have hne : (r₀ == r) = false := beq_false_of_ne (fun he => by
          subst he; exact hnd.1 (List.of_mem_zip hrest).2)
        simpa [hne] using ih hlen hnd.2 hrest

def noMutStaticBorrows (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noMutStaticBorrows tps τ₀ && noMutStaticBorrows tps τ₁
  | .ref _ τ | .unsafeCell τ => noMutStaticBorrows tps τ
  | .refMut ρ τ_in => (ρ != LLBCSharp.staticRegion || !τ_in.hasBorrowsOf tps) && noMutStaticBorrows tps τ_in

private theorem noMutStaticBorrows_of_hasBorrowsOf_false {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → noMutStaticBorrows tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .tvar _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [noMutStaticBorrows, noMutStaticBorrows_of_hasBorrowsOf_false h.1,
      noMutStaticBorrows_of_hasBorrowsOf_false h.2]
  | .unsafeCell τ, h => noMutStaticBorrows_of_hasBorrowsOf_false (τ := τ) h
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h

theorem SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.staticShapeOkOf tps = true → noMutStaticBorrows tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .tvar _, _ | .adt _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at h
    simp [noMutStaticBorrows, SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.1,
      SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.2]
  | .sum _ _, h => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at h
    simp [noMutStaticBorrows, SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.1.2,
      SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.2]
  | .unsafeCell τ, h => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at h
    exact SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf (τ := τ) h.2
  | .ref ρ τ, h => by
    dsimp only [GTy.staticShapeOkOf, noMutStaticBorrows] at h ⊢
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact noMutStaticBorrows_of_hasBorrowsOf_false h.1
    · simp only [Bool.and_eq_true] at h
      exact SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.2
  | .refMut ρ τ, h => by
    dsimp only [GTy.staticShapeOkOf, noMutStaticBorrows] at h ⊢
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [h.1, noMutStaticBorrows_of_hasBorrowsOf_false h.1]
    · rename_i hne
      have hnef : (ρ == LLBCSharp.staticRegion) = false := Bool.eq_false_iff.mpr hne
      simp only [Bool.and_eq_true] at h
      simp [bne, hnef, SubstInitFinal.noMutStaticBorrows_of_staticShapeOkOf h.2]

private theorem gty_containsRegion_false_of_hasBorrowsOf_false_imp (tps : List TyParamDecl) (r_tp : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → (∃ tp ∈ tps, tp.implicitRegion = some r_tp) →
      τ.containsRegion tps r_tp = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair a b, h, hex | .sum a b, h, hex => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, gty_containsRegion_false_of_hasBorrowsOf_false_imp tps r_tp hnone a h.1 hex,
      gty_containsRegion_false_of_hasBorrowsOf_false_imp tps r_tp hnone b h.2 hex]
  | .ref _ _, h, _ | .refMut _ _, h, _ => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell a, h, hex => gty_containsRegion_false_of_hasBorrowsOf_false_imp tps r_tp hnone a h hex
  | .adt s, h, ⟨tp, htp, hreg⟩ => by
    cases s with | mk _ args _ _ _ _ _ _ rs _ =>
      simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
      have hrs : rs = [] := by
        cases rs with
        | nil => rfl
        | cons _ _ => simp [List.isEmpty] at h
      let rec goList : ∀ (xs : GTyList), xs.hasBorrowsOf tps = false → xs.containsRegion tps r_tp = false
        | .nil, _ => rfl
        | .cons t ts, hl => by
          simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at hl
          simp [GTyList.containsRegion,
            gty_containsRegion_false_of_hasBorrowsOf_false_imp tps r_tp hnone t hl.1 ⟨tp, htp, hreg⟩, goList ts hl.2]
      simp [GTy.containsRegion, GAdtSpec.containsRegion, hrs, goList args h.2]
  | .tvar α, h, _ => by
    dsimp only [GTy.hasBorrowsOf, GTy.containsRegion] at h ⊢
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp' =>
      rw [hf] at h; simp only [Bool.not_eq_false'] at h
      simp [hnone tp' (find?_sat hf).1 h]

private theorem collectOuterOfImplicit_subset_fnRegs {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (r_tp : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hex_imp : ∃ tp ∈ tps, tp.implicitRegion = some r_tp) :
    ∀ {τ : GTy}, explicitRegsIn fnRegs τ = true → noMutStaticBorrows tps τ = true →
      ∀ ρ ∈ τ.collectOuterOfImplicit r_tp tps, ρ ∈ fnRegs
  | .bool, _, _, _, h | .int, _, _, _, h | .unit, _, _, _, h
  | .rawPtr _, _, _, _, h | .adt _, _, _, _, h | .tvar _, _, _, _, h => by cases h
  | .pair _ _, hexp, hnst, ρ, h | .sum _ _, hexp, hnst, ρ, h => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [noMutStaticBorrows, Bool.and_eq_true] at hnst
    simp only [GTy.collectOuterOfImplicit, List.mem_eraseDups, List.mem_append] at h
    rcases h with h0 | h1
    · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp hexp.1 hnst.1 ρ h0
    · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp hexp.2 hnst.2 ρ h1
  | .ref _ τ₀, hexp, hnst, ρ, h => by
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp (τ := τ₀) hexp.2 hnst ρ h
  | .unsafeCell τ₀, hexp, hnst, ρ, h => by
    exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp (τ := τ₀) hexp hnst ρ h
  | .refMut ρ' τ_in, hexp, hnst, ρ, h => by
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    simp only [noMutStaticBorrows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at hnst
    dsimp only [GTy.collectOuterOfImplicit] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_eraseDups, List.mem_cons] at h
      rcases h with rfl | hrest
      · rcases hexp.1 with rfl | hmem
        · rcases hnst.1 with hne | hnb
          · exact False.elim (hne rfl)
          · rw [gty_containsRegion_false_of_hasBorrowsOf_false_imp tps r_tp hnone τ_in hnb hex_imp] at hcond
            cases hcond.2
        · exact hmem
      · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp (τ := τ_in) hexp.2 hnst.2 ρ hrest
    · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp (τ := τ_in) hexp.2 hnst.2 ρ h

private theorem outerRegionsOfImplicit_subset_regions (gfd : GFunDecl) (r_tp : LLBC.RegionVar)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hex_imp : ∃ tp ∈ gfd.tyParams, tp.implicitRegion = some r_tp)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNst : ∀ p ∈ gfd.params, noMutStaticBorrows gfd.tyParams p.2 = true)
    (hretNst : noMutStaticBorrows gfd.tyParams gfd.retTy = true) :
    ∀ ρ ∈ gfd.outerRegionsOfImplicit r_tp, ρ ∈ gfd.regions := by
  intro ρ hρ
  simp only [GFunDecl.outerRegionsOfImplicit, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hρ
  rcases hρ with ⟨p, hp, hcol⟩ | hret
  · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp (hparamExp p hp) (hparamNst p hp) ρ hcol
  · exact collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp hretExp hretNst ρ hret

private theorem mem_implicitAbs_buildGenAbsList {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {pipeVals : LLBC.RegionVar → List GVal}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hndRegs : gfd.regions.Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNst : ∀ p ∈ gfd.params, noMutStaticBorrows gfd.tyParams p.2 = true)
    (hretNst : noMutStaticBorrows gfd.tyParams gfd.retTy = true)
    {r_tp : LLBC.RegionVar} (hr : r_tp ∈ gfd.implicitRegions.map Prod.snd) :
    (∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      ∀ p ∈ M_imp r_tp, p ∈ A.projs) ∧
    (gfd.outerRegionsOfImplicit r_tp ≠ [] →
      ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
        ∀ p ∈ P_pipe r_tp, p ∈ A.projs) := by
  have hex_imp : ∃ tp ∈ gfd.tyParams, tp.implicitRegion = some r_tp := by
    obtain ⟨⟨tp, _⟩, hm, rfl⟩ := List.mem_map.mp hr
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hm
    rcases hm with ⟨tp', htp', hopt⟩
    cases hnb : tp'.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
      rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨_, htp', hr'⟩
    · simp [hnb] at hopt
  dsimp only [buildGenAbsList]
  constructor
  · cases hif : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
        ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty
    · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp, hr, by
        simp only [hif, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩), fun p hp => by simp [hp]⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp, hr, by
        simp only [hif, ↓reduceIte]
        exact List.mem_singleton.mpr rfl⟩), fun p hp => by simp [hp]⟩
  · intro hne
    have hnot : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
        ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = false := by
      cases h : gfd.outerRegionsOfImplicit r_tp with
      | nil => exact absurd h hne
      | cons ρ rest =>
        have hρ_reg : ρ ∈ gfd.regions :=
          outerRegionsOfImplicit_subset_regions gfd r_tp hnone hex_imp hparamExp hretExp hparamNst hretNst
            ρ (by rw [h]; exact List.mem_cons_self)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ_reg
        have hzip : (absIds[i]'(by omega), gfd.regions[i]) ∈ absIds.zip gfd.regions :=
          List.mem_iff_getElem.mpr ⟨i, by simp [hlenAbs, hi], by simp⟩
        have hfind := find?_impPair_eq_of_nodup hlenAbs hndRegs hzip
        simp [hfind]
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp, hr, by
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self⟩), fun p hp => by simp [hp]⟩

/-- Extract `mainImpIds` from an `InitSymGen` derivation. -/
def SubstInitFinal.initMainImpIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mids) .. => mids

/-- Extract `mainImpIds` from a `FinalSymGen` derivation. -/
def SubstInitFinal.finalMainImpIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mids) .. => mids

/-- Filter `mainImpIds` to the borrow-bearing instantiated implicit parameters. -/
def SubstInitFinal.keptImpMainIds (gfd : GFunDecl) (θ : TySubst)
    (mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  ((mainImpIds.zip gfd.implicitRegions).filter (fun (_, (tp, _)) =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst

/-- Concrete flat-mode `absIds'` matching `instRegions gfd.tyParams gfd.regions θ`. -/
def SubstInitFinal.flatAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds ++ SubstInitFinal.keptImpMainIds gfd θ mainImpIds

private theorem nodup_map_fst_zip_filter {α β : Type _} (p : α × β → Bool) :
    ∀ {xs : List α} {ys : List β}, xs.Nodup → (((xs.zip ys).filter p).map Prod.fst).Nodup
  | [], _, _ => .nil
  | _ :: _, [], _ => by simp
  | a :: xs, b :: ys, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_map_fst_zip_filter p (ys := ys) hnd.2
    simp only [List.zip_cons_cons, List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact hnd.1 (List.of_mem_zip (List.mem_filter.mp hq).1).1
    · exact ih

private theorem nodup_flatAbsIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).Nodup := by
  have h1 : absIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodupAll).1).1
  have h2 : mainImpIds.Nodup := (List.nodup_append.mp hnodupAll).2.1
  have hsub : SubstInitFinal.keptImpMainIds gfd θ mainImpIds ⊆ mainImpIds := by
    intro x hx
    simp only [SubstInitFinal.keptImpMainIds, List.mem_map, List.mem_filter] at hx
    rcases hx with ⟨⟨a, b⟩, ⟨hz, _⟩, rfl⟩
    exact (List.of_mem_zip hz).1
  have hdisj : ∀ a ∈ absIds, a ∉ SubstInitFinal.keptImpMainIds gfd θ mainImpIds := fun a ha hk =>
    (List.nodup_append.mp hnodupAll).2.2 a (List.mem_append_left _ ha) a (hsub hk) rfl
  exact List.nodup_append.mpr ⟨h1, nodup_map_fst_zip_filter _ h2, fun a ha b hb heq => by
    subst heq; exact hdisj a ha hb⟩

private theorem length_keptImpMainIds_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_sub : ∀ tp r, (tp, r) ∈ (tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))) → tp ∈ tps) :
    ∀ {mainImpIds : List LLBCSharp.AbsId} {imps : List (TyParamDecl × LLBC.RegionVar)},
      mainImpIds.length = imps.length →
      (∀ p ∈ imps, p.1 ∈ tps) →
      (((mainImpIds.zip imps).filter (fun (_, (tp, _)) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst).length =
      (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).length
  | [], [], _, _ => rfl
  | id :: mids, (tp, r_tp) :: rest, hlen, hsub => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := length_keptImpMainIds_eq hval himp_sub hlen (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
    have hval_tp := hval tp (hsub (tp, r_tp) List.mem_cons_self)
    cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · have hnil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
        allRegions_ty_eq_nil_of_hasBorrows_false hb
      simp [List.zip_cons_cons, hb, hnil, ih]
    · obtain ⟨c, hc⟩ : ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
        rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
            hval_tp.2.2.1 with h0 | ⟨c, hc⟩
        · rw [h0.1] at hb; cases hb
        · exact ⟨c, hc.2⟩
      simp [List.zip_cons_cons, hb, hc, ih]

private theorem implicitAbs_keptIds_and_subst {gfd : GFunDecl} {θ : TySubst}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hndRegs : gfd.regions.Nodup)
    (hnodupImps : (gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (hnoOuterLinks : ∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = [] → impLinks p.2 = []) :
    ∀ (mids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      mids.length = imps.length →
      (imps.map Prod.snd).Nodup →
      (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
      (∀ p ∈ imps, (mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun q => q.2 == p.2) =
        (mids.zip (imps.map Prod.snd)).find? (fun q => q.2 == p.2)) →
      let mainPairs := absIds.zip gfd.regions
      let pipePairs := pipeIds.zip (gfd.implicitRegions.map Prod.snd)
      let impMainPairs := mainImpIds.zip (gfd.implicitRegions.map Prod.snd)
      let implicitAbsSub := (imps.map Prod.snd).flatMap fun r_tp =>
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
          (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
        let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [ { absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } ]
        else
          let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [ { absId := id_pipe, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
              projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
              waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
            { absId := id_main, regions := [r_tp],
              vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
              projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
              waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false } ]
      (implicitAbsSub.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId =
        ((mids.zip imps).filter (fun (_, (tp, _)) =>
          (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst ∧
      ∀ (keptIds : List LLBCSharp.AbsId) (A_main : LLBC.RegionVar → List GVal × List GAbsProj),
        implicitAbsSub.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
          (((mids.zip imps).filter (fun (_, (tp, _)) =>
              (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst |>.zip
            (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions))).map
            (fun (id, ρ) =>
              { absId := id, regions := [ρ],
                vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).1,
                projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).2,
                noPureShr := false })
  | [], [], _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | id_m :: mids, (tp, r_tp) :: imps, hlen, hnd_i, hsub, hfind_eq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.map_cons, List.nodup_cons] at hnd_i
    have himp_mem : (tp, r_tp) ∈ gfd.implicitRegions := hsub (tp, r_tp) List.mem_cons_self
    have htp_in : tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
      simp only [GFunDecl.implicitRegions, List.mem_filterMap] at himp_mem
      rcases himp_mem with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨htp', hnb, hr'⟩
      · simp [hnb] at hopt
    have himp_uniq : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
        tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id :=
      imp_uniq_of_nodup_regs hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
    have hmap : mapRegion gfd.tyParams θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
      mapRegion_implicit θ hnd_id himp_uniq htp_in.1 htp_in.2.2
    have hfind_rest : ∀ p ∈ imps, (mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun q => q.2 == p.2) =
        (mids.zip (imps.map Prod.snd)).find? (fun q => q.2 == p.2) := by
      intro p hp
      have h0 := hfind_eq p (List.mem_cons_of_mem _ hp)
      have hne : (r_tp == p.2) = false := beq_false_of_ne (fun h =>
        hnd_i.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      simpa [List.map_cons, List.zip_cons_cons, List.find?_cons, hne] using h0
    have ih := implicitAbs_keptIds_and_subst (absIds := absIds) (pipeIds := pipeIds)
      expandRefMut loanOf hndRegs hnodupImps hval hnd_id hnone
      hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut P_pipe M_imp impLinks
      hnoOuterLinks mids imps hlen hnd_i.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hfind_rest
    have hval_tp := hval tp htp_in.1
    have hid_eq : (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map
        Prod.fst).getD 0 = id_m := by
      rw [hfind_eq (tp, r_tp) List.mem_cons_self]
      simp [List.map_cons, List.zip_cons_cons]
    cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · have hnil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
        allRegions_ty_eq_nil_of_hasBorrows_false hb
      have her_m : ∀ (a : LLBCSharp.AbsId) (vs : List GVal) (ps : List GAbsProj) (ws es : List LLBCSharp.AbsId) (ip : Bool),
          ({ absId := a, regions := [r_tp], vals := vs, projs := ps, waitsOn := ws,
             edgeOutIds := es, isImplicit := true, isPipe := ip : GRegionAbs }.isErased gfd.tyParams θ) = true := by
        intro a vs ps ws es ip
        simp [GRegionAbs.isErased, hmap, hnil]
      constructor
      · simp only [List.map_cons, List.flatMap_cons, List.zip_cons_cons, List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [her_m, ih.1]
      · intro keptIds A_main
        have ih2 := ih.2 keptIds A_main
        simp only [List.map_cons, List.flatMap_cons, List.zip_cons_cons, List.filter_cons, hb,
          hnil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        split
        · simp [substGRegionAbsWith?, her_m, ih2]
        · simp [substGRegionAbsWith?, her_m, ih2]
    · obtain ⟨c, hc⟩ : ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
        rcases allRegions_len_le_one_cases hval_tp.2.2.2.2.1 hval_tp.2.1
            hval_tp.2.2.1 with h0 | ⟨c, hc⟩
        · rw [h0.1] at hb; cases hb
        · exact ⟨c, hc.2⟩
      have houters_nil : gfd.outerRegionsOfImplicit r_tp = [] :=
        outerRegionsOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq hnone hnodupRegs hnoImpStatic
          hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut htp_in.1 htp_in.2.2 hb
      have hlinks_nil : impLinks r_tp = [] := hnoOuterLinks (tp, r_tp) himp_mem houters_nil
      have her_f : ∀ (a : LLBCSharp.AbsId) (vs : List GVal) (ps : List GAbsProj) (ws es : List LLBCSharp.AbsId) (ip : Bool),
          ({ absId := a, regions := [r_tp], vals := vs, projs := ps, waitsOn := ws,
             edgeOutIds := es, isImplicit := true, isPipe := ip : GRegionAbs }.isErased gfd.tyParams θ) = false := by
        intro a vs ps ws es ip
        simp [GRegionAbs.isErased, hmap, hc]
      constructor
      · rw [List.map_cons, List.flatMap_cons]
        dsimp only
        rw [houters_nil, List.filterMap_nil, List.isEmpty_nil]
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [List.filter_cons, her_f, Bool.not_false]
        simp only [↓reduceIte, List.map_cons]
        rw [List.zip_cons_cons, List.filter_cons]
        simp only [hb, ↓reduceIte, List.map_cons, hid_eq]
        exact congrArg (id_m :: ·) ih.1
      · intro keptIds A_main
        have ih2 := ih.2 keptIds A_main
        rw [List.map_cons, List.flatMap_cons]
        dsimp only
        rw [houters_nil, List.filterMap_nil, List.isEmpty_nil]
        simp only [↓reduceIte, hlinks_nil, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, List.filterMap_cons, hid_eq]
        have hfind_c : gfd.tyParams.find? (fun tp' =>
            !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) = some tp :=
          find?_allRegions_eq hval hnd_id htp_in.1 htp_in.2.1 hc
        have hhead : substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds
            { absId := id_m,
              regions := [r_tp], vals := [], projs := M_imp r_tp,
              waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } =
            some
              ({ absId := id_m,
                 regions := [c],
                 vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp c).1,
                 projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp c).2,
                 noPureShr := false } : LLBCSharp.RegionAbs) := by
          simp only [substGRegionAbsWith?, her_f, Bool.false_eq_true, ↓reduceIte, List.map_nil,
            List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, hmap, hc,
            lowerFlatAbsMap, hfind_c, htp_in.2.2]
          rw [Option.some.injEq]
          congr 1
        rw [hhead]
        rw [List.zip_cons_cons, List.filter_cons]
        simp only [hb, ↓reduceIte, List.map_cons, List.flatMap_cons, hc, List.cons_append,
          List.nil_append, List.zip_cons_cons]
        exact congrArg (_ :: ·) ih2

private theorem buildGenAbsList_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (hnoRefMut : ∀ ρ ∈ gfd.regions, ∀ p ∈ (A_main ρ).2, noRefMutProj p)
    (hnoOuterLinks : ∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = [] → impLinks p.2 = []) :
    let A_in := buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks
    let keptIds := (A_in.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let A_c := lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp
    A_in.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
      ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_c ρ).1
          projs := (A_c ρ).2
          noPureShr := !fd.isPureShrCallee }) := by
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have hsub_all : ∀ p ∈ gfd.implicitRegions, p ∈ gfd.implicitRegions := fun _ h => h
  have hfind_self : ∀ p ∈ gfd.implicitRegions,
      (mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun q => q.2 == p.2) =
      (mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun q => q.2 == p.2) := fun _ _ => rfl
  have himp := implicitAbs_keptIds_and_subst (absIds := absIds) (pipeIds := pipeIds) expandRefMut loanOf
    hnd_regs hnd_imps hval hnd_id hnone
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut P_pipe M_imp impLinks
    hnoOuterLinks mainImpIds gfd.implicitRegions (by simpa using hlenImp) hnd_imps hsub_all hfind_self
  dsimp only at himp
  have hkept_eq :
      (((buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks).filter
          (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId) =
      SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds := by
    dsimp only [buildGenAbsList, SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds]
    simp only [List.nil_append]
    rw [List.filter_append, List.map_append, himp.1]
    congr 1
    clear himp
    have hfl : ∀ xs : List (LLBCSharp.AbsId × LLBC.RegionVar),
        ((xs.map (fun (aid, ρ) =>
          ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
             waitsOn := [],
             edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
               (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
               ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => Prod.snd p == r_in)).map Prod.fst,
             isImplicit := false, isPipe := false : GRegionAbs }))).filter
          (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId = xs.map Prod.fst := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨aid, ρ⟩
        rw [List.map_cons, List.filter_cons]
        have her : GRegionAbs.isErased gfd.tyParams θ
            { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
              waitsOn := [],
              edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
                ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => Prod.snd p == r_in)).map Prod.fst,
              isImplicit := false, isPipe := false } = false := rfl
        simp only [her, Bool.not_false, ↓reduceIte, List.map_cons, ih]
    rw [hfl, List.map_fst_zip (by omega)]
  have hkept_sub : ∀ id ∈ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds,
      id ∈ absIds ∨ id ∈ mainImpIds := by
    intro id hid
    simp only [SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds, List.mem_append,
      List.mem_map, List.mem_filter] at hid
    rcases hid with ha | ⟨⟨a, b⟩, ⟨hz, _⟩, rfl⟩
    · exact .inl ha
    · exact .inr (List.of_mem_zip hz).1
  have hpipe_not_kept : ∀ id ∈ pipeIds,
      id ∉ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds := by
    intro id hid hk
    rcases hkept_sub id hk with ha | hm
    · exact (List.nodup_append.mp (List.nodup_append.mp hnodupAll).1).2.2 id ha id hid rfl
    · exact (List.nodup_append.mp hnodupAll).2.2 id (List.mem_append_right _ hid) id hm rfl
  have hexp_subst :
      (((absIds.zip gfd.regions).map fun (aid, ρ) =>
        ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
           waitsOn := [],
           edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
             (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
             ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
           isImplicit := false, isPipe := false : GRegionAbs })).filterMap
        (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
          (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds))) =
      (absIds.zip gfd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).1,
          projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).2,
          noPureShr := false }) := by
    clear himp
    have hmem_zip : ∀ {xs : List (LLBCSharp.AbsId × LLBC.RegionVar)},
        (∀ p ∈ xs, p.2 ∈ gfd.regions) →
        ((xs.map fun (aid, ρ) =>
          ({ absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
             waitsOn := [],
             edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
               (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
               ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
             isImplicit := false, isPipe := false : GRegionAbs })).filterMap
          (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
            (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds))) =
        xs.map (fun (id, ρ) =>
          { absId := id, regions := [ρ],
            vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).1,
            projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_main M_imp ρ).2,
            noPureShr := false }) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨aid, ρ⟩
        have hρ := hxs (aid, ρ) List.mem_cons_self
        have ih' := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        have hmap_r : mapRegion gfd.tyParams θ ρ = [ρ] :=
          mapRegion_explicit θ hnone hnodupRegs hρ
        have hfind_none : gfd.tyParams.find? (fun tp =>
            !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) = none := by
          cases hfind : gfd.tyParams.find? (fun tp =>
              !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) with
          | none => rfl
          | some tp =>
            exfalso
            have hsat := find?_sat hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hsat
            exact (hval tp hsat.1).2.2.2.2.2.2.2.2.2.2.1 ρ (by rw [hsat.2.2]; exact List.mem_cons_self) hρ
        have hedge_nil : ((((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
            (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
              ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst).filter
            (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds |>.contains)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro id_e he
          simp only [List.mem_filterMap, Option.map_eq_some_iff] at he
          rcases he with ⟨r_in, _, p, hp_find, rfl⟩
          have hp_mem : p ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := (find?_sat hp_find).1
          have hid_pipe : p.1 ∈ pipeIds := (List.of_mem_zip hp_mem).1
          intro hc
          exact hpipe_not_kept p.1 hid_pipe (List.contains_iff_mem.mp hc)
        have hg := gabsProj_filterMap_subst_eq (tps := gfd.tyParams) (θ := θ) expandRefMut loanOf
          (A_main ρ).2 (hnoRefMut ρ hρ)
        simp only [List.map_cons, List.filterMap_cons, substGRegionAbsWith?, GRegionAbs.isErased,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hmap_r, List.filter_nil, hedge_nil, List.map_nil, ih']
        simp only [lowerFlatAbsMap, hfind_none]
        erw [hg.1, hg.2, List.append_nil]
    exact hmem_zip (fun p hp => (List.of_mem_zip hp).2)
  have himp_subst := himp.2 (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) A_main
  dsimp only
  rw [hkept_eq]
  dsimp only [buildGenAbsList]
  simp only [List.nil_append] at hexp_subst himp_subst ⊢
  rw [List.filterMap_append, hexp_subst, himp_subst]
  -- Now match RHS!
  have hfd_regs : (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions) := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_eq_append_flat hnd_id hval himp_complete
  have hlen_kept : (SubstInitFinal.keptImpMainIds gfd θ mainImpIds).length =
      (gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).length :=
    length_keptImpMainIds_eq hval (fun tp r hr => by
      simp only [List.mem_filterMap] at hr
      rcases hr with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt) (by simpa using hlenImp)
      (fun p hp => by
        simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
        rcases hp with ⟨tp', htp', hopt⟩
        cases hnb : tp'.noBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
          rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
        · simp [hnb] at hopt)
  have hzip_app : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      absIds.zip gfd.regions ++
        (SubstInitFinal.keptImpMainIds gfd θ mainImpIds).zip
          (gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)) := by
    rw [hfd_regs, SubstInitFinal.flatAbsIds, List.zip_append hlenAbs]
  rw [hzip_app, List.map_append]
  have hpure : (!(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee) = false := by
    rw [toSymbolicFunDecl_substGFunDecl_isPureShrCallee]; rfl
  rw [hpure]
  rfl

private theorem projOutputGenList_length_eq {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M → vs.length = τs.length
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ ht _ => by simp [projOutputGenList_length_eq ht]

private theorem mem_find?_zip_fst_flat {α β : Type} [BEq β] :
    ∀ {xs : List α} {ys : List β} {r : β} {a : α},
      ((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst = some a → a ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, r, a, h => by
    simp only [List.zip_cons_cons, List.find?_cons] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_find?_zip_fst_flat h)

private theorem getD_find?_zip_fst_mem_flat {ys : List LLBC.RegionVar}
    {xs : List LLBCSharp.AbsId} {r : LLBC.RegionVar}
    (hlen : xs.length = ys.length) (hnd : ys.Nodup) (hr : r ∈ ys) :
    (((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hzip : (xs[i]'(by omega), ys[i]) ∈ xs.zip ys :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi], by simp⟩
  rw [find?_impPair_eq_of_nodup hlen hnd hzip]
  exact List.getElem_mem _

private theorem buildGenAbsList_noWait_noEdge {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    {staticId : LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.waitsOn) ∧
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.edgeOutIds) := by
  have hnd_imp : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  constructor <;> intro B hB hm <;> dsimp only [buildGenAbsList] at hB
  · rcases List.mem_append.mp hB with hexp | himp
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hexp
      cases hm
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp himp
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hm
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · obtain ⟨ρ, _, hfind⟩ := List.mem_filterMap.mp hm
          exact hdisj (List.mem_append_left _ (List.mem_append_left _ (mem_find?_zip_fst_flat hfind)))
        · simp only [List.mem_singleton] at hmem2; subst hmem2
          simp only [List.mem_singleton] at hm; subst hm
          exact hdisj (List.mem_append_left _ (List.mem_append_right _
            (getD_find?_zip_fst_mem_flat (by simpa using hlenPipe) hnd_imp hr_mem)))
  · rcases List.mem_append.mp hB with hexp | himp
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hexp
      obtain ⟨r_in, _, hfind⟩ := List.mem_filterMap.mp hm
      exact hdisj (List.mem_append_left _ (List.mem_append_right _ (mem_find?_zip_fst_flat hfind)))
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp himp
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hm
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · simp only [List.mem_singleton] at hm; subst hm
          exact hdisj (List.mem_append_right _
            (getD_find?_zip_fst_mem_flat (by simpa using hlenImp) hnd_imp hr_mem))
        · simp only [List.mem_singleton] at hmem2; subst hmem2; cases hm

private theorem filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (As : List GRegionAbs) (staticId : LLBCSharp.AbsId) (vs : List GVal)
    (hnoW : ∀ B ∈ As, staticId ∉ B.waitsOn)
    (hnoE : ∀ B ∈ As, staticId ∉ B.edgeOutIds) :
    let A_all := As ++ mkStaticOutGAbs staticId vs
    let keptAll := (A_all.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
    let keptAs := (As.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
    A_all.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptAll) =
      As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptAs) ++
        LLBCSharp.mkStaticOutAbs staticId (vs.map (substGValWith expandRefMut loanOf θ)) := by
  cases vs with
  | nil => simp [mkStaticOutGAbs, LLBCSharp.mkStaticOutAbs]
  | cons v vs' =>
    dsimp only
    rw [mkStaticOutGAbs_cons, List.filter_append, List.map_append, List.filterMap_append]
    have her_st : GRegionAbs.isErased tps θ
        { absId := staticId, regions := [LLBCSharp.staticRegion], vals := v :: vs', projs := [],
          isImplicit := false, isPipe := false, noPureShr := false } = false := rfl
    simp only [List.filter_cons, List.filter_nil, her_st, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil]
    have hAs_eq : ∀ (kAs : List LLBCSharp.AbsId),
        As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ (kAs ++ [staticId])) =
        As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kAs) := by
      intro kAs
      have hpoint : ∀ B ∈ As,
          substGRegionAbsWith? expandRefMut loanOf tps θ (kAs ++ [staticId]) B =
          substGRegionAbsWith? expandRefMut loanOf tps θ kAs B := by
        intro B hB
        have hw : B.waitsOn.filter ((kAs ++ [staticId]).contains ·) =
            B.waitsOn.filter (kAs.contains ·) := by
          apply List.filter_congr
          intro x hx
          have hne : x ≠ staticId := fun he => hnoW B hB (he ▸ hx)
          simp [hne]
        have he : B.edgeOutIds.filter ((kAs ++ [staticId]).contains ·) =
            B.edgeOutIds.filter (kAs.contains ·) := by
          apply List.filter_congr
          intro x hx
          have hne : x ≠ staticId := fun heq => hnoE B hB (heq ▸ hx)
          simp [hne]
        dsimp only [substGRegionAbsWith?]
        rw [hw, he]
      clear hnoW hnoE
      induction As with
      | nil => rfl
      | cons B rest ih =>
        rw [List.filterMap_cons, List.filterMap_cons, hpoint B List.mem_cons_self,
          ih (fun C hC => hpoint C (List.mem_cons_of_mem _ hC))]
    rw [hAs_eq]
    congr 1
    have hmap_st := mapRegion_static θ hnoImpStatic
    cases expandRefMut <;>
      simp [substGRegionAbsWith?, her_st, hmap_st, LLBCSharp.mkStaticOutAbs]

private theorem lowerFlatAbsMap_staticRegion
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj) :
    (lowerFlatAbsMap expandRefMut loanOf tps θ A M LLBCSharp.staticRegion).1 =
      (A LLBCSharp.staticRegion).1.map (substGValWith expandRefMut loanOf θ) := by
  have hfind_none : tps.find? (fun tp =>
      !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [LLBCSharp.staticRegion]) = none := by
    cases hf : tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [LLBCSharp.staticRegion]) with
    | none => rfl
    | some tp =>
      have hsat := find?_sat hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hsat
      have hmem : LLBCSharp.staticRegion ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
        rw [hsat.2.2]; exact List.mem_cons_self
      have hcr := (containsRegion_iff_mem_allRegions LLBCSharp.staticRegion _).mpr hmem
      rw [hval.not_containsStatic hsat.1] at hcr; cases hcr
  simp [lowerFlatAbsMap, hfind_none]

private theorem instRegions_contains_staticRegion_false
    {tps : List TyParamDecl} {baseRegs : List LLBC.RegionVar} (θ : TySubst)
    (hnoStaticReg : baseRegs.contains LLBCSharp.staticRegion = false) :
    (instRegions tps baseRegs θ).contains LLBCSharp.staticRegion = false := by
  rw [Bool.eq_false_iff]; intro hc
  rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with hb | hd
  · rw [List.contains_iff_mem.mpr hb] at hnoStaticReg; cases hnoStaticReg
  · obtain ⟨tp, _, hns⟩ := List.mem_flatMap.mp (mem_dedupRegionsAux.mp hd).1
    exact (bne_iff_ne.mp (List.mem_filter.mp hns).2) rfl

private theorem staticId_not_mem_flatAbsIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    staticId ∉ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds := by
  intro hm
  simp only [SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds, List.mem_append,
    List.mem_map, List.mem_filter] at hm
  rcases hm with ha | ⟨⟨a, b⟩, ⟨hz, _⟩, rfl⟩
  · exact hdisj (List.mem_append_left _ (List.mem_append_left _ ha))
  · exact hdisj (List.mem_append_right _ (List.of_mem_zip hz).1)

/-- Lower an `InitSymGen` derivation under `ValidTySubst` into concrete flat `LLBCSharp.InitSym.mk`. -/
theorem initSymGen_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hflatTvar : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])
    (hinj : expandRefMut = true → Function.Injective loanOf)
    (hfreshLoanOf : expandRefMut = true → ∀ σ, Ω₀.FreshLoan (loanOf σ))
    (hfreshExtStatic : expandRefMut = true →
      ∀ σ ℓ, ((A_ext LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true → loanOf σ ≠ ℓ := by
      intro h _ _ hc; first | cases h | cases hc) :
    LLBCSharp.InitSym (substGFunDecl θ gfd).toSymbolicFunDecl
      (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit))
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext)
      (paramVals.map (substGValWith expandRefMut loanOf θ))
      (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₀) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp hnodupAll hnodupVars hnodupRegs
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hΩ
      hstaticDisj hnoStaticReg hnoImpStatic _ hparamShape =>
  change LLBCSharp.InitSym _ (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) _ _ _
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have hsup_ext := initExternGenList_support hnd_id hext (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hsup_par := projOutputGenList_support hnd_id hparams (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hnoLoanOf : expandRefMut = true → ∀ σ ℓ,
      (GAbsMap.containsLoan A_ext P_ext M_ext ℓ ∨
       GAbsMap.containsLoan A_out P_out M_out ℓ ∨
       paramVals.any (GVal.containsLoan ℓ) = true) → loanOf σ ≠ ℓ := by
    intro he σ ℓ h
    rcases h with h1 | h2 | hpar
    · obtain ⟨r, hr⟩ := initExternGenList_loans_in_vals hext ℓ h1
      obtain ⟨gv, hgv, hgl⟩ := List.any_eq_true.mp hr
      rcases hsup_ext.1 r (.inl (by intro h0; rw [h0] at hgv; cases hgv)) with rfl | hr_fn
      · exact hfreshExtStatic he σ ℓ hr
      · intro heq
        obtain ⟨A, hA, _, hvals, _⟩ := mem_explicitAbs_buildGenAbsList hlenAbs hr_fn
          (pipeIds := pipeIds) (mainImpIds := mainImpIds)
          (A_main := fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
          (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
          (pipeVals := fun _ => []) (impLinks := fun _ => [])
        have hc : Ω₀.containsLoan ℓ = true := by
          rw [hΩ]
          simp only [GState.containsLoan, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A, List.mem_append_right _ (hA_in ▸ List.mem_append_left _ hA),
            by simp [GRegionAbs.containsLoan]; exact .inl ⟨gv, hvals ▸ List.mem_append_left _ hgv, hgl⟩⟩
        rw [← heq, hfreshLoanOf he σ] at hc; cases hc
    · intro heq
      obtain ⟨r, hr⟩ := projOutputGenList_loans_in_vals hparams ℓ h2
      obtain ⟨gv, hgv, hgl⟩ := List.any_eq_true.mp hr
      have hc : Ω₀.containsLoan ℓ = true := by
        rw [hΩ]
        simp only [GState.containsLoan, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
        rcases hsup_par.1 r (.inl (by intro h0; rw [h0] at hgv; cases hgv)) with rfl | hr_fn
        · cases hst : (A_out LLBCSharp.staticRegion).1 with
          | nil => rw [hst] at hgv; cases hgv
          | cons v0 vs0 =>
            let Ast : GRegionAbs :=
              { absId := staticId, regions := [LLBCSharp.staticRegion], vals := v0 :: vs0,
                projs := [], isImplicit := false, isPipe := false, noPureShr := false }
            refine .inr ⟨Ast, ?_, ?_⟩
            · refine List.mem_append_right _ (hA_in ▸ List.mem_append_right _ ?_)
              simp [Ast, hst, mkStaticOutGAbs_cons]
            · simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨gv, by simpa [Ast, hst] using hgv, hgl⟩
        · obtain ⟨A, hA, _, hvals, _⟩ := mem_explicitAbs_buildGenAbsList hlenAbs hr_fn
            (pipeIds := pipeIds) (mainImpIds := mainImpIds)
            (A_main := fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
            (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
            (pipeVals := fun _ => []) (impLinks := fun _ => [])
          exact .inr ⟨A, List.mem_append_right _ (hA_in ▸ List.mem_append_left _ hA),
            by simp [GRegionAbs.containsLoan]; exact .inl ⟨gv, hvals ▸ List.mem_append_right _ hgv, hgl⟩⟩
      rw [← heq, hfreshLoanOf he σ] at hc; cases hc
    · intro heq
      obtain ⟨v, hv_mem, hvl⟩ := List.any_eq_true.mp hpar
      have hlen_pv : (gfd.params.map Prod.fst).length = paramVals.length := by
        simpa using (projOutputGenList_length_eq hparams).symm
      have hnv := hnodupVars
      rw [List.nodup_cons, List.nodup_append] at hnv
      obtain ⟨x, hx, hmem_bv⟩ := mem_bindVars_of_nodup hlen_pv hnv.2.1 v hv_mem
      have hnot_loc : x ∉ gfd.locals.map Prod.fst := fun hl =>
        hnv.2.2.2 x hx x hl rfl
      have hne_ret : LLBCSharp.Ident.var x ≠ .var gfd.retVar := fun h => by
        cases h; exact hnv.1 (List.mem_append_left _ hx)
      have hmem_env := mem_assocSet_preserved (v' := GVal.bot gfd.retTy) hne_ret (mem_bindBotVars_preserved hmem_bv hnot_loc)
      have hc : Ω₀.containsLoan ℓ = true := by
        rw [hΩ]
        simp only [GState.containsLoan, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨(.var x, v), hmem_env, hvl⟩
      rw [← heq, hfreshLoanOf he σ] at hc; cases hc
  have hfd_regs : (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions) := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_eq_append_flat hnd_id hval himp_complete
  have hlenAbs' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
    rw [SubstInitFinal.flatAbsIds, List.length_append, hlenAbs, hfd_regs, List.length_append]
    congr 1
    exact length_keptImpMainIds_eq hval (fun tp r hr => by
      simp only [List.mem_filterMap] at hr
      rcases hr with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt) (by simpa using hlenImp)
      (fun p hp => by
        simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
        rcases hp with ⟨tp', htp', hopt⟩
        cases hnb : tp'.noBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
          rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
        · simp [hnb] at hopt)
  have hnodupAbs' := nodup_flatAbsIds (gfd := gfd) (θ := θ) hnodupAll
  have hStateEmpty : substGStateWith expandRefMut loanOf gfd.tyParams θ (GState.mk [] [] 0 0 0) =
      LLBCSharp.State.empty := by
    apply State.ext
    · intro _; rfl
    · rfl
  have hext_c : LLBCSharp.InitExternList LLBCSharp.State.empty
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd)
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext) := by
    rw [← hStateEmpty, toSymbolicFunDecl_substGFunDecl_params]
    have hpar_eq : List.map Prod.snd (List.map (fun p => (p.1, substGTySym θ p.2)) gfd.params) =
        (gfd.params.map Prod.snd).map (substGTySym θ) := by
      simp [List.map_map, Function.comp_def]
    rw [hpar_eq]
    exact initExternGenList_subst_flat expandRefMut loanOf gfd.tyParams gfd.regions θ hval hnd_id
      hnone hnodupRegs hflatTvar hinj hext
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamNoMut (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx)
      (fun _ _ => rfl) (fun he σ ℓ hl => hnoLoanOf he σ ℓ (.inl hl))
  have hparams_c : LLBCSharp.ProjOutputList LLBCSharp.State.empty
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd)
      (paramVals.map (substGValWith expandRefMut loanOf θ))
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out M_out) := by
    rw [← hStateEmpty, toSymbolicFunDecl_substGFunDecl_params]
    have hpar_eq : List.map Prod.snd (List.map (fun p => (p.1, substGTySym θ p.2)) gfd.params) =
        (gfd.params.map Prod.snd).map (substGTySym θ) := by
      simp [List.map_map, Function.comp_def]
    rw [hpar_eq]
    exact projOutputGenList_subst_flat expandRefMut loanOf gfd.tyParams gfd.regions θ hval hnd_id
      hnone hnodupRegs hflatTvar hinj hparams
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamNoMut (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx)
      (fun _ _ => rfl) (fun he σ ℓ hl => by
        rcases hl with hl | hl
        · exact hnoLoanOf he σ ℓ (.inr (.inr hl))
        · exact hnoLoanOf he σ ℓ (.inr (.inl hl)))
  have hdisj_loan_c : ∀ ℓ,
      LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext) ℓ →
      ((paramVals.map (substGValWith expandRefMut loanOf θ)).any (fun v => v.containsLoan ℓ)) = false ∧
      ¬ LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out M_out) ℓ := by
    intro ℓ ha
    rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext P_ext M_ext ℓ ha with hl | ⟨he, σ, hs, hσℓ⟩
    · have hd := hdisjExtParams ℓ hl
      constructor
      · rw [Bool.eq_false_iff]
        intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with h1 | ⟨he, σ, _, hσℓ⟩
        · have hbt : paramVals.any (fun v => v.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨gv, hgv, h1⟩
          rw [hd.1] at hbt; cases hbt
        · exact hnoLoanOf he σ ℓ (.inl hl) hσℓ
      · intro ha1
        rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out P_out M_out ℓ ha1 with h1 | ⟨he, σ, _, hσℓ⟩
        · exact hd.2 h1
        · exact hnoLoanOf he σ ℓ (.inl hl) hσℓ
    · have hd := hdisjExtParamsSym σ hs
      constructor
      · rw [Bool.eq_false_iff]
        intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ hwl with h1 | ⟨_, σ', hs', hσ'⟩
        · exact hnoLoanOf he σ ℓ (.inr (.inr (List.any_eq_true.mpr ⟨gv, hgv, h1⟩))) hσℓ
        · have hσeq := hinj he (hσ'.trans hσℓ.symm)
          rw [hσeq] at hs'
          have hbt : paramVals.any (fun v => v.containsSym σ) = true := List.any_eq_true.mpr ⟨gv, hgv, hs'⟩
          rw [hd.1] at hbt; cases hbt
      · intro ha1
        rcases absMap_containsLoan_lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out P_out M_out ℓ ha1 with h1 | ⟨_, σ', hs', hσ'⟩
        · exact hnoLoanOf he σ ℓ (.inr (.inl h1)) hσℓ
        · have hσeq := hinj he (hσ'.trans hσℓ.symm)
          rw [hσeq] at hs'
          exact hd.2 hs'
  have hdisj_sym_c : ∀ σ,
      LLBCSharp.AbsMap.containsSym (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext) σ →
      ((paramVals.map (substGValWith expandRefMut loanOf θ)).any (fun v => v.containsSym σ)) = false ∧
      ¬ LLBCSharp.AbsMap.containsSym (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out M_out) σ := by
    intro σ ha
    have hs := absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext P_ext M_ext σ ha
    have hd := hdisjExtParamsSym σ hs
    constructor
    · rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
      obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
      rw [containsSym_substGValWith] at hws
      have hbt : paramVals.any (fun v => v.containsSym σ) = true := List.any_eq_true.mpr ⟨gv, hgv, hws⟩
      rw [hd.1] at hbt; cases hbt
    · intro ha1
      exact hd.2 (absMap_containsSym_lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out P_out M_out σ ha1)
  have hA_base := buildGenAbsList_subst_flat expandRefMut loanOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hnoImpStatic hval hnd_id hnone himp_complete
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut
    (A_main := fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
    (impLinks := fun _ => [])
    (fun ρ _ p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact noRefMutProj_initExternGenList hext ρ p h1
      · exact noRefMutProj_projOutputGenList hparams ρ p h2)
    (fun _ _ _ => rfl)
  dsimp only at hA_base
  have ⟨hnoW, hnoE⟩ := buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_in_c := filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    expandRefMut loanOf θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_in_c
  rw [hA_base, ← lowerFlatAbsMap_staticRegion expandRefMut loanOf hval A_out M_out] at hA_in_c
  rw [← hA_in] at hA_in_c
  have hΩ_eq := substGStateWith_initSymState expandRefMut loanOf gfd θ paramVals A_in _ hA_in_c
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq, lowerFlatAbsMap_append]
  have hnest_self := SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ
    hval hparamTvars hretTvars hparamNoMut hretNoMut
  have hndRegs_c : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.Nodup := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_nodup θ hnd_regs
  have hout_c := outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut
  have hndVars_c : ((substGFunDecl θ gfd).toSymbolicFunDecl.retVar ::
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.fst ++
        (substGFunDecl θ gfd).toSymbolicFunDecl.locals.map Prod.fst)).Nodup := by
    simp only [toSymbolicFunDecl_substGFunDecl_params, toSymbolicFunDecl_substGFunDecl_locals,
      toSymbolicFunDecl_substGFunDecl_retVar, List.map_map, Function.comp_def]
    exact hnodupVars
  have hstaticDisj_c := staticId_not_mem_flatAbsIds (gfd := gfd) (θ := θ) hstaticDisj
  have hnoStaticReg_c : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.contains LLBCSharp.staticRegion = false := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_contains_staticRegion_false θ hnoStaticReg
  have hparamShape_c : ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd).all
      LLBCSharp.Ty.staticShapeOk = true := by
    rw [List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    rw [toSymbolicFunDecl_substGFunDecl_params] at hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_staticShapeOk_of_validTySubst hval
      (List.all_eq_true.mp hparamShape gτ (List.mem_map.mpr ⟨(x, gτ), hg, rfl⟩))
  exact LLBCSharp.InitSym.mk (staticId := staticId) hlenAbs' hnodupAbs' hext_c hparams_c
    hdisj_loan_c hdisj_sym_c rfl hndVars_c hndRegs_c hnest_self.1 hnest_self.2 hout_c
    hstaticDisj_c hnoStaticReg_c hparamShape_c

/-- Lower a `FinalSymGen` derivation under `ValidTySubst` into concrete flat `LLBCSharp.FinalSym.mk`. -/
theorem finalSymGen_subst_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hext : InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hflatTvar : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      SubstInitFinal.flatTvarShapeOk expandRefMut (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])
    (hinj : expandRefMut = true → Function.Injective loanOf)
    (hfreshLoan₀ : expandRefMut = true → ∀ σ, Ω₀.FreshLoan (loanOf σ))
    (hfreshLoan' : expandRefMut = true → ∀ σ, Ω'.FreshLoan (loanOf σ))
    (hfreshLoan₁ : expandRefMut = true → ∀ σ, Ω₁.FreshLoan (loanOf σ)) :
    LLBCSharp.FinalSym (substGFunDecl θ gfd).toSymbolicFunDecl
      (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf hfin))
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext)
      (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₀)
      (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω')
      (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₁) := by
  cases hfin with
  | @mk pipeIds mainImpIds A_out P_out M_out impLinks v_out A_sig staticId
      hlenPipe hlenImp hnodupAll _ hret₀ hret' _ houter_links hA_sig hΩ₁ _
      hstaticDisj hnoStaticReg hnoImpStatic hretShape =>
  have hnoOuter : ∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = [] →
      impLinks p.2 = [] := fun _ _ h => houter_links _ (.inr h)
  change LLBCSharp.FinalSym _ (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hsup_ret := projOutputGen_support hnd_id hret₀ hretExp
  have hΩ₁_loan : ∀ ℓ,
      (v_out.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) →
      Ω₁.containsLoan ℓ = true := by
    intro ℓ h
    rw [hΩ₁]
    simp only [GState.containsLoan, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
    rcases h with hv | ha
    · exact .inl ⟨(.var gfd.retVar, v_out), mem_setIdent_self _ _ _, hv⟩
    · obtain ⟨r, hr⟩ := projOutputGen_loans_in_vals hret₀ ℓ ha
      obtain ⟨gv, hgv, hgl⟩ := List.any_eq_true.mp hr
      rcases hsup_ret.1 r (.inl (by intro h0; rw [h0] at hgv; cases hgv)) with rfl | hr_fn
      · cases hst : (A_out LLBCSharp.staticRegion).1 with
        | nil => rw [hst] at hgv; cases hgv
        | cons v0 vs0 =>
          let Ast : GRegionAbs :=
            { absId := staticId, regions := [LLBCSharp.staticRegion], vals := v0 :: vs0,
              projs := [], isImplicit := false, isPipe := false, noPureShr := false }
          refine .inr ⟨Ast, ?_, ?_⟩
          · refine List.mem_append_right _ (hA_sig ▸ List.mem_append_right _ ?_)
            simp [Ast, hst, mkStaticOutGAbs_cons]
          · simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨gv, by simpa [Ast, hst] using hgv, hgl⟩
      · obtain ⟨A, hA, _, hvals, _⟩ := mem_explicitAbs_buildGenAbsList hlenAbs hr_fn
          (pipeIds := pipeIds) (mainImpIds := mainImpIds)
          (A_main := fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
          (P_pipe := fun r => P_out r ++ P_ext r) (M_imp := fun r => M_out r ++ M_ext r)
          (pipeVals := fun _ => []) (impLinks := impLinks)
        exact .inr ⟨A, List.mem_append_right _ (hA_sig ▸ List.mem_append_left _ hA),
          by simp [GRegionAbs.containsLoan]; exact .inl ⟨gv, hvals ▸ List.mem_append_left _ hgv, hgl⟩⟩
  have hnoLoanOf : expandRefMut = true → ∀ σ ℓ,
      (v_out.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → loanOf σ ≠ ℓ := by
    intro he σ ℓ h heq
    have hfl := hfreshLoan₁ he σ
    have hc := hΩ₁_loan ℓ h
    rw [← heq, hfl] at hc
    cases hc
  have hret₀_c : LLBCSharp.ProjOutput (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₀)
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy
      (substGValWith expandRefMut loanOf θ v_out)
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out M_out) := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy]
    exact projOutputGen_subst_flat expandRefMut loanOf gfd.tyParams gfd.regions θ hval hnd_id
      hnone hnodupRegs hflatTvar hinj hret₀ hretTvars hretExp hretNoMut hretAdt hfreshLoan₀ hnoLoanOf
  have hret'_c : LLBCSharp.ProjOutput (substGStateWith expandRefMut loanOf gfd.tyParams θ Ω')
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy
      (substGValWith expandRefMut loanOf θ v_out)
      (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_out M_out) := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy]
    exact projOutputGen_subst_flat expandRefMut loanOf gfd.tyParams gfd.regions θ hval hnd_id
      hnone hnodupRegs hflatTvar hinj hret' hretTvars hretExp hretNoMut hretAdt hfreshLoan' hnoLoanOf
  have hA_base := buildGenAbsList_subst_flat expandRefMut loanOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hnoImpStatic hval hnd_id hnone himp_complete
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut
    (A_main := fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (P_pipe := fun r => P_out r ++ P_ext r) (M_imp := fun r => M_out r ++ M_ext r)
    (impLinks := impLinks)
    (fun ρ _ p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact noRefMutProj_projOutputGen hret₀ ρ p h1
      · exact noRefMutProj_initExternGenList hext ρ p h2)
    hnoOuter
  dsimp only at hA_base
  have ⟨hnoW, hnoE⟩ := buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_sig_c := filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    expandRefMut loanOf θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
      (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks)
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_sig_c
  rw [hA_base, ← lowerFlatAbsMap_staticRegion expandRefMut loanOf hval A_out M_out] at hA_sig_c
  rw [← hA_sig] at hA_sig_c
  have hΩ_eq := substGStateWith_finalSymState expandRefMut loanOf gfd θ v_out A_sig _ hA_sig_c
  rw [← hΩ₁] at hΩ_eq
  rw [hΩ_eq]
  have hnest_self := SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ
    hval hparamTvars hretTvars hparamNoMut hretNoMut
  have hout_c := outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut
  have hstaticDisj_c := staticId_not_mem_flatAbsIds (gfd := gfd) (θ := θ) hstaticDisj
  have hnoStaticReg_c : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.contains LLBCSharp.staticRegion = false := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_contains_staticRegion_false θ hnoStaticReg
  have hretShape_c : (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.staticShapeOk = true := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy]
    exact substGTySym_staticShapeOk_of_validTySubst hval hretShape
  exact LLBCSharp.FinalSym.mk (staticId := staticId) hret₀_c hret'_c (by
    dsimp only
    rw [lowerFlatAbsMap_append]) hnest_self.1 hout_c hstaticDisj_c hnoStaticReg_c hretShape_c

/-- Exact non-static `allAbsIds` list on `substGStateWith ... Ω₀` in flat mode. -/
theorem initSymGen_absIds_flat
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true) :
    ((substGStateWith expandRefMut loanOf gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.absId =
      SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp hnodupAll _ hnodupRegs
      hext hparams _ _ hA_in hΩ hstaticDisj hnoStaticReg hnoImpStatic _ _ =>
  have hA_base := buildGenAbsList_subst_flat expandRefMut loanOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hnoImpStatic hval hnd_id hnone himp_complete
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut
    (A_main := fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
    (impLinks := fun _ => [])
    (fun ρ _ p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact noRefMutProj_initExternGenList hext ρ p h1
      · exact noRefMutProj_projOutputGenList hparams ρ p h2)
    (fun _ _ _ => rfl)
  dsimp only at hA_base
  have ⟨hnoW, hnoE⟩ := buildGenAbsList_noWait_noEdge
    (gfd := gfd) (absIds := absIds) (pipeIds := pipeIds) (mainImpIds := mainImpIds)
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_in_c := filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    expandRefMut loanOf θ hnoImpStatic
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))
    staticId (A_out LLBCSharp.staticRegion).1 hnoW hnoE
  dsimp only at hA_in_c
  rw [hA_base, ← hA_in] at hA_in_c
  have hΩ_eq := substGStateWith_initSymState expandRefMut loanOf gfd θ paramVals A_in _ hA_in_c
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq, FunDecl.initSymState_abs, List.filter_append, LLBCSharp.filter_not_isStatic_mkStaticOutAbs,
    List.append_nil]
  have hnoStaticReg_c : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.contains LLBCSharp.staticRegion = false := by
    rw [toSymbolicFunDecl_substGFunDecl_regions]
    exact instRegions_contains_staticRegion_false θ hnoStaticReg
  have hfilt_self :
      (((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
          (substGFunDecl θ gfd).toSymbolicFunDecl.regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ],
           vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ
             (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
             (fun r => M_ext r ++ M_out r) ρ).1,
           projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ
             (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
             (fun r => M_ext r ++ M_out r) ρ).2,
           noPureShr := !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee } : LLBCSharp.RegionAbs))).filter
        (!·.isStatic) =
      ((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
          (substGFunDecl θ gfd).toSymbolicFunDecl.regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ],
           vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ
             (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
             (fun r => M_ext r ++ M_out r) ρ).1,
           projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ
             (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
             (fun r => M_ext r ++ M_out r) ρ).2,
           noPureShr := !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee } : LLBCSharp.RegionAbs)) := by
    rw [List.filter_eq_self]
    intro C hC
    obtain ⟨⟨id, ρ⟩, hz, rfl⟩ := List.mem_map.mp hC
    have hρ := (List.of_mem_zip hz).2
    have hne : ρ ≠ LLBCSharp.staticRegion := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg_c; cases hnoStaticReg_c
    have his : ([ρ] == [LLBCSharp.staticRegion]) = false := by simp [hne]
    simp [LLBCSharp.RegionAbs.isStatic, his]
  rw [hfilt_self, List.map_map]
  have hlenAbs' : (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
    rw [SubstInitFinal.flatAbsIds, List.length_append, hlenAbs,
      toSymbolicFunDecl_substGFunDecl_regions, instRegions_eq_append_flat hnd_id hval himp_complete,
      List.length_append]
    congr 1
    exact length_keptImpMainIds_eq hval (fun tp r hr => by
      simp only [List.mem_filterMap] at hr
      rcases hr with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt) (by simpa using hlenImp)
      (fun p hp => by
        simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
        rcases hp with ⟨tp', htp', hopt⟩
        cases hnb : tp'.noBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
          rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
        · simp [hnb] at hopt)
  change (((SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).zip
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions).map Prod.fst) =
    SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds
  exact List.map_fst_zip (Nat.le_of_eq hlenAbs')

end FlatModeLowering

namespace SubstInitFinal

/-! ## Public Helper Exports for Stage 2b DAG Substitution (`SubstInitFinalDag.lean`) -/

theorem explicitRegsInAdt_regionArgs {regs : List LLBC.RegionVar} {s : GAdtSpec}
    (h : explicitRegsInAdt regs s = true) : ∀ ρ ∈ s.regionArgs, ρ ∈ regs :=
  LeanDev.LLBCSharp.Generic.explicitRegsInAdt_regionArgs h

theorem explicitRegsInList_iff {regs : List LLBC.RegionVar} {τs : GTyList}
    (h : explicitRegsInList regs τs = true) :
    ∀ ρ ∈ τs.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs :=
  LeanDev.LLBCSharp.Generic.explicitRegsInList_iff h

theorem explicitRegsInAdt_iff {regs : List LLBC.RegionVar} {s : GAdtSpec}
    (h : explicitRegsInAdt regs s = true) :
    ∀ ρ ∈ s.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs :=
  LeanDev.LLBCSharp.Generic.explicitRegsInAdt_iff h

theorem explicitRegsIn_iff {regs : List LLBC.RegionVar} {τ : GTy}
    (h : explicitRegsIn regs τ = true) :
    ∀ ρ ∈ τ.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ regs :=
  LeanDev.LLBCSharp.Generic.explicitRegsIn_iff h

theorem allRegions_ty_eq_nil_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = false) : τ.allRegions = [] :=
  LeanDev.LLBCSharp.Generic.allRegions_ty_eq_nil_of_hasBorrows_false h

theorem allRegions_len_le_one_cases {τ : LLBCSharp.Ty} (hlen : τ.allRegions.length ≤ 1)
    (hflat : τ.flatMut = true) (hfg : τ.isFlatSymForget = true) :
    (τ.hasBorrows = false ∧ τ.allRegions = []) ∨
    (∃ c, τ.hasBorrows = true ∧ τ.allRegions = [c]) :=
  LeanDev.LLBCSharp.Generic.allRegions_len_le_one_cases hlen hflat hfg

theorem hasBorrows_substGTyList_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τs : GTyList}
    (htv : tvarInList tps τs = true) (hnb : τs.hasBorrowsOf tps = false) :
    (substGTyList θ τs).hasBorrows = false :=
  LeanDev.LLBCSharp.Generic.hasBorrows_substGTyList_false hval htv hnb

theorem hasBorrows_substGTySym_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy}
    (htv : tvarIn tps τ = true) (hnb : τ.hasBorrowsOf tps = false) :
    (substGTySym θ τ).hasBorrows = false :=
  LeanDev.LLBCSharp.Generic.hasBorrows_substGTySym_false hval htv hnb

theorem mem_allRegions_substGTySym {tps : List TyParamDecl} {θ : TySubst}
    (τ : GTy) {ρ : LLBC.RegionVar} (htv : tvarIn tps τ = true)
    (hρ : ρ ∈ (substGTySym θ τ).allRegions) :
    ρ ∈ τ.allExplicitRegions ∨ ∃ tp ∈ tps, ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
  LeanDev.LLBCSharp.Generic.mem_allRegions_substGTySym τ htv hρ

theorem containsRegion_substGTySym_explicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) (τ : GTy) (htv : tvarIn tps τ = true) :
    (substGTySym θ τ).containsRegion r = τ.containsRegion tps r :=
  LeanDev.LLBCSharp.Generic.containsRegion_substGTySym_explicit hval himp_disj hr τ htv

theorem containsRegion_substGTySym_implicit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r_tp,
      tp₁.implicitRegion = some r_tp → tp₂.implicitRegion = some r_tp → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion)
    (τ : GTy) (htv : tvarIn tps τ = true) (hexp : explicitRegsIn fnRegs τ = true) :
    (substGTySym θ τ).containsRegion c = τ.containsRegion tps r_tp :=
  LeanDev.LLBCSharp.Generic.containsRegion_substGTySym_implicit
    hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp

theorem toSymbolicFunDecl_substGFunDecl_name (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.name = gfd.name := rfl

theorem toSymbolicFunDecl_substGFunDecl_regions (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      instRegions gfd.tyParams gfd.regions θ := rfl

theorem toSymbolicFunDecl_substGFunDecl_params (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.params =
      gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) :=
  LeanDev.LLBCSharp.Generic.toSymbolicFunDecl_substGFunDecl_params θ gfd

theorem toSymbolicFunDecl_substGFunDecl_locals (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.locals =
      gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
  LeanDev.LLBCSharp.Generic.toSymbolicFunDecl_substGFunDecl_locals θ gfd

theorem toSymbolicFunDecl_substGFunDecl_retVar (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retVar = gfd.retVar := rfl

theorem toSymbolicFunDecl_substGFunDecl_retTy (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retTy = substGTySym θ gfd.retTy := rfl

theorem toSymbolicFunDecl_substGFunDecl_outlives (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives =
      instOutlives gfd.tyParams gfd.outlives θ := rfl

theorem toSymbolicFunDecl_substGFunDecl_isPureShrCallee (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee = true := rfl

theorem substEnv_get?_mem (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal))
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (substEnv expandRefMut loanOf θ env) id = some v) :
    ∃ g ∈ env, substGValWith expandRefMut loanOf θ g.2 = v :=
  LeanDev.LLBCSharp.Generic.substEnv_get?_mem expandRefMut loanOf θ env h

theorem substGStateWith_initSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    (paramVals : List GVal) (A_in : List GRegionAbs)
    (A_in_c : List LLBCSharp.RegionAbs)
    (habs : (A_in.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
      ((A_in.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))) = A_in_c) :
    substGStateWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy) |>.pushAbsList A_in) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.initSymState
        (paramVals.map (substGValWith expandRefMut loanOf θ)) A_in_c :=
  LeanDev.LLBCSharp.Generic.substGStateWith_initSymState
    expandRefMut loanOf gfd θ paramVals A_in A_in_c habs

theorem substGStateWith_finalSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    (v_out : GVal) (A_sig : List GRegionAbs)
    (A_sig_c : List LLBCSharp.RegionAbs)
    (habs : (A_sig.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ
      ((A_sig.filter (fun A => !A.isErased gfd.tyParams θ)).map GRegionAbs.absId))) = A_sig_c) :
    substGStateWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out |>.pushAbsList A_sig) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.finalSymState
        (substGValWith expandRefMut loanOf θ v_out) A_sig_c :=
  LeanDev.LLBCSharp.Generic.substGStateWith_finalSymState
    expandRefMut loanOf gfd θ v_out A_sig A_sig_c habs

theorem containsSym_substGValWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ : LLBCSharp.SymId) (v : GVal) :
    (substGValWith expandRefMut loanOf θ v).containsSym σ = v.containsSym σ :=
  LeanDev.LLBCSharp.Generic.containsSym_substGValWith expandRefMut loanOf θ σ v

theorem containsSym_substGAbsProj? {tps : List TyParamDecl} {θ : TySubst}
    {σ : LLBCSharp.SymId} {gp : GAbsProj} {p : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ gp = some p) :
    p.containsSym σ = gp.containsSym σ :=
  LeanDev.LLBCSharp.Generic.containsSym_substGAbsProj? h

theorem containsLoan_substGAbsProj? {tps : List TyParamDecl} {θ : TySubst}
    {ℓ : LLBC.Loan} {gp : GAbsProj} {p : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ gp = some p) :
    p.containsLoan ℓ = gp.containsLoan ℓ :=
  LeanDev.LLBCSharp.Generic.containsLoan_substGAbsProj? h

theorem containsLoan_substGValWith_imp (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan)
    {v : GVal} (h : (substGValWith expandRefMut loanOf θ v).containsLoan ℓ = true) :
    v.containsLoan ℓ = true ∨ (expandRefMut = true ∧ ∃ σ, v.containsSym σ = true ∧ loanOf σ = ℓ) :=
  LeanDev.LLBCSharp.Generic.containsLoan_substGValWith_imp expandRefMut loanOf θ ℓ h

theorem freshSym_substGStateWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hfresh : Ω.FreshSym σ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ :=
  LeanDev.LLBCSharp.Generic.freshSym_substGStateWith expandRefMut loanOf tps θ hfresh

theorem freshLoan_substGStateWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hfresh : Ω.FreshLoan ℓ)
    (hnoLoanOf : expandRefMut = true → ∀ σ, Ω.containsSym σ = true → loanOf σ ≠ ℓ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ :=
  LeanDev.LLBCSharp.Generic.freshLoan_substGStateWith expandRefMut loanOf tps θ hfresh hnoLoanOf

theorem imp_uniq_of_nodup_regs {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himps : ((tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup) :
    ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id :=
  LeanDev.LLBCSharp.Generic.imp_uniq_of_nodup_regs hnd hnone himps

theorem explicit_not_implicit {tps : List TyParamDecl} {baseRegs : List LLBC.RegionVar}
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodup : (baseRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r : LLBC.RegionVar} (hreg : tp.implicitRegion = some r) :
    r ∉ baseRegs :=
  LeanDev.LLBCSharp.Generic.explicit_not_implicit hnone hnodup htp hreg

theorem find?_sat {α : Type _} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true :=
  LeanDev.LLBCSharp.Generic.find?_sat h

theorem mapRegion_explicit {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (θ : TySubst)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodup : (fnRegs ++ (tps.filterMap fun tp =>
      if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).map Prod.snd).Nodup)
    {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    mapRegion tps θ r = [r] :=
  LeanDev.LLBCSharp.Generic.mapRegion_explicit θ hnone hnodup hr

theorem mapRegion_implicit {tps : List TyParamDecl} (θ : TySubst)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp) :
    mapRegion tps θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
  LeanDev.LLBCSharp.Generic.mapRegion_implicit θ hnd_id himp_uniq htp hreg

theorem mapRegion_static {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    mapRegion tps θ LLBCSharp.staticRegion = [LLBCSharp.staticRegion] :=
  LeanDev.LLBCSharp.Generic.mapRegion_static θ hnoImpStatic

theorem instRegions_contains_staticRegion_false
    {tps : List TyParamDecl} {baseRegs : List LLBC.RegionVar} (θ : TySubst)
    (hnoStaticReg : baseRegs.contains LLBCSharp.staticRegion = false) :
    (instRegions tps baseRegs θ).contains LLBCSharp.staticRegion = false :=
  LeanDev.LLBCSharp.Generic.instRegions_contains_staticRegion_false θ hnoStaticReg

theorem instRegions_eq_append_flat {tps : List TyParamDecl}
    {baseRegs : List LLBC.RegionVar} {θ : TySubst}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hval : ValidTySubst tps baseRegs θ)
    (himp_complete : ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    instRegions tps baseRegs θ = baseRegs ++
      ((tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
        (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)) :=
  LeanDev.LLBCSharp.Generic.instRegions_eq_append_flat hnd_id hval himp_complete

theorem find?_allRegions_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps) (hnb : tp.noBorrows = false) {c : LLBC.RegionVar}
    (hc : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c]) :
    tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) =
      some tp :=
  LeanDev.LLBCSharp.Generic.find?_allRegions_eq hval hnd_id htp hnb hc

theorem outlives_substGFunDecl_eq_nil (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives = [] :=
  LeanDev.LLBCSharp.Generic.outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut

theorem eraseDups_eq_nil_iff {α : Type _} [BEq α] [LawfulBEq α] {xs : List α} :
    xs.eraseDups = [] ↔ xs = [] :=
  LeanDev.LLBCSharp.Generic.eraseDups_eq_nil_iff

theorem collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs)
    (τ : GTy) (htv : tvarIn tps τ = true) (hexp : explicitRegsIn fnRegs τ = true)
    (hb : (substGTySym θ τ).hasBorrows = false) :
    τ.collectOuterOfImplicit r_tp tps = [] :=
  LeanDev.LLBCSharp.Generic.collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false
    hval hnd_id himp_uniq htp hreg hc hr_disj τ htv hexp hb

theorem collectOuterOfImplicit_eq_nil_of_hasBorrows
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r_tp c : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)
    (hr_disj : r_tp ∉ fnRegs) (hr_ne_st : r_tp ≠ LLBCSharp.staticRegion)
    (τ : GTy) (htv : tvarIn tps τ = true) (hexp : explicitRegsIn fnRegs τ = true)
    (hnm : noMutAroundBorrows tps θ τ = true) :
    τ.collectOuterOfImplicit r_tp tps = [] :=
  LeanDev.LLBCSharp.Generic.collectOuterOfImplicit_eq_nil_of_hasBorrows
    hval hnd_id himp_uniq htp hreg hc hr_disj hr_ne_st τ htv hexp hnm

theorem outerRegionsOfImplicit_eq_nil_of_hasBorrows
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrows gfd.tyParams θ gfd.retTy = true)
    {tp : TyParamDecl} (htp : tp ∈ gfd.tyParams) {r_tp : LLBC.RegionVar}
    (hreg : tp.implicitRegion = some r_tp)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true) :
    gfd.outerRegionsOfImplicit r_tp = [] :=
  LeanDev.LLBCSharp.Generic.outerRegionsOfImplicit_eq_nil_of_hasBorrows
    hval hnd_id himp_uniq hnone hnodupRegs hnoImpStatic hparamTvars hretTvars
    hparamExp hretExp hparamNoMut hretNoMut htp hreg hbor

theorem noRefMutProj_projOutputGen {tps : List TyParamDecl} {Ω : GState}
    {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen tps Ω τ v A P M) :
    ∀ r p, p ∈ (A r).2 → noRefMutProj p :=
  LeanDev.LLBCSharp.Generic.noRefMutProj_projOutputGen h

theorem noRefMutProj_projOutputGenList {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList tps Ω τs vs A P M) :
    ∀ r p, p ∈ (A r).2 → noRefMutProj p :=
  LeanDev.LLBCSharp.Generic.noRefMutProj_projOutputGenList h

theorem noRefMutProj_initExternGen {tps : List TyParamDecl} {Ω : GState}
    {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen tps Ω τ A P M) :
    ∀ r p, p ∈ (A r).2 → noRefMutProj p :=
  LeanDev.LLBCSharp.Generic.noRefMutProj_initExternGen h

theorem noRefMutProj_initExternGenList {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList tps Ω τs A P M) :
    ∀ r p, p ∈ (A r).2 → noRefMutProj p :=
  LeanDev.LLBCSharp.Generic.noRefMutProj_initExternGenList h

theorem initExternGen_loans_in_vals {tps : List TyParamDecl} {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen tps Ω τ A P M) :
    ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true :=
  LeanDev.LLBCSharp.Generic.initExternGen_loans_in_vals h

theorem initExternGenList_loans_in_vals {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList tps Ω τs A P M) :
    ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true :=
  LeanDev.LLBCSharp.Generic.initExternGenList_loans_in_vals h

theorem projOutputGen_loans_in_vals {tps : List TyParamDecl} {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen tps Ω τ v A P M) :
    ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true :=
  LeanDev.LLBCSharp.Generic.projOutputGen_loans_in_vals h

theorem projOutputGenList_loans_in_vals {tps : List TyParamDecl} {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList tps Ω τs vs A P M) :
    ∀ ℓ, GAbsMap.containsLoan A P M ℓ → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true :=
  LeanDev.LLBCSharp.Generic.projOutputGenList_loans_in_vals h

theorem initExternGen_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen tps Ω τ A P M) (hexp : explicitRegsIn fnRegs τ = true) :
    (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
      τ.collectOuterOfImplicit r tps ≠ []) ∧
    (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r) :=
  LeanDev.LLBCSharp.Generic.initExternGen_support hnd_id h hexp

theorem initExternGenList_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList tps Ω τs A P M)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) :
    (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
      ∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
    (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r) :=
  LeanDev.LLBCSharp.Generic.initExternGenList_support hnd_id h hexp

theorem projOutputGen_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen tps Ω τ v A P M) (hexp : explicitRegsIn fnRegs τ = true) :
    (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
      τ.collectOuterOfImplicit r tps ≠ []) ∧
    (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r) :=
  LeanDev.LLBCSharp.Generic.projOutputGen_support hnd_id h hexp

theorem projOutputGenList_support {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd_id : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList tps Ω τs vs A P M)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) :
    (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
      ∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
    (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r) :=
  LeanDev.LLBCSharp.Generic.projOutputGenList_support hnd_id h hexp

theorem mem_setIdent_self (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    (id, v) ∈ (Ω.setIdent id v).env :=
  LeanDev.LLBCSharp.Generic.mem_setIdent_self Ω id v

theorem mem_bindVars_of_nodup {xs : List LLBC.Var} {vs : List GVal} {Ω : GState}
    (hlen : xs.length = vs.length) (hnd : xs.Nodup) :
    ∀ v ∈ vs, ∃ x ∈ xs, (.var x, v) ∈ (Ω.bindVars (xs.zip vs)).env :=
  LeanDev.LLBCSharp.Generic.mem_bindVars_of_nodup hlen hnd

theorem find?_impPair_eq_of_nodup {α : Type _} {xs : List α} {rs : List LLBC.RegionVar}
    (hlen : xs.length = rs.length) (hnd : rs.Nodup)
    {x : α} {r : LLBC.RegionVar} (h : (x, r) ∈ xs.zip rs) :
    ((xs.zip rs).find? (fun p => p.2 == r)).map Prod.fst = some x :=
  LeanDev.LLBCSharp.Generic.find?_impPair_eq_of_nodup hlen hnd h

theorem collectOuterOfImplicit_subset_fnRegs {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (r_tp : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hex_imp : ∃ tp ∈ tps, tp.implicitRegion = some r_tp)
    {τ : GTy} (hexp : explicitRegsIn fnRegs τ = true) (hnst : noMutStaticBorrows tps τ = true) :
    ∀ ρ ∈ τ.collectOuterOfImplicit r_tp tps, ρ ∈ fnRegs :=
  LeanDev.LLBCSharp.Generic.collectOuterOfImplicit_subset_fnRegs r_tp hnone hex_imp hexp hnst

theorem outerRegionsOfImplicit_subset_regions (gfd : GFunDecl) (r_tp : LLBC.RegionVar)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hex_imp : ∃ tp ∈ gfd.tyParams, tp.implicitRegion = some r_tp)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamNst : ∀ p ∈ gfd.params, noMutStaticBorrows gfd.tyParams p.2 = true)
    (hretNst : noMutStaticBorrows gfd.tyParams gfd.retTy = true) :
    ∀ ρ ∈ gfd.outerRegionsOfImplicit r_tp, ρ ∈ gfd.regions :=
  LeanDev.LLBCSharp.Generic.outerRegionsOfImplicit_subset_regions
    gfd r_tp hnone hex_imp hparamExp hretExp hparamNst hretNst

theorem nodup_flatAbsIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds).Nodup :=
  LeanDev.LLBCSharp.Generic.nodup_flatAbsIds hnodupAll

theorem length_keptImpMainIds_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_sub : ∀ tp r, (tp, r) ∈ (tps.filterMap fun tp =>
        if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))) → tp ∈ tps)
    {mainImpIds : List LLBCSharp.AbsId} {imps : List (TyParamDecl × LLBC.RegionVar)}
    (hlen : mainImpIds.length = imps.length)
    (hsub : ∀ p ∈ imps, p.1 ∈ tps) :
    (((mainImpIds.zip imps).filter (fun (_, (tp, _)) =>
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst).length =
    (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions)).length :=
  LeanDev.LLBCSharp.Generic.length_keptImpMainIds_eq hval himp_sub hlen hsub

theorem projOutputGenList_length_eq {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList tps Ω τs vs A P M) : vs.length = τs.length :=
  LeanDev.LLBCSharp.Generic.projOutputGenList_length_eq h

theorem buildGenAbsList_noWait_noEdge {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    {staticId : LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.waitsOn) ∧
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.edgeOutIds) :=
  LeanDev.LLBCSharp.Generic.buildGenAbsList_noWait_noEdge
    A_main P_pipe M_imp pipeVals impLinks hlenPipe hlenImp hnodupRegs hdisj

theorem filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (As : List GRegionAbs) (staticId : LLBCSharp.AbsId) (vs : List GVal)
    (hnoW : ∀ B ∈ As, staticId ∉ B.waitsOn)
    (hnoE : ∀ B ∈ As, staticId ∉ B.edgeOutIds) :
    let A_all := As ++ mkStaticOutGAbs staticId vs
    let keptAll := (A_all.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
    let keptAs := (As.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
    A_all.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptAll) =
      As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptAs) ++
        LLBCSharp.mkStaticOutAbs staticId (vs.map (substGValWith expandRefMut loanOf θ)) :=
  LeanDev.LLBCSharp.Generic.filterMap_substGRegionAbsWith?_append_mkStaticOutGAbs
    expandRefMut loanOf θ hnoImpStatic As staticId vs hnoW hnoE

theorem lowerFlatAbsMap_staticRegion
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj) :
    (lowerFlatAbsMap expandRefMut loanOf tps θ A M LLBCSharp.staticRegion).1 =
      (A LLBCSharp.staticRegion).1.map (substGValWith expandRefMut loanOf θ) :=
  LeanDev.LLBCSharp.Generic.lowerFlatAbsMap_staticRegion expandRefMut loanOf hval A M

theorem staticId_not_mem_flatAbsIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    staticId ∉ SubstInitFinal.flatAbsIds gfd θ absIds mainImpIds :=
  LeanDev.LLBCSharp.Generic.staticId_not_mem_flatAbsIds hdisj

end SubstInitFinal

end LeanDev.LLBCSharp.Generic


