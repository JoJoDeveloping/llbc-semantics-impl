import LeanDev.LLBCSharp.Generic.SubstTop

/-!
# 2-Tier Nested `&mut` in `T` — Core Substitution & Lowering (`Generic/SubstNestedTvarCore.lean`)

Companion module to `SubstCore.lean` and `SubstInitFinal.lean` supporting **2-tier nested
mutable references inside a type parameter `T`** (e.g. `T = &'2 mut (&'3 mut Int)`, or
`T = &'2 mut (&'3 mut Int, &'3 mut Int)`), alongside borrow-free type parameters (e.g. `U = Int`):

1. **`nestedTvarAbsId`**, **`ValidTySubstNested2`**, **`validTySubstNested2Bool`**, and
   **`FunDeclNested2SubstWF`** / **`funDeclNested2SubstWFBool`**.
2. **Value, Hole, & 3-Abstraction Lowering**:
   - Preserves generic `SymId`s directly (`innerSymOf := id`) while parameterizing outer
     `.refMut` loans by injective `(outerLoanOf : LLBCSharp.SymId → LLBC.Loan)`.
   - Borrow-free `.symB σ (.tvar α)` lowers to `.sym σ τs` and its implicit `main` abstraction
     erases to `[]`.
   - 2-tier nested `.symB σ (.tvar α)` (`θ α = .refMut ρ_out τ_in`, `τ_in.allRegions.eraseDups = [ρ_in]`)
     lowers to `.borrowMut (outerLoanOf σ) (.symB σ τ_in)`, and its implicit `main` abstraction `A`
     lowers to `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` at
     `[nestedTvarAbsId A.absId 0, nestedTvarAbsId A.absId 1, nestedTvarAbsId A.absId 2]`.
3. **Operational & `InitSym`/`FinalSym` Simulation**:
   - `ResolvePlaceGen`, `ReadPlaceGen`, `UpdatePlaceGen`, `CopyValGen`, `EvalOpGen`,
     `EvalRvalGen`, `ReorgGen` (`.refl` / `.trans`).
   - `InitExternGen` → `InitExternNested`, `ProjOutputGen` → `ProjOutputNested`,
     `InitSymGen` → `InitSym.mkNested`, `FinalSymGen` → `FinalSym.mkNested`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

/-! ## Section 1: `nestedTvarAbsId`, `ValidTySubstNested2`, & `FunDeclNested2SubstWF` -/

/-- Collision-free 3-way abstraction ID allocation (`k ∈ {0, 1, 2}`):
    - explicit / outer `main_{ρ_out}`: `k = 0`
    - inner `pipe_{ρ_in}`: `k = 1`
    - inner `main_{ρ_in}`: `k = 2`. -/
def nestedTvarAbsId (aid : LLBCSharp.AbsId) (k : Nat) : LLBCSharp.AbsId :=
  3 * aid + k

theorem nestedTvarAbsId_inj {a₁ a₂ k₁ k₂ : Nat} (hk₁ : k₁ < 3) (hk₂ : k₂ < 3)
    (h : nestedTvarAbsId a₁ k₁ = nestedTvarAbsId a₂ k₂) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  simp only [nestedTvarAbsId] at h
  change 3 * a₁ + k₁ = 3 * a₂ + k₂ at h
  exact ⟨by omega, by omega⟩

mutual
/-- Whether `τs` contains no borrow-bearing `.tvar α` (`tp.noBorrows = false`). -/
def noBorrowTvarInList (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => noBorrowTvarIn tps τ && noBorrowTvarInList tps τs

/-- Whether `s` contains no borrow-bearing `.tvar α` in its type arguments. -/
def noBorrowTvarInAdt (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => noBorrowTvarInList tps args

/-- Whether `τ` contains no borrow-bearing `.tvar α` (`tp.noBorrows = false`). -/
def noBorrowTvarIn (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noBorrowTvarIn tps τ₀ && noBorrowTvarIn tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => noBorrowTvarIn tps τ
  | .adt s => noBorrowTvarInAdt tps s
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => tp.noBorrows
    | none => false
end

/-- Restrict borrow-bearing `.tvar` occurrences to top-level or `.pair` positions. -/
def tvarTopOrPairOnly (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ => tvarTopOrPairOnly tps τ₀ && tvarTopOrPairOnly tps τ₁
  | .tvar _ => true
  | τ => noBorrowTvarIn tps τ

/-- Whether `τ` has no explicit nested mutable borrow `&mut τ_in` with `τ_in.hasBorrowsOf tps = true`. -/
def noExplicitNestedMut (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noExplicitNestedMut tps τ₀ && noExplicitNestedMut tps τ₁
  | .ref _ τ | .unsafeCell τ => noExplicitNestedMut tps τ
  | .refMut _ τ_in => !τ_in.hasBorrowsOf tps && noExplicitNestedMut tps τ_in
  | _ => true

mutual
/-- Whether `τs : GTyList` syntactically mentions type variable `α`. -/
def GTyList.containsTvar (α : TyVar) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.containsTvar α || τs.containsTvar α

/-- Whether `s : GAdtSpec` syntactically mentions type variable `α` in its type arguments. -/
def GAdtSpec.containsTvar (α : TyVar) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.containsTvar α

/-- Whether `τ : GTy` syntactically mentions type variable `α`. -/
def GTy.containsTvar (α : TyVar) : GTy → Bool
  | .bool | .int | .unit => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.containsTvar α || τ₁.containsTvar α
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ.containsTvar α
  | .adt s => s.containsTvar α
  | .tvar β => α == β
end

/-- Plain-`Prop` admissibility condition on `θ : TySubst` allowing each `tp ∈ tps` to be
    either borrow-free or a 2-tier nested mutable reference `&^ρ_out mut τ_in`. -/
def ValidTySubstNested2 (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar)
    (θ : TySubst) : Prop :=
  ∀ tp ∈ tps,
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    ( (τs.hasBorrows = false ∧ τs.noRefInRef = true ∧
        τs.isFlatSymForget = true ∧ τs.noRawPtrRegions = true) ∨
      (∃ ρ_out τ_in ρ_in,
        τs = .refMut ρ_out τ_in ∧
        τ_in.hasBorrows = true ∧
        τ_in.flatMut = true ∧
        τ_in.isFlatSymForget = true ∧
        τ_in.noRefInRef = true ∧
        τ_in.noRawPtrRegions = true ∧
        τ_in.containsRegion ρ_out = false ∧
        τ_in.allRegions.eraseDups = [ρ_in] ∧
        τ_in.nestedPairCleanAt ρ_in = true ∧
        LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some (LLBCSharp.eraseTyData τ_in)) ) ∧
    (tp.isCopy = true → τ.isCopy = true) ∧
    (tp.isFreeze = true → τ.isFreeze = true) ∧
    (tp.isSend = true → τ.isSend = true) ∧
    (tp.isSync = true → τ.isSync = true) ∧
    (tp.noBorrows = true → τs.hasBorrows = false) ∧
    (∀ ρ ∈ τs.allRegions, ρ ∉ fnRegions) ∧
    (∀ tp' ∈ tps, tp'.id ≠ tp.id →
      ∀ ρ ∈ τs.allRegions, ρ ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions) ∧
    τs.containsRegion LLBCSharp.staticRegion = false ∧
    (tp.isStatic = true → τs.nonStaticRegions = [])

/-- Decidable checker for `ValidTySubstNested2`. -/
def validTySubstNested2Bool (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar)
    (θ : TySubst) : Bool :=
  tps.all fun tp =>
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    let shapeOk :=
      if !τs.hasBorrows then
        τs.noRefInRef && τs.isFlatSymForget && τs.noRawPtrRegions
      else
        match τs with
        | .refMut ρ_out τ_in =>
          match τ_in.allRegions.eraseDups with
          | [ρ_in] =>
            τ_in.hasBorrows &&
            τ_in.flatMut &&
            τ_in.isFlatSymForget &&
            τ_in.noRefInRef &&
            τ_in.noRawPtrRegions &&
            !τ_in.containsRegion ρ_out &&
            τ_in.nestedPairCleanAt ρ_in &&
            (LLBCSharp.giveBackDataTy? [ρ_in] τ_in == some (LLBCSharp.eraseTyData τ_in))
          | _ => false
        | _ => false
    shapeOk &&
    (!tp.isCopy || τ.isCopy) &&
    (!tp.isFreeze || τ.isFreeze) &&
    (!tp.isSend || τ.isSend) &&
    (!tp.isSync || τ.isSync) &&
    (!tp.noBorrows || !τs.hasBorrows) &&
    τs.allRegions.all (fun ρ => !fnRegions.contains ρ) &&
    (tps.all fun tp' =>
      (tp'.id == tp.id) ||
      τs.allRegions.all (fun ρ => !(LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains ρ)) &&
    !τs.containsRegion LLBCSharp.staticRegion &&
    (!tp.isStatic || τs.nonStaticRegions.isEmpty)

theorem validTySubstNested2Bool_sound {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (h : validTySubstNested2Bool tps fnRegions θ = true) :
    ValidTySubstNested2 tps fnRegions θ := by
  intro tp htp
  simp only [validTySubstNested2Bool, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  have htp_ok := h tp htp
  rcases htp_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, hcp⟩, hfr⟩, hse⟩, hsy⟩, hnb⟩, hfn⟩, hdisj⟩, hnst⟩, hist⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnst, ?_⟩
  · by_cases hhb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false
    · simp only [eq_true hhb, ↓reduceIte, Bool.and_eq_true] at hshape
      exact .inl ⟨hhb, hshape.1.1, hshape.1.2, hshape.2⟩
    · simp only [eq_false hhb, ↓reduceIte] at hshape
      cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        rw [hτs] at hshape
        dsimp only at hshape
        cases hed : τ_in.allRegions.eraseDups with
        | nil => rw [hed] at hshape; contradiction
        | cons ρ_in tl =>
          cases tl with
          | nil =>
            rw [hed] at hshape
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hshape
            rcases hshape with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
            exact .inr ⟨ρ_out, τ_in, ρ_in, rfl, h1, h2, h3, h4, h5, h6, hed, h7, h8⟩
          | cons _ _ => rw [hed] at hshape; contradiction
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
        rw [hτs] at hshape; contradiction
  · intro hc; simp [hc] at hcp; exact hcp
  · intro hf; simp [hf] at hfr; exact hfr
  · intro hs; simp [hs] at hse; exact hse
  · intro hsy_; simp [hsy_] at hsy; exact hsy
  · intro hnb_; simp [hnb_] at hnb; exact hnb
  · intro ρ hρ hmem
    have hf := hfn ρ hρ
    rw [List.contains_iff_mem.mpr hmem] at hf
    cases hf
  · intro tp' htp' hne ρ hρ hmem
    rcases hdisj tp' htp' with heq | hd
    · exact absurd heq hne
    · have hf := hd ρ hρ
      rw [List.contains_iff_mem.mpr hmem] at hf
      cases hf
  · intro hst; simp [hst] at hist; exact hist

/-- Well-formedness of `(gfd, θ)` for Stage 1b 2-tier nested `&mut` in `T` lowering. -/
def FunDeclNested2SubstWF (gfd : GFunDecl) (θ : TySubst) : Prop :=
  ValidTySubstNested2 gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
  tvarIn gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
  explicitRegsIn gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, tvarTopOrPairOnly gfd.tyParams p.2 = true) ∧
  tvarTopOrPairOnly gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, noExplicitNestedMut gfd.tyParams p.2 = true) ∧
  noExplicitNestedMut gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
    (gfd.params.any (fun p => p.2.containsTvar tp.id) || gfd.retTy.containsTvar tp.id) = true) ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.outlivesRegions = []) ∧
  (∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = []) ∧
  (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTys = [] ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
   fd.nestedInnerRegions ≠ [] ∧
   LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = true) ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  (gfd.tyParams.all fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
  (implicitRegsGen gfd.tyParams).contains LLBCSharp.staticRegion = false ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

/-- Decidable checker for `FunDeclNested2SubstWF`. -/
def funDeclNested2SubstWFBool (gfd : GFunDecl) (θ : TySubst) : Bool :=
  validTySubstNested2Bool gfd.tyParams gfd.regions θ &&
  (gfd.tyParams.map TyParamDecl.id).Nodup &&
  gfd.tyParams.all (fun tp => tp.noBorrows || tp.implicitRegion.isSome) &&
  gfd.tyParams.all (fun tp => !tp.noBorrows || tp.implicitRegion.isNone) &&
  gfd.tyParams.all (fun tp => match tp.implicitRegion with
    | none => true | some r_tp => !gfd.regions.contains r_tp) &&
  gfd.tyParams.all (fun tp => gfd.tyParams.all (fun tp' =>
    (tp'.id == tp.id) || !tp.implicitRegion.isSome || (tp'.implicitRegion != tp.implicitRegion))) &&
  gfd.params.all (fun p => tvarIn gfd.tyParams p.2) &&
  tvarIn gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => explicitRegsIn gfd.regions p.2) &&
  explicitRegsIn gfd.regions gfd.retTy &&
  gfd.params.all (fun p => tvarTopOrPairOnly gfd.tyParams p.2) &&
  tvarTopOrPairOnly gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => noExplicitNestedMut gfd.tyParams p.2) &&
  noExplicitNestedMut gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => adtTyArgsNoBorrows gfd.tyParams p.2) &&
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    !(LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows ||
    gfd.params.any (fun p => p.2.containsTvar tp.id) || gfd.retTy.containsTvar tp.id) &&
  gfd.outlives.isEmpty &&
  gfd.tyParams.all (fun tp => tp.noBorrows || tp.outlivesRegions.isEmpty) &&
  gfd.implicitRegions.all (fun p => (gfd.outerRegionsOfImplicit p.2).isEmpty) &&
  (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTys.isEmpty &&
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
   !fd.nestedInnerRegions.isEmpty &&
   LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy) &&
  !gfd.regions.contains LLBCSharp.staticRegion &&
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) &&
  !(implicitRegsGen gfd.tyParams).contains LLBCSharp.staticRegion &&
  gfd.params.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.locals.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.retTy.staticShapeOkOf gfd.tyParams &&
  gfd.body.staticShapeOkOf gfd.tyParams

theorem funDeclNested2SubstWF_of_bool {gfd : GFunDecl} {θ : TySubst}
    (hb : funDeclNested2SubstWFBool gfd θ = true := by decide) :
    FunDeclNested2SubstWF gfd θ := by
  have hb_tpOut : (gfd.tyParams.all fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true := by
    simp only [funDeclNested2SubstWFBool, Bool.and_eq_true] at hb
    exact hb.1.1.1.1.1.2
  simp only [funDeclNested2SubstWFBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    beq_iff_eq, bne_iff_ne] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hval, hnd⟩, h1⟩, h2⟩, h3⟩, h4⟩,
    h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩,
    ⟨h20, h21⟩⟩, h22⟩, _⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩
  refine ⟨validTySubstNested2Bool_sound hval, hnd, ?_, ?_, ?_, ?_,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, h16, ?_, h18, h19,
    ⟨List.isEmpty_eq_false_iff.mp h20, h21⟩, h22, hb_tpOut, h24, h25, h26, h27, h28⟩
  · intro tp htp hnb
    rcases h1 tp htp with hnb_t | his
    · cases hnb.symm.trans hnb_t
    · exact Option.isSome_iff_exists.mp his
  · intro tp htp hnb
    rcases h2 tp htp with hnb_f | hnone
    · cases hnb.symm.trans hnb_f
    · exact Option.isNone_iff_eq_none.mp hnone
  · intro tp htp r_tp hr hmem
    have htp3 := h3 tp htp
    have hmc : gfd.regions.contains r_tp = true := List.contains_iff_mem.mpr hmem
    rw [hr] at htp3; dsimp only at htp3; rw [hmc] at htp3; cases htp3
  · intro tp htp tp' htp' hne his heq
    rcases h4 tp htp tp' htp' with (ha | ha) | ha
    · exact hne ha
    · exact Bool.false_ne_true (ha.symm.trans his)
    · exact ha heq
  · intro tp htp hnb hbor
    rcases h15 tp htp with ((ha | ha) | ha) | ha
    · cases hnb.symm.trans ha
    · cases hbor.symm.trans ha
    · simp [ha]
    · simp [ha]
  · intro tp htp hnb
    rcases h17 tp htp with ha | ha
    · cases hnb.symm.trans ha
    · exact ha

/-! ### Pure `ValidTySubstNested2` Type & Region Helpers -/

theorem ValidTySubstNested2.shape_cases {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    let τs := LLBCSharp.toSymbolicTy (θ tp.id)
    (τs.hasBorrows = false ∧ τs.noRefInRef = true ∧
      τs.isFlatSymForget = true ∧ τs.noRawPtrRegions = true ∧ τs.allRegions = []) ∨
    (∃ ρ_out τ_in ρ_in,
      τs = .refMut ρ_out τ_in ∧
      τ_in.hasBorrows = true ∧
      τ_in.flatMut = true ∧
      τ_in.isFlatSymForget = true ∧
      τ_in.noRefInRef = true ∧
      τ_in.noRawPtrRegions = true ∧
      τ_in.containsRegion ρ_out = false ∧
      τ_in.allRegions.eraseDups = [ρ_in] ∧
      τ_in.nestedPairCleanAt ρ_in = true ∧
      LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some (LLBCSharp.eraseTyData τ_in)) := by
  rcases (hval tp htp).1 with ⟨hb, hnr, hfg, hrp⟩ | ⟨ρ_out, τ_in, ρ_in, h⟩
  · exact .inl ⟨hb, hnr, hfg, hrp, SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false hb⟩
  · exact .inr ⟨ρ_out, τ_in, ρ_in, h⟩

theorem ValidTySubstNested2.noRefInRef {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).noRefInRef = true := by
  rcases (hval tp htp).1 with ⟨_, hnr, _, _⟩ | ⟨ρ_out, τ_in, ρ_in, hτ, _, _, _, hnr, _⟩
  · exact hnr
  · rw [hτ]; exact hnr

theorem ValidTySubstNested2.noRawPtrRegions {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).noRawPtrRegions = true := by
  rcases (hval tp htp).1 with ⟨_, _, _, hnr⟩ | ⟨ρ_out, τ_in, ρ_in, hτ, _, _, _, _, hnr, _⟩
  · exact hnr
  · rw [hτ]; exact hnr

theorem ValidTySubstNested2.isFlatSymForget {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).isFlatSymForget = true := by
  rcases (hval tp htp).1 with ⟨_, _, hfg, _⟩ | ⟨ρ_out, τ_in, ρ_in, hτ, _⟩
  · exact hfg
  · rw [hτ]; rfl

theorem ValidTySubstNested2.hasBorrows_false_of_noBorrows {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    (hnb : tp.noBorrows = true) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false :=
  (hval tp htp).2.2.2.2.2.1 hnb

theorem ValidTySubstNested2.isCopy_of_isCopy {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    (hc : tp.isCopy = true) :
    (θ tp.id).isCopy = true :=
  (hval tp htp).2.1 hc

theorem ValidTySubstNested2.disjoint_fnRegions {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    ρ ∉ fnRegs :=
  (hval tp htp).2.2.2.2.2.2.1 ρ hρ

theorem ValidTySubstNested2.disjoint_params {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp tp' : TyParamDecl} (htp : tp ∈ tps)
    (htp' : tp' ∈ tps) (hne : tp'.id ≠ tp.id)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    ρ ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions :=
  (hval tp htp).2.2.2.2.2.2.2.1 tp' htp' hne ρ hρ

theorem ValidTySubstNested2.not_containsStatic {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
  (hval tp htp).2.2.2.2.2.2.2.2.1

theorem ValidTySubstNested2.isStatic_nonStaticRegions_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    (hst : tp.isStatic = true) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions = [] :=
  (hval tp htp).2.2.2.2.2.2.2.2.2 hst

theorem ValidTySubstNested2.nonStaticRegions_eq_allRegions {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions =
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
  LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)

theorem substGTySym_staticShapeOk_nested2 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ)
    {τ : GTy} (h : τ.staticShapeOkOf tps = true) :
    (substGTySym θ τ).staticShapeOk = true :=
  substGTySym_staticShapeOk_of_tp tps θ
    (fun _ htp => LLBCSharp.Ty.staticShapeOk_of_containsStatic_false (hval.not_containsStatic htp))
    (fun _ htp => hval.noRawPtrRegions htp)
    (fun _ htp => hval.hasBorrows_false_of_noBorrows htp)
    (fun _ htp _ => hval.not_containsStatic htp) h

theorem FunDeclNested2SubstWF.regionsStaticWF {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = Bool.true := by
  rcases hwf with ⟨hval, _, _, _, _, _, hparamTvars, hretTvars, hparamExp, hretExp,
    _, _, _, _, _, _, _, houtlives, _, _, _, _,
    hnoStaticReg, htpOutlStatic, _, hparamShape, hlocalShape, hretShape, hbodyShape⟩
  exact SubstInitFinal.regionsStaticWF_substGFunDecl_of_tp gfd θ hnoStaticReg
    (by simp [houtlives]) htpOutlStatic hparamTvars hretTvars hparamExp hretExp
    hparamShape hlocalShape hretShape hbodyShape
    (fun _ h => substGTySym_staticShapeOk_nested2 hval h)

theorem FunDeclNested2SubstWF.noImpStatic {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
  rcases hwf with ⟨_, _, _, hnoBor_imp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hnoImpRegs, _, _, _, _⟩
  rw [List.all_eq_true]
  intro tp htp
  rw [bne_iff_ne]
  intro heq
  cases hnb : tp.noBorrows with
  | true =>
    rw [hnoBor_imp tp htp hnb] at heq; cases heq
  | false =>
    have hm : LLBCSharp.staticRegion ∈ implicitRegsGen gfd.tyParams :=
      List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, heq]⟩
    rw [List.contains_iff_mem.mpr hm] at hnoImpRegs; cases hnoImpRegs

theorem ValidTySubstNested2.nested2_mem_eraseDups_iff {τ_in : LLBCSharp.Ty} {ρ_in r : LLBC.RegionVar}
    (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    r ∈ τ_in.allRegions ↔ r = ρ_in := by
  rw [← List.mem_eraseDups (a := r), hed, List.mem_singleton]

theorem ValidTySubstNested2.nested2_containsRegion_iff {τ_in : LLBCSharp.Ty} {ρ_in r : LLBC.RegionVar}
    (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    τ_in.containsRegion r = true ↔ r = ρ_in := by
  rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
    ValidTySubstNested2.nested2_mem_eraseDups_iff hed]

theorem ValidTySubstNested2.nested2_regions_ne {ρ_out : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    {ρ_in : LLBC.RegionVar} (hno : τ_in.containsRegion ρ_out = false)
    (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    ρ_out ≠ ρ_in := by
  intro heq
  subst heq
  have hc : τ_in.containsRegion ρ_out = true :=
    (ValidTySubstNested2.nested2_containsRegion_iff hed).mpr rfl
  rw [hno] at hc
  cases hc

private theorem toSymbolicTy_isCopy_eq_n2 (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).isCopy = τ.isCopy := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | adt s => cases s; rfl

theorem substGTySym_isCopy_of_isCopyOf_nested2 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isCopyOf tps = true → (substGTySym θ τ).isCopy = true
  | .bool, _ | .int, _ | .unit, _ | .ref _ _, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf_nested2 hval h.1,
      substGTySym_isCopy_of_isCopyOf_nested2 hval h.2]
  | .sum _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf_nested2 hval h.1,
      substGTySym_isCopy_of_isCopyOf_nested2 hval h.2]
  | .refMut _ _, h | .unsafeCell _, h | .adt _, h => by simp [GTy.isCopyOf] at h
  | .tvar α, h => by
    dsimp only [GTy.isCopyOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
      rw [← heq]
      simpa [substGTySym, substGTy, toSymbolicTy_isCopy_eq_n2] using
        hval.isCopy_of_isCopy hmem h

private theorem toSymbolicTy_hasBorrows_eq_n2 (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows] using ih
  | adt _ => rfl

mutual
private theorem substGTyList_hasBorrows_false_nested2 (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {args : GTyList}, args.hasBorrowsOf tps = false →
      LLBC.TyList.hasBorrows (substGTyList θ args) = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h.1
    have htl := substGTyList_hasBorrows_false_nested2 θ hval h.2
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    exact ⟨by simpa [substGTySym, toSymbolicTy_hasBorrows_eq_n2] using hhd, htl⟩

private theorem substGAdtSpec_hasBorrows_false_nested2 (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {s : GAdtSpec}, s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).hasBorrows = false
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hargs := substGTyList_hasBorrows_false_nested2 θ hval h.2
    rw [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq]
    simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.isEmpty_iff.mp h.1, hargs]

theorem substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → (substGTySym θ τ).hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h.1,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h.2]
  | .sum _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h.1,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows] using
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval h
  | .adt s, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using
      substGAdtSpec_hasBorrows_false_nested2 θ hval h
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
      rw [← heq]
      exact hval.hasBorrows_false_of_noBorrows hmem h
end

mutual
theorem substGTyList_hasBorrows_of_noBorrowTvarInList {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {l : GTyList}, noBorrowTvarInList tps l = true →
      LLBC.TyList.hasBorrows (substGTyList θ l) = l.hasBorrowsOf tps
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [noBorrowTvarInList, Bool.and_eq_true] at h
    have hhd := substGTySym_hasBorrows_of_noBorrowTvarIn hval h.1
    have htl := substGTyList_hasBorrows_of_noBorrowTvarInList hval h.2
    simp only [substGTyList, LLBC.TyList.hasBorrows, GTyList.hasBorrowsOf]
    have hhd' : (substGTy θ hd).hasBorrows = hd.hasBorrowsOf tps := by
      rw [← toSymbolicTy_hasBorrows_eq_n2]
      exact hhd
    rw [hhd', htl]

theorem substGAdtSpec_hasBorrows_of_noBorrowTvarInAdt {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {s : GAdtSpec}, noBorrowTvarInAdt tps s = true →
      (substGAdtSpec θ s).hasBorrows = s.hasBorrowsOf tps
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [noBorrowTvarInAdt] at h
    have hargs := substGTyList_hasBorrows_of_noBorrowTvarInList hval h
    simp [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, GAdtSpec.hasBorrowsOf, hargs]

theorem substGTySym_hasBorrows_of_noBorrowTvarIn {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {τ : GTy}, noBorrowTvarIn tps τ = true →
      (substGTySym θ τ).hasBorrows = τ.hasBorrowsOf tps
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .refMut _ _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [noBorrowTvarIn, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows, GTy.hasBorrowsOf,
      substGTySym_hasBorrows_of_noBorrowTvarIn hval h.1,
      substGTySym_hasBorrows_of_noBorrowTvarIn hval h.2]
  | .sum τ₀ τ₁, h => by
    simp only [noBorrowTvarIn, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows, GTy.hasBorrowsOf,
      substGTySym_hasBorrows_of_noBorrowTvarIn hval h.1,
      substGTySym_hasBorrows_of_noBorrowTvarIn hval h.2]
  | .unsafeCell τ, h => by
    simp only [noBorrowTvarIn] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows, GTy.hasBorrowsOf] using
      substGTySym_hasBorrows_of_noBorrowTvarIn hval h
  | .adt s, h => by
    simp only [noBorrowTvarIn] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      GTy.hasBorrowsOf] using substGAdtSpec_hasBorrows_of_noBorrowTvarInAdt hval h
  | .tvar α, h => by
    dsimp only [noBorrowTvarIn] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      rw [hf] at h
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      have hnb := hval.hasBorrows_false_of_noBorrows hmem h
      rw [heq] at hnb
      simp only [GTy.hasBorrowsOf, hf, h, Bool.not_true]
      exact hnb
end


/-! ## Section 2: 2-Tier Nested Value, Hole, 3-Abstraction, & State Lowering -/

section ValueAndStateLowering

/-- Lower `.symB σ τ` from concrete substituted type `τs := substGTySym θ τ`. -/
def substSymBNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) : LLBCSharp.Ty → LLBCSharp.Val
  | .refMut ρ_out τ_in =>
    if τ_in.hasBorrows then
      .borrowMut (outerLoanOf σ) (.symB σ τ_in)
    else
      .symB σ (.refMut ρ_out τ_in)
  | .bool => if LLBCSharp.Ty.bool.hasBorrows then .symB σ .bool else .sym σ .bool
  | .int => if LLBCSharp.Ty.int.hasBorrows then .symB σ .int else .sym σ .int
  | .unit => if LLBCSharp.Ty.unit.hasBorrows then .symB σ .unit else .sym σ .unit
  | .rawPtr τ => if (LLBCSharp.Ty.rawPtr τ).hasBorrows then .symB σ (.rawPtr τ) else .sym σ (.rawPtr τ)
  | .pair τ₀ τ₁ =>
    if (LLBCSharp.Ty.pair τ₀ τ₁).hasBorrows then .symB σ (.pair τ₀ τ₁) else .sym σ (.pair τ₀ τ₁)
  | .sum τ₀ τ₁ =>
    if (LLBCSharp.Ty.sum τ₀ τ₁).hasBorrows then .symB σ (.sum τ₀ τ₁) else .sym σ (.sum τ₀ τ₁)
  | .ref ρ τ =>
    if (LLBCSharp.Ty.ref ρ τ).hasBorrows then .symB σ (.ref ρ τ) else .sym σ (.ref ρ τ)
  | .unsafeCell τ =>
    if (LLBCSharp.Ty.unsafeCell τ).hasBorrows then .symB σ (.unsafeCell τ) else .sym σ (.unsafeCell τ)
  | .adt s =>
    if (LLBCSharp.Ty.adt s).hasBorrows then .symB σ (.adt s) else .sym σ (.adt s)

/-- Lower a `GVal` under `θ` using `outerLoanOf` for 2-tier nested `.tvar`s (`innerSymOf := id`).
    - Borrow-free `.symB σ τ` lowers to `.sym σ (substGTySym θ τ)`.
    - 2-tier nested `.symB σ τ` (`θ τ = .refMut ρ_out τ_in`, `τ_in.hasBorrows = true`)
      lowers to `.borrowMut (outerLoanOf σ) (.symB σ τ_in)`.
    - Explicit borrow-bearing `.symB σ τ` (e.g. `.refMut ρ Int` or `.ref ρ Int`) stays `.symB σ τs`. -/
def substGValNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) : GVal → LLBCSharp.Val
  | .lit l => .lit (LLBCSharp.toSymbolicLit l)
  | .unit => .unit
  | .bot τ => .bot (substGTySym θ τ)
  | .ignored τ => .ignored (substGTySym θ τ)
  | .pair v₀ v₁ =>
    .pair (substGValNested2 outerLoanOf θ v₀) (substGValNested2 outerLoanOf θ v₁)
  | .left v τ₁ => .left (substGValNested2 outerLoanOf θ v) (substGTySym θ τ₁)
  | .right τ₀ v => .right (substGValNested2 outerLoanOf θ v) (substGTySym θ τ₀)
  | .sym σ τ => .sym σ (substGTySym θ τ)
  | .symB σ τ => substSymBNested2 outerLoanOf σ (substGTySym θ τ)
  | .borrowMut ℓ v => .borrowMut ℓ (substGValNested2 outerLoanOf θ v)
  | .loanMut ℓ τ => .loanMut ℓ (substGTySym θ τ)
  | .borrowShr ℓ τ => .borrowShr ℓ (substGTySym θ τ)
  | .loanShr ℓ v => .loanShr ℓ (substGValNested2 outerLoanOf θ v)
  | .resBorrowMut ℓ τ => .borrowRes ℓ (substGTySym θ τ)

/-- Lower a rooted `GHole` into `LLBCSharp.Hole`, mapping explicit abstraction IDs via
    `nestedTvarAbsId · 0`. -/
def substGHoleNested2 : GHole → LLBCSharp.Hole
  | .inVar x h => substGValHole (.id x) h
  | .inAbs aid idx h => substGValHole (.abs (nestedTvarAbsId aid 0) idx) h
  | _ => .id (.unnamed 0)

/-- Outer-tier `main_{ρ_out}` value entries emitted from an implicit `GRegionAbs` projector. -/
def nested2OuterVal (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (τ_in : LLBCSharp.Ty) :
    GAbsProj → List LLBCSharp.Val
  | .projBorrows σ _ _ => [.borrowMut (outerLoanOf σ) (.ignored τ_in)]
  | .projLoans σ _ _ => [.loanMut (outerLoanOf σ) τ_in]
  | _ => []

/-- Middle-tier `pipe_{ρ_in}` projector entries emitted from an implicit `GRegionAbs` projector. -/
def nested2PipeProj (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (τ_in : LLBCSharp.Ty)
    (ρ_in : LLBC.RegionVar) : GAbsProj → List LLBCSharp.AbsProj
  | .projBorrows σ _ _ => [.pendingProjLoans (outerLoanOf σ) τ_in [ρ_in]]
  | .projLoans σ _ _ => [.pendingProjBorrows (outerLoanOf σ) τ_in [ρ_in]]
  | _ => []

/-- Inner-tier `main_{ρ_in}` projector entries emitted from an implicit `GRegionAbs` projector. -/
def nested2MainProj (τ_in : LLBCSharp.Ty) (ρ_in : LLBC.RegionVar) :
    GAbsProj → List LLBCSharp.AbsProj
  | .projBorrows σ _ _ => [.projBorrows σ τ_in [ρ_in]]
  | .projLoans σ _ _ => [.projLoans σ τ_in [ρ_in]]
  | _ => []

/-- Lower a single generic `GRegionAbs` into zero (borrow-free implicit), one (explicit), or
    three (`[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` for 2-tier nested implicit) concrete
    `LLBCSharp.RegionAbs`s. -/
def substGRegionAbsListNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) : List LLBCSharp.RegionAbs :=
  if A.isImplicit then
    match A.regions with
    | [r_tp] =>
      match tps.find? (fun tp => !tp.noBorrows && (tp.implicitRegion == some r_tp)) with
      | some tp =>
        match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut ρ_out τ_in =>
          if τ_in.hasBorrows then
            match τ_in.allRegions.eraseDups with
            | [ρ_in] =>
              let id₀ := nestedTvarAbsId A.absId 0
              let id₁ := nestedTvarAbsId A.absId 1
              let id₂ := nestedTvarAbsId A.absId 2
              [ { absId := id₀
                  regions := [ρ_out]
                  vals := A.projs.flatMap (nested2OuterVal outerLoanOf τ_in)
                  projs := []
                  waitsOn := []
                  edgeOutTys := [(id₁, [])]
                  noPureShr := A.noPureShr },
                { absId := id₁
                  regions := [ρ_in]
                  vals := []
                  projs := A.projs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)
                  waitsOn := [id₀]
                  edgeOutTys := [(id₂, [])]
                  noPureShr := A.noPureShr },
                { absId := id₂
                  regions := [ρ_in]
                  vals := []
                  projs := A.projs.flatMap (nested2MainProj τ_in ρ_in)
                  waitsOn := [id₁]
                  edgeOutTys := []
                  noPureShr := A.noPureShr } ]
            | _ => []
          else []
        | _ => []
      | none => []
    | _ => []
  else
    [ { absId := nestedTvarAbsId A.absId 0
        regions := A.regions
        vals := A.vals.map (substGValNested2 outerLoanOf θ)
        projs := A.projs.filterMap (substGAbsProj? tps θ)
        waitsOn := A.waitsOn.map (nestedTvarAbsId · 0)
        edgeOutTys := A.edgeOutIds.map (fun wid => (nestedTvarAbsId wid 0, []))
        noPureShr := A.noPureShr } ]

/-- Helper matching `substGStateNested2`'s environment fold. -/
private def lowerGEnvNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) : LLBCSharp.Env :=
  env.foldr (fun (id, v) m =>
      Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id (substGValNested2 outerLoanOf θ v))
    (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))

/-- Lower a `GState` into `LLBCSharp.State` under 2-tier nested `tvar` substitution. -/
def substGStateNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  { env := lowerGEnvNested2 outerLoanOf θ Ω.env
    abs := Ω.abs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ) }

/-- Shape invariant on `Ω.abs` maintained throughout straight-line 2-tier nested execution:
    - Every implicit `A ∈ Ω.abs` has `A.vals = []`, `A.waitsOn = []`, `A.edgeOutIds = []`,
      single region `[r_tp]` of some borrow-bearing `tp ∈ tps`, and all projectors in
      `A.projs` target `.tvar tp.id` at `[r_tp]`.
    - Every explicit `A ∈ Ω.abs` has `A.waitsOn = []`, `A.edgeOutIds = []`, and
      `noBorrowTvarIn tps p.ty = true` for all `p ∈ A.projs`. -/
def ValidAbsShapeNested2 (tps : List TyParamDecl) (Ω : GState) : Prop :=
  (tps.map TyParamDecl.id).Nodup ∧
  (∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
    tp₁.noBorrows = false → tp₁.implicitRegion = some r →
    tp₂.noBorrows = false → tp₂.implicitRegion = some r → tp₁ = tp₂) ∧
  ∀ A ∈ Ω.abs,
    if A.isImplicit then
      A.vals = [] ∧ A.waitsOn = [] ∧ A.edgeOutIds = [] ∧
      ∃ tp ∈ tps, ∃ r_tp,
        tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧ A.regions = [r_tp] ∧
        ∀ p ∈ A.projs, p.ty = .tvar tp.id ∧ p.regions = [r_tp]
    else
      A.waitsOn = [] ∧ A.edgeOutIds = [] ∧
      ∀ p ∈ A.projs, noBorrowTvarIn tps p.ty = true

/-- All loans explicitly occurring in `Ω` are avoided by `outerLoanOf`. -/
def ExplicitLoansDisjoint (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (Ω : GState) : Prop :=
  ∀ σ ℓ, Ω.containsLoan ℓ → outerLoanOf σ ≠ ℓ

/-! ### Value Coherence Lemmas -/

private theorem substSymBNested2_ty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    LLBCSharp.EqUpToRegions (substSymBNested2 outerLoanOf σ τs).ty τs := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;>
    simp [LLBCSharp.Val.ty] <;> first | exact .refl _ | exact .refMut _ _ (.refl _)

private theorem substSymBNested2_hasOuterLoan (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).hasOuterLoan = false := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_canTakeMutBor (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).canTakeMutBor = true := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_canTakeImmBor (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).canTakeImmBor = true := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_canEndMutBor (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).canEndMutBor = true := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_isBot (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).isBot = false := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_stripLoans (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).stripLoans = substSymBNested2 outerLoanOf σ τs := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_containsSym (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ' σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ' τs).containsSym σ = (σ == σ') := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_containsLoan_iff (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).containsLoan ℓ = true → outerLoanOf σ = ℓ := by
  intro h
  cases τs with
  | refMut ρ_out τ_in =>
    dsimp [substSymBNested2] at h
    split at h
    · simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
      rcases h with heq | hbot
      · exact (beq_iff_eq.mp heq).symm
      · cases hbot
    · cases h
  | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    dsimp [substSymBNested2] at h
    split at h <;> cases h

private theorem substSymBNested2_containsBorrowShrRes_false
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).containsBorrowShrRes ℓ = false := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_containsLoanShr_false
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).containsLoanShr ℓ = false := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_containsLoanMut_false
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).containsLoanMut ℓ = false := by
  cases τs <;> dsimp [substSymBNested2] <;> split <;> rfl

private theorem substSymBNested2_containsBorrowMut_false
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ : LLBC.Loan) (hne : outerLoanOf σ ≠ ℓ) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).containsBorrowMut ℓ = false := by
  cases τs with
  | refMut ρ_out τ_in =>
    dsimp [substSymBNested2]
    split
    · simp [LLBCSharp.Val.containsBorrowMut, beq_false_of_ne hne.symm]
    · rfl
  | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    dsimp [substSymBNested2]; split <;> rfl

private theorem substSymBNested2_substLoan_of_ne
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (ℓ_new ℓ_old : LLBC.Loan) (hne : outerLoanOf σ ≠ ℓ_old)
    (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).substLoan ℓ_new ℓ_old =
      substSymBNested2 outerLoanOf σ τs := by
  cases τs with
  | refMut ρ_out τ_in =>
    dsimp [substSymBNested2]
    split
    · simp [LLBCSharp.Val.substLoan, beq_false_of_ne hne]
    · rfl
  | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    dsimp [substSymBNested2]; split <;> rfl

private theorem substSymBNested2_substSymB_of_ne
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ σ_new σ_old : LLBCSharp.SymId) (hne : σ ≠ σ_old) (τs : LLBCSharp.Ty) :
    (substSymBNested2 outerLoanOf σ τs).substSymB σ_new σ_old =
      substSymBNested2 outerLoanOf σ τs := by
  cases τs with
  | refMut ρ_out τ_in =>
    dsimp [substSymBNested2]
    split
    · simp [LLBCSharp.Val.substSymB, beq_false_of_ne hne]
    · simp [LLBCSharp.Val.substSymB, beq_false_of_ne hne]
  | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    dsimp [substSymBNested2]; split <;> simp [LLBCSharp.Val.substSymB, beq_false_of_ne hne]

theorem substGValNested2_ty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal,
      LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ v).ty (substGTySym θ v.ty)
  | .lit l => by cases l <;> exact .refl _
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _
  | .sym _ _ => by
    simp [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_unit,
      substGTySym_ref, substGTySym_refMut] <;> exact .refl _
  | .pair v₀ v₁ => by
    simpa [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_pair] using
      LLBCSharp.EqUpToRegions.pair
        (substGValNested2_ty outerLoanOf θ v₀) (substGValNested2_ty outerLoanOf θ v₁)
  | .left v τ₁ => by
    simpa [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum] using
      LLBCSharp.EqUpToRegions.sum (substGValNested2_ty outerLoanOf θ v) (.refl _)
  | .right τ₀ v => by
    simpa [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum] using
      LLBCSharp.EqUpToRegions.sum (.refl _) (substGValNested2_ty outerLoanOf θ v)
  | .borrowMut _ v => by
    simpa [substGValNested2, LLBCSharp.Val.ty, GVal.ty, substGTySym_refMut] using
      LLBCSharp.EqUpToRegions.refMut _ _ (substGValNested2_ty outerLoanOf θ v)
  | .loanShr _ v => substGValNested2_ty outerLoanOf θ v
  | .symB σ τ => substSymBNested2_ty outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_sizeof_of_sizeEq (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} {τ : GTy} (h : sizeEqBool v.ty τ = true) :
    (substGValNested2 outerLoanOf θ v).sizeof = (substGTySym θ τ).sizeof := by
  have heq := (LLBCSharp.sizeof_eq_of_eqUpToRegions (substGValNested2_ty outerLoanOf θ v)).trans
    (sizeof_substGTySym_eq_of_sizeEq (sizeEqBool_sound h) θ)
  simpa [LLBCSharp.Val.sizeof_ty] using heq

theorem substGValNested2_sizeof_ty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (v : GVal) :
    (substGValNested2 outerLoanOf θ v).sizeof = (substGTySym θ v.ty).sizeof := by
  simpa [LLBCSharp.Val.sizeof_ty] using
    LLBCSharp.sizeof_eq_of_eqUpToRegions (substGValNested2_ty outerLoanOf θ v)

theorem substGValNested2_hasOuterLoan (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, (substGValNested2 outerLoanOf θ v).hasOuterLoan = v.hasOuterLoan
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .loanShr _ _ | .resBorrowMut _ _ => rfl
  | .borrowMut _ _ | .borrowShr _ _ => rfl
  | .left v _ | .right _ v =>
    substGValNested2_hasOuterLoan outerLoanOf θ v
  | .pair v₀ v₁ => by
    simp [substGValNested2, LLBCSharp.Val.hasOuterLoan, GVal.hasOuterLoan,
      substGValNested2_hasOuterLoan outerLoanOf θ v₀,
      substGValNested2_hasOuterLoan outerLoanOf θ v₁]
  | .symB σ τ => substSymBNested2_hasOuterLoan outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_canMove (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, v.canMove = true → (substGValNested2 outerLoanOf θ v).canMove = true
  | .lit _ | .unit | .borrowShr _ _ | .sym _ _ => fun _ => rfl
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .resBorrowMut _ _ | .ignored _ => fun h => by
    cases h
  | .left v _ | .right _ v | .borrowMut _ v => fun h => by
    simpa [substGValNested2, LLBCSharp.Val.canTakeMutBor, GVal.canMove] using
      substGValNested2_canMove outerLoanOf θ v h
  | .pair v₀ v₁ => fun h => by
    simp only [GVal.canMove, Bool.and_eq_true] at h
    have h₀ := substGValNested2_canMove outerLoanOf θ v₀ h.1
    have h₁ := substGValNested2_canMove outerLoanOf θ v₁ h.2
    simp [substGValNested2, LLBCSharp.Val.canTakeMutBor] at h₀ h₁ ⊢
    exact ⟨h₀, h₁⟩
  | .symB σ τ => fun _ => substSymBNested2_canTakeMutBor outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_canTakeImmBor (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, v.canTakeImmBor = true → (substGValNested2 outerLoanOf θ v).canTakeImmBor = true
  | .lit _ | .unit | .borrowShr _ _ | .sym _ _ => fun _ => rfl
  | .bot _ | .loanMut _ _ | .resBorrowMut _ _ | .ignored _ => fun h => by cases h
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => fun h => by
    simpa [substGValNested2, LLBCSharp.Val.canTakeImmBor, GVal.canTakeImmBor] using
      substGValNested2_canTakeImmBor outerLoanOf θ v h
  | .pair v₀ v₁ => fun h => by
    simp only [GVal.canTakeImmBor, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.canTakeImmBor,
      substGValNested2_canTakeImmBor outerLoanOf θ v₀ h.1,
      substGValNested2_canTakeImmBor outerLoanOf θ v₁ h.2]
  | .symB σ τ => fun _ => substSymBNested2_canTakeImmBor outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_canEndMutBor (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, v.canEndMutBor = true → (substGValNested2 outerLoanOf θ v).canEndMutBor = true
  | .lit _ | .unit | .bot _ | .borrowShr _ _ | .sym _ _ => fun _ => rfl
  | .loanMut _ _ | .loanShr _ _ | .resBorrowMut _ _ | .ignored _ => fun h => by cases h
  | .left v _ | .right _ v | .borrowMut _ v => fun h => by
    simpa [substGValNested2, LLBCSharp.Val.canEndMutBor, GVal.canEndMutBor] using
      substGValNested2_canEndMutBor outerLoanOf θ v h
  | .pair v₀ v₁ => fun h => by
    simp only [GVal.canEndMutBor, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.canEndMutBor,
      substGValNested2_canEndMutBor outerLoanOf θ v₀ h.1,
      substGValNested2_canEndMutBor outerLoanOf θ v₁ h.2]
  | .symB σ τ => fun _ => substSymBNested2_canEndMutBor outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_canOverwriteInAssign (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} (h : v.canOverwriteInAssign = true) :
    (substGValNested2 outerLoanOf θ v).canOverwriteInAssign = true := by
  have hol : v.hasOuterLoan = false := GVal.hasOuterLoan_false_of_canEndMutBor h
  simp [LLBCSharp.Val.canOverwriteInAssign, substGValNested2_hasOuterLoan outerLoanOf θ v, hol]

theorem substGValNested2_isBot (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, (substGValNested2 outerLoanOf θ v).isBot = v.isBot
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ | .pair _ _ | .left _ _ | .right _ _
  | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => substSymBNested2_isBot outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_isPlainVal_of_isPlain (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (_hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ v : GVal, v.isPlain tps = true →
      (substGValNested2 outerLoanOf θ v).isPlainVal = true := by
  intro v
  induction v with
  | lit l => intro _; cases l <;> rfl
  | unit => intro _; rfl
  | left v _ ih => exact fun h => ih h
  | right _ v ih => exact fun h => ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.isPlainVal, ih₀ h.1, ih₁ h.2]
  | sym σ τ =>
    intro h
    simp only [GVal.isPlain, Bool.not_eq_true'] at h
    simp only [substGValNested2, LLBCSharp.Val.isPlainVal]
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ => intro h; cases h

theorem substGValNested2_hasNoLoansOrBorrows (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (_hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ v : GVal, v.hasNoLoansOrBorrows tps = true →
      (substGValNested2 outerLoanOf θ v).hasNoLoansOrBorrows = true := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ => intro _; rfl
  | left v _ ih | right _ v ih => exact fun h => ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [substGValNested2, LLBCSharp.Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ => intro h; cases h

theorem substGValNested2_stripLoans (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal,
      (substGValNested2 outerLoanOf θ v).stripLoans =
        substGValNested2 outerLoanOf θ v.stripLoans
  | .loanShr _ v => substGValNested2_stripLoans outerLoanOf θ v
  | .lit _ | .unit | .bot _ | .ignored _ | .pair _ _ | .left _ _ | .right _ _
  | .sym _ _ | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => substSymBNested2_stripLoans outerLoanOf σ (substGTySym θ τ)

theorem substGValNested2_containsSym (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ : LLBCSharp.SymId) :
    ∀ v : GVal, (substGValNested2 outerLoanOf θ v).containsSym σ = v.containsSym σ
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ | .loanMut _ _
  | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    substGValNested2_containsSym outerLoanOf θ σ v
  | .pair v₀ v₁ => by
    simp [substGValNested2, LLBCSharp.Val.containsSym, GVal.containsSym,
      substGValNested2_containsSym outerLoanOf θ σ v₀,
      substGValNested2_containsSym outerLoanOf θ σ v₁]
  | .symB σ' τ => substSymBNested2_containsSym outerLoanOf σ' σ (substGTySym θ τ)

theorem substGValNested2_containsLoan_iff (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      (substGValNested2 outerLoanOf θ v).containsLoan ℓ = true →
      v.containsLoan ℓ = true ∨ ∃ σ, v.containsSym σ = true ∧ outerLoanOf σ = ℓ
  | .lit _, h | .unit, h | .bot _, h | .ignored _, h | .sym _ _, h => by
    simp [substGValNested2, LLBCSharp.Val.containsLoan] at h
  | .left v _, h | .right _ v, h => by
    rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v h with hv | ⟨σ, hσ, hl⟩
    · exact .inl hv
    · exact .inr ⟨σ, hσ, hl⟩
  | .pair v₀ v₁, h => by
    simp only [substGValNested2, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v₀ h₀ with hv | ⟨σ, hσ, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hv])
      · exact .inr ⟨σ, by simp [GVal.containsSym, hσ], hl⟩
    · rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v₁ h₁ with hv | ⟨σ, hσ, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hv])
      · exact .inr ⟨σ, by simp [GVal.containsSym, hσ], hl⟩
  | .loanMut ℓ' _, h | .borrowShr ℓ' _, h | .resBorrowMut ℓ' _, h => by
    simp [substGValNested2, LLBCSharp.Val.containsLoan] at h
    exact .inl (by simp [GVal.containsLoan, h])
  | .borrowMut ℓ' v, h | .loanShr ℓ' v, h => by
    simp only [substGValNested2, LLBCSharp.Val.containsLoan, Bool.or_eq_true] at h
    rcases h with heq | hv
    · exact .inl (by simp [GVal.containsLoan, heq])
    · rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hv with hv' | ⟨σ, hσ, hl⟩
      · exact .inl (by simp [GVal.containsLoan, hv'])
      · exact .inr ⟨σ, by simp [GVal.containsSym, hσ], hl⟩
  | .symB σ τ, h =>
    .inr ⟨σ, by simp [GVal.containsSym], substSymBNested2_containsLoan_iff outerLoanOf σ ℓ _ h⟩

theorem substGValNested2_containsBorrowShrRes_false (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      (∀ σ, outerLoanOf σ ≠ ℓ) →
      v.containsBorrowShrRes ℓ = false →
      (substGValNested2 outerLoanOf θ v).containsBorrowShrRes ℓ = false
  | .lit _, _, _ | .unit, _, _ | .bot _, _, _ | .ignored _, _, _ | .sym _ _, _, _
  | .loanMut _ _, _, _ => rfl
  | .borrowShr ℓ' _, _, h | .resBorrowMut ℓ' _, _, h => by
    simpa [substGValNested2, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes] using h
  | .left v _, hne, h | .right _ v, hne, h | .borrowMut _ v, hne, h | .loanShr _ v, hne, h =>
    substGValNested2_containsBorrowShrRes_false outerLoanOf θ ℓ v hne h
  | .pair v₀ v₁, hne, h => by
    simp only [GVal.containsBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [substGValNested2, LLBCSharp.Val.containsBorrowShrRes,
      substGValNested2_containsBorrowShrRes_false outerLoanOf θ ℓ v₀ hne h.1,
      substGValNested2_containsBorrowShrRes_false outerLoanOf θ ℓ v₁ hne h.2]
  | .symB σ τ, _, _ => substSymBNested2_containsBorrowShrRes_false outerLoanOf σ ℓ (substGTySym θ τ)

theorem substGValNested2_containsLoanShr_false (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      v.containsLoan ℓ = false →
      (substGValNested2 outerLoanOf θ v).containsLoanShr ℓ = false
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .left v _, h | .right _ v, h =>
    substGValNested2_containsLoanShr_false outerLoanOf θ ℓ v h
  | .borrowMut _ v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    exact substGValNested2_containsLoanShr_false outerLoanOf θ ℓ v h.2
  | .loanShr ℓ' v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    simp [substGValNested2, LLBCSharp.Val.containsLoanShr, h.1,
      substGValNested2_containsLoanShr_false outerLoanOf θ ℓ v h.2]
  | .pair v₀ v₁, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    simp [substGValNested2, LLBCSharp.Val.containsLoanShr,
      substGValNested2_containsLoanShr_false outerLoanOf θ ℓ v₀ h.1,
      substGValNested2_containsLoanShr_false outerLoanOf θ ℓ v₁ h.2]
  | .symB σ τ, _ => substSymBNested2_containsLoanShr_false outerLoanOf σ ℓ (substGTySym θ τ)

theorem substGValNested2_containsLoanMut_false (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal,
      v.containsLoan ℓ = false →
      (substGValNested2 outerLoanOf θ v).containsLoanMut ℓ = false
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .loanMut ℓ' _, h => by
    simpa [substGValNested2, LLBCSharp.Val.containsLoanMut, GVal.containsLoan] using h
  | .left v _, h | .right _ v, h =>
    substGValNested2_containsLoanMut_false outerLoanOf θ ℓ v h
  | .borrowMut _ v, h | .loanShr _ v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    exact substGValNested2_containsLoanMut_false outerLoanOf θ ℓ v h.2
  | .pair v₀ v₁, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    simp [substGValNested2, LLBCSharp.Val.containsLoanMut,
      substGValNested2_containsLoanMut_false outerLoanOf θ ℓ v₀ h.1,
      substGValNested2_containsLoanMut_false outerLoanOf θ ℓ v₁ h.2]
  | .symB σ τ, _ => substSymBNested2_containsLoanMut_false outerLoanOf σ ℓ (substGTySym θ τ)

theorem substGValNested2_containsBorrowMut_false (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : ∀ σ₁ σ₂, outerLoanOf σ₁ = outerLoanOf σ₂ → σ₁ = σ₂)
    (θ : TySubst) (σ_old : LLBCSharp.SymId) :
    ∀ v : GVal,
      v.containsLoan (outerLoanOf σ_old) = false →
      v.containsSym σ_old = false →
      (substGValNested2 outerLoanOf θ v).containsBorrowMut (outerLoanOf σ_old) = false
  | .lit _, _, _ | .unit, _, _ | .bot _, _, _ | .ignored _, _, _ | .sym _ _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .resBorrowMut _ _, _, _ => rfl
  | .left v _, hl, hs | .right _ v, hl, hs =>
    substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old v hl hs
  | .loanShr _ v, hl, hs => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    exact substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old v hl.2 hs
  | .borrowMut ℓ' v, hl, hs => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    simp only [substGValNested2, LLBCSharp.Val.containsBorrowMut, Bool.or_eq_false_iff]
    exact ⟨hl.1, substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old v hl.2 hs⟩
  | .pair v₀ v₁, hl, hs => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hs
    simp [substGValNested2, LLBCSharp.Val.containsBorrowMut,
      substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old v₀ hl.1 hs.1,
      substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old v₁ hl.2 hs.2]
  | .symB σ τ, _, hs => by
    simp only [GVal.containsSym, beq_eq_false_iff_ne] at hs
    exact substSymBNested2_containsBorrowMut_false outerLoanOf σ (outerLoanOf σ_old)
      (fun heq => hs (hinj σ_old σ heq.symm)) (substGTySym θ τ)

theorem substGValNested2_substLoan_of_noSym (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : ∀ σ₁ σ₂, outerLoanOf σ₁ = outerLoanOf σ₂ → σ₁ = σ₂)
    (θ : TySubst) (ℓ_new : LLBC.Loan) (σ_old : LLBCSharp.SymId) :
    ∀ v : GVal,
      v.containsLoan (outerLoanOf σ_old) = false →
      v.containsSym σ_old = false →
      (substGValNested2 outerLoanOf θ v).substLoan ℓ_new (outerLoanOf σ_old) =
        substGValNested2 outerLoanOf θ v
  | .lit _, _, _ | .unit, _, _ | .bot _, _, _ | .ignored _, _, _ | .sym _ _, _, _ => rfl
  | .loanMut ℓ' _, hl, _ | .borrowShr ℓ' _, hl, _ | .resBorrowMut ℓ' _, hl, _ => by
    simp only [GVal.containsLoan, beq_eq_false_iff_ne] at hl
    simp [substGValNested2, LLBCSharp.Val.substLoan, beq_false_of_ne (Ne.symm hl)]
  | .left v _, hl, hs | .right _ v, hl, hs => by
    simp [substGValNested2, LLBCSharp.Val.substLoan,
      substGValNested2_substLoan_of_noSym outerLoanOf hinj θ ℓ_new σ_old v hl hs]
  | .borrowMut ℓ' v, hl, hs | .loanShr ℓ' v, hl, hs => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hl
    simp [substGValNested2, LLBCSharp.Val.substLoan, beq_false_of_ne (Ne.symm hl.1),
      substGValNested2_substLoan_of_noSym outerLoanOf hinj θ ℓ_new σ_old v hl.2 hs]
  | .pair v₀ v₁, hl, hs => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hs
    simp [substGValNested2, LLBCSharp.Val.substLoan,
      substGValNested2_substLoan_of_noSym outerLoanOf hinj θ ℓ_new σ_old v₀ hl.1 hs.1,
      substGValNested2_substLoan_of_noSym outerLoanOf hinj θ ℓ_new σ_old v₁ hl.2 hs.2]
  | .symB σ τ, _, hs => by
    simp only [GVal.containsSym, beq_eq_false_iff_ne] at hs
    exact substSymBNested2_substLoan_of_ne outerLoanOf σ ℓ_new (outerLoanOf σ_old)
      (fun heq => hs (hinj σ_old σ heq.symm)) (substGTySym θ τ)

theorem substGValNested2_substSymB_of_noSym (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ_new σ_old : LLBCSharp.SymId) :
    ∀ v : GVal, v.containsSym σ_old = false →
      (substGValNested2 outerLoanOf θ v).substSymB σ_new σ_old =
        substGValNested2 outerLoanOf θ v
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .left v _, hs | .right _ v, hs | .borrowMut _ v, hs | .loanShr _ v, hs => by
    simp [substGValNested2, LLBCSharp.Val.substSymB,
      substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old v hs]
  | .pair v₀ v₁, hs => by
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hs
    simp [substGValNested2, LLBCSharp.Val.substSymB,
      substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old v₀ hs.1,
      substGValNested2_substSymB_of_noSym outerLoanOf θ σ_new σ_old v₁ hs.2]
  | .symB σ τ, hs => by
    simp only [GVal.containsSym, beq_eq_false_iff_ne] at hs
    exact substSymBNested2_substSymB_of_ne outerLoanOf σ σ_new σ_old (Ne.symm hs) (substGTySym θ τ)

/-! ### State Coherence Lemmas -/

private theorem get?_lowerGEnvNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) (q : LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (lowerGEnvNested2 outerLoanOf θ env) q =
      (env.lookup q).map (substGValNested2 outerLoanOf θ) := by
  induction env with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [lowerGEnvNested2, List.foldr_cons, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    by_cases hqk : k = q
    · subst hqk; simp
    · have hqk' : (q == k) = false := beq_false_of_ne (Ne.symm hqk)
      simp only [hqk, ↓reduceIte, hqk']
      exact ih

theorem substGStateNested2_lookupIdent? (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    (substGStateNested2 outerLoanOf tps θ Ω) id =
      (Ω.lookupIdent? id).map (substGValNested2 outerLoanOf θ) :=
  get?_lowerGEnvNested2 outerLoanOf θ Ω.env id

theorem substGStateNested2_lookupVar? (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) :
    (substGStateNested2 outerLoanOf tps θ Ω) (.var x) =
      (Ω.lookupVar? x).map (substGValNested2 outerLoanOf θ) :=
  substGStateNested2_lookupIdent? outerLoanOf tps θ Ω (.var x)

theorem substGStateNested2_inDom (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) :
    (substGStateNested2 outerLoanOf tps θ Ω).inDom x = Ω.inDom x := by
  simp [LLBCSharp.State.inDom, GState.inDom, GState.lookupVar?,
    substGStateNested2_lookupIdent?]

theorem substGStateNested2_setIdent (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (id : LLBCSharp.Ident) (v : GVal) :
    substGStateNested2 outerLoanOf tps θ (Ω.setIdent id v) =
      (substGStateNested2 outerLoanOf tps θ Ω).set id (substGValNested2 outerLoanOf θ v) := by
  apply LLBCSharp.State.ext
  · intro q
    simp only [substGStateNested2, LLBCSharp.State.set]
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (lowerGEnvNested2 outerLoanOf θ (assocSet id v Ω.env)) q =
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF)
          (lowerGEnvNested2 outerLoanOf θ Ω.env) id (substGValNested2 outerLoanOf θ v)) q
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    rw [get?_lowerGEnvNested2, get?_lowerGEnvNested2, assocSet_lookup]
    by_cases hqid : id = q
    · subst hqid; simp
    · have hqid' : (q == id) = false := beq_false_of_ne (Ne.symm hqid)
      simp [hqid, hqid']
  · rfl

theorem substGStateNested2_updateVar (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) (v : GVal) :
    substGStateNested2 outerLoanOf tps θ (Ω.updateVar x v) =
      (substGStateNested2 outerLoanOf tps θ Ω).set (.var x) (substGValNested2 outerLoanOf θ v) :=
  substGStateNested2_setIdent outerLoanOf tps θ Ω (.var x) v

theorem substGStateNested2_eraseIdent (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    substGStateNested2 outerLoanOf tps θ (Ω.eraseIdent id) =
      (substGStateNested2 outerLoanOf tps θ Ω).erase id := by
  apply LLBCSharp.State.ext
  · intro q
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (lowerGEnvNested2 outerLoanOf θ (assocErase id Ω.env)) q =
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF)
          (lowerGEnvNested2 outerLoanOf θ Ω.env) id) q
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    rw [get?_lowerGEnvNested2, get?_lowerGEnvNested2, assocErase_lookup]
    by_cases hqid : id = q
    · subst hqid; simp
    · have hqid' : (q == id) = false := beq_false_of_ne (Ne.symm hqid)
      simp [hqid, hqid']
  · rfl

theorem substGStateNested2_pushAbsList (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (As : List GRegionAbs) :
    substGStateNested2 outerLoanOf tps θ (Ω.pushAbsList As) =
      (substGStateNested2 outerLoanOf tps θ Ω).pushAbsList
        (As.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)) := by
  simp [GState.pushAbsList, LLBCSharp.State.pushAbsList, substGStateNested2, List.flatMap_append]

theorem substGRegionAbsListNested2_mem_absId (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (B : GRegionAbs) :
    ∀ {Bc}, Bc ∈ substGRegionAbsListNested2 outerLoanOf tps θ B →
      ∃ k, k < 3 ∧ Bc.absId = nestedTvarAbsId B.absId k := by
  intro Bc hBc
  dsimp only [substGRegionAbsListNested2] at hBc
  cases hBimp : B.isImplicit
  · simp only [hBimp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBc
    subst hBc
    exact ⟨0, by omega, rfl⟩
  · simp only [hBimp, ↓reduceIte] at hBc
    split at hBc <;> try contradiction
    split at hBc <;> try contradiction
    split at hBc <;> try contradiction
    split at hBc <;> try contradiction
    split at hBc <;> try contradiction
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hBc
    rcases hBc with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩

private theorem substGRegionAbsListNested2_nodup_absId (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (B : GRegionAbs) (k : Nat) (hk : k < 3) :
    ((substGRegionAbsListNested2 outerLoanOf tps θ B).filter
      (fun Bc => Bc.absId == nestedTvarAbsId B.absId k)).length ≤ 1 := by
  dsimp only [substGRegionAbsListNested2]
  cases B.isImplicit
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
    split <;> simp
  · simp only [↓reduceIte]
    split <;> try simp
    split <;> try simp
    split <;> try simp
    split <;> try simp
    split <;> try simp
    have h01 : nestedTvarAbsId B.absId 0 ≠ nestedTvarAbsId B.absId 1 :=
      fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
    have h02 : nestedTvarAbsId B.absId 0 ≠ nestedTvarAbsId B.absId 2 :=
      fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
    have h12 : nestedTvarAbsId B.absId 1 ≠ nestedTvarAbsId B.absId 2 :=
      fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
    simp only [List.filter_cons, List.filter_nil]
    match k with
    | 0 => simp [beq_false_of_ne h01.symm, beq_false_of_ne h02.symm]
    | 1 => simp [beq_false_of_ne h01, beq_false_of_ne h12.symm]
    | 2 => simp [beq_false_of_ne h02, beq_false_of_ne h12]

theorem substGStateNested2_uniqueAbsAt (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    (k : Nat) (hk : k < 3) (huniq : Ω.UniqueAbsAt aid) :
    (substGStateNested2 outerLoanOf tps θ Ω).UniqueAbsAt (nestedTvarAbsId aid k) := by
  simp only [LLBCSharp.State.UniqueAbsAt, List.countP_eq_length_filter, substGStateNested2]
  simp only [GState.UniqueAbsAt] at huniq
  have hle : ∀ xs : List GRegionAbs,
      ((xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).filter
        (fun Bc => Bc.absId == nestedTvarAbsId aid k)).length ≤
      (xs.filter (fun A => A.absId == aid)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      by_cases heq : B.absId = aid
      · subst heq
        have hB := substGRegionAbsListNested2_nodup_absId outerLoanOf tps θ B k hk
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have hnil : (substGRegionAbsListNested2 outerLoanOf tps θ B).filter
            (fun Bc => Bc.absId == nestedTvarAbsId aid k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro Bc hBc
          rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc with ⟨k', hk', hkid⟩
          simp only [hkid, beq_iff_eq]
          intro hc
          exact heq (nestedTvarAbsId_inj hk' hk hc).1
        rw [hnil]
        simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, List.length_nil,
          Nat.zero_add]
        exact ih
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem substGValHole_absId?_n2 (base : LLBCSharp.Hole) :
    ∀ {h : GHole}, h.valStepOnly = true →
      (substGValHole base h).absId? = base.absId?
  | .hole, _ => rfl
  | .pairL h _, hh => substGValHole_absId?_n2 (.step base .fst) hh
  | .pairR _ h, hh => substGValHole_absId?_n2 (.step base .snd) hh
  | .sumLeft h _, hh => substGValHole_absId?_n2 (.step base .left) hh
  | .sumRight _ h, hh => substGValHole_absId?_n2 (.step base .right) hh
  | .borrowMut _ h, hh => substGValHole_absId?_n2 (.step base .borrowMut) hh
  | .loanShr _ h, hh => substGValHole_absId?_n2 (.step base .loanShr) hh
  | .inVar _ _, hh | .inAbs _ _ _, hh => by cases hh

theorem substGStateNested2_uniqueAbsIn (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {h : GHole}
    (hh : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω) :
    (substGHoleNested2 h).UniqueAbsIn (substGStateNested2 outerLoanOf tps θ Ω) := by
  cases h with
  | inVar x h' =>
    have habs : (substGValHole (.id x) h').absId? = none := substGValHole_absId?_n2 (.id x) hh
    simp [LLBCSharp.Hole.UniqueAbsIn, substGHoleNested2, habs]
  | inAbs aid idx h' =>
    have habs : (substGValHole (.abs (nestedTvarAbsId aid 0) idx) h').absId? =
        some (nestedTvarAbsId aid 0) :=
      substGValHole_absId?_n2 (.abs (nestedTvarAbsId aid 0) idx) hh
    simp only [LLBCSharp.Hole.UniqueAbsIn, substGHoleNested2, habs]
    exact substGStateNested2_uniqueAbsAt outerLoanOf tps θ 0 (by omega) huniq
  | _ => cases hh

theorem substGStateNested2_findAbs?_explicit (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    {A : GRegionAbs} (hA : Ω.lookupAbs? aid = some A) (hexp : A.isImplicit = false) :
    (substGStateNested2 outerLoanOf tps θ Ω).findAbs? (nestedTvarAbsId aid 0) =
      some { absId := nestedTvarAbsId A.absId 0
             regions := A.regions
             vals := A.vals.map (substGValNested2 outerLoanOf θ)
             projs := A.projs.filterMap (substGAbsProj? tps θ)
             waitsOn := A.waitsOn.map (nestedTvarAbsId · 0)
             edgeOutTys := A.edgeOutIds.map (fun wid => (nestedTvarAbsId wid 0, []))
             noPureShr := A.noPureShr } := by
  simp only [LLBCSharp.State.findAbs?, substGStateNested2]
  simp only [GState.lookupAbs?] at hA
  have hsub : ∀ xs : List GRegionAbs,
      xs.find? (fun x => x.absId == aid) = some A →
      (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).find?
        (fun x => x.absId == nestedTvarAbsId aid 0) =
      some { absId := nestedTvarAbsId A.absId 0
             regions := A.regions
             vals := A.vals.map (substGValNested2 outerLoanOf θ)
             projs := A.projs.filterMap (substGAbsProj? tps θ)
             waitsOn := A.waitsOn.map (nestedTvarAbsId · 0)
             edgeOutTys := A.edgeOutIds.map (fun wid => (nestedTvarAbsId wid 0, []))
             noPureShr := A.noPureShr } := by
    intro xs hf
    induction xs with
    | nil => cases hf
    | cons B Bs ih =>
      simp only [List.find?] at hf
      by_cases hBid : B.absId == aid
      · rw [hBid] at hf
        cases hf
        have hBid_eq : A.absId = aid := beq_iff_eq.mp hBid
        simp [substGRegionAbsListNested2, hexp, hBid_eq]
      · have hBfalse : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
        rw [hBfalse] at hf
        have ih' := ih hf
        have hnone : ∀ Bc ∈ substGRegionAbsListNested2 outerLoanOf tps θ B,
            (Bc.absId == nestedTvarAbsId aid 0) = false := by
          intro Bc hBc
          rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc with ⟨k, hk, hkid⟩
          rw [hkid]
          exact beq_false_of_ne fun heq =>
            hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk (by omega) heq).1)
        simp only [List.flatMap_cons, List.find?_append]
        have hnil : (substGRegionAbsListNested2 outerLoanOf tps θ B).find?
            (fun x => x.absId == nestedTvarAbsId aid 0) = none :=
          List.find?_eq_none.mpr fun Bc hBc => by simp [hnone Bc hBc]
        rw [hnil]
        exact ih'
  exact hsub Ω.abs hA

private theorem substGRegionAbsListNested2_implicit_eq_nil
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst}
    {A : GRegionAbs} (himp : A.isImplicit = true)
    (hshape : ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      A.regions = [r_tp])
    (huniqTp : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.noBorrows = false → tp₁.implicitRegion = some r →
      tp₂.noBorrows = false → tp₂.implicitRegion = some r → tp₁ = tp₂)
    (hfree : ∀ tp ∈ tps, tp.implicitRegion = some A.regions.head! →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) :
    substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
  rcases hshape with ⟨tp, htp, r_tp, hnb, hreg, hAreg⟩
  dsimp only [substGRegionAbsListNested2]
  simp only [himp, ↓reduceIte, hAreg]
  cases hfind : tps.find? (fun tp => !tp.noBorrows && (tp.implicitRegion == some r_tp)) with
  | none => rfl
  | some tp' =>
    dsimp only
    have htp' := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some (p := fun tp : TyParamDecl => !tp.noBorrows && (tp.implicitRegion == some r_tp)) hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    have heq : tp' = tp := huniqTp tp' htp' tp htp r_tp hp.1 hp.2 hnb hreg
    subst heq
    rw [hAreg] at hfree
    have hhb := hfree tp' htp' hreg
    cases hτs : LLBCSharp.toSymbolicTy (θ tp'.id) with
    | refMut ρ_out τ_in =>
      rw [hτs] at hhb
      simp [LLBCSharp.Ty.hasBorrows] at hhb
    | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
      rfl

theorem substGStateNested2_findAbs?_implicit_none (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω)
    {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (himp : A.isImplicit = true)
    (k : Nat) (hk : k < 3)
    (hfree : ∀ tp ∈ tps, tp.implicitRegion = some A.regions.head! →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) :
    (substGStateNested2 outerLoanOf tps θ Ω).findAbs? (nestedTvarAbsId aid k) = none := by
  simp only [LLBCSharp.State.findAbs?, substGStateNested2]
  simp only [GState.lookupAbs?] at hA
  simp only [GState.UniqueAbsAt] at huniq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAshape := hvs.2.2 A hmemA
  simp only [himp, ↓reduceIte] at hAshape
  rcases hAshape with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hAreg, _⟩
  have hAempty : substGRegionAbsListNested2 outerLoanOf tps θ A = [] :=
    substGRegionAbsListNested2_implicit_eq_nil outerLoanOf himp ⟨tp, htp, r_tp, hnb, hreg, hAreg⟩
      hvs.2.1 hfree
  have hsub_none : ∀ xs : List GRegionAbs,
      xs.find? (fun x => x.absId == aid) = some A →
      (xs.filter (fun x => x.absId == aid)).length ≤ 1 →
      (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).find?
        (fun x => x.absId == nestedTvarAbsId aid k) = none := by
    intro xs hf hu
    induction xs with
    | nil => cases hf
    | cons B Bs ih =>
      simp only [List.find?] at hf
      by_cases hBid : B.absId == aid
      · rw [hBid] at hf
        cases hf
        simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons,
          Nat.succ_le_succ_iff, Nat.le_zero_eq, List.length_eq_zero_iff,
          List.filter_eq_nil_iff] at hu
        simp only [List.flatMap_cons, hAempty, List.nil_append]
        apply List.find?_eq_none.mpr
        intro Bc hBc
        simp only [List.mem_flatMap] at hBc
        rcases hBc with ⟨C, hC, hCc⟩
        rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ C hCc with ⟨k', hk', hkid⟩
        simp only [hkid]
        intro heq
        exact hu C hC (beq_iff_eq.mpr (nestedTvarAbsId_inj hk' hk (beq_iff_eq.mp heq)).1)
      · have hBfalse : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
        rw [hBfalse] at hf
        simp only [List.filter_cons, hBfalse, Bool.false_eq_true, ↓reduceIte] at hu
        simp only [List.flatMap_cons, List.find?_append]
        have hnil : (substGRegionAbsListNested2 outerLoanOf tps θ B).find?
            (fun x => x.absId == nestedTvarAbsId aid k) = none := by
          apply List.find?_eq_none.mpr
          intro Bc hBc
          rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc with ⟨k', hk', hkid⟩
          simp only [hkid]
          intro heq
          exact hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk' hk (beq_iff_eq.mp heq)).1)
        rw [hnil]
        exact ih hf hu
  exact hsub_none Ω.abs hA huniq

theorem substGStateNested2_findAbs?_nested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω)
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {tp : TyParamDecl} {r_tp ρ_out ρ_in : LLBC.RegionVar}
    {τ_in : LLBCSharp.Ty}
    (hA : Ω.lookupAbs? aid = some A) (himp : A.isImplicit = true)
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    (hAreg : A.regions = [r_tp])
    (hτs : LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    (substGStateNested2 outerLoanOf tps θ Ω).findAbs? (nestedTvarAbsId aid 0) =
      some { absId := nestedTvarAbsId A.absId 0
             regions := [ρ_out]
             vals := A.projs.flatMap (nested2OuterVal outerLoanOf τ_in)
             projs := []
             waitsOn := []
             edgeOutTys := [(nestedTvarAbsId A.absId 1, [])]
             noPureShr := A.noPureShr } ∧
    (substGStateNested2 outerLoanOf tps θ Ω).findAbs? (nestedTvarAbsId aid 1) =
      some { absId := nestedTvarAbsId A.absId 1
             regions := [ρ_in]
             vals := []
             projs := A.projs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)
             waitsOn := [nestedTvarAbsId A.absId 0]
             edgeOutTys := [(nestedTvarAbsId A.absId 2, [])]
             noPureShr := A.noPureShr } ∧
    (substGStateNested2 outerLoanOf tps θ Ω).findAbs? (nestedTvarAbsId aid 2) =
      some { absId := nestedTvarAbsId A.absId 2
             regions := [ρ_in]
             vals := []
             projs := A.projs.flatMap (nested2MainProj τ_in ρ_in)
             waitsOn := [nestedTvarAbsId A.absId 1]
             edgeOutTys := []
             noPureShr := A.noPureShr } := by
  have htriple : substGRegionAbsListNested2 outerLoanOf tps θ A =
      [ { absId := nestedTvarAbsId A.absId 0, regions := [ρ_out],
          vals := A.projs.flatMap (nested2OuterVal outerLoanOf τ_in), projs := [],
          waitsOn := [], edgeOutTys := [(nestedTvarAbsId A.absId 1, [])], noPureShr := A.noPureShr },
        { absId := nestedTvarAbsId A.absId 1, regions := [ρ_in], vals := [],
          projs := A.projs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in),
          waitsOn := [nestedTvarAbsId A.absId 0], edgeOutTys := [(nestedTvarAbsId A.absId 2, [])],
          noPureShr := A.noPureShr },
        { absId := nestedTvarAbsId A.absId 2, regions := [ρ_in], vals := [],
          projs := A.projs.flatMap (nested2MainProj τ_in ρ_in),
          waitsOn := [nestedTvarAbsId A.absId 1], edgeOutTys := [],
          noPureShr := A.noPureShr } ] := by
    dsimp only [substGRegionAbsListNested2]
    simp only [himp, ↓reduceIte, hAreg]
    cases hfind : tps.find? (fun tp => !tp.noBorrows && (tp.implicitRegion == some r_tp)) with
    | none =>
      exfalso
      have hp : (!tp.noBorrows && (tp.implicitRegion == some r_tp)) = true := by simp [hnb, hreg]
      exact (List.find?_eq_none.mp hfind) tp htp hp |> fun hc => by cases hc
    | some tp' =>
      dsimp only
      have htp' := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some (p := fun tp : TyParamDecl => !tp.noBorrows && (tp.implicitRegion == some r_tp)) hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
      have heq : tp' = tp := hvs.2.1 tp' htp' tp htp r_tp hp.1 hp.2 hnb hreg
      subst heq
      rw [hτs]
      simp [hbor, hed]
  have hsub : ∀ {k : Nat} (hk : k < 3) (xs : List GRegionAbs),
      xs.find? (fun x => x.absId == aid) = some A →
      (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).find?
        (fun x => x.absId == nestedTvarAbsId aid k) =
      (substGRegionAbsListNested2 outerLoanOf tps θ A).find?
        (fun x => x.absId == nestedTvarAbsId aid k) := by
    intro k hk xs hf
    induction xs with
    | nil => cases hf
    | cons B Bs ih =>
      simp only [List.find?] at hf
      by_cases hBid : B.absId == aid
      · rw [hBid] at hf; cases hf
        simp only [List.flatMap_cons, List.find?_append]
        cases hres : (substGRegionAbsListNested2 outerLoanOf tps θ A).find?
            (fun x => x.absId == nestedTvarAbsId aid k) with
        | some t => simp
        | none =>
          -- impossible for `k < 3` because `A.absId = aid`, or prove directly from `htriple`
          exfalso
          have hA_eq : A.absId = aid := beq_iff_eq.mp hBid
          rw [htriple] at hres
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
            · simp only [List.find?, hA_eq, beq_self_eq_true] at hres
              repeat (split at hres <;> try cases hres)
              try cases hres
      · have hBfalse : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
        rw [hBfalse] at hf
        simp only [List.flatMap_cons, List.find?_append]
        have hnil : (substGRegionAbsListNested2 outerLoanOf tps θ B).find?
            (fun x => x.absId == nestedTvarAbsId aid k) = none := by
          apply List.find?_eq_none.mpr
          intro Bc hBc
          rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc with ⟨k', hk', hkid⟩
          simp only [hkid]
          intro heq
          exact hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk' hk (beq_iff_eq.mp heq)).1)
        rw [hnil]
        exact ih hf
  simp only [GState.lookupAbs?] at hA
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun x : GRegionAbs => x.absId == aid) hA)
  have h01 : nestedTvarAbsId aid 0 ≠ nestedTvarAbsId aid 1 :=
    fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
  have h02 : nestedTvarAbsId aid 0 ≠ nestedTvarAbsId aid 2 :=
    fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
  have h12 : nestedTvarAbsId aid 1 ≠ nestedTvarAbsId aid 2 :=
    fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [LLBCSharp.State.findAbs?, substGStateNested2, hsub (k := 0) (by omega) Ω.abs hA,
      htriple, hAid]
  · simp [LLBCSharp.State.findAbs?, substGStateNested2, hsub (k := 1) (by omega) Ω.abs hA,
      htriple, hAid, beq_false_of_ne h01]
  · simp [LLBCSharp.State.findAbs?, substGStateNested2, hsub (k := 2) (by omega) Ω.abs hA,
      htriple, hAid, beq_false_of_ne h02, beq_false_of_ne h12]

private theorem state_lookup_substGValHoleNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w : GVal},
      Ωc.lookup base = some (substGValNested2 outerLoanOf θ v) →
      GHole.lookupVal? v h = some w →
      Ωc.lookup (substGValHole base h) = some (substGValNested2 outerLoanOf θ w) := by
  intro h
  induction h with
  | hole =>
    intro base v w hbase hlook
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook; exact hbase
  | pairL h _ ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | pairR _ h ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | sumLeft h _ ih =>
    intro base v w hbase hlook
    cases v with
    | left v₀ τ₁ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | sumRight _ h ih =>
    intro base v w hbase hlook
    cases v with
    | right τ₀ v₀ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | borrowMut _ h ih =>
    intro base v w hbase hlook
    cases v with
    | borrowMut ℓ v₀ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | loanShr _ h ih =>
    intro base v w hbase hlook
    cases v with
    | loanShr ℓ v₀ =>
      exact ih (by simp [LLBCSharp.State.lookup, hbase, substGValNested2]) hlook
    | _ => cases hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w _ hlook; cases v <;> cases hlook

theorem substGStateNested2_lookupHole? (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω)
    {h : GHole} {v : GVal} (hlook : Ω.lookupHole? h = some v) :
    (substGStateNested2 outerLoanOf tps θ Ω).lookup (substGHoleNested2 h) =
      some (substGValNested2 outerLoanOf θ v) := by
  cases h with
  | inVar id h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hv₀⟩ := hlook
    apply state_lookup_substGValHoleNested2 outerLoanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, substGStateNested2_lookupIdent?, hid]
  | inAbs aid idx h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨A, hA, v₀, hv_idx, hv₀⟩ := hlook
    have hAmem := List.mem_of_find?_eq_some hA
    have hAshape := hvs.2.2 A hAmem
    have hexp : A.isImplicit = false := by
      cases himp : A.isImplicit
      · rfl
      · simp [himp] at hAshape
        simp [hAshape.1] at hv_idx
    have hfind := substGStateNested2_findAbs?_explicit outerLoanOf tps θ hA hexp
    have hvals_idx : (A.vals.map (substGValNested2 outerLoanOf θ))[idx]? =
        some (substGValNested2 outerLoanOf θ v₀) := by
      simp [List.getElem?_map, hv_idx]
    apply state_lookup_substGValHoleNested2 outerLoanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, hfind, hvals_idx]
  | _ => cases hlook

private theorem state_update_substGValHoleNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w v' : GVal},
      Ωc.lookup base = some (substGValNested2 outerLoanOf θ v) →
      GHole.updateVal? v h w = some v' →
      Ωc.update (substGValHole base h) (substGValNested2 outerLoanOf θ w) =
        Ωc.update base (substGValNested2 outerLoanOf θ v') := by
  intro h
  induction h with
  | hole =>
    intro base v w v' _ hupd
    simp only [GHole.updateVal?, Option.some.injEq] at hupd
    subst hupd; rfl
  | pairL h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .fst) = some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | pairR _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₁', hv₁', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .snd) = some (substGValNested2 outerLoanOf θ v₁) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₁']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | sumLeft h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | left v₀ τ₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .left) = some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | sumRight _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | right τ₀ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .right) = some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | borrowMut _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .borrowMut) = some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | loanShr _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | loanShr ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .loanShr) = some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValNested2]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValNested2]
    | _ => cases hupd
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w v' _ hupd; cases v <;> cases hupd

private theorem mem_of_lookup_eq_some_n2 {α β : Type} [BEq α] [LawfulBEq α]
    {k : α} {v : β} : ∀ xs : List (α × β), xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    cases hkk : k == k'
    · rw [hkk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_n2 rest h)
    · rw [hkk] at h
      cases h
      rw [beq_iff_eq.mp hkk]
      exact List.mem_cons_self

private theorem list_map_eq_self_n2 {α : Type} {f : α → α} :
    ∀ xs : List α, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self_n2 xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem list_set_append_left_n2 {α : Type} {i : Nat} {a : α} :
    ∀ (l₁ l₂ : List α), i < l₁.length → (l₁ ++ l₂).set i a = l₁.set i a ++ l₂
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: l₁, l₂, h => by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.set_cons_succ, List.cons.injEq, true_and]
      exact list_set_append_left_n2 l₁ l₂ (Nat.lt_of_succ_lt_succ h)

theorem substGStateNested2_updateAbsVals (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    {A : GRegionAbs} (hA : Ω.lookupAbs? aid = some A) (hexp : A.isImplicit = false)
    (huniq : Ω.UniqueAbsAt aid) (vals' : List GVal) :
    substGStateNested2 outerLoanOf tps θ (Ω.updateAbsVals aid vals') =
      (substGStateNested2 outerLoanOf tps θ Ω).updateAbsVals (nestedTvarAbsId aid 0)
        (vals'.map (substGValNested2 outerLoanOf θ)) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateNested2, GState.updateAbsVals, LLBCSharp.State.updateAbsVals]
    simp only [GState.lookupAbs?] at hA
    simp only [GState.UniqueAbsAt] at huniq
    have hsub : ∀ xs : List GRegionAbs,
        xs.find? (fun x => x.absId == aid) = some A →
        (xs.filter (fun x => x.absId == aid)).length ≤ 1 →
        (xs.map (fun B => if B.absId == aid then { B with vals := vals' } else B)).flatMap
            (substGRegionAbsListNested2 outerLoanOf tps θ) =
          (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map fun Bc =>
            if Bc.absId == nestedTvarAbsId aid 0 then
              { Bc with vals := vals'.map (substGValNested2 outerLoanOf θ) }
            else Bc := by
      intro xs hf hu
      induction xs with
      | nil => cases hf
      | cons B Bs ih =>
        simp only [List.find?] at hf
        by_cases hBid : B.absId == aid
        · rw [hBid] at hf
          cases hf
          simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons,
            Nat.succ_le_succ_iff, Nat.le_zero_eq, List.length_eq_zero_iff,
            List.filter_eq_nil_iff] at hu
          have hAid : A.absId = aid := beq_iff_eq.mp hBid
          have hhead :
              (substGRegionAbsListNested2 outerLoanOf tps θ { A with vals := vals' }) =
                (substGRegionAbsListNested2 outerLoanOf tps θ A).map fun Bc =>
                  if Bc.absId == nestedTvarAbsId aid 0 then
                    { Bc with vals := vals'.map (substGValNested2 outerLoanOf θ) }
                  else Bc := by
            simp [substGRegionAbsListNested2, hexp, hAid]
          have htail1 : (Bs.map (fun B => if B.absId == aid then { B with vals := vals' } else B)) = Bs := by
            apply list_map_eq_self_n2
            intro C hC
            have hne : (C.absId == aid) = false := Bool.eq_false_iff.mpr (hu C hC)
            simp [hne]
          have htail2 : (Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map (fun Bc =>
              if Bc.absId == nestedTvarAbsId aid 0 then
                { Bc with vals := vals'.map (substGValNested2 outerLoanOf θ) }
              else Bc) =
              Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ) := by
            apply list_map_eq_self_n2
            intro Bc hBc
            simp only [List.mem_flatMap] at hBc
            rcases hBc with ⟨C, hC, hCc⟩
            rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ C hCc with ⟨k, hk, hkid⟩
            have hne : (Bc.absId == nestedTvarAbsId aid 0) = false := by
              rw [hkid]
              exact beq_false_of_ne fun heq => hu C hC (beq_iff_eq.mpr (nestedTvarAbsId_inj hk (by omega) heq).1)
            simp [hne]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBid, ↓reduceIte,
            hhead, htail1, htail2]
        · have hBfalse : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
          rw [hBfalse] at hf
          simp only [List.filter_cons, hBfalse, Bool.false_eq_true, ↓reduceIte] at hu
          have hhead : (substGRegionAbsListNested2 outerLoanOf tps θ B).map (fun Bc =>
              if Bc.absId == nestedTvarAbsId aid 0 then
                { Bc with vals := vals'.map (substGValNested2 outerLoanOf θ) }
              else Bc) =
              substGRegionAbsListNested2 outerLoanOf tps θ B := by
            apply list_map_eq_self_n2
            intro Bc hBc
            rcases substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc with ⟨k, hk, hkid⟩
            have hne : (Bc.absId == nestedTvarAbsId aid 0) = false := by
              rw [hkid]
              exact beq_false_of_ne fun heq =>
                hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk (by omega) heq).1)
            simp [hne]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBfalse,
            Bool.false_eq_true, ↓reduceIte]
          rw [hhead, ih hf hu]
    exact hsub Ω.abs hA huniq

theorem substGStateNested2_updateHole? (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hvs : ValidAbsShapeNested2 tps Ω) (huniq : h.UniqueAbsIn Ω)
    (hupd : Ω.updateHole? h w = some Ω') :
    (substGStateNested2 outerLoanOf tps θ Ω).update (substGHoleNested2 h)
        (substGValNested2 outerLoanOf θ w) =
      some (substGStateNested2 outerLoanOf tps θ Ω') := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨v₀, hid, v', hv', rfl⟩ := hupd
    have hbase : (substGStateNested2 outerLoanOf tps θ Ω).lookup (.id id) =
        some (substGValNested2 outerLoanOf θ v₀) := by
      simp [LLBCSharp.State.lookup, substGStateNested2_lookupIdent?, hid]
    rw [substGHoleNested2, state_update_substGValHoleNested2 outerLoanOf θ _ hbase hv']
    simp [LLBCSharp.State.update, substGStateNested2_setIdent]
  | inAbs aid idx h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff] at hupd
    obtain ⟨A, hA, hrest⟩ := hupd
    split at hrest
    · rename_i hlen
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
      obtain ⟨v₀, hv_idx, v', hv', rfl⟩ := hrest
      have hAmem := List.mem_of_find?_eq_some hA
      have hAshape := hvs.2.2 A hAmem
      have hexp : A.isImplicit = false := by
        cases himp : A.isImplicit
        · rfl
        · simp [himp] at hAshape
          simp [hAshape.1] at hlen
      have huniqA : Ω.UniqueAbsAt aid := by
        simpa [GHole.UniqueAbsIn, GHole.absId?] using huniq
      have hfind := substGStateNested2_findAbs?_explicit outerLoanOf tps θ hA hexp
      have hlenAc : idx < (A.vals.map (substGValNested2 outerLoanOf θ)).length := by
        simpa using hlen
      have hvals_idx : (A.vals.map (substGValNested2 outerLoanOf θ))[idx]? =
          some (substGValNested2 outerLoanOf θ v₀) := by
        simp [List.getElem?_map, hv_idx]
      have hbase : (substGStateNested2 outerLoanOf tps θ Ω).lookup
          (.abs (nestedTvarAbsId aid 0) idx) =
          some (substGValNested2 outerLoanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hfind, hvals_idx]
      rw [substGHoleNested2, state_update_substGValHoleNested2 outerLoanOf θ _ hbase hv']
      simp only [LLBCSharp.State.update, hfind, hlenAc, ↓reduceIte, Option.some.injEq]
      rw [substGStateNested2_updateAbsVals outerLoanOf tps θ hA hexp huniqA (A.vals.set idx v')]
      congr 2
      simp [List.map_set]
    · cases hrest
  | _ => cases hupd

private theorem substGValHole_insideBorrowedValue_n2 (base : LLBCSharp.Hole) :
    ∀ {h : GHole}, h.valStepOnly = true →
      (substGValHole base h).insideBorrowedValue = (base.insideBorrowedValue || h.insideBorrowedValue)
  | .hole, _ => by simp [substGValHole, GHole.insideBorrowedValue]
  | .pairL h _, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .fst) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .pairR _ h, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .snd) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .sumLeft h _, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .left) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .sumRight _ h, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .right) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .borrowMut _ h, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .borrowMut) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .loanShr _ h, hh =>
    (substGValHole_insideBorrowedValue_n2 (.step base .loanShr) (h := h) hh).trans (by
      simp [LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed,
        GHole.insideBorrowedValue])
  | .inVar _ _, hh | .inAbs _ _ _, hh => by cases hh

theorem substGHoleNested2_insideBorrowedValue :
    ∀ {h : GHole}, h.isRootedClean = true →
      (substGHoleNested2 h).insideBorrowedValue = h.insideBorrowedValue
  | .inVar x h', hh => by
    simpa [substGHoleNested2, LLBCSharp.Hole.insideBorrowedValue, GHole.insideBorrowedValue] using
      substGValHole_insideBorrowedValue_n2 (.id x) hh
  | .inAbs aid idx h', hh => by
    simpa [substGHoleNested2, LLBCSharp.Hole.insideBorrowedValue, GHole.insideBorrowedValue] using
      substGValHole_insideBorrowedValue_n2 (.abs (nestedTvarAbsId aid 0) idx) hh
  | .hole, hh | .pairL _ _, hh | .pairR _ _, hh | .sumLeft _ _, hh
  | .sumRight _ _, hh | .borrowMut _ _, hh | .loanShr _ _, hh => by cases hh

theorem substGHoleNested2_insideAbs :
    ∀ {h : GHole}, h.valStepOnly = false → h.isRootedClean = true →
      (substGHoleNested2 h).insideAbs = h.insideAbs
  | .inVar x h', _, hh => by
    have : ∀ base : LLBCSharp.Hole, base.insideAbs = false →
        ∀ g : GHole, g.valStepOnly = true → (substGValHole base g).insideAbs = false := by
      intro base hb g hg
      induction g generalizing base with
      | hole => exact hb
      | pairL g _ ih | pairR _ g ih | sumLeft g _ ih | sumRight _ g ih
      | borrowMut _ g ih | loanShr _ g ih => exact ih (.step base _) hb hg
      | inVar _ _ | inAbs _ _ _ => cases hg
    exact this (.id x) rfl h' hh
  | .inAbs aid idx h', _, hh => by
    have : ∀ base : LLBCSharp.Hole, base.insideAbs = true →
        ∀ g : GHole, g.valStepOnly = true → (substGValHole base g).insideAbs = true := by
      intro base hb g hg
      induction g generalizing base with
      | hole => exact hb
      | pairL g _ ih | pairR _ g ih | sumLeft g _ ih | sumRight _ g ih
      | borrowMut _ g ih | loanShr _ g ih => exact ih (.step base _) hb hg
      | inVar _ _ | inAbs _ _ _ => cases hg
    exact this (.abs (nestedTvarAbsId aid 0) idx) rfl h' hh
  | .hole, _, hh | .pairL _ _, _, hh | .pairR _ _, _, hh | .sumLeft _ _, _, hh
  | .sumRight _ _, _, hh | .borrowMut _ _, _, hh | .loanShr _ _, _, hh => by cases hh

theorem substGStateNested2_freshSym (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hfresh : Ω.FreshSym σ) :
    (substGStateNested2 outerLoanOf tps θ Ω).FreshSym σ := by
  simp only [LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym]
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff,
    List.any_eq_false] at hfresh
  rintro (⟨id, vc, hid, hvc⟩ | ⟨Bc, hBc, hBsym⟩)
  · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    have hmem := mem_of_lookup_eq_some_n2 Ω.env hv
    have hf := hfresh.1 (id, v) hmem
    rw [substGValNested2_containsSym] at hvc
    exact absurd hvc (by simp [hf])
  · simp only [substGStateNested2, List.mem_flatMap] at hBc
    rcases hBc with ⟨B, hB, hBmem⟩
    have hfB := hfresh.2 B hB
    simp only [GRegionAbs.containsSym, Bool.or_eq_true, not_or,
      Bool.not_eq_true, List.any_eq_false] at hfB
    simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
      LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hBsym
    dsimp only [substGRegionAbsListNested2] at hBmem
    cases hBimp : B.isImplicit
    · simp only [hBimp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBmem
      subst hBmem
      rcases hBsym with ⟨vc, hvc, hsym⟩ | ⟨pc, hpc, hsym⟩
      · simp only [List.mem_map] at hvc
        obtain ⟨v, hv, rfl⟩ := hvc
        rw [substGValNested2_containsSym] at hsym
        have hfalse := hfB.1 v hv
        simp_all
      · simp only [List.mem_filterMap] at hpc
        obtain ⟨p, hp, hsubp⟩ := hpc
        have hfalse := hfB.2 p hp
        cases p <;> simp [substGAbsProj?] at hsubp <;> rcases hsubp with ⟨_, rfl⟩ <;>
          simp_all [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym]
    · simp only [hBimp, ↓reduceIte] at hBmem
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBmem
      rcases hBmem with rfl | rfl | rfl
      · rcases hBsym with ⟨vc, hvc, hsym⟩ | ⟨pc, hpc, hsym⟩
        · simp only [List.mem_flatMap] at hvc
          obtain ⟨p, _, hpv⟩ := hvc
          cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;>
            simp [LLBCSharp.Val.containsSym] at hsym
        · simp at hpc
      · rcases hBsym with ⟨vc, hvc, hsym⟩ | ⟨pc, hpc, hsym⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, _, hpp⟩ := hpc
          cases p <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            simp [LLBCSharp.AbsProj.containsSym] at hsym
      · rcases hBsym with ⟨vc, hvc, hsym⟩ | ⟨pc, hpc, hsym⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, hp, hpp⟩ := hpc
          cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
            · simp [LLBCSharp.AbsProj.containsSym] at hsym
              have hfalse := hfB.2 _ hp
              simp_all [GAbsProj.containsSym]

theorem substGStateNested2_freshLoan (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hfresh : Ω.FreshLoan ℓ) (hno : ∀ σ, outerLoanOf σ ≠ ℓ) :
    (substGStateNested2 outerLoanOf tps θ Ω).FreshLoan ℓ := by
  simp only [LLBCSharp.State.FreshLoan, LLBCSharp.State.containsLoan]
  simp only [GState.FreshLoan, GState.containsLoan, Bool.or_eq_false_iff,
    List.any_eq_false] at hfresh
  rintro (⟨id, vc, hid, hvc⟩ | ⟨Bc, hBc, hBlo⟩)
  · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    have hmem := mem_of_lookup_eq_some_n2 Ω.env hv
    have hf := hfresh.1 (id, v) hmem
    rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hvc with hl | ⟨σ, _, hlo⟩
    · simp_all
    · exact hno σ hlo
  · simp only [substGStateNested2, List.mem_flatMap] at hBc
    rcases hBc with ⟨B, hB, hBmem⟩
    have hfB := hfresh.2 B hB
    simp only [GRegionAbs.containsLoan, Bool.or_eq_true, not_or,
      Bool.not_eq_true, List.any_eq_false] at hfB
    simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
      LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hBlo
    dsimp only [substGRegionAbsListNested2] at hBmem
    cases hBimp : B.isImplicit
    · simp only [hBimp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBmem
      subst hBmem
      rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
      · simp only [List.mem_map] at hvc
        obtain ⟨v, hv, rfl⟩ := hvc
        rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hlo with hl | ⟨σ, _, heq⟩
        · have := hfB.1 v hv; simp_all
        · exact hno σ heq
      · simp only [List.mem_filterMap] at hpc
        obtain ⟨p, hp, hsubp⟩ := hpc
        have hfalse := hfB.2 p hp
        cases p <;> simp [substGAbsProj?] at hsubp <;> rcases hsubp with ⟨_, rfl⟩ <;>
          simp_all [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan]
    · simp only [hBimp, ↓reduceIte] at hBmem
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBmem
      rcases hBmem with rfl | rfl | rfl
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp only [List.mem_flatMap] at hvc
          obtain ⟨p, _, hpv⟩ := hvc
          cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;>
            · simp [LLBCSharp.Val.containsLoan, beq_iff_eq] at hlo
              exact hno _ hlo.symm
        · simp at hpc
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, _, hpp⟩ := hpc
          cases p <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            · simp [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hlo
              exact hno _ hlo.symm
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, _, hpp⟩ := hpc
          cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
            simp [LLBCSharp.AbsProj.containsLoan] at hlo

theorem substGStateNested2_envTypesPreservedStrong (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω₀ Ω₁ : GState}
    (hdom : ∀ id, (Ω₀.lookupIdent? id).isSome = true → (Ω₁.lookupIdent? id).isSome = true)
    (hty : ∀ id u₀ u₁, Ω₀.lookupIdent? id = some u₀ → Ω₁.lookupIdent? id = some u₁ →
      u₁.ty.eqUpToRegions u₀.ty = true) :
    EnvTypesPreservedStrong (substGStateNested2 outerLoanOf tps θ Ω₀)
      (substGStateNested2 outerLoanOf tps θ Ω₁) := by
  constructor
  · intro id hid
    rw [substGStateNested2_lookupIdent?] at hid ⊢
    simpa [Option.isSome_map] using hdom id (by simpa [Option.isSome_map] using hid)
  · intro id uc₀ uc₁ huc₀ huc₁
    rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at huc₀
    rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at huc₁
    obtain ⟨u₀, hu₀, rfl⟩ := huc₀
    obtain ⟨u₁, hu₁, rfl⟩ := huc₁
    have h0 := substGValNested2_ty outerLoanOf θ u₀
    have h1 := substGValNested2_ty outerLoanOf θ u₁
    have h01 := eqUpToRegions_substGTySym_of_eqUpToRegions (hty id u₀ u₁ hu₀ hu₁) θ
    exact LLBCSharp.eqUpToRegions_stateValTy_iff.mpr
      (LLBCSharp.eqUpToRegions_stateValTy_right_iff.mpr (h1.trans (h01.trans h0.symm)))

end ValueAndStateLowering

/-! ## Section 3: Operational & Straight-Line Reorganization Simulation -/

section OperationalSimulation

theorem substGHoleNested2_appendStep {h : GHole} (hh : h.isRootedClean = true) (s : GHole) :
    substGHoleNested2 (h.appendStep s) = substGValHole (substGHoleNested2 h) s := by
  cases h with
  | inVar x h' => exact substGValHole_appendStep (.id x) hh s
  | inAbs aid idx h' => exact substGValHole_appendStep (.abs (nestedTvarAbsId aid 0) idx) hh s
  | _ => cases hh

theorem validAbsShapeNested2_setIdent {tps : List TyParamDecl} {Ω : GState}
    (hvs : ValidAbsShapeNested2 tps Ω) (id : LLBCSharp.Ident) (v : GVal) :
    ValidAbsShapeNested2 tps (Ω.setIdent id v) :=
  hvs

theorem validAbsShapeNested2_eraseIdent {tps : List TyParamDecl} {Ω : GState}
    (hvs : ValidAbsShapeNested2 tps Ω) (id : LLBCSharp.Ident) :
    ValidAbsShapeNested2 tps (Ω.eraseIdent id) :=
  hvs

theorem validAbsShapeNested2_updateHole?_noAbs {tps : List TyParamDecl} {Ω Ω' : GState}
    (hvs : ValidAbsShapeNested2 tps Ω) {h : GHole} {w : GVal}
    (hno : h.insideAbs = false) (hupd : Ω.updateHole? h w = some Ω') :
    ValidAbsShapeNested2 tps Ω' := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨_, _, _, _, rfl⟩ := hupd
    exact hvs
  | inAbs _ _ _ => simp [GHole.insideAbs] at hno
  | _ => cases hupd

mutual
theorem resolvePlaceGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h →
      LLBCSharp.ResolvePlace (substGStateNested2 outerLoanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleNested2 h)
  | _, _, _, .base hdom =>
    LLBCSharp.ResolvePlace.base (by simpa [substGStateNested2_inDom] using hdom)
  | _, _, _, .projPairFst hp hlook => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairFst ih hlookc
  | _, .proj p .snd, _, .projPairSnd hp hlook hpair hnoTvar hfst => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rcases hpair with ⟨τ₀, τ₁, hpt⟩
    have hty := substGPlaceSym_ty θ hnoTvar
    rw [hpt] at hty
    have hs := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hfst
    rw [hpt] at hs
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairSnd ih hlookc
      (by simpa [GTy.projTy, hty, substGTySym_pair, LLBCSharp.Ty.fstSize] using hs)
  | _, _, _, .projSumLeft hp hlook => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumLeft ih hlookc
  | _, _, _, .projSumRight hp hlook => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumRight ih hlookc
  | _, _, _, .derefMutBorrow hk hp hlook => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.derefMutBorrow hk ih hlookc
  | _, _, _, .derefSharedBorrow hp hlook hloan => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hloanc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hloan
    dsimp only [substGValNested2] at hlookc hloanc
    exact LLBCSharp.ResolvePlace.derefSharedBorrow ih hlookc hloanc

theorem resolvePlaceInGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h →
      LLBCSharp.ResolvePlaceIn (substGStateNested2 outerLoanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleNested2 h)
  | _, _, _, .sub hp =>
    LLBCSharp.ResolvePlaceIn.sub (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hp)
  | _, _, _, .sharedLoan hp hlook => by
    have ih := resolvePlaceInGen_substNested2 outerLoanOf tps θ hvs hp
    have hlookc := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    dsimp only [substGValNested2] at hlookc
    rw [substGHoleNested2_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlaceIn.sharedLoan ih hlookc
end

theorem readPlaceGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω)
    {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} (hrd : ReadPlaceGen Ω k p v) :
    LLBCSharp.ReadPlace (substGStateNested2 outerLoanOf tps θ Ω) k
      (substGPlaceSym θ p) (substGValNested2 outerLoanOf θ v) := by
  cases hrd with
  | mk hnoTvar hres hlook hsize =>
    have hsz := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize
    rw [← substGPlaceSym_ty θ hnoTvar] at hsz
    exact LLBCSharp.ReadPlace.mk
      (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres)
      (substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook)
      hsz

theorem copyValGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {Ω : GState} :
    ∀ {v v' : GVal}, CopyValGen tps Ω v v' →
      LLBCSharp.CopyVal .llbcSharp (substGStateNested2 outerLoanOf tps θ Ω)
        (substGValNested2 outerLoanOf θ v) (substGValNested2 outerLoanOf θ v')
  | _, _, .scalar l => by
    cases l <;> exact LLBCSharp.CopyVal.scalar _
  | _, _, .unit => LLBCSharp.CopyVal.scalar _
  | _, _, .sharedBorrow ℓ τ => LLBCSharp.CopyVal.sharedBorrow ℓ (substGTySym θ τ)
  | _, _, .sharedLoan hcopy =>
    LLBCSharp.CopyVal.sharedLoan (copyValGen_substNested2 outerLoanOf hval hcopy)
  | _, _, .sumLeft hcopy =>
    LLBCSharp.CopyVal.sumLeft (copyValGen_substNested2 outerLoanOf hval hcopy)
  | _, _, .sumRight hcopy =>
    LLBCSharp.CopyVal.sumRight (copyValGen_substNested2 outerLoanOf hval hcopy)
  | _, _, .pair h₀ h₁ hdisj =>
    LLBCSharp.CopyVal.pair
      (copyValGen_substNested2 outerLoanOf hval h₀)
      (copyValGen_substNested2 outerLoanOf hval h₁)
      (by
        intro σ hσ
        rw [substGValNested2_containsSym] at hσ ⊢
        exact hdisj σ hσ)
  | _, _, .sym hfresh hcopy =>
    LLBCSharp.CopyVal.sym (Or.inr rfl)
      (substGStateNested2_freshSym outerLoanOf tps θ hfresh)
      (substGTySym_isCopy_of_isCopyOf_nested2 hval hcopy)

/-- `EvalOpGen.move` with `h.insideAbs = false` automatically preserves `ValidAbsShapeNested2`. -/
def EvalOpGen.noAbsHole : ∀ {tps : List TyParamDecl} {Ω Ω' : GState} {op : GOperand} {v : GVal},
    EvalOpGen tps Ω op v Ω' → Bool
  | _, _, _, _, _, .move (h := h) .. => !h.insideAbs
  | _, _, _, _, _, .copy .. => true
  | _, _, _, _, _, .const _ | _, _, _, _, _, .unit => true
  | _, _, _, _, _, .sumLeft he => he.noAbsHole
  | _, _, _, _, _, .sumRight he => he.noAbsHole
  | _, _, _, _, _, .pair he₀ he₁ _ => he₀.noAbsHole && he₁.noAbsHole

theorem evalOpGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ValidAbsShapeNested2 tps Ω → he.noAbsHole = true →
      LLBCSharp.EvalOp .llbcSharp (substGStateNested2 outerLoanOf tps θ Ω)
        (substGOperandSym θ op) (substGValNested2 outerLoanOf θ v)
        (substGStateNested2 outerLoanOf tps θ Ω') ∧ ValidAbsShapeNested2 tps Ω'
  | Ω, _, _, _, .move (p := p) (h := h) hnoTvar hres hlook hvalid hupd hsize, hvs, hna => by
    simp only [EvalOpGen.noAbsHole, Bool.not_eq_true'] at hna
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hna
    have hsz := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize
    rw [← substGPlaceSym_ty θ hnoTvar] at hsz
    refine ⟨LLBCSharp.EvalOp.move
      (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres)
      (substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook)
      (substGValNested2_canMove outerLoanOf θ _ hvalid)
      (by
        have hu := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
        dsimp only [substGValNested2] at hu
        have hty := substGPlaceSym_ty θ hnoTvar
        change (substGStateNested2 outerLoanOf tps θ Ω).update (substGHoleNested2 h)
          (.bot (substGPlaceSym θ p).ty) = some _
        rw [hty]
        exact hu)
      hsz, validAbsShapeNested2_updateHole?_noAbs hvs hna hupd⟩
  | _, _, _, _, .copy hrd hcopy, hvs, _ =>
    ⟨LLBCSharp.EvalOp.copy
      (readPlaceGen_substNested2 outerLoanOf tps θ hvs hrd)
      (copyValGen_substNested2 outerLoanOf hval hcopy), hvs⟩
  | _, _, _, _, .const l, hvs, _ => by
    cases l <;> exact ⟨LLBCSharp.EvalOp.const _, hvs⟩
  | _, _, _, _, .unit, hvs, _ => ⟨LLBCSharp.EvalOp.const .unit, hvs⟩
  | _, _, _, _, .sumLeft he, hvs, hna => by
    obtain ⟨ih, hvs'⟩ := evalOpGen_substNested2 outerLoanOf hval he hvs hna
    exact ⟨LLBCSharp.EvalOp.sumLeft ih, hvs'⟩
  | _, _, _, _, .sumRight he, hvs, hna => by
    obtain ⟨ih, hvs'⟩ := evalOpGen_substNested2 outerLoanOf hval he hvs hna
    exact ⟨LLBCSharp.EvalOp.sumRight ih, hvs'⟩
  | _, _, _, _, .pair he₀ he₁ hdisj, hvs, hna => by
    simp only [EvalOpGen.noAbsHole, Bool.and_eq_true] at hna
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hna.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hna.2
    refine ⟨LLBCSharp.EvalOp.pair ih₀ ih₁ ?_, hvs₂⟩
    intro σ hσ hmem
    rw [substGValNested2_containsSym] at hσ ⊢
    refine hdisj σ hσ fun id w hid => ?_
    have hmc := hmem id (substGValNested2 outerLoanOf θ w)
      (by simp [substGStateNested2_lookupIdent?, hid])
    simpa [substGValNested2_containsSym] using hmc

/-- Side condition restricting `EvalRvalGen` to constructors safe under 2-tier nested `tvar`
    substitution (`h.insideAbs = false`, `outerLoanOf` disjoint from fresh explicit loans, and
    exact `.ty` preservation on shared/reserved borrows). -/
def EvalRvalGen.validNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ {tps : List TyParamDecl} {Ω Ω' : GState} {rv : GRval} {v : GVal},
      EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, _, .op he => he.noAbsHole = true
  | _, _, _, _, _, .mutBorrow (h := h) (ℓ := ℓ) .. =>
    h.insideAbs = false ∧ ∀ σ, outerLoanOf σ ≠ ℓ
  | _, _, _, _, _, .sharedBorrow (h := h) (v := v) (ℓ := ℓ) .. =>
    h.insideAbs = false ∧ (∀ σ, outerLoanOf σ ≠ ℓ) ∧
      (substGValNested2 outerLoanOf θ v).ty = substGTySym θ v.ty
  | _, _, _, _, _, .reservedBorrow (h := h) (v := v) (ℓ := ℓ) .. =>
    h.insideAbs = false ∧ (∀ σ, outerLoanOf σ ≠ ℓ) ∧
      (substGValNested2 outerLoanOf θ v).ty = substGTySym θ v.ty
  | _, _, _, _, _, .unOpNeg he | _, _, _, _, _, .unOpNot he => he.noAbsHole = true
  | _, _, _, _, _, .binOpAdd he₀ he₁ | _, _, _, _, _, .binOpSub he₀ he₁
  | _, _, _, _, _, .binOpMul he₀ he₁ | _, _, _, _, _, .binOpLe he₀ he₁
  | _, _, _, _, _, .binOpEq he₀ he₁ => he₀.noAbsHole = true ∧ he₁.noAbsHole = true

private theorem substSymBNested2_ne_loanShr (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (σ : LLBCSharp.SymId) (τs : LLBCSharp.Ty) (ℓ : LLBC.Loan) (w : LLBCSharp.Val) :
    substSymBNested2 outerLoanOf σ τs ≠ LLBCSharp.Val.loanShr ℓ w := by
  intro h
  cases τs <;> simp only [substSymBNested2] at h <;> split at h <;> cases h

private theorem sharedLoanStepGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan}
    (hloan : SharedLoanStepGen Ω v v' ℓ) (hno : ∀ σ, outerLoanOf σ ≠ ℓ) :
    LLBCSharp.SharedLoanStep (substGStateNested2 outerLoanOf tps θ Ω)
      (substGValNested2 outerLoanOf θ v) (substGValNested2 outerLoanOf θ v') ℓ := by
  cases hloan with
  | reuse heq =>
    subst heq
    exact .inl ⟨_, rfl, rfl⟩
  | fresh hnot hfresh =>
    refine .inr ⟨?_, substGStateNested2_freshLoan outerLoanOf tps θ hfresh hno, rfl⟩
    intro ℓ₀ w heq
    cases v with
    | loanShr ℓ₁ v₁ =>
      simp only [substGValNested2, LLBCSharp.Val.loanShr.injEq] at heq
      exact hnot ℓ₀ v₁ (by rw [heq.1])
    | symB σ τ =>
      exact absurd heq (substSymBNested2_ne_loanShr outerLoanOf σ (substGTySym θ τ) ℓ₀ w)
    | _ => simp [substGValNested2] at heq

theorem evalRvalGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (he : EvalRvalGen tps Ω rv v Ω'),
      ValidAbsShapeNested2 tps Ω → he.validNested2 outerLoanOf θ →
      LLBCSharp.EvalRval .llbcSharp (substGStateNested2 outerLoanOf tps θ Ω)
        (substGRvalSym θ rv) (substGValNested2 outerLoanOf θ v)
        (substGStateNested2 outerLoanOf tps θ Ω') ∧ ValidAbsShapeNested2 tps Ω'
  | _, _, _, _, .op he, hvs, hv => by
    obtain ⟨ih, hvs'⟩ := evalOpGen_substNested2 outerLoanOf hval he hvs hv
    exact ⟨LLBCSharp.EvalRval.op ih, hvs'⟩
  | Ω, _, _, _, .mutBorrow hnoTvar hres hlook hvalid hfresh hupd hsize hty, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    rcases hv with ⟨hna, hno⟩
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hna
    have hsz := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize
    have hty_c := (substGValNested2_ty outerLoanOf θ _).trans
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)
    refine ⟨LLBCSharp.EvalRval.mutBorrow
      (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres)
      (substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook)
      (substGValNested2_canMove outerLoanOf θ _ hvalid)
      (substGStateNested2_freshLoan outerLoanOf tps θ hfresh hno)
      (by
        have hu := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
        dsimp only [substGValNested2] at hu
        exact hu)
      hsz hty_c, validAbsShapeNested2_updateHole?_noAbs hvs hna hupd⟩
  | Ω, Ω', _, _, .sharedBorrow (v := v) (v' := v') (ℓ := ℓ) hnoTvar hres hlook hvalid hloan hupd huniq, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    rcases hv with ⟨hna, hno, htyeq⟩
    have hloan_c := sharedLoanStepGen_substNested2 outerLoanOf tps θ hloan hno
    have hupdc := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    have hrb := LLBCSharp.EvalRval.sharedBorrow (m := .llbcSharp)
      (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres)
      (substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook)
      (substGValNested2_canTakeImmBor outerLoanOf θ _ hvalid)
      hloan_c hupdc
      (substGStateNested2_uniqueAbsIn outerLoanOf tps θ (lookupHole?_some_isRootedClean hlook) huniq)
    rw [htyeq] at hrb
    exact ⟨hrb, validAbsShapeNested2_updateHole?_noAbs hvs hna hupd⟩
  | Ω, Ω', _, _, .reservedBorrow (v := v) (v' := v') (ℓ := ℓ) hnoTvar hres hlook hvalid hloan hupd, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    rcases hv with ⟨hna, hno, htyeq⟩
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hna
    have hloan_c := sharedLoanStepGen_substNested2 outerLoanOf tps θ hloan hno
    have hupdc := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    have hrb := LLBCSharp.EvalRval.reservedBorrow (m := .llbcSharp)
      (resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres)
      (substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook)
      (substGValNested2_canTakeImmBor outerLoanOf θ _ hvalid)
      hloan_c hupdc
    rw [htyeq] at hrb
    exact ⟨hrb, validAbsShapeNested2_updateHole?_noAbs hvs hna hupd⟩
  | _, _, _, _, .unOpNeg he, hvs, hv => by
    obtain ⟨ih, hvs'⟩ := evalOpGen_substNested2 outerLoanOf hval he hvs hv
    exact ⟨LLBCSharp.EvalRval.unOpNeg ih, hvs'⟩
  | _, _, _, _, .unOpNot he, hvs, hv => by
    obtain ⟨ih, hvs'⟩ := evalOpGen_substNested2 outerLoanOf hval he hvs hv
    exact ⟨LLBCSharp.EvalRval.unOpNot ih, hvs'⟩
  | _, _, _, _, .binOpAdd he₀ he₁, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hv.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hv.2
    exact ⟨LLBCSharp.EvalRval.binOpAdd ih₀ ih₁, hvs₂⟩
  | _, _, _, _, .binOpSub he₀ he₁, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hv.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hv.2
    exact ⟨LLBCSharp.EvalRval.binOpSub ih₀ ih₁, hvs₂⟩
  | _, _, _, _, .binOpMul he₀ he₁, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hv.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hv.2
    exact ⟨LLBCSharp.EvalRval.binOpMul ih₀ ih₁, hvs₂⟩
  | _, _, _, _, .binOpLe he₀ he₁, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hv.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hv.2
    exact ⟨LLBCSharp.EvalRval.binOpLe ih₀ ih₁, hvs₂⟩
  | _, _, _, _, .binOpEq he₀ he₁, hvs, hv => by
    dsimp only [EvalRvalGen.validNested2] at hv
    obtain ⟨ih₀, hvs₁⟩ := evalOpGen_substNested2 outerLoanOf hval he₀ hvs hv.1
    obtain ⟨ih₁, hvs₂⟩ := evalOpGen_substNested2 outerLoanOf hval he₁ hvs₁ hv.2
    exact ⟨LLBCSharp.EvalRval.binOpEq ih₀ ih₁, hvs₂⟩

/-- Whether `ReorgGen` uses only `.refl` and `.trans` (straight-line functions needing no
    reorganization steps). -/
def ReorgGen.isReflTrans {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ → Bool
  | _, _, .refl _ => true
  | _, _, .trans h₀₁ h₁₂ => h₀₁.isReflTrans && h₁₂.isReflTrans
  | _, _, .endMutBorrow ..
  | _, _, .endShrBorrow ..
  | _, _, .endSharedLoan ..
  | _, _, .activateReserved ..
  | _, _, .endAbstraction ..
  | _, _, .endAbstractionNested ..
  | _, _, .splitPendingMutBorrow ..
  | _, _, .dropStaticMut ..
  | _, _, .dropStaticLoanMut ..
  | _, _, .dropStaticLoanShr ..
  | _, _, .freezeStatic ..
  | _, _, .clearStaticAbs .. => false

/-- Lower a straight-line `ReorgGen` (`.refl`/`.trans`) into a concrete ITree continuation
    transformer (`id`). -/
def lowerReorgGenContNested2 {E : Effect.{0}} {R : Type} {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ →
      (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | _, _, _ => fun k => k

theorem reorgGen_substNested2 {E : Effect.{0}} {R : Type}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      h.isReflTrans = true →
      ∀ (k : LLBCSharp.ContITree E R),
        LLBCSharp.ReorgITree (substGStateNested2 outerLoanOf tps θ Ω₀)
          (substGStateNested2 outerLoanOf tps θ Ω₁) k (lowerReorgGenContNested2 h k) := by
  intro Ω₀ Ω₁ h hrt k
  cases h with
  | refl _ => exact LLBCSharp.ReorgITreeM.none
  | trans h₀₁ h₁₂ =>
    simp only [ReorgGen.isReflTrans, Bool.and_eq_true] at hrt
    exact LLBCSharp.ReorgITreeM.seq
      (reorgGen_substNested2 outerLoanOf tps θ h₀₁ hrt.1 (lowerReorgGenContNested2 h₁₂ k))
      (reorgGen_substNested2 outerLoanOf tps θ h₁₂ hrt.2 k)
  | _ => cases hrt

theorem reorgGen_preserves_validAbsShapeNested2 {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      h.isReflTrans = true → ValidAbsShapeNested2 tps Ω₀ → ValidAbsShapeNested2 tps Ω₁ := by
  intro Ω₀ Ω₁ h hrt hvs
  cases h with
  | refl _ => exact hvs
  | trans h₀₁ h₁₂ =>
    simp only [ReorgGen.isReflTrans, Bool.and_eq_true] at hrt
    exact reorgGen_preserves_validAbsShapeNested2 h₁₂ hrt.2
      (reorgGen_preserves_validAbsShapeNested2 h₀₁ hrt.1 hvs)
  | _ => cases hrt

end OperationalSimulation
