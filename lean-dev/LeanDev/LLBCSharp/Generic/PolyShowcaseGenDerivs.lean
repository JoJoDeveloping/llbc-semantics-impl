import LeanDev.LLBCSharp.Generic.BorrowCheck
import LeanDev.LLBCSharp.Generic.Decls
import LeanDev.LLBCSharp.Generic.SubstTop

/-!
# Polymorphism-Showcase Single-Pass Generic Derivations (`Generic/PolyShowcaseGenDerivs.lean`)

Defines and proves single-pass generic `GenDeriv`s (`BorrowChecksGen`) and `ValidTySubst`
witnesses (both positive and negative trait-bound rejections) for three polymorphism showcases:
1. **Trait-Bounded `Copy` Polymorphism (`dupCopyGenDecl`)**:
   `fn dup_copy<T: Copy + 'static>(x : T) -> (T, T)` — accepts `Int` and `(Int, Bool)`, while
   statically rejecting non-`Copy` `Cell<Int>` and `&'2 mut Int`.
2. **Shared-Borrow Interior-Mutability Copy Polymorphism (`dupShrGenDecl`)**:
   `fn dup_shr<'0, T: 'static>(x : &'0 T) -> Int` — duplicates `x : &'0 T` into
   `p : (&'0 T, &'0 T) = (copy x, copy x)` via `CopyValGen.sharedBorrow` *without* requiring
   `T : Copy`, passing both shared borrows to `use_shr_pair<'0, T: 'static>(a : &'0 T, b : &'0 T) -> Int`
   and instantiating cleanly at both `T = Int` and interior-mutable `T = Cell<Int>`.
3. **Multi-Type-Parameter Polymorphism (`pairSwapGenDecl`)**:
   `fn pair_swap<T, U>(p : (T, U)) -> (U, T)` — polymorphic over two unconstrained, potentially
   borrow-bearing type parameters `<T, U>`, instantiating and lowering via `SubstTop` at
   `(Int, Cell<Int>)`, `(Option<&'2 Int>, Option<&'3 Int>)`, and
   `(MutexGuard<'2, Int>, Option<&'3 Int>)` (where `.adt` / `.sum` heads satisfy
   `SubstInstSig.flatTvarShapeOk`).
-/

namespace LeanDev.LLBCSharp.Generic.PolyShowcase

open LeanDev.LLBCSharp.Generic

/-! ## Section 0: Shared Generic Derivation Helpers -/

def stateRel_cast {tps : List TyParamDecl} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (hr : StateRelGen tps Ω₀ Ω₁) : StateRelGen tps Ω₀ Ω₂ :=
  h ▸ hr

def initExternList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : InitExternGenList tps Ω τs A₀ P₀ M₀) :
    InitExternGenList tps Ω τs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

def projOutputList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {vs : List GVal}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : ProjOutputGenList tps Ω τs vs A₀ P₀ M₀) :
    ProjOutputGenList tps Ω τs vs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

def stateRel_clearUnnamedEmpty {tps : List TyParamDecl} {Ω : GState}
    (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω.lookupIdent? (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows tps = true) :
    StateRelGen tps Ω (Ω.eraseIdent (.unnamed u)) := by
  have hrel := StateRelGen.toAbs (tps := tps) (Ω_l := Ω) (u := u) (v := v) (As := [])
    hlook (.empty hplain) (by simp) (fun _ hmem => by cases hmem)
  simpa [GState.pushAbsList] using hrel

theorem sizeEqBool_of_eqUpToRegions {τ₁ τ₂ : GTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    sizeEqBool τ₁ τ₂ = true := by
  unfold sizeEqBool sizeEqBoolAux
  simp [h]

theorem not_containsLoan_empty (ℓ : LLBC.Loan) :
    ¬ GAbsMap.containsLoan (fun _ => ([], [])) (fun _ => []) (fun _ => []) ℓ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

theorem not_containsSym_empty (σ : LLBCSharp.SymId) :
    ¬ GAbsMap.containsSym (fun _ => ([], [])) (fun _ => []) (fun _ => []) σ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

theorem gabsMap_containsLoan_of_support {R : List LLBC.RegionVar}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hsupp : ∀ r, r ∉ R → (A r).1 = [] ∧ (A r).2 = [] ∧ P r = [] ∧ M r = [])
    {ℓ : LLBC.Loan} (h : GAbsMap.containsLoan A P M ℓ) :
    R.any (fun r => (A r).1.any (GVal.containsLoan ℓ) || (A r).2.any (GAbsProj.containsLoan ℓ) ||
      (P r).any (GAbsProj.containsLoan ℓ) || (M r).any (GAbsProj.containsLoan ℓ)) = true := by
  rcases h with ⟨r, hr⟩
  have hmem : r ∈ R := by
    by_cases hm : r ∈ R
    · exact hm
    · obtain ⟨h1, h2, h3, h4⟩ := hsupp r hm
      simp [h1, h2, h3, h4] at hr
  refine List.any_eq_true.mpr ⟨r, hmem, ?_⟩
  rcases hr with hr | hr | hr | hr <;> simp [hr]

theorem gabsMap_containsSym_of_support {R : List LLBC.RegionVar}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hsupp : ∀ r, r ∉ R → (A r).1 = [] ∧ (A r).2 = [] ∧ P r = [] ∧ M r = [])
    {σ : LLBCSharp.SymId} (h : GAbsMap.containsSym A P M σ) :
    R.any (fun r => (A r).1.any (GVal.containsSym σ) || (A r).2.any (GAbsProj.containsSym σ) ||
      (P r).any (GAbsProj.containsSym σ) || (M r).any (GAbsProj.containsSym σ)) = true := by
  rcases h with ⟨r, hr⟩
  have hmem : r ∈ R := by
    by_cases hm : r ∈ R
    · exact hm
    · obtain ⟨h1, h2, h3, h4⟩ := hsupp r hm
      simp [h1, h2, h3, h4] at hr
  refine List.any_eq_true.mpr ⟨r, hmem, ?_⟩
  rcases hr with hr | hr | hr | hr <;> simp [hr]

theorem projsTy_of_bool {tps : List TyParamDecl} {Ω : GState} {σ : LLBCSharp.SymId} {τ : GTy}
    (h : Ω.abs.all (fun A => A.projs.all (fun p =>
      !p.containsSym σ || (A.isImplicit && decide (p.ty = τ) &&
        p.regions.all (fun r => decide (r ∈ τ.allRegionsGen tps))))) = true) :
    ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps := by
  intro A hA p hp hcs
  rw [List.all_eq_true] at h
  have hpall := h A hA
  rw [List.all_eq_true] at hpall
  have hok := hpall p hp
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  rcases hok with hfalse | ⟨⟨himp, hty⟩, hregs⟩
  · rw [hcs] at hfalse; cases hfalse
  · exact ⟨himp, hty, hregs⟩

/-! ## Section 1: Trait-Bounded `Copy` Polymorphism (`dupCopyGenDecl`) -/

/-- `fn dup_copy<T: Copy + 'static>(x : T) -> (T, T) { ret := (copy x, copy x); return }` -/
def dupCopyGenDecl : GFunDecl :=
  { name := "dup_copy"
    tyParams := [{ id := 0, isCopy := true, noBorrows := true }]
    regions := []
    params := [("x", .tvar 0)]
    locals := []
    retVar := "ret"
    retTy := .pair (.tvar 0) (.tvar 0)
    body :=
      .seq
        (.assign (.var "ret" (.pair (.tvar 0) (.tvar 0)))
          (.op (.pair (.copy (.var "x" (.tvar 0))) (.copy (.var "x" (.tvar 0))))))
        .ret }

def dupCopy_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def dupCopy_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def dupCopy_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []

def dupCopy_abs_in : List GRegionAbs :=
  buildGenAbsList dupCopyGenDecl [] [] []
    (fun _ => ([], [])) (fun _ => []) (fun _ => [])

def dupCopy_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("x", .sym 0 (.tvar 0))]).bindBotVars
    dupCopyGenDecl.locals).setIdent (.var dupCopyGenDecl.retVar) (.bot dupCopyGenDecl.retTy)).pushAbsList
    dupCopy_abs_in

def dupCopy_init :
    InitSymGen dupCopyGenDecl [] dupCopy_A_ext dupCopy_P_ext dupCopy_M_ext
      [.sym 0 (.tvar 0)] dupCopy_Ω₀ := by
  have hext0 : InitExternGen dupCopyGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      dupCopy_A_ext dupCopy_P_ext dupCopy_M_ext :=
    InitExternGen.symbolic rfl
  have hout0 : ProjOutputGen dupCopyGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      (.sym 0 (.tvar 0)) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl rfl
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
    (A_in := dupCopy_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; rfl)
      (InitExternGenList.cons hext0 .nil ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
  · refine projOutputList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; rfl)
      (ProjOutputGenList.cons hout0 .nil ?_)
    refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
  · intro ℓ h; exact False.elim (not_containsLoan_empty ℓ h)
  · intro σ h; exact False.elim (not_containsSym_empty σ h)

def dupCopy_vret : GVal :=
  .pair (.sym 1 (.tvar 0)) (.sym 2 (.tvar 0))

def dupCopy_Ω₁_mid : GState :=
  (dupCopy_Ω₀.updateHole? (.inVar (.var "ret") .hole) dupCopy_vret).getD dupCopy_Ω₀

def dupCopy_Ω_exit : GState :=
  dupCopy_Ω₁_mid.setIdent (.unnamed 0) (.bot (.pair (.tvar 0) (.tvar 0)))

def dupCopy_eval :
    SymEvalStmtGen dupCopyGenDecl.tyParams [dupCopyGenDecl] []
      dupCopy_Ω₀ dupCopyGenDecl.body [(.ret, dupCopy_Ω_exit)] := by
  have hread : ReadPlaceGen dupCopy_Ω₀ .imm (.var "x" (.tvar 0)) (.sym 0 (.tvar 0)) :=
    ReadPlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hc1 : EvalOpGen dupCopyGenDecl.tyParams dupCopy_Ω₀ (.copy (.var "x" (.tvar 0)))
      (.sym 1 (.tvar 0)) dupCopy_Ω₀ :=
    EvalOpGen.copy hread (CopyValGen.sym rfl rfl)
  have hc2 : EvalOpGen dupCopyGenDecl.tyParams dupCopy_Ω₀ (.copy (.var "x" (.tvar 0)))
      (.sym 2 (.tvar 0)) dupCopy_Ω₀ :=
    EvalOpGen.copy hread (CopyValGen.sym rfl rfl)
  have hpair : EvalOpGen dupCopyGenDecl.tyParams dupCopy_Ω₀
      (.pair (.copy (.var "x" (.tvar 0))) (.copy (.var "x" (.tvar 0))))
      dupCopy_vret dupCopy_Ω₀ := by
    refine EvalOpGen.pair hc1 hc2 ?_
    intro σ h _
    simp only [GVal.containsSym, beq_iff_eq] at h
    subst h; rfl
  have hev : SymEvalStmtGen dupCopyGenDecl.tyParams [dupCopyGenDecl] []
      dupCopy_Ω₀
      (.assign (.var "ret" (.pair (.tvar 0) (.tvar 0)))
        (.op (.pair (.copy (.var "x" (.tvar 0))) (.copy (.var "x" (.tvar 0))))))
      [(.unit, dupCopy_Ω_exit)] := by
    refine SymEvalStmtGen.assign (v := dupCopy_vret) (Ω' := dupCopy_Ω₀) (.op hpair) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide)
  exact SymEvalStmtGen.seq hev
    (SymEvalContGen.consUnit (SymEvalStmtGen.ret dupCopy_Ω_exit) (.nil .ret))

def dupCopy_A_sig : List GRegionAbs :=
  buildGenAbsList dupCopyGenDecl [] [] []
    (fun _ => ([], [])) (fun _ => []) (fun _ => [])

def dupCopyFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars dupCopyGenDecl.params).bindBotVars
    dupCopyGenDecl.locals).setIdent (.var dupCopyGenDecl.retVar)
    (.sym 3 (.pair (.tvar 0) (.tvar 0)))).pushAbsList dupCopy_A_sig

def dupCopy_rel_final :
    StateRelGen dupCopyGenDecl.tyParams dupCopy_Ω_exit dupCopyFinalState := by
  have h1 : StateRelGen dupCopyGenDecl.tyParams dupCopy_Ω_exit
      (dupCopy_Ω_exit.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.bot (.pair (.tvar 0) (.tvar 0))) rfl rfl
  let Ω_er := dupCopy_Ω_exit.eraseIdent (.unnamed 0)
  let Ω_mx1 := (Ω_er.updateHole? (.inVar (.var "x") .hole) (.bot (.tvar 0))).getD Ω_er
  have h2a : StateRelGen dupCopyGenDecl.tyParams Ω_er (Ω_mx1.setIdent (.unnamed 0) (.sym 0 (.tvar 0))) :=
    StateRelGen.moveValue (h := .inVar (.var "x") .hole) (v := .sym 0 (.tvar 0))
      (u := 0) (τ := .tvar 0) rfl rfl rfl rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  have h2b : StateRelGen dupCopyGenDecl.tyParams (Ω_mx1.setIdent (.unnamed 0) (.sym 0 (.tvar 0)))
      ((Ω_mx1.setIdent (.unnamed 0) (.sym 0 (.tvar 0))).eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.sym 0 (.tvar 0)) rfl rfl
  let Ω_cx := (Ω_mx1.setIdent (.unnamed 0) (.sym 0 (.tvar 0))).eraseIdent (.unnamed 0)
  let Ω_sym := (Ω_cx.updateHole? (.inVar (.var "ret") .hole)
    (.sym 3 (.pair (.tvar 0) (.tvar 0)))).getD Ω_cx
  have h3 : StateRelGen dupCopyGenDecl.tyParams Ω_cx Ω_sym :=
    StateRelGen.toSymbolic (h := .inVar (.var "ret") .hole) (v := dupCopy_vret)
      (σ := 3) (τ := .pair (.tvar 0) (.tvar 0))
      rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  have hfin : Ω_sym = dupCopyFinalState := rfl
  exact .trans h1 (.trans h2a (.trans h2b (stateRel_cast hfin h3)))

def dupCopyFinal :
    FinalSymGen dupCopyGenDecl [] dupCopy_A_ext dupCopy_P_ext dupCopy_M_ext
      dupCopy_Ω₀ dupCopy_Ω_exit dupCopyFinalState :=
  FinalSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
    (impLinks := fun _ => []) (v_out := .sym 3 (.pair (.tvar 0) (.tvar 0)))
    (A_sig := dupCopy_A_sig)
    rfl rfl (by decide)
    (fun p hp => by simp [dupCopyGenDecl, GFunDecl.implicitRegions] at hp)
    (ProjOutputGen.symbolic rfl rfl)
    (ProjOutputGen.symbolic rfl rfl)
    (fun p hp => by simp [dupCopyGenDecl, GFunDecl.implicitRegions] at hp)
    (fun _ _ => rfl) rfl rfl dupCopy_rel_final

def dupCopyFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ =>
      FinalSymGen dupCopyGenDecl [] dupCopy_A_ext dupCopy_P_ext dupCopy_M_ext
        dupCopy_Ω₀ Ω' Ω₁) :=
  if h : Ω' = dupCopy_Ω_exit then some (h ▸ ⟨dupCopyFinalState, dupCopyFinal⟩) else none

@[simp] theorem dupCopyFinalHint_exit :
    dupCopyFinalHint dupCopy_Ω_exit = some ⟨dupCopyFinalState, dupCopyFinal⟩ := by
  simp only [dupCopyFinalHint, dite_true]

def dupCopyGenDeriv : GenDeriv [dupCopyGenDecl] [] dupCopyGenDecl :=
  GenDeriv.mk dupCopy_init dupCopy_eval fun p hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact Or.inr ⟨dupCopyFinalState, rfl, ⟨dupCopyFinal⟩⟩

theorem dupCopyGen_borrowChecksGen :
    BorrowChecksGen [dupCopyGenDecl] [] dupCopyGenDecl :=
  ⟨dupCopyGenDeriv⟩

abbrev θ_pairIntBool : TySubst := fun _ => .pair .int .bool

theorem validTySubst_dupCopy_int :
    ValidTySubst dupCopyGenDecl.tyParams dupCopyGenDecl.regions Decls.θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_dupCopy_pairIntBool :
    ValidTySubst dupCopyGenDecl.tyParams dupCopyGenDecl.regions (fun _ => .pair .int .bool) :=
  validTySubstBool_sound (by decide)

theorem not_validTySubst_dupCopy_cellInt :
    ¬ ValidTySubst dupCopyGenDecl.tyParams dupCopyGenDecl.regions Decls.θ_cellInt := by
  intro h
  have htp := h { id := 0, isCopy := true, noBorrows := true } (by decide)
  have hcopy := htp.2.2.2.2.2.1 rfl
  revert hcopy; decide

theorem not_validTySubst_dupCopy_mutInt :
    ¬ ValidTySubst dupCopyGenDecl.tyParams dupCopyGenDecl.regions (Decls.θ_mutInt 2) := by
  intro h
  have htp := h { id := 0, isCopy := true, noBorrows := true } (by decide)
  have hcopy := htp.2.2.2.2.2.1 rfl
  revert hcopy; decide

/-! ## Section 2: Shared-Borrow Interior-Mutability Copy Polymorphism (`dupShrGenDecl`) -/

/-- Generic signature `fn use_shr_pair<'0, T: 'static>(a : &'0 T, b : &'0 T) -> Int`:
    consumes two simultaneous shared borrows `&'0 T` (e.g. `Cell<Int>` interior mutation + read). -/
def gUseShrPairSig : GFunSig :=
  { name := "use_shr_pair"
    tyParams := [{ id := 0, noBorrows := true }]
    regions := [0]
    params := [("a", .ref 0 (.tvar 0)), ("b", .ref 0 (.tvar 0))]
    retTy := .int
    outlives := []
    emitBack := false
    pureShrOk := true
    noUnwind := true }

theorem substGFunSig_gUseShrPairSig_eq (τ : LLBC.Ty) (hnb : τ.hasBorrows = false) :
    substGFunSig (fun _ => τ) gUseShrPairSig =
      { name := "use_shr_pair"
        regions := [0]
        params := [("a", .ref 0 τ), ("b", .ref 0 τ)]
        retTy := .int
        emitBack := false
        outlives := []
        pureShrOk := true } := by
  have har := Decls.allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ hnb
  simp [substGFunSig, gUseShrPairSig, instRegions, instOutlives, dedupRegionsAux,
    LLBCSharp.Ty.nonStaticRegions, har, substGTy]

/-- `fn dup_shr<'0, T: 'static>(x : &'0 T) -> Int`:
    showcases Rust's `&'0 T : Copy` even when `T : !Copy` (`Cell<Int>`):
    `T` does NOT declare `isCopy = true`, yet `CopyValGen.sharedBorrow` duplicates `x : &'0 T`
    into `p : (&'0 T, &'0 T) = (copy x, copy x)` and passes both shared borrows to `use_shr_pair`. -/
def dupShrGenDecl : GFunDecl :=
  let rTy : GTy := .ref 0 (.tvar 0)
  let pTy : GTy := .pair rTy rTy
  { name := "dup_shr"
    tyParams := [{ id := 0, noBorrows := true }]
    regions := [0]
    params := [("x", rTy)]
    locals := [("p", pTy)]
    retVar := "ret"
    retTy := .int
    body :=
      .seq
        (.assign (.var "p" pTy)
          (.op (.pair (.copy (.var "x" rTy)) (.copy (.var "x" rTy)))))
        (.seq
          (.call (.var "ret" .int) "use_shr_pair"
            [.move (.proj (.var "p" pTy) .fst), .move (.proj (.var "p" pTy) .snd)])
          .ret) }

abbrev dupShr_rTy : GTy := .ref 0 (.tvar 0)
abbrev dupShr_pTy : GTy := .pair dupShr_rTy dupShr_rTy

def dupShr_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 0 then [.borrowShr 0 (.tvar 0)] else [], [])
def dupShr_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def dupShr_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []

def dupShr_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 0 then [.loanShr 1 (.sym 0 (.tvar 0))] else [], [])
def dupShr_P_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []
def dupShr_M_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []

def dupShr_abs_in : List GRegionAbs :=
  buildGenAbsList dupShrGenDecl [0] [] []
    (fun r => ((dupShr_A_ext r).1 ++ (dupShr_A_out0 r).1, (dupShr_A_ext r).2 ++ (dupShr_A_out0 r).2))
    (fun r => dupShr_P_ext r ++ dupShr_P_out0 r)
    (fun r => dupShr_M_ext r ++ dupShr_M_out0 r)

def dupShr_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("x", .borrowShr 1 (.tvar 0))]).bindBotVars
    dupShrGenDecl.locals).setIdent (.var dupShrGenDecl.retVar) (.bot dupShrGenDecl.retTy)).pushAbsList
    dupShr_abs_in

def dupShr_init :
    InitSymGen dupShrGenDecl [0] dupShr_A_ext dupShr_P_ext dupShr_M_ext
      [.borrowShr 1 (.tvar 0)] dupShr_Ω₀ := by
  have hext0 : InitExternGen dupShrGenDecl.tyParams (GState.mk [] [] 0 0 0) dupShr_rTy
      dupShr_A_ext dupShr_P_ext dupShr_M_ext :=
    InitExternGen.shared (ℓ := 0) rfl rfl
  have hout0 : ProjOutputGen dupShrGenDecl.tyParams (GState.mk [] [] 0 0 0) dupShr_rTy
      (.borrowShr 1 (.tvar 0)) dupShr_A_out0 dupShr_P_out0 dupShr_M_out0 :=
    ProjOutputGen.shared (σ := 0) (ℓ := 1) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := dupShr_A_out0) (P_out := dupShr_P_out0) (M_out := dupShr_M_out0)
    (A_in := dupShr_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [dupShr_A_ext, hr])
      (by funext r; rfl) (by funext r; rfl)
      (InitExternGenList.cons hext0 .nil ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
  · refine projOutputList_cast
      (by funext r; by_cases hr : r = 0 <;> simp [dupShr_A_out0, hr])
      (by funext r; rfl) (by funext r; rfl)
      (ProjOutputGenList.cons hout0 .nil ?_)
    refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [0])
      (fun r hr => by simp at hr; simp [dupShr_A_ext, dupShr_P_ext, dupShr_M_ext, hr]) h
    simp [dupShr_A_ext, dupShr_P_ext, dupShr_M_ext, GVal.containsLoan] at hb
    subst hb
    refine ⟨rfl, fun hcon => ?_⟩
    have hc := gabsMap_containsLoan_of_support (R := [0])
      (fun r hr => by simp at hr; simp [dupShr_A_out0, dupShr_P_out0, dupShr_M_out0, hr]) hcon
    revert hc; decide
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [0])
      (fun r hr => by simp at hr; simp [dupShr_A_ext, dupShr_P_ext, dupShr_M_ext, hr]) h
    simp [dupShr_A_ext, dupShr_P_ext, dupShr_M_ext, GVal.containsSym] at hb

def dupShr_vp : GVal :=
  .pair (.borrowShr 1 (.tvar 0)) (.borrowShr 1 (.tvar 0))

def dupShr_Ω₁_pre : GState :=
  (dupShr_Ω₀.updateHole? (.inVar (.var "p") .hole) dupShr_vp).getD dupShr_Ω₀

def dupShr_Ω₁ : GState :=
  dupShr_Ω₁_pre.setIdent (.unnamed 0) (.bot dupShr_pTy)

def dupShr_Ω₂_a : GState :=
  (dupShr_Ω₁.updateHole?
    (.inVar (.var "p") (.pairL .hole (.borrowShr 1 (.tvar 0))))
    (.bot dupShr_rTy)).getD dupShr_Ω₁

def dupShr_Ω₂_b : GState :=
  (dupShr_Ω₂_a.updateHole?
    (.inVar (.var "p") (.pairR (.bot dupShr_rTy) .hole))
    (.bot dupShr_rTy)).getD dupShr_Ω₂_a

def dupShr_call_abs : GRegionAbs :=
  { absId := 1, regions := [0],
    vals := [.borrowShr 1 (.tvar 0), .borrowShr 1 (.tvar 0)],
    projs := [], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }

def dupShr_Ω_abs : GState :=
  dupShr_Ω₂_b.pushAbsList [dupShr_call_abs]

def dupShr_Ω₃_pre : GState :=
  (dupShr_Ω_abs.updateHole? (.inVar (.var "ret") .hole) (.sym 1 .int)).getD dupShr_Ω_abs

def dupShr_Ω_raw : GState :=
  dupShr_Ω₃_pre.setIdent (.unnamed 1) (.bot .int)

def dupShr_eval_raw :
    SymEvalStmtGen dupShrGenDecl.tyParams [dupShrGenDecl] [gUseShrPairSig]
      dupShr_Ω₀ dupShrGenDecl.body [(.ret, dupShr_Ω_raw)] := by
  have hread_x : ReadPlaceGen dupShr_Ω₀ .imm (.var "x" dupShr_rTy) (.borrowShr 1 (.tvar 0)) :=
    ReadPlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hcopy_x : EvalOpGen dupShrGenDecl.tyParams dupShr_Ω₀ (.copy (.var "x" dupShr_rTy))
      (.borrowShr 1 (.tvar 0)) dupShr_Ω₀ :=
    EvalOpGen.copy hread_x (CopyValGen.sharedBorrow 1 (.tvar 0))
  have hpair_x : EvalOpGen dupShrGenDecl.tyParams dupShr_Ω₀
      (.pair (.copy (.var "x" dupShr_rTy)) (.copy (.var "x" dupShr_rTy)))
      dupShr_vp dupShr_Ω₀ :=
    EvalOpGen.pair hcopy_x hcopy_x (fun _ h _ => by cases h)
  have hs1 : SymEvalStmtGen dupShrGenDecl.tyParams [dupShrGenDecl] [gUseShrPairSig]
      dupShr_Ω₀
      (.assign (.var "p" dupShr_pTy)
        (.op (.pair (.copy (.var "x" dupShr_rTy)) (.copy (.var "x" dupShr_rTy)))))
      [(.unit, dupShr_Ω₁)] := by
    refine SymEvalStmtGen.assign (v := dupShr_vp) (Ω' := dupShr_Ω₀) (.op hpair_x) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide)
  have hmv_a : EvalOpGen dupShrGenDecl.tyParams dupShr_Ω₁
      (.move (.proj (.var "p" dupShr_pTy) .fst))
      (.borrowShr 1 (.tvar 0)) dupShr_Ω₂_a :=
    EvalOpGen.move rfl
      (ResolvePlaceGen.projPairFst (ResolvePlaceInGen.sub (ResolvePlaceGen.base rfl)) rfl)
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hmv_b : EvalOpGen dupShrGenDecl.tyParams dupShr_Ω₂_a
      (.move (.proj (.var "p" dupShr_pTy) .snd))
      (.borrowShr 1 (.tvar 0)) dupShr_Ω₂_b :=
    EvalOpGen.move rfl
      (ResolvePlaceGen.projPairSnd (ResolvePlaceInGen.sub (ResolvePlaceGen.base rfl)) rfl
        ⟨dupShr_rTy, dupShr_rTy, rfl⟩ rfl (sizeEqBool_of_eqUpToRegions (by decide)))
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hargs : EvalArgsGen dupShrGenDecl.tyParams dupShr_Ω₁
      [.move (.proj (.var "p" dupShr_pTy) .fst), .move (.proj (.var "p" dupShr_pTy) .snd)]
      [.borrowShr 1 (.tvar 0), .borrowShr 1 (.tvar 0)] dupShr_Ω₂_b :=
    EvalArgsGen.cons hmv_a (EvalArgsGen.cons hmv_b (.nil _))
  have hwt1 : WellTypedArgGen dupShrGenDecl.tyParams dupShr_Ω₂_b [0] false
      (.borrowShr 1 (.tvar 0)) dupShr_rTy :=
    WellTypedArgGen.shared (h_loan := .inAbs 0 1 .hole) (v_shr := .sym 0 (.tvar 0))
      (by decide) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl
  have hinst : GInstSig dupShrGenDecl.tyParams gUseShrPairSig (fun _ => .tvar 0) id
      dupShr_Ω₂_b [.borrowShr 1 (.tvar 0), .borrowShr 1 (.tvar 0)]
      (.sym 1 .int) [dupShr_call_abs] dupShr_Ω_abs := by
    refine GInstSig.mk (paramTys := [dupShr_rTy, dupShr_rTy]) (retTy := .int)
      (absIds := [1]) (pipeIds := []) (mainImpIds := []) (staticId := 100)
      (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := fun r => if r == 0 then [.borrowShr 1 (.tvar 0), .borrowShr 1 (.tvar 0)] else [])
      (A_in_projs := fun _ => []) (P_in := fun _ => [])
      (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
      rfl rfl (by decide) rfl rfl rfl (by decide)
      (by intro id hid; simp only [List.append_nil, List.mem_singleton] at hid; subst hid; rfl)
      (WellTypedArgsGen.cons hwt1 (WellTypedArgsGen.cons hwt1 .nil))
      ?_ (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
      ?_ ?_ (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    · intro ρ hρ
      have hρ0 : ρ = 0 := by simpa [gUseShrPairSig, dupShrGenDecl, implicitRegsGen] using hρ
      subst hρ0
      exact ⟨ProjInputsGen.cons (ProjInputGen.shared rfl)
        (ProjInputsGen.cons (ProjInputGen.shared rfl) .nil)⟩
    · intro v hv ℓ hℓ
      have hv' : v = .borrowShr 1 (.tvar 0) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> rfl
      subst hv'
      simp only [GVal.containsBorrowShrRes, beq_iff_eq] at hℓ
      subst hℓ
      exact ⟨.inAbs 0 1 .hole, .sym 0 (.tvar 0), rfl⟩
    · intro _ _ ℓ hℓ
      rcases hℓ with hℓ | hℓ
      · cases hℓ
      · exact False.elim (not_containsLoan_empty ℓ hℓ)
  have hs2 : SymEvalStmtGen dupShrGenDecl.tyParams [dupShrGenDecl] [gUseShrPairSig]
      dupShr_Ω₁
      (.call (.var "ret" .int) "use_shr_pair"
        [.move (.proj (.var "p" dupShr_pTy) .fst), .move (.proj (.var "p" dupShr_pTy) .snd)])
      [(.unit, dupShr_Ω_raw)] := by
    refine SymEvalStmtGen.callSymbolic (sig := gUseShrPairSig)
      (tyInst := fun _ => .tvar 0) (regMap := id)
      rfl (Or.inl (List.mem_singleton.mpr rfl)) rfl (by decide)
      (fun tp htp hnb => by simp [dupShrGenDecl] at htp; subst htp; cases hnb)
      ?_ (by decide) hargs hinst
      (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
        (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
        (by decide) (by decide))
      rfl
    intro tp htp
    simp only [gUseShrPairSig, List.mem_singleton] at htp
    subst htp
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      (fun hc => Bool.noConfusion hc), (fun hf => Bool.noConfusion hf),
      (fun hs => Bool.noConfusion hs), (fun hsy => Bool.noConfusion hsy),
      (fun _ => rfl), (fun ho => absurd rfl ho), ?_, ?_, rfl, nofun, fun _ => rfl, nofun⟩
    · intro ρ hρ; cases hρ
    · intro tp' htp' hne; simp [gUseShrPairSig] at htp'; subst htp'; exact absurd rfl hne
  exact SymEvalStmtGen.seq hs1
    (SymEvalContGen.consUnit
      (SymEvalStmtGen.seq hs2
        (SymEvalContGen.consUnit (SymEvalStmtGen.ret dupShr_Ω_raw) (.nil .ret)))
      (.nil _))

def dupShr_abs0 : GRegionAbs :=
  { absId := 0, regions := [0],
    vals := [.borrowShr 0 (.tvar 0), .loanShr 1 (.sym 0 (.tvar 0))],
    projs := [], waitsOn := [], edgeOutIds := [],
    isImplicit := false, isPipe := false, noPureShr := false }

def dupShr_Ω_clean_vars : GState :=
  let Ωa := (dupShr_Ω_raw.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)
  let Ωb := (Ωa.updateHole? (.inVar (.var "p") .hole) (.bot dupShr_pTy)).getD Ωa
  (Ωb.setIdent (.unnamed 0) (.pair (.bot dupShr_rTy) (.bot dupShr_rTy))).eraseIdent (.unnamed 0)

def dupShr_Ω_merged : GState :=
  ((dupShr_Ω_clean_vars.removeAbs 0).removeAbs 1).pushAbs dupShr_abs0

def dupShr_rel_raw_merged :
    StateRelGen dupShrGenDecl.tyParams dupShr_Ω_raw dupShr_Ω_merged := by
  have hu0 : StateRelGen dupShrGenDecl.tyParams dupShr_Ω_raw
      (dupShr_Ω_raw.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.bot dupShr_pTy) rfl rfl
  have hu1 : StateRelGen dupShrGenDecl.tyParams (dupShr_Ω_raw.eraseIdent (.unnamed 0))
      ((dupShr_Ω_raw.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)) :=
    stateRel_clearUnnamedEmpty 1 (.bot .int) rfl rfl
  let Ωa := (dupShr_Ω_raw.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)
  let Ωb := (Ωa.updateHole? (.inVar (.var "p") .hole) (.bot dupShr_pTy)).getD Ωa
  have hp1 : StateRelGen dupShrGenDecl.tyParams Ωa
      (Ωb.setIdent (.unnamed 0) (.pair (.bot dupShr_rTy) (.bot dupShr_rTy))) :=
    StateRelGen.moveValue (h := .inVar (.var "p") .hole)
      (v := .pair (.bot dupShr_rTy) (.bot dupShr_rTy)) (u := 0) (τ := dupShr_pTy)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  have hp2 : StateRelGen dupShrGenDecl.tyParams
      (Ωb.setIdent (.unnamed 0) (.pair (.bot dupShr_rTy) (.bot dupShr_rTy)))
      dupShr_Ω_clean_vars :=
    stateRel_clearUnnamedEmpty 0 (.pair (.bot dupShr_rTy) (.bot dupShr_rTy)) rfl rfl
  have habs : dupShr_Ω_clean_vars.abs = [dupShr_abs0, dupShr_call_abs] := by decide
  have hm : StateRelGen dupShrGenDecl.tyParams dupShr_Ω_clean_vars dupShr_Ω_merged := by
    refine StateRelGen.mergeAbs (Ω_l := dupShr_Ω_clean_vars)
      (A₀ := dupShr_abs0) (A₁ := dupShr_call_abs) (A := dupShr_abs0)
      (by decide) (by decide) (by decide) ?_
      (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide)
      ?_ ?_ ?_ ?_ ?_ (by decide) rfl rfl ?_ ?_ ?_
      (fun _ h => by cases h) (fun _ h => by cases h) rfl rfl
    · exact MergeAbsGen.sharedCancel (v := .sym 0 (.tvar 0))
        (pre₁ := []) (suf₁ := [.borrowShr 1 (.tvar 0)]) (by decide) rfl
        (MergeAbsGen.sharedCancel (v := .sym 0 (.tvar 0))
          (pre₁ := []) (suf₁ := []) (by decide) rfl
          (MergeAbsGen.union _ _ 0 ⟨by decide, by decide⟩ ⟨rfl, rfl⟩))
    · intro ℓ h1 _
      have hℓ : ℓ = 1 := by
        simp [dupShr_call_abs, GRegionAbs.containsBorrowShrRes, GVal.containsBorrowShrRes] at h1
        exact h1
      subst hℓ; decide
    · intro ℓ h0 _
      simp [dupShr_abs0, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro ℓ h0 _
      simp [dupShr_abs0, GRegionAbs.containsLoanMut, GVal.containsLoanMut] at h0
    · intro _ _ _ _ _ h _; cases h
    · intro _ h; cases h
    · intro C hC _ _
      rw [habs] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> decide
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> simp [dupShr_abs0, dupShr_call_abs] at hp
    · rintro ℓ τ R ⟨C, hC, hp⟩
      rw [habs] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> simp [dupShr_abs0, dupShr_call_abs] at hp
  exact .trans hu0 (.trans hu1 (.trans hp1 (.trans hp2 hm)))

def dupShr_Ω_end_x : GState :=
  (dupShr_Ω_merged.updateHole? (.inVar (.var "x") .hole) (.bot dupShr_rTy)).getD dupShr_Ω_merged

def dupShr_Ω_exit : GState :=
  (dupShr_Ω_end_x.updateHole? (.inAbs 0 1 .hole) (.sym 0 (.tvar 0))).getD dupShr_Ω_end_x

def dupShr_reorg_post :
    ReorgGen dupShrGenDecl.tyParams dupShr_Ω_merged dupShr_Ω_exit := by
  have h1 : ReorgGen dupShrGenDecl.tyParams dupShr_Ω_merged dupShr_Ω_end_x :=
    ReorgGen.endShrBorrow (h := .inVar (.var "x") .hole) (h_loan := .inAbs 0 1 .hole)
      (ℓ := 1) (v := .borrowShr 1 (.tvar 0)) (v' := .sym 0 (.tvar 0))
      rfl ⟨.tvar 0, Or.inl rfl⟩ rfl rfl rfl rfl
  have h2 : ReorgGen dupShrGenDecl.tyParams dupShr_Ω_end_x dupShr_Ω_exit :=
    ReorgGen.endSharedLoan (h := .inAbs 0 1 .hole) (ℓ := 1) (v := .sym 0 (.tvar 0))
      rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
      (by simp [GHole.UniqueAbsIn, GHole.absId?, GState.UniqueAbsAt]; decide)
  exact .trans h1 h2

def dupShr_eval :
    SymEvalStmtGen dupShrGenDecl.tyParams [dupShrGenDecl] [gUseShrPairSig]
      dupShr_Ω₀ dupShrGenDecl.body [(.ret, dupShr_Ω_exit)] :=
  let hj : SymEvalStmtGen dupShrGenDecl.tyParams [dupShrGenDecl] [gUseShrPairSig]
      dupShr_Ω₀ dupShrGenDecl.body [(.ret, dupShr_Ω_merged)] :=
    SymEvalStmtGen.join dupShr_eval_raw
      (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨(.ret, dupShr_Ω_merged), List.mem_singleton.mpr rfl, rfl, ⟨dupShr_rel_raw_merged⟩⟩)
      (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact ⟨(.ret, dupShr_Ω_raw), List.mem_singleton.mpr rfl, rfl, ⟨dupShr_rel_raw_merged⟩⟩)
  SymEvalStmtGen.postReorg hj
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨(.ret, dupShr_Ω_exit), List.mem_singleton.mpr rfl, rfl, ⟨dupShr_reorg_post⟩⟩)
    (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨(.ret, dupShr_Ω_merged), List.mem_singleton.mpr rfl, rfl, ⟨dupShr_reorg_post⟩⟩)

def dupShr_A_sig : List GRegionAbs :=
  buildGenAbsList dupShrGenDecl [0] [] []
    (fun r => ((dupShr_A_ext r).1, (dupShr_A_ext r).2))
    dupShr_P_ext dupShr_M_ext

def dupShrFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars dupShrGenDecl.params).bindBotVars
    dupShrGenDecl.locals).setIdent (.var dupShrGenDecl.retVar) (.sym 2 .int)).pushAbsList
    dupShr_A_sig

def dupShr_rel_final :
    StateRelGen dupShrGenDecl.tyParams dupShr_Ω_exit dupShrFinalState := by
  let Ω_sym := (dupShr_Ω_exit.updateHole? (.inVar (.var "ret") .hole) (.sym 2 .int)).getD dupShr_Ω_exit
  have h1 : StateRelGen dupShrGenDecl.tyParams dupShr_Ω_exit Ω_sym :=
    StateRelGen.toSymbolic (h := .inVar (.var "ret") .hole) (v := .sym 1 .int)
      (σ := 2) (τ := .int) rfl rfl rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  let A_ex : GRegionAbs :=
    { dupShr_abs0 with vals := [.borrowShr 0 (.tvar 0), .sym 0 (.tvar 0)] }
  have h2 : StateRelGen dupShrGenDecl.tyParams Ω_sym
      (Ω_sym.updateAbsVals 0 ([.borrowShr 0 (.tvar 0)] ++ [])) :=
    StateRelGen.absClearValue (Ω_l := Ω_sym) (A := A_ex)
      (pre := [.borrowShr 0 (.tvar 0)]) (v := .sym 0 (.tvar 0)) (suf := [])
      rfl rfl rfl (by unfold GState.UniqueAbsAt; decide)
  have hfin : Ω_sym.updateAbsVals 0 ([.borrowShr 0 (.tvar 0)] ++ []) = dupShrFinalState := by
    decide
  exact .trans h1 (stateRel_cast hfin h2)

def dupShrFinal :
    FinalSymGen dupShrGenDecl [0] dupShr_A_ext dupShr_P_ext dupShr_M_ext
      dupShr_Ω₀ dupShr_Ω_exit dupShrFinalState :=
  FinalSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
    (impLinks := fun _ => []) (v_out := .sym 2 .int) (A_sig := dupShr_A_sig)
    rfl rfl (by decide)
    (fun p hp => by simp [dupShrGenDecl, GFunDecl.implicitRegions] at hp)
    (ProjOutputGen.symbolic rfl rfl)
    (ProjOutputGen.symbolic rfl rfl)
    (fun p hp => by simp [dupShrGenDecl, GFunDecl.implicitRegions] at hp)
    (fun _ _ => rfl) rfl rfl dupShr_rel_final

def dupShrReorgHint (Ω₀ Ω₁ : GState) : Option (ReorgGen dupShrGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = dupShr_Ω_merged then
    if h1 : Ω₁ = dupShr_Ω_exit then some (h0 ▸ h1 ▸ dupShr_reorg_post) else none
  else none

@[simp] theorem dupShrReorgHint_merged_exit :
    dupShrReorgHint dupShr_Ω_merged dupShr_Ω_exit = some dupShr_reorg_post := by
  simp only [dupShrReorgHint, dite_true]

def dupShrRelHint (Ω₀ Ω₁ : GState) : Option (StateRelGen dupShrGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = dupShr_Ω_raw then
    if h1 : Ω₁ = dupShr_Ω_merged then some (h0 ▸ h1 ▸ dupShr_rel_raw_merged) else none
  else none

@[simp] theorem dupShrRelHint_raw_merged :
    dupShrRelHint dupShr_Ω_raw dupShr_Ω_merged = some dupShr_rel_raw_merged := by
  simp only [dupShrRelHint, dite_true]

def dupShrFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ =>
      FinalSymGen dupShrGenDecl [0] dupShr_A_ext dupShr_P_ext dupShr_M_ext
        dupShr_Ω₀ Ω' Ω₁) :=
  if h : Ω' = dupShr_Ω_exit then some (h ▸ ⟨dupShrFinalState, dupShrFinal⟩) else none

@[simp] theorem dupShrFinalHint_exit :
    dupShrFinalHint dupShr_Ω_exit = some ⟨dupShrFinalState, dupShrFinal⟩ := by
  simp only [dupShrFinalHint, dite_true]

def dupShrGenDeriv : GenDeriv [dupShrGenDecl] [gUseShrPairSig] dupShrGenDecl :=
  GenDeriv.mk dupShr_init dupShr_eval fun p hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact Or.inr ⟨dupShrFinalState, rfl, ⟨dupShrFinal⟩⟩

theorem dupShrGen_borrowChecksGen :
    BorrowChecksGen [dupShrGenDecl] [gUseShrPairSig] dupShrGenDecl :=
  ⟨dupShrGenDeriv⟩

theorem validTySubst_dupShr_int :
    ValidTySubst dupShrGenDecl.tyParams dupShrGenDecl.regions Decls.θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_dupShr_cellInt :
    ValidTySubst dupShrGenDecl.tyParams dupShrGenDecl.regions Decls.θ_cellInt :=
  validTySubstBool_sound (by decide)

/-! ## Section 3: Multi-Type-Parameter Polymorphism (`pairSwapGenDecl` over `<T, U>`) -/

/-- `fn pair_swap<T, U>(p : (T, U)) -> (U, T) { ret := (move p.1, move p.0); return }` -/
def pairSwapGenDecl : GFunDecl :=
  let inTy : GTy := .pair (.tvar 0) (.tvar 1)
  let outTy : GTy := .pair (.tvar 1) (.tvar 0)
  { name := "pair_swap"
    tyParams := [{ id := 0, implicitRegion := some 10 }, { id := 1, implicitRegion := some 11 }]
    regions := []
    params := [("p", inTy)]
    locals := []
    retVar := "ret"
    retTy := outTy
    body :=
      .seq
        (.assign (.var "ret" outTy)
          (.op (.pair (.move (.proj (.var "p" inTy) .snd))
                      (.move (.proj (.var "p" inTy) .fst)))))
        .ret }

abbrev pairSwap_inTy : GTy := .pair (.tvar 0) (.tvar 1)
abbrev pairSwap_outTy : GTy := .pair (.tvar 1) (.tvar 0)

def pairSwap_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def pairSwap_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def pairSwap_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r =>
    (if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []) ++
    (if r == 11 then [.projBorrows 1 (.tvar 1) [11]] else [])

def pairSwap_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def pairSwap_P_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []
def pairSwap_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r =>
    (if r == 10 then [.projLoans 2 (.tvar 0) [10]] else []) ++
    (if r == 11 then [.projLoans 3 (.tvar 1) [11]] else [])

def pairSwap_paramVal : GVal :=
  .pair (.symB 2 (.tvar 0)) (.symB 3 (.tvar 1))

def pairSwap_abs_in : List GRegionAbs :=
  buildGenAbsList pairSwapGenDecl [] [0, 1] [2, 3]
    (fun r => ((pairSwap_A_ext r).1 ++ (pairSwap_A_out0 r).1,
               (pairSwap_A_ext r).2 ++ (pairSwap_A_out0 r).2))
    (fun r => pairSwap_P_ext r ++ pairSwap_P_out0 r)
    (fun r => pairSwap_M_ext r ++ pairSwap_M_out0 r)

def pairSwap_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("p", pairSwap_paramVal)]).bindBotVars
    pairSwapGenDecl.locals).setIdent (.var pairSwapGenDecl.retVar)
    (.bot pairSwapGenDecl.retTy)).pushAbsList pairSwap_abs_in

def pairSwap_init :
    InitSymGen pairSwapGenDecl [] pairSwap_A_ext pairSwap_P_ext pairSwap_M_ext
      [pairSwap_paramVal] pairSwap_Ω₀ := by
  let M_e0 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []
  let M_e1 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 11 then [.projBorrows 1 (.tvar 1) [11]] else []
  have he0 : InitExternGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      (fun _ => ([], [])) (fun _ => []) M_e0 :=
    InitExternGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (σ_ext := 0)
      (by decide) rfl rfl rfl
  have he1 : InitExternGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 1)
      (fun _ => ([], [])) (fun _ => []) M_e1 :=
    InitExternGen.symProjTvar (tp := { id := 1, implicitRegion := some 11 }) (σ_ext := 1)
      (by decide) rfl rfl rfl
  have he_pair : InitExternGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) pairSwap_inTy
      (fun _ => ([] ++ [], [] ++ [])) (fun _ => [] ++ []) (fun r => M_e0 r ++ M_e1 r) := by
    refine InitExternGen.pair he0 he1 ?_ ?_
    · intro ℓ h
      have hb := gabsMap_containsLoan_of_support (R := [10])
        (fun r hr => by simp at hr; simp [M_e0, hr]) h
      simp [M_e0, GAbsProj.containsLoan] at hb
    · intro σ h hcon
      have hb := gabsMap_containsSym_of_support (R := [10])
        (fun r hr => by simp at hr; simp [M_e0, hr]) h
      simp [M_e0, GAbsProj.containsSym] at hb
      subst hb
      have hc := gabsMap_containsSym_of_support (R := [11])
        (fun r hr => by simp at hr; simp [M_e1, hr]) hcon
      revert hc; decide
  let M_o0 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 2 (.tvar 0) [10]] else []
  let M_o1 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 11 then [.projLoans 3 (.tvar 1) [11]] else []
  have ho0 : ProjOutputGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      (.symB 2 (.tvar 0)) (fun _ => ([], [])) (fun _ => []) M_o0 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (σ := 2)
      (by decide) rfl rfl rfl
  have ho1 : ProjOutputGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 1)
      (.symB 3 (.tvar 1)) (fun _ => ([], [])) (fun _ => []) M_o1 :=
    ProjOutputGen.symProjTvar (tp := { id := 1, implicitRegion := some 11 }) (σ := 3)
      (by decide) rfl rfl rfl
  have ho_pair : ProjOutputGen pairSwapGenDecl.tyParams (GState.mk [] [] 0 0 0) pairSwap_inTy
      pairSwap_paramVal (fun _ => ([] ++ [], [] ++ [])) (fun _ => [] ++ [])
      (fun r => M_o0 r ++ M_o1 r) := by
    refine ProjOutputGen.pair ho0 ho1 ⟨?_, ?_⟩
    · intro ℓ h
      rcases h with h | h
      · cases h
      · have hb := gabsMap_containsLoan_of_support (R := [10])
          (fun r hr => by simp at hr; simp [M_o0, hr]) h
        simp [M_o0, GAbsProj.containsLoan] at hb
    · intro σ h
      have hσ : σ = 2 := by
        rcases h with h | h
        · simpa [GVal.containsSym] using h
        · have hb := gabsMap_containsSym_of_support (R := [10])
            (fun r hr => by simp at hr; simp [M_o0, hr]) h
          simpa [M_o0, GAbsProj.containsSym] using hb
      subst hσ
      refine ⟨rfl, fun hcon => ?_⟩
      have hc := gabsMap_containsSym_of_support (R := [11])
        (fun r hr => by simp at hr; simp [M_o1, hr]) hcon
      revert hc; decide
  refine InitSymGen.mk (pipeIds := [0, 1]) (mainImpIds := [2, 3])
    (A_out := pairSwap_A_out0) (P_out := pairSwap_P_out0) (M_out := pairSwap_M_out0)
    (A_in := pairSwap_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast
      (by funext r; rfl) (by funext r; rfl)
      (by funext r; simp [pairSwap_M_ext, M_e0, M_e1])
      (InitExternGenList.cons he_pair .nil ?_ ?_)
    · intro ℓ _; exact not_containsLoan_empty ℓ
    · intro σ _; exact not_containsSym_empty σ
  · refine projOutputList_cast
      (by funext r; rfl) (by funext r; rfl)
      (by funext r; simp [pairSwap_M_out0, M_o0, M_o1])
      (ProjOutputGenList.cons ho_pair .nil ?_)
    refine ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [10, 11])
      (fun r hr => by simp at hr; simp [pairSwap_A_ext, pairSwap_P_ext, pairSwap_M_ext, hr.1, hr.2]) h
    simp [pairSwap_A_ext, pairSwap_P_ext, pairSwap_M_ext, GAbsProj.containsLoan] at hb
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [10, 11])
      (fun r hr => by simp at hr; simp [pairSwap_A_ext, pairSwap_P_ext, pairSwap_M_ext, hr.1, hr.2]) h
    simp [pairSwap_A_ext, pairSwap_P_ext, pairSwap_M_ext, GAbsProj.containsSym] at hb
    rcases hb with rfl | rfl <;> refine ⟨rfl, fun hcon => ?_⟩
    · have hc := gabsMap_containsSym_of_support (R := [10, 11])
        (fun r hr => by simp at hr; simp [pairSwap_A_out0, pairSwap_P_out0, pairSwap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide
    · have hc := gabsMap_containsSym_of_support (R := [10, 11])
        (fun r hr => by simp at hr; simp [pairSwap_A_out0, pairSwap_P_out0, pairSwap_M_out0, hr.1, hr.2]) hcon
      revert hc; decide

def pairSwap_Ω₁ : GState :=
  (pairSwap_Ω₀.updateHole?
    (.inVar (.var "p") (.pairR (.symB 2 (.tvar 0)) .hole))
    (.bot (.tvar 1))).getD pairSwap_Ω₀

def pairSwap_Ω₂ : GState :=
  (pairSwap_Ω₁.updateHole?
    (.inVar (.var "p") (.pairL .hole (.bot (.tvar 1))))
    (.bot (.tvar 0))).getD pairSwap_Ω₁

def pairSwap_vret : GVal :=
  .pair (.symB 3 (.tvar 1)) (.symB 2 (.tvar 0))

def pairSwap_Ω₃ : GState :=
  (pairSwap_Ω₂.updateHole? (.inVar (.var "ret") .hole) pairSwap_vret).getD pairSwap_Ω₂

def pairSwap_Ω_exit : GState :=
  pairSwap_Ω₃.setIdent (.unnamed 0) (.bot pairSwap_outTy)

def pairSwap_eval :
    SymEvalStmtGen pairSwapGenDecl.tyParams [pairSwapGenDecl] []
      pairSwap_Ω₀ pairSwapGenDecl.body [(.ret, pairSwap_Ω_exit)] := by
  have hsnd : EvalOpGen pairSwapGenDecl.tyParams pairSwap_Ω₀
      (.move (.proj (.var "p" pairSwap_inTy) .snd))
      (.symB 3 (.tvar 1)) pairSwap_Ω₁ :=
    EvalOpGen.move rfl
      (ResolvePlaceGen.projPairSnd (ResolvePlaceInGen.sub (ResolvePlaceGen.base rfl)) rfl
        ⟨.tvar 0, .tvar 1, rfl⟩ rfl (sizeEqBool_of_eqUpToRegions (by decide)))
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hfst : EvalOpGen pairSwapGenDecl.tyParams pairSwap_Ω₁
      (.move (.proj (.var "p" pairSwap_inTy) .fst))
      (.symB 2 (.tvar 0)) pairSwap_Ω₂ :=
    EvalOpGen.move rfl
      (ResolvePlaceGen.projPairFst (ResolvePlaceInGen.sub (ResolvePlaceGen.base rfl)) rfl)
      rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hpair : EvalOpGen pairSwapGenDecl.tyParams pairSwap_Ω₀
      (.pair (.move (.proj (.var "p" pairSwap_inTy) .snd))
             (.move (.proj (.var "p" pairSwap_inTy) .fst)))
      pairSwap_vret pairSwap_Ω₂ := by
    refine EvalOpGen.pair hsnd hfst ?_
    intro σ h _
    simp only [GVal.containsSym, beq_iff_eq] at h
    subst h; rfl
  have hev : SymEvalStmtGen pairSwapGenDecl.tyParams [pairSwapGenDecl] []
      pairSwap_Ω₀
      (.assign (.var "ret" pairSwap_outTy)
        (.op (.pair (.move (.proj (.var "p" pairSwap_inTy) .snd))
                    (.move (.proj (.var "p" pairSwap_inTy) .fst)))))
      [(.unit, pairSwap_Ω_exit)] := by
    refine SymEvalStmtGen.assign (v := pairSwap_vret) (Ω' := pairSwap_Ω₂) (.op hpair) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide)
  exact SymEvalStmtGen.seq hev
    (SymEvalContGen.consUnit (SymEvalStmtGen.ret pairSwap_Ω_exit) (.nil .ret))

def pairSwap_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r =>
    (if r == 11 then [.projLoans 4 (.tvar 1) [11]] else []) ++
    (if r == 10 then [.projLoans 5 (.tvar 0) [10]] else [])

def pairSwap_A_sig : List GRegionAbs :=
  buildGenAbsList pairSwapGenDecl [] [0, 1] [2, 3]
    (fun r => ((pairSwap_A_ext r).1, (pairSwap_A_ext r).2))
    (fun r => pairSwap_P_ext r)
    (fun r => pairSwap_M_out_f r ++ pairSwap_M_ext r)

def pairSwapFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars pairSwapGenDecl.params).bindBotVars
    pairSwapGenDecl.locals).setIdent (.var pairSwapGenDecl.retVar)
    (.pair (.symB 4 (.tvar 1)) (.symB 5 (.tvar 0)))).pushAbsList pairSwap_A_sig

def pairSwap_rel_final :
    StateRelGen pairSwapGenDecl.tyParams pairSwap_Ω_exit pairSwapFinalState := by
  have h1 : StateRelGen pairSwapGenDecl.tyParams pairSwap_Ω_exit
      (pairSwap_Ω_exit.eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.bot pairSwap_outTy) rfl rfl
  let Ω_er := pairSwap_Ω_exit.eraseIdent (.unnamed 0)
  let Ω_mp := (Ω_er.updateHole? (.inVar (.var "p") .hole) (.bot pairSwap_inTy)).getD Ω_er
  have hp1 : StateRelGen pairSwapGenDecl.tyParams Ω_er
      (Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1)))) :=
    StateRelGen.moveValue (h := .inVar (.var "p") .hole)
      (v := .pair (.bot (.tvar 0)) (.bot (.tvar 1))) (u := 0) (τ := pairSwap_inTy)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  have hp2 : StateRelGen pairSwapGenDecl.tyParams
      (Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1))))
      ((Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1)))).eraseIdent (.unnamed 0)) :=
    stateRel_clearUnnamedEmpty 0 (.pair (.bot (.tvar 0)) (.bot (.tvar 1))) rfl rfl
  let Ω_cp := (Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1)))).eraseIdent (.unnamed 0)
  have hs1 : StateRelGen pairSwapGenDecl.tyParams Ω_cp (Ω_cp.substSymB 4 3) :=
    StateRelGen.substSymBAt (.inVar (.var "ret") (.pairL .hole (.symB 2 (.tvar 0))))
      4 3 (.tvar 1) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
  let Ω_s1 := Ω_cp.substSymB 4 3
  have hs2 : StateRelGen pairSwapGenDecl.tyParams Ω_s1 (Ω_s1.substSymB 5 2) :=
    StateRelGen.substSymBAt (.inVar (.var "ret") (.pairR (.symB 4 (.tvar 1)) .hole))
      5 2 (.tvar 0) rfl rfl rfl rfl (projsTy_of_bool (by decide)) rfl
  let Ω_s2 := Ω_s1.substSymB 5 2
  let A2 : GRegionAbs :=
    { absId := 2, regions := [10],
      projs := [.projBorrows 0 (.tvar 0) [10], .projLoans 5 (.tvar 0) [10]],
      isImplicit := true, isPipe := false }
  have hperm2 : StateRelGen pairSwapGenDecl.tyParams Ω_s2
      (Ω_s2.updateAbsProjs 2 [.projLoans 5 (.tvar 0) [10], .projBorrows 0 (.tvar 0) [10]]) :=
    StateRelGen.absPermProjs (Ω_l := Ω_s2) (A := A2) rfl (List.Perm.swap _ _ _)
      (by decide) (by unfold GState.UniqueAbsAt; decide)
  let Ω_p2 := Ω_s2.updateAbsProjs 2 [.projLoans 5 (.tvar 0) [10], .projBorrows 0 (.tvar 0) [10]]
  let A3 : GRegionAbs :=
    { absId := 3, regions := [11],
      projs := [.projBorrows 1 (.tvar 1) [11], .projLoans 4 (.tvar 1) [11]],
      isImplicit := true, isPipe := false }
  have hperm3 : StateRelGen pairSwapGenDecl.tyParams Ω_p2
      (Ω_p2.updateAbsProjs 3 [.projLoans 4 (.tvar 1) [11], .projBorrows 1 (.tvar 1) [11]]) :=
    StateRelGen.absPermProjs (Ω_l := Ω_p2) (A := A3) rfl (List.Perm.swap _ _ _)
      (by decide) (by unfold GState.UniqueAbsAt; decide)
  have hfin :
      Ω_p2.updateAbsProjs 3 [.projLoans 4 (.tvar 1) [11], .projBorrows 1 (.tvar 1) [11]] =
        pairSwapFinalState := by
    decide
  exact .trans h1 (.trans hp1 (.trans hp2 (.trans hs1 (.trans hs2
    (.trans hperm2 (stateRel_cast hfin hperm3))))))

def pairSwap_retProj (Ω : GState)
    (hf4 : Ω.FreshSym 4) (hf5 : Ω.FreshSym 5) :
    ProjOutputGen pairSwapGenDecl.tyParams Ω pairSwap_outTy
      (.pair (.symB 4 (.tvar 1)) (.symB 5 (.tvar 0)))
      (fun _ => ([] ++ [], [] ++ [])) (fun _ => [] ++ []) pairSwap_M_out_f := by
  let M4 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 11 then [.projLoans 4 (.tvar 1) [11]] else []
  let M5 : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projLoans 5 (.tvar 0) [10]] else []
  have h4 : ProjOutputGen pairSwapGenDecl.tyParams Ω (.tvar 1) (.symB 4 (.tvar 1))
      (fun _ => ([], [])) (fun _ => []) M4 :=
    ProjOutputGen.symProjTvar (tp := { id := 1, implicitRegion := some 11 }) (σ := 4)
      (by decide) rfl rfl hf4
  have h5 : ProjOutputGen pairSwapGenDecl.tyParams Ω (.tvar 0) (.symB 5 (.tvar 0))
      (fun _ => ([], [])) (fun _ => []) M5 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (σ := 5)
      (by decide) rfl rfl hf5
  refine ProjOutputGen.pair h4 h5 ⟨?_, ?_⟩
  · intro ℓ h
    rcases h with h | h
    · cases h
    · have hb := gabsMap_containsLoan_of_support (R := [11])
        (fun r hr => by simp at hr; simp [M4, hr]) h
      simp [M4, GAbsProj.containsLoan] at hb
  · intro σ h
    have hσ : σ = 4 := by
      rcases h with h | h
      · simpa [GVal.containsSym] using h
      · have hb := gabsMap_containsSym_of_support (R := [11])
          (fun r hr => by simp at hr; simp [M4, hr]) h
        simpa [M4, GAbsProj.containsSym] using hb
    subst hσ
    refine ⟨rfl, fun hcon => ?_⟩
    have hc := gabsMap_containsSym_of_support (R := [10])
      (fun r hr => by simp at hr; simp [M5, hr]) hcon
    revert hc; decide

def pairSwapFinal :
    FinalSymGen pairSwapGenDecl [] pairSwap_A_ext pairSwap_P_ext pairSwap_M_ext
      pairSwap_Ω₀ pairSwap_Ω_exit pairSwapFinalState :=
  FinalSymGen.mk (pipeIds := [0, 1]) (mainImpIds := [2, 3])
    (A_out := fun _ => ([] ++ [], [] ++ [])) (P_out := fun _ => [] ++ [])
    (M_out := pairSwap_M_out_f) (impLinks := fun _ => [])
    (v_out := .pair (.symB 4 (.tvar 1)) (.symB 5 (.tvar 0)))
    (A_sig := pairSwap_A_sig)
    rfl rfl (by decide)
    (fun p _ hne => by
      simp [pairSwapGenDecl, GFunDecl.outerRegionsOfImplicit, GTy.collectOuterOfImplicit] at hne)
    (pairSwap_retProj pairSwap_Ω₀ rfl rfl)
    (pairSwap_retProj pairSwap_Ω_exit rfl rfl)
    (fun _ _ => by simp [GInternalLink.mutBeforeSymProjGen])
    (fun _ _ => rfl) rfl rfl pairSwap_rel_final

def pairSwapFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ =>
      FinalSymGen pairSwapGenDecl [] pairSwap_A_ext pairSwap_P_ext pairSwap_M_ext
        pairSwap_Ω₀ Ω' Ω₁) :=
  if h : Ω' = pairSwap_Ω_exit then some (h ▸ ⟨pairSwapFinalState, pairSwapFinal⟩) else none

@[simp] theorem pairSwapFinalHint_exit :
    pairSwapFinalHint pairSwap_Ω_exit = some ⟨pairSwapFinalState, pairSwapFinal⟩ := by
  simp only [pairSwapFinalHint, dite_true]

def pairSwapGenDeriv : GenDeriv [pairSwapGenDecl] [] pairSwapGenDecl :=
  GenDeriv.mk pairSwap_init pairSwap_eval fun p hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact Or.inr ⟨pairSwapFinalState, rfl, ⟨pairSwapFinal⟩⟩

theorem pairSwapGen_borrowChecksGen :
    BorrowChecksGen [pairSwapGenDecl] [] pairSwapGenDecl :=
  ⟨pairSwapGenDeriv⟩

def θ_int_cellInt : TySubst :=
  fun i => if i == 0 then .int else .adt (LLBC.CellLib.cellSpec .int)

def θ_optShr2_optShr3 : TySubst :=
  fun i => if i == 0 then .sum (.ref 2 .int) .unit else .sum (.ref 3 .int) .unit

def θ_mg2_optShr3 : TySubst :=
  fun i => if i == 0 then .adt (LLBC.MutexGuardLib.mutexGuardSpec 2 .int) else .sum (.ref 3 .int) .unit

theorem validTySubst_pairSwap_int_cellInt :
    ValidTySubst pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ_int_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_pairSwap_optShr2_optShr3 :
    ValidTySubst pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ_optShr2_optShr3 :=
  validTySubstBool_sound (by decide)

theorem validTySubst_pairSwap_mg2_optShr3 :
    ValidTySubst pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ_mg2_optShr3 :=
  validTySubstBool_sound (by decide)

/-! ## Section 4: Hint-Index Definitional Alignment & Shared `FunDeclFlatSubstWF` Decidable Checker -/

def funDeclFlatSubstWFBool (gfd : GFunDecl) (θ : TySubst) : Bool :=
  (gfd.tyParams.map TyParamDecl.id).Nodup &&
  gfd.tyParams.all (fun tp => tp.noBorrows || tp.implicitRegion.isSome) &&
  gfd.tyParams.all (fun tp => !tp.noBorrows || tp.implicitRegion.isNone) &&
  gfd.tyParams.all (fun tp => match tp.implicitRegion with
    | none => true | some r_tp => !gfd.regions.contains r_tp) &&
  gfd.tyParams.all (fun tp => gfd.tyParams.all (fun tp' =>
    (tp'.id == tp.id) || !tp.implicitRegion.isSome || (tp'.implicitRegion != tp.implicitRegion))) &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id))) &&
  gfd.params.all (fun p => tvarIn gfd.tyParams p.2) &&
  tvarIn gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => explicitRegsIn gfd.regions p.2) &&
  explicitRegsIn gfd.regions gfd.retTy &&
  gfd.params.all (fun p => noMutAroundBorrows gfd.tyParams θ p.2) &&
  noMutAroundBorrows gfd.tyParams θ gfd.retTy &&
  gfd.params.all (fun p => adtTyArgsNoBorrows gfd.tyParams p.2) &&
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy &&
  gfd.outlives.isEmpty &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    !(LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows || tp.outlivesRegions.isEmpty) &&
  !gfd.regions.contains LLBCSharp.staticRegion &&
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) &&
  gfd.params.all (fun p => GTy.staticShapeOkOf gfd.tyParams p.2) &&
  gfd.locals.all (fun p => GTy.staticShapeOkOf gfd.tyParams p.2) &&
  GTy.staticShapeOkOf gfd.tyParams gfd.retTy &&
  GStmt.staticShapeOkOf gfd.tyParams gfd.body

theorem funDeclFlatSubstWF_of_bool {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hb : funDeclFlatSubstWFBool gfd θ = true := by decide) :
    FunDeclFlatSubstWF gfd θ := by
  have hb_orig := hb
  simp only [funDeclFlatSubstWFBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    beq_iff_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, _h17⟩, h18⟩, h19⟩, h20⟩, h21⟩
  have h17' : (gfd.tyParams.all fun tp => tp.outlivesRegions.all fun x => x != LLBCSharp.staticRegion) = true := by
    simp only [funDeclFlatSubstWFBool, Bool.and_eq_true] at hb_orig
    exact hb_orig.1.1.1.1.2
  refine ⟨hval, hnd, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_,
    h16, h17', h18, h19, h20, h21⟩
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
    rcases h4 tp htp tp' htp' with (h1 | h1) | h2
    · exact hne h1
    · exact Bool.false_ne_true (h1.symm.trans his)
    · exact (bne_iff_ne.mp h2) heq
  · intro tp htp hnb
    rcases h5 tp htp with hnb_t | hsh
    · cases hnb.symm.trans hnb_t
    · exact hsh
  · intro tp htp hnb hbor
    rcases h15 tp htp with (h1 | h1) | h1
    · cases hnb.symm.trans h1
    · cases hbor.symm.trans h1
    · exact h1

theorem dupCopyFinalHint_type_ok :
    FinalHint dupCopyGenDecl dupCopyGenDeriv.absIdsOf dupCopyGenDeriv.A_extOf
      dupCopyGenDeriv.P_extOf dupCopyGenDeriv.M_extOf dupCopyGenDeriv.Ω₀Of =
    FinalHint dupCopyGenDecl [] dupCopy_A_ext dupCopy_P_ext dupCopy_M_ext dupCopy_Ω₀ :=
  rfl

theorem dupShrFinalHint_type_ok :
    FinalHint dupShrGenDecl dupShrGenDeriv.absIdsOf dupShrGenDeriv.A_extOf
      dupShrGenDeriv.P_extOf dupShrGenDeriv.M_extOf dupShrGenDeriv.Ω₀Of =
    FinalHint dupShrGenDecl [0] dupShr_A_ext dupShr_P_ext dupShr_M_ext dupShr_Ω₀ :=
  rfl

theorem pairSwapFinalHint_type_ok :
    FinalHint pairSwapGenDecl pairSwapGenDeriv.absIdsOf pairSwapGenDeriv.A_extOf
      pairSwapGenDeriv.P_extOf pairSwapGenDeriv.M_extOf pairSwapGenDeriv.Ω₀Of =
    FinalHint pairSwapGenDecl [] pairSwap_A_ext pairSwap_P_ext pairSwap_M_ext pairSwap_Ω₀ :=
  rfl

/-! ## Section 5: Shared `StateRelGen.validForConcrete` Decidable Checker (`stateRelValidBool`) -/

def mergeConcreteValidBool (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs) : Bool :=
  (A₀.isErased tps θ && A₁.isErased tps θ) ||
  (!A₀.isErased tps θ && !A₁.isErased tps θ &&
    Ω_l.abs.all (fun B => B.waitsOn.isEmpty && B.edgeOutIds.isEmpty) &&
    (A₀.regions ++ A₁.regions).all (fun r₁ =>
      (A₀.regions ++ A₁.regions).all (fun r₂ =>
        (r₁ == r₂) || (mapRegion tps θ r₁).all (fun c => !(mapRegion tps θ r₂).contains c))) &&
    A₀.projs.all (fun | .projLoans _ τ _ => τ.noRawPtrRegionsOf tps | _ => true) &&
    (let Ω_c := substGStateWith false (fun _ => 0) tps θ Ω_l
     let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
       (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]
     match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
           substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A_out with
     | some A₀_c, some A₁_c, some A_c =>
       A₀_c.vals.isEmpty && A₁_c.vals.isEmpty &&
       A₀_c.projs.all (fun
         | .projLoans σ τ₀ R₀ =>
           A₁_c.projs.all (fun
             | .projBorrows σ' τ₁ R₁ =>
               (σ != σ') ||
               (!A_c.projs.contains (.projLoans σ τ₀ R₀) &&
                !A_c.projs.contains (.projBorrows σ τ₁ R₁))
             | _ => true)
         | _ => true) &&
       A₀_c.projBorrowsData.all (fun p => A₁_c.projBorrowsData.all (fun q => p.1 != q.1)) &&
       A₀_c.uniqProjCancel A₁_c
     | _, _, _ => false))

theorem mergeConcreteValidBool_sound (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs)
    (hb : mergeConcreteValidBool tps θ Ω_l A₀ A₁ A_out = true) :
    MergeConcreteValid false (fun _ => 0) tps θ Ω_l A₀ A₁ A_out false false := by
  refine ⟨(fun h => by rcases h with h | h <;> cases h), ?_⟩
  simp only [mergeConcreteValidBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨he₀, he₁⟩ | ⟨⟨⟨⟨⟨hne₀, hne₁⟩, hwe⟩, hreg⟩, hnr⟩, hbody⟩
  · exact Or.inl ⟨he₀, he₁⟩
  · right
    rw [List.all_eq_true] at hwe hreg hnr
    refine ⟨hne₀, hne₁, ?_, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
    · intro B hB _ _
      have hw := hwe B hB
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hw
      simp [hw.2]
    · intro B hB
      have hw := hwe B hB
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hw
      simp [hw.1, hw.2]
    · intro r₁ hr₁ r₂ hr₂ hne_r c hc₁ hc₂
      have hr := hreg r₁ hr₁
      rw [List.all_eq_true] at hr
      have hr' := hr r₂ hr₂
      simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hr'
      rcases hr' with rfl | hdisj
      · exact hne_r rfl
      · have hnc := hdisj c hc₁
        rw [List.contains_iff_mem.mpr hc₂] at hnc
        cases hnc
    · intro σ τ R hp
      exact hnr _ hp
    · dsimp only at hbody ⊢
      cases hf₀ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId with
      | none => simp [hf₀] at hbody
      | some A₀_c =>
        cases hf₁ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId with
        | none => simp [hf₀, hf₁] at hbody
        | some A₁_c =>
          cases hfo : substGRegionAbsWith? false (fun _ => 0) tps θ
              ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
                (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]) A_out with
          | none => simp [hf₀, hf₁, hfo] at hbody
          | some A_c =>
            simp only [hf₀, hf₁, hfo, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hbody
            rcases hbody with ⟨⟨⟨⟨hv₀, hv₁⟩, hunc⟩, hdisjB⟩, huniqC⟩
            dsimp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_, ?_, huniqC, ?_, ?_,
              (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsBorrowShrRes, hv₁] at hc
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀] at hc
            · intro ℓ hc; simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀] at hc
            · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁
              have h1 := hunc _ hp₀
              rw [List.all_eq_true] at h1
              have h2 := h1 _ hp₁
              simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, Bool.not_eq_true'] at h2
              rcases h2 with hne | ⟨hnc₀, hnc₁⟩
              · exact absurd rfl hne
              · exact ⟨fun hm => Bool.false_ne_true (hnc₀.symm.trans (List.contains_iff_mem.mpr hm)),
                       fun hm => Bool.false_ne_true (hnc₁.symm.trans (List.contains_iff_mem.mpr hm))⟩
            · intro p hp q hq
              simpa [bne_iff_ne] using hdisjB p hp q hq
            · intro _ _ _ _ h; rw [hv₀, hv₁] at h; rcases h with h | h <;> cases h
            · intro _ _ _ _ h
              simp [LLBCSharp.RegionAbs.containsLoanMut, hv₀, hv₁] at h

def stateRelValidBool (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst) : {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Bool
  | _, _, .refl _ => true
  | _, _, .trans a b => stateRelValidBool tps fnRegs θ a && stateRelValidBool tps fnRegs θ b
  | _, _, .toSymbolic .. | _, _, .moveValue .. | _, _, .substSymBAt ..
  | _, _, .reborrowMutBorrow .. | _, _, .absPerm .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    mergeConcreteValidBool tps θ Ω_l A₀ A₁ A
  | Ω_l, _, .absPermProjs (A := A) .. =>
    match (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A.absId with
    | none => true
    | some A_c =>
      decide (A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
  | _, _, _ => false

theorem stateRelValidBool_sound (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar)
    (θ : TySubst) {Ω_l Ω_r : GState} (r : StateRelGen tps Ω_l Ω_r)
    (h : stateRelValidBool tps fnRegs θ r = true) :
    r.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  induction r with
  | refl | toSymbolic | moveValue | absPerm | absClearValue | absTaintNoPureShr => trivial
  | trans a b iha ihb =>
    simp only [stateRelValidBool, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | substSymBAt | reborrowMutBorrow => exact fun hf => by cases hf
  | toAbs =>
    simp only [stateRelValidBool, List.isEmpty_iff] at h
    subst h
    exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | mergeAbs =>
    exact mergeConcreteValidBool_sound tps θ _ _ _ _ h
  | toAbsSymB | substLoan | mergeAbsWaits | mergeParentChildWaits
  | dropStaticMut | dropStaticLoanMut | dropStaticShr | dropStaticLoanShr
  | clearStaticAbs | introEmptyAbs =>
    simp [stateRelValidBool] at h
  | absPermProjs =>
    intro A_c hA_c
    dsimp only [stateRelValidBool] at h
    rw [hA_c] at h
    simpa [decide_eq_true_eq] using h

end LeanDev.LLBCSharp.Generic.PolyShowcase
