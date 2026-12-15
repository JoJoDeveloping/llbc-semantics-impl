import LeanDev.Examples.Lib.PanicUnwind
import LeanDev.AdequacyNested
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.Examples.Utils.Ergonomics

/-!
# Pure Symbolic Borrow-Checker Rejection Engine — Base (`PanicUnwindRejectBase.lean`)
-/

namespace LeanDev.LLBC.PanicUnwind.RejectEngine

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp LeanDev.LLBCSharp.IrisWP LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode


abbrev SState := LLBCSharp.State
abbrev SVal   := LLBCSharp.Val
abbrev STy    := LLBCSharp.Ty
abbrev SLoan  := LLBCSharp.Loan
abbrev SSymId := LLBCSharp.SymId
abbrev SPlace := LLBCSharp.Place
abbrev SStmt  := LLBCSharp.Stmt
abbrev SHole  := LLBCSharp.Hole
abbrev SIdent := LLBCSharp.Ident
abbrev SAbs   := LLBCSharp.RegionAbs
abbrev SProj  := LLBCSharp.AbsProj

/-- Left-branch transition of `SymEvalStmtITree.expandSymSum`. -/
def ExpandSymSumStep (Ω Ω' : SState) : Prop :=
  ∃ (h : SHole) (σ σ₀ : SSymId) (τ₀ τ₁ : STy) (Ω_mid : SState),
    Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.update h (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid ∧
    h.UniqueAbsIn Ω ∧
    (h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) ∧
    Ω' = Ω_mid.expandSymSumLeftProjs σ σ₀ τ₀

/-- Precondition closed under input-side statement wrappers (`.reorg` and `.expandSymSum`). -/
structure PreClosed (P : SState → Prop) : Prop where
  reorg : ∀ {Ω Ω'}, P Ω → LLBCSharp.ReorgCoreI .llbcSharp Ω Ω' → P Ω'
  expandLeft : ∀ {Ω Ω'}, P Ω → ExpandSymSumStep Ω Ω' → P Ω'

/-- State invariant closed under `ReorgCoreI .llbcSharp`, `StateRelITree`, and `ExpandSymSumStep`. -/
structure ClosedPred (P : SState → Prop) : Prop extends PreClosed P where
  stateRel : ∀ {E' : Effect} {Ret' : Type} {Ω Ω' : SState}
    {k_r k_l : LLBCSharp.ContITree E' Ret'},
    P Ω → LLBCSharp.StateRelITree Ω Ω' k_r k_l → P Ω'

theorem PreClosed.or {P Q : SState → Prop} (hP : PreClosed P) (hQ : PreClosed Q) :
    PreClosed (fun Ω => P Ω ∨ Q Ω) where
  reorg h hr := h.elim (fun hp => .inl (hP.reorg hp hr)) (fun hq => .inr (hQ.reorg hq hr))
  expandLeft h he := h.elim (fun hp => .inl (hP.expandLeft hp he)) (fun hq => .inr (hQ.expandLeft hq he))

theorem ClosedPred.or {P Q : SState → Prop} (hP : ClosedPred P) (hQ : ClosedPred Q) :
    ClosedPred (fun Ω => P Ω ∨ Q Ω) where
  toPreClosed := hP.toPreClosed.or hQ.toPreClosed
  stateRel h hs := h.elim (fun hp => .inl (hP.stateRel hp hs)) (fun hq => .inr (hQ.stateRel hq hs))

/-- Outcome-branch witness `∃ Ω', (r, Ω') ∈ S ∧ P Ω'`. -/
def HasOutcomeWith (r : LLBCSharp.Outcome) (P : SState → Prop)
    (S : List (LLBCSharp.Outcome × SState)) : Prop :=
  ∃ Ω', (r, Ω') ∈ S ∧ P Ω'

section SymEvalCombinators
variable {E : Effect} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} {R : Type}

theorem HasOutcomeWith.of_join {r : LLBCSharp.Outcome} {P : SState → Prop} (hP : ClosedPred P)
    {S₀ S : List (LLBCSharp.Outcome × SState)} {K₀ K : List (LLBCSharp.ContITree E R)}
    (_hlen₀ : S₀.length = K₀.length) (_hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      LLBCSharp.StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (hw : HasOutcomeWith r P S₀) : HasOutcomeWith r P S := by
  obtain ⟨Ω₀', hmem, hp₀⟩ := hw; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  obtain ⟨j, hj, hr_eq, hrel⟩ := hjoin i hi; rw [heq] at hr_eq hrel
  exact ⟨(S[j]'hj).2, (Prod.ext hr_eq rfl : (r, (S[j]'hj).2) = S[j]'hj).symm ▸ List.getElem_mem hj,
    hP.stateRel hp₀ hrel⟩

theorem HasOutcomeWith.of_postReorg {r : LLBCSharp.Outcome} {P : SState → Prop} (hP : ClosedPred P)
    {S₀ S : List (LLBCSharp.Outcome × SState)} {K₀ K : List (LLBCSharp.ContITree E R)}
    (_hlen₀ : S₀.length = K₀.length) (_hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      LLBCSharp.ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (hw : HasOutcomeWith r P S₀) : HasOutcomeWith r P S := by
  obtain ⟨Ω₀', hmem, hp₀⟩ := hw; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  obtain ⟨j, hj, hr_eq, hr⟩ := hreorg i hi; rw [heq] at hr_eq hr
  exact ⟨(S[j]'hj).2, (Prod.ext hr_eq rfl : (r, (S[j]'hj).2) = S[j]'hj).symm ▸ List.getElem_mem hj,
    hP.reorg hp₀ hr.toCoreI⟩

def IsBaseStmtStep (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E)
    (R : Type) (Ω : SState) : SStmt → List (LLBCSharp.Outcome × SState) → Prop
  | .assign p rv, S =>
    ∃ Ω' Ω'' v v_p h u,
      LLBCSharp.EvalRval .llbcSharp Ω rv v Ω' ∧ LLBCSharp.ResolvePlace Ω' .mut p h ∧
      Ω'.lookup h = some v_p ∧ v_p.canOverwriteInAssign = Bool.true ∧
      Ω'.update h v = some Ω'' ∧ Ω'' (.unnamed u) = none ∧
      LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω' v) p.ty ∧
      S = [(.unit, Ω''.set (.unnamed u) v_p)]
  | .call dest fnName args _, S =>
    ∃ Ω_n Ω' fd argVals As v_out v_p h u S_tail,
      prog.findFun? fnName = some fd ∧ LLBCSharp.EvalArgs .llbcSharp Ω args argVals Ω_n ∧
      (LLBCSharp.InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out ∨
       LLBCSharp.InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out) ∧
      LLBCSharp.ResolvePlace (Ω_n.pushAbsList As) .mut dest h ∧
      (Ω_n.pushAbsList As).lookup h = some v_p ∧ v_p.canOverwriteInAssign = Bool.true ∧
      (Ω_n.pushAbsList As).update h v_out = some Ω' ∧ Ω' (.unnamed u) = none ∧
      S = (.unit, Ω'.set (.unnamed u) v_p) :: S_tail
  | .panic, S => S = [(.panic, Ω)]
  | .skip, S => S = [(.unit, Ω)]
  | .seq s₀ s₁, S =>
    ∃ (S₀ : List (LLBCSharp.Outcome × SState)) (K₀ K : List (LLBCSharp.ContITree E R))
      (k₀ : LLBCSharp.ContITree E R),
      LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ k₀ ∧
      LLBCSharp.SymEvalContITree prog fnEnv S₀ s₁ S K K₀
  | _, _ => True

theorem symEval_unwrap {Pre : SState → Prop} (hPre : PreClosed Pre)
    {Goal : List (LLBCSharp.Outcome × SState) → Prop}
    (hleft : ∀ {S₀ S₁}, Goal S₀ → Goal (S₀ ++ S₁))
    (hjoinG : ∀ {S₀ S : List (LLBCSharp.Outcome × SState)} {K₀ K : List (LLBCSharp.ContITree E R)}
      (_hlen₀ : S₀.length = K₀.length) (_hlen : S.length = K.length),
      (∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        LLBCSharp.StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))) →
      Goal S₀ → Goal S)
    (hpostG : ∀ {S₀ S : List (LLBCSharp.Outcome × SState)} {K₀ K : List (LLBCSharp.ContITree E R)}
      (_hlen₀ : S₀.length = K₀.length) (_hlen : S.length = K.length),
      (∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        LLBCSharp.ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))) →
      Goal S₀ → Goal S)
    {s : SStmt} (hbase : ∀ {Ω' S'}, Pre Ω' → IsBaseStmtStep prog fnEnv R Ω' s S' → Goal S')
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω s S K k) (hΩ : Pre Ω) : Goal S :=
  match heval with
  | .reorg hr heval' => symEval_unwrap hPre hleft hjoinG hpostG hbase heval' (hPre.reorg hΩ hr.toCoreI)
  | .expandSymSum hlook hfresh₀ _ hupd₀ _ huniq heval₀ _ habsShr =>
    hleft (symEval_unwrap hPre hleft hjoinG hpostG hbase heval₀
      (hPre.expandLeft hΩ ⟨_, _, _, _, _, _, hlook, hfresh₀, hupd₀, huniq, habsShr, rfl⟩))
  | .join heval' hlen₀ hlen hjoin _ =>
    hjoinG hlen₀ hlen hjoin (symEval_unwrap hPre hleft hjoinG hpostG hbase heval' hΩ)
  | .postReorg heval' hlen₀ hlen hreorg _ =>
    hpostG hlen₀ hlen hreorg (symEval_unwrap hPre hleft hjoinG hpostG hbase heval' hΩ)
  | .congr heval' _ => symEval_unwrap hPre hleft hjoinG hpostG hbase heval' hΩ
  | .assign hrv hres hlook hover hupd hfresh _ _ _ hty_v _ _ =>
    hbase hΩ ⟨_, _, _, _, _, _, hrv, hres, hlook, hover, hupd, hfresh, hty_v, rfl⟩
  | .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh .. =>
    hbase hΩ ⟨_, _, _, _, _, _, _, _, _, [], hfd, hargs, .inl hinst, habs ▸ hres,
      habs ▸ hlook, hover, habs ▸ hupd, hfresh, rfl⟩
  | .callSymbolicDag hfd hargs hinst habs hres hlook hover hupd hfresh .. =>
    hbase hΩ ⟨_, _, _, _, _, _, _, _, _, [], hfd, hargs, .inr hinst, habs ▸ hres,
      habs ▸ hlook, hover, habs ▸ hupd, hfresh, rfl⟩
  | .callSymbolicWithPanic hfd hargs hinst habs hres hlook hover hupd hfresh .. =>
    hbase hΩ ⟨_, _, _, _, _, _, _, _, _, _, hfd, hargs, .inl hinst, habs ▸ hres,
      habs ▸ hlook, hover, habs ▸ hupd, hfresh, rfl⟩
  | .callSymbolicDagWithPanic hfd hargs hinst habs hres hlook hover hupd hfresh .. =>
    hbase hΩ ⟨_, _, _, _, _, _, _, _, _, _, hfd, hargs, .inr hinst, habs ▸ hres,
      habs ▸ hlook, hover, habs ▸ hupd, hfresh, rfl⟩
  | .panic _ _ => hbase hΩ rfl
  | .skip .. => hbase hΩ rfl
  | .seq heval₀ hcont => hbase hΩ ⟨_, _, _, _, heval₀, hcont⟩
  | .ifTrue .. | .ifFalse .. | .ifSymbolic .. | .matchSum .. | .matchSymbolic ..
  | .output .. | .ret .. | .abort .. | .brk .. | .cont .. | .loop .. | .loopFixpoint .. =>
    hbase hΩ trivial

theorem symEval_step_of_unwrap {r : LLBCSharp.Outcome} {Pre Post : SState → Prop}
    (hPre : PreClosed Pre) (hPost : ClosedPred Post) {s : SStmt}
    (hbase : ∀ {Ω' S'}, Pre Ω' → IsBaseStmtStep prog fnEnv R Ω' s S' → HasOutcomeWith r Post S')
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω s S K k) (hΩ : Pre Ω) : HasOutcomeWith r Post S :=
  symEval_unwrap hPre (fun ⟨Ω', hm, hp⟩ => ⟨Ω', List.mem_append_left _ hm, hp⟩)
    (HasOutcomeWith.of_join hPost) (HasOutcomeWith.of_postReorg hPost) hbase heval hΩ

theorem symEval_false_of_unwrap {Pre : SState → Prop} (hPre : PreClosed Pre) {s : SStmt}
    (hbase : ∀ {Ω' S'}, Pre Ω' → IsBaseStmtStep prog fnEnv R Ω' s S' → False)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω s S K k) (hΩ : Pre Ω) : False :=
  symEval_unwrap (Goal := fun _ => False) hPre id (fun _ _ _ => id) (fun _ _ _ => id) hbase heval hΩ

theorem symEval_assign_step {Pre Post : SState → Prop} (hPre : PreClosed Pre) (hPost : ClosedPred Post)
    {p : SPlace} {rv : LLBCSharp.Rval}
    (hbase : ∀ {Ω Ω' Ω'' : SState} {v v_p : SVal} {h : SHole} {u : LLBCSharp.Unnamed},
      Pre Ω → LLBCSharp.EvalRval .llbcSharp Ω rv v Ω' → LLBCSharp.ResolvePlace Ω' .mut p h →
      Ω'.lookup h = some v_p → v_p.canOverwriteInAssign = Bool.true →
      Ω'.update h v = some Ω'' → Ω'' (.unnamed u) = none →
      LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω' v) p.ty →
      Post (Ω''.set (.unnamed u) v_p))
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.assign p rv) S K k)
    (hΩ : Pre Ω) : HasOutcomeWith .unit Post S :=
  symEval_step_of_unwrap (s := .assign p rv) hPre hPost
    (fun hp ⟨_, _, _, _, _, _, hrv, hres, hlook, hover, hupd, hfresh, hty_v, hS⟩ =>
      hS ▸ ⟨_, .head _, hbase hp hrv hres hlook hover hupd hfresh hty_v⟩) heval hΩ

theorem symEval_assign_false {Pre : SState → Prop} (hPre : PreClosed Pre) {p : SPlace} {rv : LLBCSharp.Rval}
    (hbase : ∀ {Ω Ω' : SState} {v v_p : SVal} {h : SHole},
      Pre Ω → LLBCSharp.EvalRval .llbcSharp Ω rv v Ω' → LLBCSharp.ResolvePlace Ω' .mut p h →
      Ω'.lookup h = some v_p → v_p.canOverwriteInAssign = Bool.true → False)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.assign p rv) S K k) (hΩ : Pre Ω) : False :=
  symEval_false_of_unwrap (s := .assign p rv) hPre
    (fun hp ⟨_, _, _, _, _, _, hrv, hres, hlook, hover, _⟩ => hbase hp hrv hres hlook hover) heval hΩ

theorem symEval_call_step {Pre Post : SState → Prop} (hPre : PreClosed Pre) (hPost : ClosedPred Post)
    {dest : SPlace} {fnName : LLBCSharp.FunName} {args : List LLBCSharp.Operand} {onUnwind : SStmt}
    (hbase : ∀ {Ω₀ Ω_n Ω' : SState} {fd : LLBCSharp.FunDecl}
      {argVals : List SVal} {As : List SAbs} {v_out v_p : SVal} {h : SHole} {u : LLBCSharp.Unnamed},
      Pre Ω₀ → prog.findFun? fnName = some fd → LLBCSharp.EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
      (LLBCSharp.InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out ∨
       LLBCSharp.InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out) →
      LLBCSharp.ResolvePlace (Ω_n.pushAbsList As) .mut dest h →
      (Ω_n.pushAbsList As).lookup h = some v_p → v_p.canOverwriteInAssign = Bool.true →
      (Ω_n.pushAbsList As).update h v_out = some Ω' → Ω' (.unnamed u) = none →
      Post (Ω'.set (.unnamed u) v_p))
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.call dest fnName args onUnwind) S K k)
    (hΩ : Pre Ω) : HasOutcomeWith .unit Post S :=
  symEval_step_of_unwrap (s := .call dest fnName args onUnwind) hPre hPost
    (fun hp ⟨_, _, _, _, _, _, _, _, _, _, hfd, hargs, hinst, hres, hlook, hover, hupd, hfresh, hS⟩ =>
      hS ▸ ⟨_, .head _, hbase hp hfd hargs hinst hres hlook hover hupd hfresh⟩) heval hΩ

theorem symEval_panic_step {P : SState → Prop} (hP : ClosedPred P)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω .panic S K k) (hΩ : P Ω) : HasOutcomeWith .panic P S :=
  symEval_step_of_unwrap (s := .panic) hP.toPreClosed hP (fun hp hS => hS ▸ ⟨_, .head _, hp⟩) heval hΩ

theorem symEval_skip_step {P : SState → Prop} (hP : ClosedPred P)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω .skip S K k) (hΩ : P Ω) : HasOutcomeWith .unit P S :=
  symEval_step_of_unwrap (s := .skip) hP.toPreClosed hP (fun hp hS => hS ▸ ⟨_, .head _, hp⟩) heval hΩ

theorem symEvalCont_step {r : LLBCSharp.Outcome} {Mid Post : SState → Prop} {s₁ : SStmt}
    (hs₁ : ∀ {Ω S₁ K₁ k₁}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ (R := R) k₁ →
      Mid Ω → HasOutcomeWith r Post S₁)
    {S₀ S : List (LLBCSharp.Outcome × SState)} {K K₀ : List (LLBCSharp.ContITree E R)}
    (hcont : LLBCSharp.SymEvalContITree prog fnEnv S₀ s₁ S K K₀)
    (hw : HasOutcomeWith .unit Mid S₀) : HasOutcomeWith r Post S :=
  match hcont with
  | .nil _ => by rcases hw with ⟨_, hm, _⟩; cases hm
  | .consUnit heval₁ hrest => by
    rcases hw with ⟨Ω_m, hm, hMid⟩
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq; obtain ⟨Ω', hm', hp'⟩ := hs₁ heval₁ hMid; exact ⟨Ω', List.mem_append_left _ hm', hp'⟩
    · obtain ⟨Ω', hm', hp'⟩ := symEvalCont_step hs₁ hrest ⟨Ω_m, htl, hMid⟩
      exact ⟨Ω', List.mem_append_right _ hm', hp'⟩
  | .consNonUnit hr hrest => by
    rcases hw with ⟨Ω_m, hm, hMid⟩
    rcases List.mem_cons.mp hm with hEq | htl
    · exact False.elim (hr (Prod.mk.inj hEq).1.symm)
    · obtain ⟨Ω', hm', hp'⟩ := symEvalCont_step hs₁ hrest ⟨Ω_m, htl, hMid⟩
      exact ⟨Ω', List.mem_cons_of_mem _ hm', hp'⟩

theorem symEvalCont_false {Mid : SState → Prop} {s₁ : SStmt}
    (hs₁ : ∀ {Ω S₁ K₁ k₁}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ (R := R) k₁ → Mid Ω → False)
    {S₀ S : List (LLBCSharp.Outcome × SState)} {K K₀ : List (LLBCSharp.ContITree E R)}
    (hcont : LLBCSharp.SymEvalContITree prog fnEnv S₀ s₁ S K K₀) (hw : HasOutcomeWith .unit Mid S₀) : False :=
  match hcont with
  | .nil _ => by rcases hw with ⟨_, hm, _⟩; cases hm
  | .consUnit heval₁ hrest => by
    rcases hw with ⟨Ω_m, hm, hMid⟩
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq; exact hs₁ heval₁ hMid
    · exact symEvalCont_false hs₁ hrest ⟨Ω_m, htl, hMid⟩
  | .consNonUnit hr hrest => by
    rcases hw with ⟨Ω_m, hm, hMid⟩
    rcases List.mem_cons.mp hm with hEq | htl
    · exact hr (Prod.mk.inj hEq).1.symm
    · exact symEvalCont_false hs₁ hrest ⟨Ω_m, htl, hMid⟩

theorem symEval_seq_step {r : LLBCSharp.Outcome} {Pre Mid Post : SState → Prop}
    (hPre : PreClosed Pre) (hPost : ClosedPred Post) {s₀ s₁ : SStmt}
    (hs₀ : ∀ {Ω S₀ K₀ k₀}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ (R := R) k₀ →
      Pre Ω → HasOutcomeWith .unit Mid S₀)
    (hs₁ : ∀ {Ω S₁ K₁ k₁}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ (R := R) k₁ →
      Mid Ω → HasOutcomeWith r Post S₁)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.seq s₀ s₁) S K k) (hΩ : Pre Ω) : HasOutcomeWith r Post S :=
  symEval_step_of_unwrap (s := .seq s₀ s₁) hPre hPost
    (fun hp ⟨_, _, _, _, heval₀, hcont⟩ => symEvalCont_step hs₁ hcont (hs₀ heval₀ hp)) heval hΩ

theorem symEval_seq_false {Pre Mid : SState → Prop} (hPre : PreClosed Pre) {s₀ s₁ : SStmt}
    (hs₀ : ∀ {Ω S₀ K₀ k₀}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ (R := R) k₀ →
      Pre Ω → HasOutcomeWith .unit Mid S₀)
    (hs₁ : ∀ {Ω S₁ K₁ k₁}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ (R := R) k₁ → Mid Ω → False)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.seq s₀ s₁) S K k) (hΩ : Pre Ω) : False :=
  symEval_false_of_unwrap (s := .seq s₀ s₁) hPre
    (fun hp ⟨_, _, _, _, heval₀, hcont⟩ => symEvalCont_false hs₁ hcont (hs₀ heval₀ hp)) heval hΩ

theorem symEval_seq_left_false {Pre : SState → Prop} (hPre : PreClosed Pre) {s₀ s₁ : SStmt}
    (hs₀ : ∀ {Ω S₀ K₀ k₀}, LLBCSharp.SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ (R := R) k₀ → Pre Ω → False)
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv Ω (.seq s₀ s₁) S K k) (hΩ : Pre Ω) : False :=
  symEval_false_of_unwrap (s := .seq s₀ s₁) hPre (fun hp ⟨_, _, _, _, heval₀, _⟩ => hs₀ heval₀ hp) heval hΩ

end SymEvalCombinators

/-! #### Pure `Hole`, `UniqueAbsAt`, `insertAbove`, & `AbsBlocked` Lemmas -/

theorem eq_of_findAbs?_unique {Ω : SState} {aid : LLBCSharp.AbsId} {A B : SAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hB : B ∈ Ω.abs) (hid : B.absId = aid) : B = A := by
  rcases Ω with ⟨_, abs⟩
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.UniqueAbsAt] at hfind huniq hB
  induction abs with
  | nil => simp at hfind
  | cons C Cs ih =>
    simp only [List.find?_cons, List.countP_cons] at hfind huniq
    by_cases hC : C.absId == aid
    · simp only [hC, ↓reduceIte, Option.some.injEq] at hfind huniq; subst hfind
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · have hcnt : List.countP (fun X => X.absId == aid) Cs = 0 := by omega
        have hf := Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp hcnt) B hB_tl)
        simp [hid] at hf
    · simp only [hC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · simp [hid] at hC
      · exact ih hfind huniq hB_tl

def insertAbove (m n : Nat) : Nat := if n ≤ m then n else n + 1

theorem insertAbove_pos {m n : Nat} (hn : 0 < n) : 0 < insertAbove m n := by
  dsimp only [insertAbove]; split <;> omega
theorem insertAbove_lt {m a b : Nat} (h : a < b) : insertAbove m a < insertAbove m b := by
  dsimp only [insertAbove]; split <;> split <;> omega
theorem insertAbove_self (m : Nat) : insertAbove m m = m := by
  dsimp only [insertAbove]; split <;> omega
theorem lt_insertAbove_of_lt {m n : Nat} (h : m < n) : m + 1 < insertAbove m n := by
  dsimp only [insertAbove]; split <;> omega
theorem insertAbove_le_self {m a : Nat} (h : a ≤ m) : insertAbove m a = a := by
  dsimp only [insertAbove]; split <;> omega
theorem insertAbove_le_succ {m n b : Nat} (h : n ≤ b) : insertAbove m n ≤ b + 1 := by
  dsimp only [insertAbove]; split <;> omega

/-- Generic fuel-indexed graph reachability over `As` to an abstraction satisfying `anchor n`. -/
def AbsReach (edge : SAbs → SAbs → Prop) (anchor : Nat → SAbs → Prop) (As : List SAbs) :
    Nat → Nat → SAbs → Prop
  | 0, n, A => anchor n A
  | fuel + 1, n, A => anchor n A ∨ ∃ B ∈ As, edge A B ∧ AbsReach edge anchor As fuel n B

abbrev AbsBlocked := AbsReach (fun A B => B.absId ∈ A.waitsOn)

theorem AbsReach.mono_anchor {edge : SAbs → SAbs → Prop} {a₁ a₂ : Nat → SAbs → Prop}
    {As : List SAbs} {n₁ n₂ : Nat} (himp : ∀ B, a₁ n₁ B → a₂ n₂ B) :
    ∀ {fuel A}, AbsReach edge a₁ As fuel n₁ A → AbsReach edge a₂ As fuel n₂ A
  | 0, _, h => himp _ h
  | _ + 1, _, .inl h => .inl (himp _ h)
  | _ + 1, _, .inr ⟨B, hB, hw, hb⟩ => .inr ⟨B, hB, hw, hb.mono_anchor himp⟩

theorem AbsReach.mono_anchor_mem {edge : SAbs → SAbs → Prop} {a₁ a₂ : Nat → SAbs → Prop}
    {As : List SAbs} {n₁ n₂ : Nat} (himp : ∀ B ∈ As, a₁ n₁ B → a₂ n₂ B) :
    ∀ {fuel A}, A ∈ As → AbsReach edge a₁ As fuel n₁ A → AbsReach edge a₂ As fuel n₂ A
  | 0, _, hA, h => himp _ hA h
  | _ + 1, _, hA, .inl h => .inl (himp _ hA h)
  | _ + 1, _, _, .inr ⟨B, hB, hw, hb⟩ => .inr ⟨B, hB, hw, hb.mono_anchor_mem himp hB⟩

theorem AbsReach.mono_sublist {edge : SAbs → SAbs → Prop} {anchor : Nat → SAbs → Prop}
    {As₁ As₂ : List SAbs} (hsub : ∀ B ∈ As₁, B ∈ As₂) :
    ∀ {fuel n A}, AbsReach edge anchor As₁ fuel n A → AbsReach edge anchor As₂ fuel n A
  | 0, _, _, h => h
  | _ + 1, _, _, .inl h => .inl h
  | _ + 1, _, _, .inr ⟨B, hB, hw, hb⟩ => .inr ⟨B, hsub B hB, hw, hb.mono_sublist hsub⟩

theorem AbsReach.congr_map {edge₁ edge₂ : SAbs → SAbs → Prop}
    {a₁ a₂ : Nat → SAbs → Prop} {As : List SAbs} {f : SAbs → SAbs} {n₁ n₂ : Nat}
    (hanc : ∀ B ∈ As, a₁ n₁ B → a₂ n₂ (f B))
    (hed : ∀ X Y, X ∈ As → Y ∈ As → edge₁ X Y → edge₂ (f X) (f Y)) :
    ∀ {fuel A}, A ∈ As → AbsReach edge₁ a₁ As fuel n₁ A → AbsReach edge₂ a₂ (As.map f) fuel n₂ (f A)
  | 0, _, hA, h => hanc _ hA h
  | _ + 1, _, hA, .inl h => .inl (hanc _ hA h)
  | _ + 1, _, hA, .inr ⟨B, hB, hw, hb⟩ =>
    .inr ⟨f B, List.mem_map.mpr ⟨B, hB, rfl⟩, hed _ _ hA hB hw, hb.congr_map hanc hed hB⟩

theorem AbsReach.exists_anchor {edge : SAbs → SAbs → Prop} {anchor : Nat → SAbs → Prop}
    {As : List SAbs} : ∀ {fuel n A}, A ∈ As → AbsReach edge anchor As fuel n A → ∃ B ∈ As, anchor n B
  | 0, _, A, hA, h => ⟨A, hA, h⟩
  | _ + 1, _, A, hA, .inl h => ⟨A, hA, h⟩
  | _ + 1, _, _, _, .inr ⟨_, hB, _, hb⟩ => hb.exists_anchor hB

theorem AbsReach.of_merge {edge : SAbs → SAbs → Prop} {anchor : Nat → SAbs → Prop}
    {As As' : List SAbs} {mapM : SAbs → SAbs} (μ : Nat → Nat)
    (hmemM : ∀ X ∈ As, mapM X ∈ As')
    (hedgeM : ∀ X B, X ∈ As → B ∈ As → edge X B → mapM X = mapM B ∨ edge (mapM X) (mapM B))
    (hancM : ∀ k, (∀ m, μ m < μ k → ∀ Y ∈ As, ∀ f, AbsReach edge anchor As f m Y →
        ∃ f', AbsReach edge anchor As' f' m (mapM Y)) →
      ∀ X ∈ As, anchor k X → ∃ f', AbsReach edge anchor As' f' k (mapM X)) :
    ∀ k {X} (_ : X ∈ As) {fuel}, AbsReach edge anchor As fuel k X →
      ∃ f', AbsReach edge anchor As' f' k (mapM X) := by
  suffices ∀ d k, μ k = d → ∀ {X} (_ : X ∈ As) {fuel}, AbsReach edge anchor As fuel k X →
      ∃ f', AbsReach edge anchor As' f' k (mapM X) from fun k {_} hX {_} hb => this (μ k) k rfl hX hb
  intro d; induction d using Nat.strongRecOn with
  | ind d ih_d =>
    intro k hk
    have hanc_k := hancM k (fun m hmk Y hY f hb => ih_d (μ m) (hk ▸ hmk) m rfl hY hb)
    intro X hX fuel; induction fuel generalizing X with
    | zero => exact hanc_k X hX
    | succ _ ih_f =>
      rintro (ha | ⟨B, hB, hw, hb⟩)
      · exact hanc_k X hX ha
      · obtain ⟨f', hbf'⟩ := ih_f hB hb
        exact (hedgeM X B hX hB hw).elim (fun hsame => ⟨f', hsame ▸ hbf'⟩)
          (fun hw' => ⟨f' + 1, .inr ⟨mapM B, hmemM B hB, hw', hbf'⟩⟩)

theorem AbsBlocked.of_waitsOn_nil {anchor : Nat → SAbs → Prop}
    {As : List SAbs} {fuel n : Nat} {A : SAbs}
    (hw : A.waitsOn = []) (hb : AbsBlocked anchor As fuel n A) : anchor n A := by
  cases fuel with
  | zero => exact hb
  | succ _ =>
    rcases hb with ha | ⟨_, _, hm, _⟩
    · exact ha
    · rw [hw] at hm; cases hm

theorem AbsBlocked.of_removeAbs {anchor : Nat → SAbs → Prop} {Ω : SState} {A₀ : SAbs}
    (hfind : Ω.findAbs? A₀.absId = some A₀) (huniq : Ω.UniqueAbsAt A₀.absId)
    (hwaits : A₀.waitsOn = []) (hnoAnc : ∀ n, ¬ anchor n A₀) :
    ∀ {fuel n X}, X ∈ Ω.abs → AbsBlocked anchor Ω.abs fuel n X →
      X.absId ≠ A₀.absId ∧ AbsBlocked anchor (Ω.removeAbs A₀.absId).abs fuel n X
  | 0, n, X, hX, h => ⟨fun heq => hnoAnc n (eq_of_findAbs?_unique hfind huniq hX heq ▸ h), h⟩
  | _ + 1, n, X, hX, h => by
    have hne : X.absId ≠ A₀.absId := fun heq =>
      hnoAnc n (AbsBlocked.of_waitsOn_nil hwaits (eq_of_findAbs?_unique hfind huniq hX heq ▸ h))
    rcases h with ha | ⟨B, hB, hw, hb⟩
    · exact ⟨hne, .inl ha⟩
    · obtain ⟨hneB, hb'⟩ := AbsBlocked.of_removeAbs hfind huniq hwaits hnoAnc hB hb
      exact ⟨hne, .inr ⟨B, by simp [LLBCSharp.State.removeAbs, hB, hneB], hw, hb'⟩⟩

theorem AbsBlocked.of_removeAbs_removeWaits {anchor : Nat → SAbs → Prop} {Ω : SState} {A₀ : SAbs}
    (hfind : Ω.findAbs? A₀.absId = some A₀) (huniq : Ω.UniqueAbsAt A₀.absId)
    (hwaits : A₀.waitsOn = []) (hnoAnc : ∀ n, ¬ anchor n A₀)
    (hanc_rw : ∀ k B, anchor k B → anchor k (B.removeWaitsOn A₀.absId))
    {fuel n : Nat} {X : SAbs} (hX : X ∈ Ω.abs) (hb : AbsBlocked anchor Ω.abs fuel n X) :
    AbsBlocked anchor ((Ω.removeAbs A₀.absId).removeWaitsOnAll A₀.absId).abs
      fuel n (X.removeWaitsOn A₀.absId) := by
  obtain ⟨hneX, hb₁⟩ := AbsBlocked.of_removeAbs hfind huniq hwaits hnoAnc hX hb
  have hmem₁ : X ∈ (Ω.removeAbs A₀.absId).abs := by simp [LLBCSharp.State.removeAbs, hX, hneX]
  refine hb₁.congr_map (f := LLBCSharp.RegionAbs.removeWaitsOn A₀.absId)
    (fun B _ ha => hanc_rw n B ha) (fun _ Y _ hY hw => ?_) hmem₁
  have hneY : Y.absId ≠ A₀.absId := by simp [LLBCSharp.State.removeAbs] at hY; exact hY.2
  simpa [LLBCSharp.RegionAbs.removeWaitsOn, hneY] using hw

/-! #### `flatMut`, `ExtLoanPin`, & Unified `ValidBipolarRank` Closed State Engine -/

theorem hasBorrows_false_imp_flatMut :
    ∀ {τ : STy}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, hasBorrows_false_imp_flatMut h.1, hasBorrows_false_imp_flatMut h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, h => by simp [LLBCSharp.Ty.hasBorrows] at h; simp [LLBCSharp.Ty.flatMut, h]
  | .adt s, h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

theorem flatMut_of_splitPendingByTy {R : List LLBCSharp.RegionVar} {v : SVal} :
    ∀ {τ : STy}, τ.flatMut = Bool.true → LLBCSharp.SplitPendingArgOK R v τ = Bool.true →
      ∀ ℓ' τ' R', LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (LLBCSharp.splitPendingByTy R v τ).2.2 →
        τ'.flatMut = Bool.true := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOK] at hok
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
    exact (List.mem_append.mp hm).elim (ih₀ hf.1 hok.1 ℓ' τ' R') (ih₁ hf.2 hok.2 ℓ' τ' R')
  | left _ _ ih =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOK] at hok
    exact ih (Bool.and_eq_true _ _ |>.mp hf).1 hok.2 ℓ' τ' R' hm
  | right _ _ ih =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOK] at hok
    exact ih (Bool.and_eq_true _ _ |>.mp hf).2 hok.2 ℓ' τ' R' hm
  | borrowMut _ _ ih =>
    intro τ hf hok ℓ' τ'' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOK] at hok
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
    dsimp only [LLBCSharp.splitPendingByTy] at hm; split at hm
    · cases hm
    · exact ih (hasBorrows_false_imp_flatMut hf) hok.2 ℓ' τ'' R' hm
  | loanMut _ _ =>
    intro τ hf hok _ _ _ hm; cases τ <;> try cases hm
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hok
    dsimp only [LLBCSharp.splitPendingByTy] at hm; split at hm
    · rcases List.mem_singleton.mp hm with ⟨⟩; exact hok.1.symm ▸ hf
    · cases hm
  | borrowShr _ _ =>
    intro τ _ _ _ _ _ hm; cases τ <;> dsimp only [LLBCSharp.splitPendingByTy] at hm <;>
      (try split at hm) <;> simp at hm
  | symB _ _ => intro _ _ _ _ _ _ hm; dsimp only [LLBCSharp.splitPendingByTy] at hm; split at hm <;> simp at hm
  | _ => intro _ _ _ _ _ _ hm; cases hm

theorem flatMut_of_splitPendingByTyDag (R_ subR : List LLBCSharp.RegionVar) {v : SVal} :
    ∀ {τ : STy}, τ.flatMut = Bool.true → LLBCSharp.SplitPendingArgOKDag R_ v τ = Bool.true →
      ∀ ℓ' τ' R', LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (LLBCSharp.splitPendingByTyDag subR v τ).2.2 →
        τ'.flatMut = Bool.true := by
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOKDag] at hok
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
    exact (List.mem_append.mp hm).elim (ih₀ hf.1 hok.1 ℓ' τ' R') (ih₁ hf.2 hok.2 ℓ' τ' R')
  | left _ _ ih =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOKDag] at hok
    exact ih (Bool.and_eq_true _ _ |>.mp hf).1 hok.2 ℓ' τ' R' hm
  | right _ _ ih =>
    intro τ hf hok ℓ' τ' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOKDag] at hok
    exact ih (Bool.and_eq_true _ _ |>.mp hf).2 hok.2 ℓ' τ' R' hm
  | borrowMut _ _ ih =>
    intro τ hf hok ℓ' τ'' R' hm; cases τ <;> simp [LLBCSharp.SplitPendingArgOKDag] at hok
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
    dsimp only [LLBCSharp.splitPendingByTyDag] at hm
    split at hm <;> exact ih (hasBorrows_false_imp_flatMut hf) hok.2 ℓ' τ'' R' hm
  | loanMut _ _ =>
    intro τ hf hok _ _ _ hm; cases τ <;> try cases hm
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
    dsimp only [LLBCSharp.splitPendingByTyDag] at hm; split at hm
    · rcases List.mem_singleton.mp hm with ⟨⟩; exact hok.1.symm ▸ hf
    · cases hm
  | borrowShr _ _ =>
    intro τ _ _ _ _ _ hm; cases τ <;> dsimp only [LLBCSharp.splitPendingByTyDag] at hm <;>
      (try split at hm) <;> simp at hm
  | symB _ _ => intro _ _ _ _ _ _ hm; dsimp only [LLBCSharp.splitPendingByTyDag] at hm; split at hm <;> simp at hm
  | _ => intro _ _ _ _ _ _ hm; cases hm

theorem containsLoanMut_of_lookup {ℓ : SLoan} {Ω : SState} {h : SHole} {u : SVal}
    (hlook : Ω.lookup h = some u) (hc : u.containsLoanMut ℓ = Bool.true) : Ω.containsLoanMut ℓ := by
  induction h generalizing u with
  | id id' => exact .inl ⟨id', u, hlook, hc⟩
  | abs absId _ =>
    simp only [LLBCSharp.State.lookup] at hlook
    cases hf : Ω.findAbs? absId <;> simp [hf] at hlook
    exact .inr ⟨_, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hc⟩⟩
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; injection hlook with hEq; subst hEq
      exact ih hmatch (by simp [LLBCSharp.Val.containsLoanMut, hc])

theorem containsLoanShr_of_lookup {ℓ : SLoan} {Ω : SState} {h : SHole} {u : SVal}
    (hlook : Ω.lookup h = some u) (hc : u.containsLoanShr ℓ = Bool.true) : Ω.containsLoanShr ℓ := by
  induction h generalizing u with
  | id id' => exact .inl ⟨id', u, hlook, hc⟩
  | abs absId _ =>
    simp only [LLBCSharp.State.lookup] at hlook
    cases hf : Ω.findAbs? absId <;> simp [hf] at hlook
    exact .inr ⟨_, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hc⟩⟩
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; injection hlook with hEq; subst hEq
      exact ih hmatch (by simp [LLBCSharp.Val.containsLoanShr, hc])

theorem containsLoanMut_of_update_imp {ℓ : SLoan} {Ω Ω' : SState} {h : SHole} {w : SVal}
    (hupd : Ω.update h w = some Ω') (hc : Ω'.containsLoanMut ℓ) :
    Ω.containsLoanMut ℓ ∨ w.containsLoanMut ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id id₀ =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd
    rcases hc with ⟨id', v', hget, hv⟩ | habs
    · simp only [LLBCSharp.State.set_apply] at hget
      by_cases heq : id' == id₀
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hget; exact .inr (hget ▸ hv)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget; exact .inl (.inl ⟨id', v', hget, hv⟩)
    · exact .inl (.inr habs)
  | abs absId _ =>
    simp only [LLBCSharp.State.update] at hupd
    cases hf : Ω.findAbs? absId <;> simp [hf] at hupd
    rcases hupd with ⟨_, rfl⟩
    rcases hc with henv | ⟨B', hB', hBm⟩
    · exact .inl (.inl henv)
    · obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
      by_cases hId : B.absId == absId
      · simp only [hId, ↓reduceIte] at hEq; subst hEq
        obtain ⟨v', hv'_mem, hv'⟩ := List.any_eq_true.mp hBm
        exact (List.mem_or_eq_of_mem_set hv'_mem).elim
          (fun hv0 => .inl (.inr ⟨_, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨v', hv0, hv'⟩⟩))
          (fun hEq' => .inr (hEq' ▸ hv'))
      · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hEq; exact .inl (.inr ⟨B, hB, hEq ▸ hBm⟩)
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      rcases ih hupd hc with hΩ | hw'
      · exact .inl hΩ
      · simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hw'
        first
        | exact .inr hw'
        | exact hw'.elim .inr (fun h1 => .inl (containsLoanMut_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanMut, h1])))
        | exact hw'.elim (fun h0 => .inl (containsLoanMut_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanMut, h0]))) .inr

theorem containsLoanShr_of_update_imp {ℓ : SLoan} {Ω Ω' : SState} {h : SHole} {w : SVal}
    (hupd : Ω.update h w = some Ω') (hc : Ω'.containsLoanShr ℓ) :
    Ω.containsLoanShr ℓ ∨ w.containsLoanShr ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id id₀ =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd
    rcases hc with ⟨id', v', hget, hv⟩ | habs
    · simp only [LLBCSharp.State.set_apply] at hget
      by_cases heq : id' == id₀
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hget; exact .inr (hget ▸ hv)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget; exact .inl (.inl ⟨id', v', hget, hv⟩)
    · exact .inl (.inr habs)
  | abs absId _ =>
    simp only [LLBCSharp.State.update] at hupd
    cases hf : Ω.findAbs? absId <;> simp [hf] at hupd
    rcases hupd with ⟨_, rfl⟩
    rcases hc with henv | ⟨B', hB', hBm⟩
    · exact .inl (.inl henv)
    · obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
      by_cases hId : B.absId == absId
      · simp only [hId, ↓reduceIte] at hEq; subst hEq
        obtain ⟨v', hv'_mem, hv'⟩ := List.any_eq_true.mp hBm
        exact (List.mem_or_eq_of_mem_set hv'_mem).elim
          (fun hv0 => .inl (.inr ⟨_, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨v', hv0, hv'⟩⟩))
          (fun hEq' => .inr (hEq' ▸ hv'))
      · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hEq; exact .inl (.inr ⟨B, hB, hEq ▸ hBm⟩)
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      rcases ih hupd hc with hΩ | hw'
      · exact .inl hΩ
      · simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hw'
        first
        | exact .inr hw'
        | exact hw'.elim (fun h0 => .inl (containsLoanShr_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanShr, h0]))) .inr
        | exact hw'.elim .inr (fun h1 => .inl (containsLoanShr_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoanShr, h1])))

/-- Pin for an external direct mutable borrow `ℓ_ext` (no `loanMut`/`loanShr`, active `borrowMut`). -/
def ExtLoanPin (ℓ_ext : SLoan) (Ω : SState) : Prop :=
  ¬ Ω.containsLoanMut ℓ_ext ∧ ¬ Ω.containsLoanShr ℓ_ext ∧ Ω.containsBorrowMut ℓ_ext

theorem ExtLoanPin.ne_of_freshLoan {ℓ_ext ℓ : SLoan} {Ω : SState}
    (hpin : ExtLoanPin ℓ_ext Ω) (hf : Ω.FreshLoan ℓ) : ℓ ≠ ℓ_ext := by
  rintro rfl; exact hf (LLBCSharp.State.containsLoan_of_containsBorrowMut hpin.2.2)

theorem ExtLoanPin.ne_of_lookup_loanMut {ℓ_ext ℓ : SLoan} {Ω : SState} {h : SHole} {τ : STy}
    (hpin : ExtLoanPin ℓ_ext Ω) (hlk : Ω.lookup h = some (.loanMut ℓ τ)) : ℓ ≠ ℓ_ext := by
  rintro rfl; exact hpin.1 (containsLoanMut_of_lookup hlk (by simp [LLBCSharp.Val.containsLoanMut]))

theorem ExtLoanPin.ne_of_lookup_loanShr {ℓ_ext ℓ : SLoan} {Ω : SState} {h : SHole} {v : SVal}
    (hpin : ExtLoanPin ℓ_ext Ω) (hlk : Ω.lookup h = some (.loanShr ℓ v)) : ℓ ≠ ℓ_ext := by
  rintro rfl; exact hpin.2.1 (containsLoanShr_of_lookup hlk (by simp [LLBCSharp.Val.containsLoanShr]))

/-! #### Bipolar Rank Context (`RankCtx`) & Value/Abstraction Guards -/

def IsMutIntRefTy : STy → Bool
  | .refMut _ .int => Bool.true
  | _ => Bool.false

theorem isMutIntRefTy_of_eqUpToRegions {τ₁ τ₂ : STy}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) : IsMutIntRefTy τ₁ = IsMutIntRefTy τ₂ := by
  have h := LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mp heq
  cases τ₁ <;> cases τ₂ <;> simp_all [LLBCSharp.Ty.eraseRegions, IsMutIntRefTy]
  rename_i a _ b; cases a <;> cases b <;> simp_all [LLBCSharp.Ty.eraseRegions]

theorem ty_eq_int_of_eqUpToRegions {τ : STy} (heq : LLBCSharp.EqUpToRegions τ .int) : τ = .int := by
  have h := LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mp heq
  cases τ <;> simp [LLBCSharp.Ty.eraseRegions] at h; rfl

structure RankCtx where
  bwd   : SLoan → Option Nat
  fwd   : SLoan → Option Nat
  sym   : SSymId → Option Nat
  bound : Nat

def RankCtx.empty : RankCtx := ⟨fun _ => none, fun _ => none, fun _ => none, 0⟩

def RankCtx.wf (R : RankCtx) : Prop :=
  (∀ ℓ, (R.bwd ℓ).isSome = Bool.true → R.fwd ℓ = none) ∧
  (∀ ℓ n, R.bwd ℓ = some n → n < R.bound) ∧
  (∀ ℓ n, R.fwd ℓ = some n → 0 < n ∧ n ≤ R.bound) ∧
  (∀ σ n, R.sym σ = some n → 0 < n ∧ n ≤ R.bound)

def RankCtx.shift (m : Nat) (R : RankCtx) : RankCtx where
  bwd ℓ := (R.bwd ℓ).map (insertAbove m)
  fwd ℓ := (R.fwd ℓ).map (insertAbove m)
  sym σ := (R.sym σ).map (insertAbove m)
  bound := R.bound + 1

theorem RankCtx.shift_wf {R : RankCtx} (hwf : R.wf) (m : Nat) : (R.shift m).wf := by
  refine ⟨fun ℓ hs => ?_, fun ℓ n hn => ?_, fun ℓ n hn => ?_, fun σ n hn => ?_⟩
  · dsimp only [RankCtx.shift] at hs ⊢
    cases hb : R.bwd ℓ <;> simp [hb] at hs; rw [hwf.1 ℓ (by simp [hb])]; rfl
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    have hlt := hwf.2.1 ℓ k hk; dsimp only [RankCtx.shift, insertAbove]; split <;> omega
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨insertAbove_pos (hwf.2.2.1 ℓ k hk).1, insertAbove_le_succ (hwf.2.2.1 ℓ k hk).2⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨insertAbove_pos (hwf.2.2.2 σ k hk).1, insertAbove_le_succ (hwf.2.2.2 σ k hk).2⟩

def valDeadRk (allowBot : Bool) (fwd : SLoan → Option Nat) : SVal → Option Nat
  | .bot _ => if allowBot then some 0 else none
  | .loanMut ℓ _ => fwd ℓ
  | _ => none

def DeadLt (allowBot : Bool) (R : RankCtx) (w : SVal) (n : Nat) : Prop :=
  ∃ m, valDeadRk allowBot R.fwd w = some m ∧ m < n

def peelLoanShr : SVal → SVal
  | .loanShr _ u => peelLoanShr u
  | v => v

def valCarrierRk (R : RankCtx) (v : SVal) : Option Nat :=
  match peelLoanShr v with
  | .loanMut ℓ τ => if IsMutIntRefTy τ then R.bwd ℓ else none
  | .borrowMut ℓ u => if u.ty == .int then R.fwd ℓ else none
  | .symB σ τ => if IsMutIntRefTy τ then R.sym σ else none
  | _ => none

mutual

def ValBipolarGuard (allowBot : Bool) (R : RankCtx) : SVal → Prop
  | .borrowMut ℓ w =>
    match R.bwd ℓ with
    | some m =>
      R.fwd ℓ = none ∧ (∃ k, valCarrierRk R w = some k ∧ m < k) ∧ ValCarrierInnerGuard allowBot R w
    | none =>
      (∀ n, R.fwd ℓ = some n → DeadLt allowBot R w n) ∧
      (R.fwd ℓ = none → ValBipolarGuard allowBot R w)
  | .loanMut ℓ _ | .borrowRes ℓ _ => R.bwd ℓ = none ∧ R.fwd ℓ = none
  | .symB σ _ => R.sym σ = none
  | .loanShr _ w | .left w _ | .right w _ => ValBipolarGuard allowBot R w
  | .pair v₀ v₁ => ValBipolarGuard allowBot R v₀ ∧ ValBipolarGuard allowBot R v₁
  | _ => True

def ValCarrierInnerGuard (allowBot : Bool) (R : RankCtx) : SVal → Prop
  | .loanShr _ u => ValCarrierInnerGuard allowBot R u
  | .borrowMut ℓ_c u => R.bwd ℓ_c = none ∧ ValBipolarGuard allowBot R u
  | _ => True

end

def CarrierAt (allowBot : Bool) (R : RankCtx) (m : Nat) (w : SVal) : Prop :=
  (∃ k, valCarrierRk R w = some k ∧ m < k) ∧ ValCarrierInnerGuard allowBot R w

def absInRk (R : RankCtx) (A : SAbs) (n : Nat) : Prop :=
  (∃ ℓ, A.containsLoanMut ℓ = Bool.true ∧ R.fwd ℓ = some n) ∨
  (∃ σ τ R_reg, LLBCSharp.AbsProj.projLoans σ τ R_reg ∈ A.projs ∧ R.sym σ = some n) ∨
  (∃ ℓ_b τ R_reg, LLBCSharp.AbsProj.pendingProjLoans ℓ_b τ R_reg ∈ A.projs ∧ R.bwd ℓ_b = some n)

def AbsAnchorLt (R : RankCtx) (n : Nat) (A : SAbs) : Prop :=
  ∃ m, absInRk R A m ∧ m < n

theorem AbsAnchorLt.mono_le {R : RankCtx} {m k : Nat} {A : SAbs}
    (hle : m ≤ k) : AbsAnchorLt R m A → AbsAnchorLt R k A
  | ⟨j, hj, hlt⟩ => ⟨j, hj, Nat.lt_of_lt_of_le hlt hle⟩

def ValAbsSubGuard (allowBot : Bool) (R : RankCtx) (As : List SAbs) (A : SAbs) : SVal → Prop
  | .borrowMut ℓ u =>
    R.bwd ℓ = none ∧
    (∀ n, R.fwd ℓ = some n →
      DeadLt allowBot R u n ∨ ∃ fuel, AbsBlocked (AbsAnchorLt R) As fuel n A) ∧
    ValAbsSubGuard allowBot R As A u
  | .loanMut ℓ _ => R.bwd ℓ = none
  | .borrowRes ℓ _ => R.bwd ℓ = none ∧ R.fwd ℓ = none
  | .symB σ _ => R.sym σ = none
  | .loanShr _ u | .left u _ | .right u _ => ValAbsSubGuard allowBot R As A u
  | .pair u₀ u₁ => ValAbsSubGuard allowBot R As A u₀ ∧ ValAbsSubGuard allowBot R As A u₁
  | _ => True

def ValAbsElemGuard (allowBot : Bool) (R : RankCtx) (As : List SAbs) (A : SAbs) (v : SVal) : Prop :=
  (∃ ℓ τ m, v = .borrowMut ℓ (.ignored τ) ∧ R.bwd ℓ = some m ∧ R.fwd ℓ = none ∧ IsMutIntRefTy τ = Bool.true) ∨
  (∃ ℓ τ m, v = .loanMut ℓ τ ∧ R.bwd ℓ = some m ∧ R.fwd ℓ = none ∧ IsMutIntRefTy τ = Bool.true) ∨
  ValAbsSubGuard allowBot R As A v

def AbsProjGuard (R : RankCtx) (As : List SAbs) (A : SAbs) : SProj → Prop
  | .projBorrows σ _ _ =>
    ∀ n, R.sym σ = some n → ∃ fuel, AbsBlocked (AbsAnchorLt R) As fuel n A
  | .pendingProjBorrows ℓ τ R_reg =>
    τ.flatMut = Bool.true ∧
    (∀ m, R.bwd ℓ = some m →
      IsMutIntRefTy τ = Bool.true ∧ τ.containsAnyRegion R_reg = Bool.true ∧
      ∃ fuel, AbsBlocked (AbsAnchorLt R) As fuel m A)
  | _ => True

def valNoNestedLoanMut : SVal → Bool
  | .loanMut _ τ => !(τ.hasBorrows && τ.nestedMutShapeOk)
  | .borrowMut _ w | .loanShr _ w | .left w _ | .right w _ => valNoNestedLoanMut w
  | .pair a b => valNoNestedLoanMut a && valNoNestedLoanMut b
  | _ => Bool.true

theorem valNoNestedLoanMut_of_noNestedMutSlots {v : SVal}
    (h : v.noNestedMutSlots = Bool.true) : valNoNestedLoanMut v = Bool.true := by
  induction v with
  | loanMut _ _ => exact h
  | borrowMut _ _ ih => simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at h; exact ih h.2
  | loanShr _ _ ih | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ iha ihb =>
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at h
    simp [valNoNestedLoanMut, iha h.1, ihb h.2]
  | _ => rfl

theorem valNoNestedLoanMut_of_isPlainVal {v : SVal}
    (h : v.isPlainVal = Bool.true) : valNoNestedLoanMut v = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, valNoNestedLoanMut]

@[simp]
theorem valNoNestedLoanMut_mkSym (σ : SSymId) (τ : STy) :
    valNoNestedLoanMut (LLBCSharp.Val.mkSym σ τ) = Bool.true := by
  by_cases hb : τ.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valNoNestedLoanMut]

theorem valNoNestedLoanMut_of_lookup {v u : SVal} {vh : LLBCSharp.ValHole}
    (hv : valNoNestedLoanMut v = Bool.true) (hlk : v.lookup vh = some u) :
    valNoNestedLoanMut u = Bool.true := by
  induction v generalizing vh with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hv
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; simp only [valNoNestedLoanMut, Bool.and_eq_true] at hv
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      · exact iha hv.1 hlk
      · exact ihb hv.2 hlk
  | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hv
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk; exact ih hv hlk
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hv
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk

theorem valUpdate_valNoNestedLoanMut {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hpres : valNoNestedLoanMut u = Bool.true → valNoNestedLoanMut u' = Bool.true)
    (hv : valNoNestedLoanMut v = Bool.true) : valNoNestedLoanMut v' = Bool.true := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [valNoNestedLoanMut, Bool.and_eq_true] at hv
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [valNoNestedLoanMut, iha ha' hlook hv.1, hv.2]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [valNoNestedLoanMut, hv.1, ihb hb' hlook hv.2]
  | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [valNoNestedLoanMut] at hv ⊢; exact ih hw' hlook hv
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

def StaticAbsUnranked (R : RankCtx) (A : SAbs) : Prop :=
  (∀ ℓ, A.containsLoanMut ℓ = Bool.true → R.bwd ℓ = none ∧ R.fwd ℓ = none) ∧
  (∀ v ∈ A.vals, valNoNestedLoanMut v = Bool.true) ∧
  A.projs = []

def valHasBorrowRes : SVal → Bool
  | .borrowRes _ _ => Bool.true
  | .borrowMut _ w | .loanShr _ w | .left w _ | .right w _ => valHasBorrowRes w
  | .pair a b => valHasBorrowRes a || valHasBorrowRes b
  | _ => Bool.false

def shiftCap (m cap : Nat) : Nat := if cap = 0 then 0 else if m ≤ cap then cap + 1 else cap

theorem shiftCap_lt_insertAbove {m cap k : Nat} (h : cap < k) :
    shiftCap m cap < insertAbove m k := by
  dsimp only [shiftCap, insertAbove]; split <;> (try split) <;> (try split) <;> omega

theorem insertAbove_le_shiftCap {m cap j : Nat} (hpos : 0 < cap) (hj : j ≤ cap) :
    insertAbove m j ≤ shiftCap m cap := by
  dsimp only [shiftCap, insertAbove]; split <;> (try split) <;> (try split) <;> omega

structure ValidBipolarRank (allowBot : Bool) (deadVar ex : Option LLBCSharp.Var)
    (extLoan : Option SLoan) (cap : Nat) (R : RankCtx) (Ω : SState) : Prop where
  wf : R.wf
  wfCap : 0 < cap → (∀ ℓ m, R.bwd ℓ = some m → m ≤ cap) ∧
    (∀ id v, Ω id = some v → valHasBorrowRes v = Bool.false)
  deadOk : ∀ x, deadVar = some x →
    ∃ v, Ω (.var x) = some v ∧ (valDeadRk allowBot R.fwd v).isSome = Bool.true
  exDisj : ∀ x y, deadVar = some x → ex = some y → x ≠ y
  exMode : ex.isSome = Bool.true → allowBot = Bool.false
  extMode : extLoan.isSome = Bool.true → allowBot = Bool.false
  envOk : ∀ id v, Ω id = some v →
    (∃ x, deadVar = some x ∧ id = .var x) ∨
    ((∃ y, ex = some y ∧ id = .var y) ∧ CarrierAt allowBot R cap v) ∨
    ValBipolarGuard allowBot R v
  absValOk : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, ValAbsElemGuard allowBot R Ω.abs A v
  absProjOk : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, AbsProjGuard R Ω.abs A p
  staticOk : ∀ A ∈ Ω.abs, A.isStatic = Bool.true → StaticAbsUnranked R A
  extLoanOk : ∀ ℓ_ext, extLoan = some ℓ_ext →
    ExtLoanPin ℓ_ext Ω ∧ (R.fwd ℓ_ext).isSome = Bool.true

def DeadVar (x : LLBCSharp.Var) (Ω : SState) : Prop :=
  ∃ R, ValidBipolarRank Bool.true (some x) none none 0 R Ω

def LockedXP (Ω : SState) : Prop :=
  ∃ R, ValidBipolarRank Bool.false (some "x") (some "p") none 0 R Ω

def TrapB (ℓ_ext : SLoan) (Ω : SState) : Prop :=
  ∃ R, ValidBipolarRank Bool.false none none (some ℓ_ext) 0 R Ω

/-! #### Basic `ValBipolarGuard`, `RankCtx.empty`, & Monotonicity Properties -/

theorem valBipolarGuard_empty (allowBot : Bool) :
    ∀ v : SVal, ValBipolarGuard allowBot RankCtx.empty v
  | .borrowMut _ w => ⟨(fun _ h => nomatch h), fun _ => valBipolarGuard_empty allowBot w⟩
  | .loanShr _ w | .left w _ | .right w _ => valBipolarGuard_empty allowBot w
  | .pair a b => ⟨valBipolarGuard_empty allowBot a, valBipolarGuard_empty allowBot b⟩
  | .loanMut _ _ | .borrowRes _ _ => ⟨rfl, rfl⟩
  | .symB _ _ => rfl
  | .lit _ | .rawPtr .. | .bot _ | .borrowShr _ _ | .sym _ _ | .ignored _ => trivial

theorem valAbsSubGuard_empty (allowBot : Bool) (As : List SAbs) (A : SAbs) :
    ∀ v : SVal, ValAbsSubGuard allowBot RankCtx.empty As A v
  | .borrowMut _ u => ⟨rfl, (fun _ h => nomatch h), valAbsSubGuard_empty allowBot As A u⟩
  | .loanShr _ u | .left u _ | .right u _ => valAbsSubGuard_empty allowBot As A u
  | .pair a b => ⟨valAbsSubGuard_empty allowBot As A a, valAbsSubGuard_empty allowBot As A b⟩
  | .loanMut _ _ | .symB _ _ => rfl
  | .borrowRes _ _ => ⟨rfl, rfl⟩
  | .lit _ | .rawPtr .. | .bot _ | .borrowShr _ _ | .sym _ _ | .ignored _ => trivial

theorem deadVar_of_bot {x : LLBCSharp.Var} {τ : STy} {Ω : SState}
    (hx : Ω (.var x) = some (.bot τ))
    (hflat : ∀ A ∈ Ω.abs, ∀ ℓ τ' Rr,
      LLBCSharp.AbsProj.pendingProjBorrows ℓ τ' Rr ∈ A.projs → τ'.flatMut = Bool.true)
    (hstat : ∀ A ∈ Ω.abs, A.isStatic = Bool.true →
      (∀ v ∈ A.vals, valNoNestedLoanMut v = Bool.true) ∧ A.projs = []) :
    DeadVar x Ω := by
  refine ⟨RankCtx.empty, {
    wf := ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h),
           (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    wfCap := fun h => nomatch h
    deadOk := fun _ hEq => by injection hEq with h'; subst h'; exact ⟨.bot τ, hx, rfl⟩
    exDisj := fun _ _ _ h => nomatch h
    exMode := fun h => nomatch h
    extMode := fun h => nomatch h
    envOk := fun _ v _ => Or.inr (Or.inr (valBipolarGuard_empty Bool.true v))
    absValOk := fun A _ v _ => Or.inr (Or.inr (valAbsSubGuard_empty Bool.true Ω.abs A v))
    absProjOk := fun A hA p hp => by
      cases p with
      | projBorrows _ _ _ => exact fun _ h => nomatch h
      | pendingProjBorrows ℓ τ' Rr => exact ⟨hflat A hA ℓ τ' Rr hp, fun _ h => nomatch h⟩
      | _ => trivial
    staticOk := fun A hA hs => ⟨fun _ _ => ⟨rfl, rfl⟩, (hstat A hA hs).1, (hstat A hA hs).2⟩
    extLoanOk := fun _ h => nomatch h }⟩

theorem valBipolarGuard_of_isPlainVal {allowBot : Bool} {R : RankCtx} {v : SVal}
    (hp : v.isPlainVal = Bool.true) : ValBipolarGuard allowBot R v := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, ValBipolarGuard]
theorem valBipolarGuard_of_isAnonClearable {allowBot : Bool} {R : RankCtx} {v : SVal}
    (hc : v.isAnonClearable = Bool.true) : ValBipolarGuard allowBot R v := by
  induction v <;> simp_all [LLBCSharp.Val.isAnonClearable, ValBipolarGuard]
theorem valBipolarGuard_of_hasNoLoansOrBorrows {allowBot : Bool} {R : RankCtx} {v : SVal}
    (hn : v.hasNoLoansOrBorrows = Bool.true) : ValBipolarGuard allowBot R v := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, ValBipolarGuard]
theorem valAbsSubGuard_of_isShrDropVal {allowBot : Bool} {R : RankCtx}
    {As : List SAbs} {A : SAbs} {v : SVal} (hd : v.isShrDropVal = Bool.true) : ValAbsSubGuard allowBot R As A v := by
  induction v <;> simp_all [LLBCSharp.Val.isShrDropVal, ValAbsSubGuard]
theorem valAbsSubGuard_of_hasNoLoansOrBorrows {allowBot : Bool} {R : RankCtx}
    {As : List SAbs} {A : SAbs} {v : SVal} (hn : v.hasNoLoansOrBorrows = Bool.true) : ValAbsSubGuard allowBot R As A v := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, ValAbsSubGuard]
theorem valCarrierRk_eq_none_of_isPlainVal {R : RankCtx} {v : SVal}
    (hp : v.isPlainVal = Bool.true) : valCarrierRk R v = none := by
  cases v <;> simp_all [LLBCSharp.Val.isPlainVal, valCarrierRk, peelLoanShr]
theorem deadLt_false_of_isPlainVal {allowBot : Bool} {R : RankCtx} {v : SVal} {n : Nat}
    (hp : v.isPlainVal = Bool.true) : ¬ DeadLt allowBot R v n := by
  rintro ⟨_, hm, _⟩; cases v <;> simp [LLBCSharp.Val.isPlainVal] at hp <;> simp [valDeadRk] at hm
theorem deadLt_false_of_canMove {allowBot : Bool} {R : RankCtx} {v : SVal} {n : Nat}
    (hmv : v.canMove = Bool.true) : ¬ DeadLt allowBot R v n := by
  rintro ⟨_, hm, _⟩; cases v <;> simp [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor] at hmv <;> simp [valDeadRk] at hm
theorem deadLt_false_of_canTakeImmBor {allowBot : Bool} {R : RankCtx} {v : SVal} {n : Nat}
    (him : v.canTakeImmBor = Bool.true) : ¬ DeadLt allowBot R v n := by
  rintro ⟨_, hm, _⟩; cases v <;> simp [LLBCSharp.Val.canTakeImmBor] at him <;> simp [valDeadRk] at hm
theorem deadLt_false_of_isPlainOrIgnored {allowBot : Bool} {R : RankCtx} {v : SVal} {n : Nat}
    (hpi : v.isPlainOrIgnored = Bool.true) : ¬ DeadLt allowBot R v n := by
  cases v with
  | ignored _ => rintro ⟨_, hm, _⟩; simp [valDeadRk] at hm
  | _ => exact deadLt_false_of_isPlainVal hpi
theorem deadLt_bot_of_canEndMutBor {allowBot : Bool} {R : RankCtx} {v : SVal} {n : Nat}
    (hd : DeadLt allowBot R v n) (hcan : v.canEndMutBor = Bool.true) :
    allowBot = Bool.true ∧ ∃ τ, v = .bot τ := by
  rcases hd with ⟨m, hm, _⟩; cases v <;> simp [valDeadRk] at hm
  · exact ⟨hm.1, _, rfl⟩
  · simp [LLBCSharp.Val.canEndMutBor] at hcan

theorem ValAbsSubGuard.mono_blocked {allowBot : Bool} {R₁ R₂ : RankCtx}
    {As₁ As₂ : List SAbs} {A₁ A₂ : SAbs}
    (hbwd : ∀ ℓ, R₁.bwd ℓ = none → R₂.bwd ℓ = none)
    (hres : ∀ ℓ, R₁.bwd ℓ = none ∧ R₁.fwd ℓ = none → R₂.bwd ℓ = none ∧ R₂.fwd ℓ = none)
    (hsym : ∀ σ, R₁.sym σ = none → R₂.sym σ = none)
    (hfwd : ∀ ℓ u n₂, R₂.fwd ℓ = some n₂ →
      ∃ n₁, R₁.fwd ℓ = some n₁ ∧
        (DeadLt allowBot R₁ u n₁ → DeadLt allowBot R₂ u n₂) ∧
        ((∃ f, AbsBlocked (AbsAnchorLt R₁) As₁ f n₁ A₁) →
          ∃ f', AbsBlocked (AbsAnchorLt R₂) As₂ f' n₂ A₂))
    (v : SVal) (hv : ValAbsSubGuard allowBot R₁ As₁ A₁ v) :
    ValAbsSubGuard allowBot R₂ As₂ A₂ v := by
  induction v with
  | borrowMut ℓ u ih =>
    obtain ⟨n₁_f, _⟩ := (⟨(), ()⟩ : Unit × Unit)
    refine ⟨hbwd ℓ hv.1, fun n₂ hn₂ => ?_, ih hv.2.2⟩
    obtain ⟨n₁, hn₁, hd_imp, hb_imp⟩ := hfwd ℓ u n₂ hn₂
    exact (hv.2.1 n₁ hn₁).imp hd_imp hb_imp
  | loanMut ℓ _ => exact hbwd ℓ hv
  | borrowRes ℓ _ => exact hres ℓ hv
  | symB σ _ => exact hsym σ hv
  | loanShr _ _ ih | left _ _ ih | right _ _ ih => exact ih hv
  | pair _ _ iha ihb => exact ⟨iha hv.1, ihb hv.2⟩
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | ignored _ => trivial

theorem valAbsSubGuard_of_valBipolarGuard {allowBot : Bool} {R : RankCtx}
    (hwf : R.wf) {As : List SAbs} {A : SAbs} {v : SVal}
    (hnoBwd : ∀ ℓ w, R.bwd ℓ ≠ none → ¬ ∃ vh, v.lookup vh = some (.borrowMut ℓ w))
    (hg : ValBipolarGuard allowBot R v) : ValAbsSubGuard allowBot R As A v := by
  induction v with
  | borrowMut ℓ w ih =>
    dsimp only [ValBipolarGuard] at hg
    cases hb : R.bwd ℓ with
    | some _ => exact False.elim (hnoBwd ℓ w (by simp [hb]) ⟨.here, rfl⟩)
    | none =>
      rw [hb] at hg; refine ⟨hb, fun n hn => .inl (hg.1 n hn), ?_⟩
      by_cases hf : R.fwd ℓ = none
      · exact ih (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
          ⟨LLBCSharp.Hole.ValHole.prepend .borrowMut vh,
            by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) (hg.2 hf)
      · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hf
        rcases hg.1 n hn with ⟨m, hm, _⟩; cases w <;> simp [valDeadRk] at hm
        · trivial
        · rename_i ℓ' _; dsimp only [ValAbsSubGuard]
          cases hbw : R.bwd ℓ' with
          | none => rfl
          | some _ => rw [hwf.1 ℓ' (by simp [hbw])] at hm; cases hm
  | loanMut _ _ => exact hg.1
  | borrowRes _ _ | symB _ _ => exact hg
  | loanShr _ w ih =>
    exact ih (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
      ⟨LLBCSharp.Hole.ValHole.prepend .loanShr vh,
        by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) hg
  | left w _ ih =>
    exact ih (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
      ⟨LLBCSharp.Hole.ValHole.prepend .left vh,
        by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) hg
  | right w _ ih =>
    exact ih (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
      ⟨LLBCSharp.Hole.ValHole.prepend .right vh,
        by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) hg
  | pair a b iha ihb =>
    exact ⟨iha (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
        ⟨LLBCSharp.Hole.ValHole.prepend .fst vh,
          by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) hg.1,
      ihb (fun ℓ' w' hne ⟨vh, hlk⟩ => hnoBwd ℓ' w' hne
        ⟨LLBCSharp.Hole.ValHole.prepend .snd vh,
          by simp [LLBCSharp.Val.lookup_prepend, LLBCSharp.Val.lookup, hlk]⟩) hg.2⟩
  | _ => trivial

/-! #### Rank Agreement, Congruence, Trimming, Shifting, & `ValHole` Lens -/

def RankCtx.AgreeOnVal (R₁ R₂ : RankCtx) (v : SVal) : Prop :=
  (∀ ℓ, v.containsLoan ℓ = Bool.true → R₁.bwd ℓ = R₂.bwd ℓ ∧ R₁.fwd ℓ = R₂.fwd ℓ) ∧
  (∀ σ, v.containsSym σ = Bool.true → R₁.sym σ = R₂.sym σ)

def RankCtx.AgreeOnAbs (R₁ R₂ : RankCtx) (A : SAbs) : Prop :=
  (∀ ℓ, A.containsLoan ℓ = Bool.true → R₁.bwd ℓ = R₂.bwd ℓ ∧ R₁.fwd ℓ = R₂.fwd ℓ) ∧
  (∀ σ, A.containsSym σ = Bool.true → R₁.sym σ = R₂.sym σ)

theorem agreeOnVal_peelLoanShr {R₁ R₂ : RankCtx} {v : SVal}
    (h : R₁.AgreeOnVal R₂ v) : R₁.AgreeOnVal R₂ (peelLoanShr v) := by
  induction v with
  | loanShr _ _ ih =>
    exact ih ⟨fun ℓ' hc => h.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
      fun σ hc => h.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩
  | _ => exact h

theorem valDeadRk_congr {allowBot : Bool} {R₁ R₂ : RankCtx} {v : SVal}
    (h : R₁.AgreeOnVal R₂ v) : valDeadRk allowBot R₁.fwd v = valDeadRk allowBot R₂.fwd v := by
  cases v with
  | loanMut ℓ _ => exact (h.1 ℓ (by simp [LLBCSharp.Val.containsLoan])).2
  | _ => rfl

theorem valCarrierRk_congr {R₁ R₂ : RankCtx} {v : SVal}
    (h : R₁.AgreeOnVal R₂ v) : valCarrierRk R₁ v = valCarrierRk R₂ v := by
  have hp := agreeOnVal_peelLoanShr h; dsimp only [valCarrierRk]
  cases hu : peelLoanShr v <;> rw [hu] at hp <;> dsimp only
  · rename_i ℓ _; rw [(hp.1 ℓ (by simp [LLBCSharp.Val.containsLoan])).1]
  · rename_i ℓ _; rw [(hp.1 ℓ (by simp [LLBCSharp.Val.containsLoan])).2]
  · rename_i σ _; rw [hp.2 σ (by simp [LLBCSharp.Val.containsSym])]

theorem valBipolar_and_inner_congr (allowBot : Bool) {R₁ R₂ : RankCtx} :
    ∀ v : SVal, R₁.AgreeOnVal R₂ v →
      (ValBipolarGuard allowBot R₁ v ↔ ValBipolarGuard allowBot R₂ v) ∧
      (ValCarrierInnerGuard allowBot R₁ v ↔ ValCarrierInnerGuard allowBot R₂ v)
  | .borrowMut ℓ w, h => by
    have hℓ := h.1 ℓ (by simp [LLBCSharp.Val.containsLoan])
    have hw : R₁.AgreeOnVal R₂ w :=
      ⟨fun ℓ' hc => h.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
       fun σ hc => h.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩
    have ih := valBipolar_and_inner_congr allowBot w hw
    refine ⟨?_, by dsimp only [ValCarrierInnerGuard]; rw [hℓ.1, ih.1]⟩
    dsimp only [ValBipolarGuard]; rw [← hℓ.1, ← hℓ.2]
    cases R₁.bwd ℓ <;> simp only [valCarrierRk_congr hw, DeadLt, valDeadRk_congr hw, ih.1, ih.2]
  | .loanShr _ w, h =>
    valBipolar_and_inner_congr allowBot w
      ⟨fun ℓ' hc => h.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
       fun σ hc => h.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩
  | .left w _, h | .right w _, h =>
    ⟨(valBipolar_and_inner_congr allowBot w
      ⟨fun ℓ' hc => h.1 ℓ' (by simpa [LLBCSharp.Val.containsLoan] using hc),
       fun σ hc => h.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩).1, Iff.rfl⟩
  | .pair a b, h =>
    ⟨and_congr
      (valBipolar_and_inner_congr allowBot a
        ⟨fun ℓ' hc => h.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
         fun σ hc => h.2 σ (by simp [LLBCSharp.Val.containsSym, hc])⟩).1
      (valBipolar_and_inner_congr allowBot b
        ⟨fun ℓ' hc => h.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
         fun σ hc => h.2 σ (by simp [LLBCSharp.Val.containsSym, hc])⟩).1, Iff.rfl⟩
  | .loanMut ℓ _, h | .borrowRes ℓ _, h => by
    have hℓ := h.1 ℓ (by simp [LLBCSharp.Val.containsLoan])
    exact ⟨by dsimp only [ValBipolarGuard]; rw [hℓ.1, hℓ.2], Iff.rfl⟩
  | .symB σ _, h =>
    ⟨by dsimp only [ValBipolarGuard]; rw [h.2 σ (by simp [LLBCSharp.Val.containsSym])], Iff.rfl⟩
  | .lit _, _ | .rawPtr .., _ | .bot _, _ | .borrowShr _ _, _ | .sym _ _, _ | .ignored _, _ =>
    ⟨Iff.rfl, Iff.rfl⟩

theorem absInRk_congr {R₁ R₂ : RankCtx} {A : SAbs}
    (h : R₁.AgreeOnAbs R₂ A) (n : Nat) : absInRk R₁ A n ↔ absInRk R₂ A n := by
  have hps : ∀ {σ τ Rr}, LLBCSharp.AbsProj.projLoans σ τ Rr ∈ A.projs → A.containsSym σ = Bool.true :=
    fun hp => Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
  have hpl : ∀ {ℓ τ Rr}, LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A.projs → A.containsLoan ℓ = Bool.true :=
    fun hp => Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
  refine or_congr ⟨fun ⟨ℓ, hc, hr⟩ => ⟨ℓ, hc, (h.1 ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut hc)).2 ▸ hr⟩,
    fun ⟨ℓ, hc, hr⟩ => ⟨ℓ, hc, (h.1 ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut hc)).2.symm ▸ hr⟩⟩
    (or_congr
      ⟨fun ⟨σ, τ, Rr, hp, hr⟩ => ⟨σ, τ, Rr, hp, h.2 σ (hps hp) ▸ hr⟩,
       fun ⟨σ, τ, Rr, hp, hr⟩ => ⟨σ, τ, Rr, hp, (h.2 σ (hps hp)).symm ▸ hr⟩⟩
      ⟨fun ⟨ℓ, τ, Rr, hp, hr⟩ => ⟨ℓ, τ, Rr, hp, (h.1 ℓ (hpl hp)).1 ▸ hr⟩,
       fun ⟨ℓ, τ, Rr, hp, hr⟩ => ⟨ℓ, τ, Rr, hp, (h.1 ℓ (hpl hp)).1.symm ▸ hr⟩⟩)

theorem valAbsSubGuard_congr {allowBot : Bool} {R₁ R₂ : RankCtx}
    {As : List SAbs} {A : SAbs} (hAs : ∀ B ∈ As, R₁.AgreeOnAbs R₂ B) (hA : A ∈ As) :
    ∀ v : SVal, R₁.AgreeOnVal R₂ v →
      (ValAbsSubGuard allowBot R₁ As A v → ValAbsSubGuard allowBot R₂ As A v) := by
  have hblk : ∀ {f n}, AbsBlocked (AbsAnchorLt R₁) As f n A → AbsBlocked (AbsAnchorLt R₂) As f n A :=
    fun hb => hb.mono_anchor_mem (fun B hB ⟨j, hj, hlt⟩ => ⟨j, (absInRk_congr (hAs B hB) j).mp hj, hlt⟩) hA
  intro v hv hg; induction v with
  | borrowMut ℓ u ih =>
    have hℓ := hv.1 ℓ (by simp [LLBCSharp.Val.containsLoan])
    have hu : R₁.AgreeOnVal R₂ u :=
      ⟨fun ℓ' hc => hv.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
       fun σ hc => hv.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩
    refine ⟨hℓ.1 ▸ hg.1, fun n hn => ?_, ih hu hg.2.2⟩
    exact (hg.2.1 n (hℓ.2.symm ▸ hn)).imp
      (fun ⟨m, hm, hlt⟩ => ⟨m, valDeadRk_congr hu ▸ hm, hlt⟩) (fun ⟨f, hfb⟩ => ⟨f, hblk hfb⟩)
  | loanMut ℓ _ => dsimp only [ValAbsSubGuard] at hg ⊢; exact (hv.1 ℓ (by simp [LLBCSharp.Val.containsLoan])).1 ▸ hg
  | borrowRes ℓ _ =>
    have hℓ := hv.1 ℓ (by simp [LLBCSharp.Val.containsLoan]); exact ⟨hℓ.1 ▸ hg.1, hℓ.2 ▸ hg.2⟩
  | symB σ _ => dsimp only [ValAbsSubGuard] at hg ⊢; exact (hv.2 σ (by simp [LLBCSharp.Val.containsSym])) ▸ hg
  | loanShr _ _ ih =>
    exact ih ⟨fun ℓ' hc => hv.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
      fun σ hc => hv.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩ hg
  | left _ _ ih | right _ _ ih =>
    exact ih ⟨fun ℓ' hc => hv.1 ℓ' (by simpa [LLBCSharp.Val.containsLoan] using hc),
      fun σ hc => hv.2 σ (by simpa [LLBCSharp.Val.containsSym] using hc)⟩ hg
  | pair _ _ iha ihb =>
    exact ⟨iha ⟨fun ℓ' hc => hv.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
        fun σ hc => hv.2 σ (by simp [LLBCSharp.Val.containsSym, hc])⟩ hg.1,
      ihb ⟨fun ℓ' hc => hv.1 ℓ' (by simp [LLBCSharp.Val.containsLoan, hc]),
        fun σ hc => hv.2 σ (by simp [LLBCSharp.Val.containsSym, hc])⟩ hg.2⟩
  | _ => trivial

theorem ValidBipolarRank.congr {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R₁ R₂ : RankCtx} {Ω : SState}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R₁ Ω) (hwf₂ : R₂.wf)
    (hwfCap₂ : 0 < cap → ∀ ℓ m, R₂.bwd ℓ = some m → m ≤ cap)
    (hagV : ∀ id v, Ω id = some v → R₁.AgreeOnVal R₂ v)
    (hagA : ∀ A ∈ Ω.abs, R₁.AgreeOnAbs R₂ A) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R₂ Ω where
  wf := hwf₂
  wfCap hpos := ⟨hwfCap₂ hpos, (hV.wfCap hpos).2⟩
  deadOk x hx := let ⟨v, hv, hd⟩ := hV.deadOk x hx; ⟨v, hv, valDeadRk_congr (hagV _ v hv) ▸ hd⟩
  exDisj := hV.exDisj
  exMode := hV.exMode
  extMode := hV.extMode
  envOk id v hv := by
    have hag := hagV id v hv
    rcases hV.envOk id v hv with h1 | ⟨hy, ⟨k, hk, hlt⟩, hin⟩ | hg
    · exact .inl h1
    · exact .inr (.inl ⟨hy, ⟨k, valCarrierRk_congr hag ▸ hk, hlt⟩,
        (valBipolar_and_inner_congr allowBot v hag).2.mp hin⟩)
    · exact .inr (.inr ((valBipolar_and_inner_congr allowBot v hag).1.mp hg))
  absValOk A hA v hv := by
    have hag : R₁.AgreeOnVal R₂ v :=
      ⟨fun ℓ hc => (hagA A hA).1 ℓ (Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩))),
       fun σ hc => (hagA A hA).2 σ (Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩)))⟩
    rcases hV.absValOk A hA v hv with ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | hsub
    · have hℓ := hag.1 ℓ (by simp [LLBCSharp.Val.containsLoan])
      exact .inl ⟨ℓ, τ, m, rfl, hℓ.1 ▸ hb, hℓ.2 ▸ hf, hty⟩
    · have hℓ := hag.1 ℓ (by simp [LLBCSharp.Val.containsLoan])
      exact .inr (.inl ⟨ℓ, τ, m, rfl, hℓ.1 ▸ hb, hℓ.2 ▸ hf, hty⟩)
    · exact .inr (.inr (valAbsSubGuard_congr hagA hA v hag hsub))
  absProjOk A hA p hp := by
    have hag := hagA A hA; have hp0 := hV.absProjOk A hA p hp
    cases p with
    | projBorrows σ _ _ =>
      intro n hn
      have hs : A.containsSym σ = Bool.true :=
        Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
      obtain ⟨f, hfb⟩ := hp0 n (hag.2 σ hs ▸ hn)
      exact ⟨f, hfb.mono_anchor_mem (fun B hB ⟨j, hj, hlt⟩ =>
        ⟨j, (absInRk_congr (hagA B hB) j).mp hj, hlt⟩) hA⟩
    | pendingProjBorrows ℓ _ _ =>
      refine ⟨hp0.1, fun m hm => ?_⟩
      have hl : A.containsLoan ℓ = Bool.true :=
        Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
      obtain ⟨hi, hc, f, hfb⟩ := hp0.2 m ((hag.1 ℓ hl).1 ▸ hm)
      exact ⟨hi, hc, f, hfb.mono_anchor_mem (fun B hB ⟨j, hj, hlt⟩ =>
        ⟨j, (absInRk_congr (hagA B hB) j).mp hj, hlt⟩) hA⟩
    | _ => trivial
  staticOk A hA hs :=
    let hag := hagA A hA; let ⟨hml, hnn, hpr⟩ := hV.staticOk A hA hs
    ⟨fun ℓ hc => let h0 := hag.1 ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut hc)
       ⟨h0.1 ▸ (hml ℓ hc).1, h0.2 ▸ (hml ℓ hc).2⟩, hnn, hpr⟩
  extLoanOk ℓ_ext hext := by
    obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    refine ⟨hpin, ?_⟩
    rcases hpin.2.2 with ⟨id, v, hv, hbm⟩ | ⟨A, hA, hbm⟩
    · exact ((hagV id v hv).1 ℓ_ext (LLBCSharp.Val.containsLoan_of_containsBorrowMut hbm)).2 ▸ hfs
    · exact ((hagA A hA).1 ℓ_ext (LLBCSharp.RegionAbs.containsLoan_of_containsBorrowMut hbm)).2 ▸ hfs

open Classical in
noncomputable def RankCtx.trim (Ω : SState) (R : RankCtx) : RankCtx where
  bwd ℓ := if Ω.containsLoan ℓ then R.bwd ℓ else none
  fwd ℓ := if Ω.containsLoan ℓ then R.fwd ℓ else none
  sym σ := if Ω.containsSym σ then R.sym σ else none
  bound := R.bound

open Classical in
theorem ValidBipolarRank.trim {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan cap R' Ω ∧
      (∀ ℓ, Ω.FreshLoan ℓ → R'.bwd ℓ = none ∧ R'.fwd ℓ = none) ∧
      (∀ σ, Ω.FreshSym σ → R'.sym σ = none) := by
  let R' := R.trim Ω
  have hL : ∀ ℓ, Ω.containsLoan ℓ → R.bwd ℓ = R'.bwd ℓ ∧ R.fwd ℓ = R'.fwd ℓ :=
    fun ℓ h => ⟨by simp [R', RankCtx.trim, h], by simp [R', RankCtx.trim, h]⟩
  have hS : ∀ σ, Ω.containsSym σ → R.sym σ = R'.sym σ := fun σ h => by simp [R', RankCtx.trim, h]
  refine ⟨R', hV.congr ⟨fun ℓ hs => ?_, fun ℓ n hn => ?_, fun ℓ n hn => ?_, fun σ n hn => ?_⟩
    (fun hpos ℓ n hn => by
      dsimp only [R', RankCtx.trim] at hn; by_cases hc : Ω.containsLoan ℓ <;> simp [hc] at hn
      exact (hV.wfCap hpos).1 ℓ n hn)
    (fun id v hv => ⟨fun ℓ hc => hL ℓ (.inl ⟨id, v, hv, hc⟩), fun σ hc => hS σ (.inl ⟨id, v, hv, hc⟩)⟩)
    (fun A hA => ⟨fun ℓ hc => hL ℓ (.inr ⟨A, hA, hc⟩), fun σ hc => hS σ (.inr ⟨A, hA, hc⟩)⟩),
    fun ℓ hf => ⟨by simp [R', RankCtx.trim, show ¬ Ω.containsLoan ℓ from hf],
      by simp [R', RankCtx.trim, show ¬ Ω.containsLoan ℓ from hf]⟩,
    fun σ hf => by simp [R', RankCtx.trim, show ¬ Ω.containsSym σ from hf]⟩
  · dsimp only [R', RankCtx.trim] at hs ⊢
    by_cases hc : Ω.containsLoan ℓ <;> simp [hc] at hs ⊢; exact hV.wf.1 ℓ hs
  · dsimp only [R', RankCtx.trim] at hn
    by_cases hc : Ω.containsLoan ℓ <;> simp [hc] at hn; exact hV.wf.2.1 ℓ n hn
  · dsimp only [R', RankCtx.trim] at hn
    by_cases hc : Ω.containsLoan ℓ <;> simp [hc] at hn; exact hV.wf.2.2.1 ℓ n hn
  · dsimp only [R', RankCtx.trim] at hn
    by_cases hc : Ω.containsSym σ <;> simp [hc] at hn; exact hV.wf.2.2.2 σ n hn

theorem valCarrierRk_shift {R : RankCtx} (m : Nat) (v : SVal) :
    valCarrierRk (R.shift m) v = (valCarrierRk R v).map (insertAbove m) := by
  dsimp only [valCarrierRk, RankCtx.shift]; cases peelLoanShr v <;> dsimp only <;> try rfl
  all_goals split <;> rfl

theorem deadLt_shift {allowBot : Bool} {R : RankCtx} (m : Nat)
    {w : SVal} {n : Nat} (hpos : 0 < n) (hd : DeadLt allowBot R w n) :
    DeadLt allowBot (R.shift m) w (insertAbove m n) := by
  rcases hd with ⟨k, hk, hlt⟩; cases w <;> simp [valDeadRk] at hk
  · exact ⟨0, by simp [valDeadRk, hk.1], insertAbove_pos hpos⟩
  · exact ⟨insertAbove m k, by simp [valDeadRk, RankCtx.shift, hk], insertAbove_lt hlt⟩

theorem valBipolar_and_inner_shift (allowBot : Bool) {R : RankCtx} (hwf : R.wf) (m : Nat) :
    ∀ v : SVal,
      (ValBipolarGuard allowBot R v → ValBipolarGuard allowBot (R.shift m) v) ∧
      (ValCarrierInnerGuard allowBot R v → ValCarrierInnerGuard allowBot (R.shift m) v)
  | .borrowMut ℓ w => by
    have ih := valBipolar_and_inner_shift allowBot hwf m w
    refine ⟨fun hg => ?_, fun ⟨hb, hgw⟩ => ⟨by simp [RankCtx.shift, hb], ih.1 hgw⟩⟩
    dsimp only [ValBipolarGuard] at hg ⊢
    cases hb : R.bwd ℓ with
    | some j =>
      rw [hb] at hg
      have hb' : (R.shift m).bwd ℓ = some (insertAbove m j) := by simp [RankCtx.shift, hb]
      rw [hb']; obtain ⟨hf, ⟨k, hk, hlt⟩, hin⟩ := hg
      exact ⟨by simp [RankCtx.shift, hf], ⟨insertAbove m k, by rw [valCarrierRk_shift, hk]; rfl,
        insertAbove_lt hlt⟩, ih.2 hin⟩
    | none =>
      rw [hb] at hg; have hb' : (R.shift m).bwd ℓ = none := by simp [RankCtx.shift, hb]
      rw [hb']; refine ⟨fun n' hn' => ?_, fun hfn => ih.1 (hg.2 (by
        dsimp only [RankCtx.shift] at hfn; cases h0 : R.fwd ℓ <;> simp [h0] at hfn; rfl))⟩
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hn'
      exact deadLt_shift m (hwf.2.2.1 ℓ n hn).1 (hg.1 n hn)
  | .loanShr _ w => valBipolar_and_inner_shift allowBot hwf m w
  | .left w _ | .right w _ => ⟨(valBipolar_and_inner_shift allowBot hwf m w).1, id⟩
  | .pair a b =>
    ⟨fun h => ⟨(valBipolar_and_inner_shift allowBot hwf m a).1 h.1,
      (valBipolar_and_inner_shift allowBot hwf m b).1 h.2⟩, id⟩
  | .loanMut ℓ _ | .borrowRes ℓ _ =>
    ⟨fun ⟨hb, hf⟩ => ⟨by simp [RankCtx.shift, hb], by simp [RankCtx.shift, hf]⟩, id⟩
  | .symB _ _ => ⟨fun hs => by dsimp only [ValBipolarGuard] at hs ⊢; simp [RankCtx.shift, hs], id⟩
  | .lit _ | .rawPtr .. | .bot _ | .borrowShr _ _ | .sym _ _ | .ignored _ => ⟨id, id⟩

theorem absInRk_shift_iff {R : RankCtx} (m : Nat) (A : SAbs) (n' : Nat) :
    absInRk (R.shift m) A n' ↔ ∃ n, n' = insertAbove m n ∧ absInRk R A n := by
  dsimp only [absInRk, RankCtx.shift]; constructor
  · rintro (⟨ℓ, hc, hr⟩ | ⟨σ, τ, Rr, hp, hr⟩ | ⟨ℓ, τ, Rr, hp, hr⟩)
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hr; exact ⟨n, rfl, .inl ⟨ℓ, hc, hn⟩⟩
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hr; exact ⟨n, rfl, .inr (.inl ⟨σ, τ, Rr, hp, hn⟩)⟩
    · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hr; exact ⟨n, rfl, .inr (.inr ⟨ℓ, τ, Rr, hp, hn⟩)⟩
  · rintro ⟨n, rfl, ⟨ℓ, hc, hn⟩ | ⟨σ, τ, Rr, hp, hn⟩ | ⟨ℓ, τ, Rr, hp, hn⟩⟩
    · exact .inl ⟨ℓ, hc, by simp [hn]⟩
    · exact .inr (.inl ⟨σ, τ, Rr, hp, by simp [hn]⟩)
    · exact .inr (.inr ⟨ℓ, τ, Rr, hp, by simp [hn]⟩)

theorem ValidBipolarRank.shift {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState} (m : Nat)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω) :
    ValidBipolarRank allowBot deadVar ex extLoan (shiftCap m cap) (R.shift m) Ω where
  wf := RankCtx.shift_wf hV.wf m
  wfCap hpos := by
    have hpos₀ : 0 < cap := by dsimp only [shiftCap] at hpos; split at hpos <;> omega
    refine ⟨fun ℓ _ hn => ?_, (hV.wfCap hpos₀).2⟩
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact insertAbove_le_shiftCap hpos₀ ((hV.wfCap hpos₀).1 ℓ j hj)
  deadOk x hx := by
    obtain ⟨v, hv, hd⟩ := hV.deadOk x hx; refine ⟨v, hv, ?_⟩
    cases v <;> simp [valDeadRk] at hd ⊢
    · exact hd
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hd; simp [RankCtx.shift, hk]
  exDisj := hV.exDisj
  exMode := hV.exMode
  extMode := hV.extMode
  envOk id v hv := by
    rcases hV.envOk id v hv with h1 | ⟨hy, ⟨k, hk, hlt⟩, hin⟩ | hg
    · exact .inl h1
    · exact .inr (.inl ⟨hy, ⟨insertAbove m k, by rw [valCarrierRk_shift, hk]; rfl,
        shiftCap_lt_insertAbove hlt⟩, (valBipolar_and_inner_shift allowBot hV.wf m v).2 hin⟩)
    · exact .inr (.inr ((valBipolar_and_inner_shift allowBot hV.wf m v).1 hg))
  absValOk A hA v hv := by
    rcases hV.absValOk A hA v hv with ⟨ℓ, τ, j, rfl, hb, hf, hty⟩ | ⟨ℓ, τ, j, rfl, hb, hf, hty⟩ | hsub
    · exact .inl ⟨ℓ, τ, insertAbove m j, rfl, by simp [RankCtx.shift, hb], by simp [RankCtx.shift, hf], hty⟩
    · exact .inr (.inl ⟨ℓ, τ, insertAbove m j, rfl, by simp [RankCtx.shift, hb], by simp [RankCtx.shift, hf], hty⟩)
    · refine .inr (.inr (hsub.mono_blocked (fun ℓ h => by simp [RankCtx.shift, h])
        (fun ℓ ⟨h1, h2⟩ => ⟨by simp [RankCtx.shift, h1], by simp [RankCtx.shift, h2]⟩)
        (fun σ h => by simp [RankCtx.shift, h]) (fun ℓ u n₂ hn₂ => ?_) v))
      obtain ⟨n₁, hn₁, rfl⟩ := Option.map_eq_some_iff.mp hn₂
      exact ⟨n₁, hn₁, deadLt_shift m (hV.wf.2.2.1 ℓ n₁ hn₁).1, fun ⟨f, hfb⟩ =>
        ⟨f, hfb.mono_anchor fun B ⟨j, hj, hlt⟩ =>
          ⟨insertAbove m j, (absInRk_shift_iff m B _).mpr ⟨j, rfl, hj⟩, insertAbove_lt hlt⟩⟩⟩
  absProjOk A hA p hp := by
    have hp0 := hV.absProjOk A hA p hp
    cases p with
    | projBorrows _ _ _ =>
      intro _ hn'; obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hn'
      obtain ⟨f, hfb⟩ := hp0 n hn
      exact ⟨f, hfb.mono_anchor fun B ⟨j, hj, hlt⟩ =>
        ⟨insertAbove m j, (absInRk_shift_iff m B _).mpr ⟨j, rfl, hj⟩, insertAbove_lt hlt⟩⟩
    | pendingProjBorrows _ _ _ =>
      refine ⟨hp0.1, fun _ hj' => ?_⟩; obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hj'
      obtain ⟨hi, hc, f, hfb⟩ := hp0.2 j hj
      exact ⟨hi, hc, f, hfb.mono_anchor fun B ⟨i, hin, hlt⟩ =>
        ⟨insertAbove m i, (absInRk_shift_iff m B _).mpr ⟨i, rfl, hin⟩, insertAbove_lt hlt⟩⟩
    | _ => trivial
  staticOk A hA hs :=
    let ⟨hml, hnn, hpr⟩ := hV.staticOk A hA hs
    ⟨fun ℓ hc => ⟨by simp [RankCtx.shift, (hml ℓ hc).1], by simp [RankCtx.shift, (hml ℓ hc).2]⟩, hnn, hpr⟩
  extLoanOk ℓ_ext hext := by
    obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hfs
    exact ⟨hpin, by simp [RankCtx.shift, hn]⟩

/-! #### `ValHole` Type-Preservation & 3-Branch Value Lens -/

theorem eqUpToRegions_ty_of_valUpdate {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hty : LLBCSharp.EqUpToRegions u'.ty u.ty) : LLBCSharp.EqUpToRegions v'.ty v.ty := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; exact .pair (iha ha' hlook) (.refl _)
      · rcases hupd with ⟨_, hb', rfl⟩; exact .pair (.refl _) (ihb hb' hlook)
  | left _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨_, ha', rfl⟩; exact .sum (ih ha' hlook) (.refl _)
  | right _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨_, hb', rfl⟩; exact .sum (.refl _) (ih hb' hlook)
  | borrowMut _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨_, hw', rfl⟩; exact .refMut 0 0 (ih hw' hlook)
  | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.ty]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ hty
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

@[simp]
theorem holeToValHole_insideBorrowedValue (h : SHole) :
    (LLBCSharp.holeToValHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id _ | abs _ _ => rfl
  | step _ _ ih =>
    simp [LLBCSharp.holeToValHole, LLBCSharp.ValHole.insideBorrowedValue,
      LLBCSharp.Hole.insideBorrowedValue, ih]

@[simp]
theorem insideBorrowedValue_prepend (δ : LLBCSharp.ValStep) (vh : LLBCSharp.ValHole) :
    (LLBCSharp.Hole.ValHole.prepend δ vh).insideBorrowedValue =
      (δ.isBorrowed || vh.insideBorrowedValue) := by
  induction vh with
  | here => simp [LLBCSharp.Hole.ValHole.prepend, LLBCSharp.ValHole.insideBorrowedValue]
  | step vh' δ' ih =>
    simp only [LLBCSharp.Hole.ValHole.prepend, LLBCSharp.ValHole.insideBorrowedValue, ih]
    cases δ.isBorrowed <;> cases δ'.isBorrowed <;> cases vh'.insideBorrowedValue <;> rfl

theorem ty_eq_int_of_lookup_int {w u : SVal} {vh : LLBCSharp.ValHole}
    (hw : w.ty = .int) (hlk : w.lookup vh = some u) : u.ty = .int := by
  induction w generalizing vh with
  | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hw
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      exact ih hw hlk
  | pair _ _ _ _ | left _ _ _ | right _ _ _ | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [LLBCSharp.Val.ty] at hw
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hw
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk

def BipolarLensOut (allowBot : Bool) (R : RankCtx)
    (v : SVal) (vh : LLBCSharp.ValHole) (u : SVal) : Prop :=
  (ValBipolarGuard allowBot R u ∧
    ∀ u' v', v.update vh u' = some v' →
      (vh.insideBorrowedValue = Bool.false ∨ (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty)) →
      ValBipolarGuard allowBot R u' → ValBipolarGuard allowBot R v') ∨
  (vh.insideBorrowedValue = Bool.true ∧ ∃ m, CarrierAt allowBot R m u ∧
    ∀ u' v', v.update vh u' = some v' → (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty) →
      CarrierAt allowBot R m u' → ValBipolarGuard allowBot R v') ∨
  (vh.insideBorrowedValue = Bool.true ∧ ∃ n, DeadLt allowBot R u n ∧
    ∀ u' v', v.update vh u' = some v' → (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty) →
      DeadLt allowBot R u' n → ValBipolarGuard allowBot R v')

theorem BipolarLensOut.lift {allowBot : Bool} {R : RankCtx}
    {v w u : SVal} {δ : LLBCSharp.ValStep} {vh' : LLBCSharp.ValHole} (mk : SVal → SVal)
    (hupd_mk : ∀ u' v', v.update (LLBCSharp.Hole.ValHole.prepend δ vh') u' = some v' →
      ∃ w', w.update vh' u' = some w' ∧ mk w' = v')
    (hpres : ∀ w', ValBipolarGuard allowBot R w' → ValBipolarGuard allowBot R (mk w'))
    (hout : BipolarLensOut allowBot R w vh' u) :
    BipolarLensOut allowBot R v (LLBCSharp.Hole.ValHole.prepend δ vh') u := by
  rcases hout with ⟨hgu, hup⟩ | ⟨hib, m, hc, hup⟩ | ⟨hib, n, hd, hup⟩
  · refine .inl ⟨hgu, fun u' v' hupd hty hgu' => ?_⟩
    obtain ⟨w', hw', rfl⟩ := hupd_mk u' v' hupd
    exact hpres w' (hup u' w' hw' (hty.imp_left fun h => by simp at h; exact h.2) hgu')
  · refine .inr (.inl ⟨by simp [hib], m, hc, fun u' v' hupd hty hc' => ?_⟩)
    obtain ⟨w', hw', rfl⟩ := hupd_mk u' v' hupd
    exact hpres w' (hup u' w' hw' hty hc')
  · refine .inr (.inr ⟨by simp [hib], n, hd, fun u' v' hupd hty hd' => ?_⟩)
    obtain ⟨w', hw', rfl⟩ := hupd_mk u' v' hupd
    exact hpres w' (hup u' w' hw' hty hd')

mutual

theorem valBipolar_lens {allowBot : Bool} {R : RankCtx} :
    ∀ (v : SVal) {vh : LLBCSharp.ValHole} {u : SVal},
      ValBipolarGuard allowBot R v → v.lookup vh = some u → BipolarLensOut allowBot R v vh u
  | v, vh, u, hg, hlook => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact .inl ⟨hg, fun u' v' hupd _ hg' => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hg'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook
      cases v with
      | pair a b =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        · exact (valBipolar_lens a hg.1 hlook).lift (fun a' => .pair a' b)
            (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu) (fun _ h => ⟨h, hg.2⟩)
        · exact (valBipolar_lens b hg.2 hlook).lift (fun b' => .pair a b')
            (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu) (fun _ h => ⟨hg.1, h⟩)
      | left w τ =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        exact (valBipolar_lens w hg hlook).lift (fun w' => .left w' τ)
          (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu) (fun _ h => h)
      | right w τ =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        exact (valBipolar_lens w hg hlook).lift (fun w' => .right w' τ)
          (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu) (fun _ h => h)
      | loanShr ℓ w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        exact (valBipolar_lens w hg hlook).lift (fun w' => .loanShr ℓ w')
          (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu) (fun _ h => h)
      | borrowMut ℓ w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        dsimp only [ValBipolarGuard] at hg
        cases hb : R.bwd ℓ with
        | some m =>
          rw [hb] at hg; obtain ⟨hf, hcr, hin⟩ := hg
          rcases carrierAt_lens w ⟨hcr, hin⟩ hlook with
            ⟨_, m', _, hc, hup⟩ | ⟨_, hgu, hup⟩ | ⟨_, n, hd, hup⟩
          · exact .inr (.inl ⟨by simp [LLBCSharp.ValStep.isBorrowed], m', hc, fun u' v' hupd hty hc' => by
              rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
              have ⟨hcr', hin'⟩ := hup u' w' hw' (.inr hty) hc'
              dsimp only [ValBipolarGuard]; rw [hb]; exact ⟨hf, hcr', hin'⟩⟩)
          · exact .inl ⟨hgu, fun u' v' hupd hty hgu' => by
              rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
              rcases hty with hfl | hty'
              · simp [LLBCSharp.ValStep.isBorrowed] at hfl
              · have ⟨hcr', hin'⟩ := hup u' w' hw' hty' hgu'
                dsimp only [ValBipolarGuard]; rw [hb]; exact ⟨hf, hcr', hin'⟩⟩
          · exact .inr (.inr ⟨by simp [LLBCSharp.ValStep.isBorrowed], n, hd, fun u' v' hupd hty hd' => by
              rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
              have ⟨hcr', hin'⟩ := hup u' w' hw' hty hd'
              dsimp only [ValBipolarGuard]; rw [hb]; exact ⟨hf, hcr', hin'⟩⟩)
        | none =>
          rw [hb] at hg; dsimp only at hg
          cases hf : R.fwd ℓ with
          | some n =>
            rcases hg.1 n hf with ⟨k, hk, hlt⟩
            rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
              refine .inr (.inr ⟨by simp [LLBCSharp.ValStep.isBorrowed], n, ⟨k, hk, hlt⟩,
                fun u' v' hupd _ hd' => ?_⟩)
              rw [LLBCSharp.Val.update_prepend] at hupd
              simp only [LLBCSharp.Val.update, Option.map_some, Option.some.injEq] at hupd
              subst hupd; dsimp only [ValBipolarGuard]; rw [hb]; dsimp only
              exact ⟨fun _ hn' => (Option.some.inj (hf.symm.trans hn')) ▸ hd',
                fun hfn => by rw [hf] at hfn; cases hfn⟩
            · rw [LLBCSharp.Val.lookup_prepend] at hlook
              cases w <;> simp [valDeadRk] at hk <;> cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlook
          | none =>
            exact (valBipolar_lens w (hg.2 hf) hlook).lift (fun w' => .borrowMut ℓ w')
              (fun _ _ hu => by rw [LLBCSharp.Val.update_prepend] at hu; simpa using hu)
              (fun _ h => by
                dsimp only [ValBipolarGuard]; rw [hb]
                exact ⟨fun _ hn' => (nomatch hf.symm.trans hn'), fun _ => h⟩)
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem carrierAt_lens {allowBot : Bool} {R : RankCtx} :
    ∀ (v : SVal) {m₀ : Nat} {vh : LLBCSharp.ValHole} {u : SVal},
      CarrierAt allowBot R m₀ v → v.lookup vh = some u →
      ((vh.insideBorrowedValue = Bool.false → vh = .here) ∧ ∃ m, (m = m₀ ∨ vh.insideBorrowedValue = Bool.true) ∧
        CarrierAt allowBot R m u ∧
        ∀ u' v', v.update vh u' = some v' →
          (vh = .here ∨ (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty)) →
          CarrierAt allowBot R m u' → CarrierAt allowBot R m₀ v') ∨
      (vh.insideBorrowedValue = Bool.true ∧ ValBipolarGuard allowBot R u ∧
        ∀ u' v', v.update vh u' = some v' → (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty) →
          ValBipolarGuard allowBot R u' → CarrierAt allowBot R m₀ v') ∨
      (vh.insideBorrowedValue = Bool.true ∧ ∃ n, DeadLt allowBot R u n ∧
        ∀ u' v', v.update vh u' = some v' → (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty) →
          DeadLt allowBot R u' n → CarrierAt allowBot R m₀ v')
  | v, m₀, vh, u, hcar, hlook => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact .inl ⟨fun _ => rfl, m₀, .inl rfl, hcar, fun u' v' hupd _ hc' => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hc'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook
      cases v with
      | loanShr ℓ w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        rcases carrierAt_lens w hcar hlook with ⟨_, m, _, hc, hup⟩ | ⟨_, hgu, hup⟩ | ⟨_, n, hd, hup⟩
        · refine .inl ⟨fun hib => by simp [LLBCSharp.ValStep.isBorrowed] at hib,
            m, .inr (by simp [LLBCSharp.ValStep.isBorrowed]), hc, fun u' v' hupd hty hc' => ?_⟩
          rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
          rcases hty with h_eq | hty'
          · cases vh' <;> simp [LLBCSharp.Hole.ValHole.prepend] at h_eq
          · exact hup u' w' hw' (.inr hty') hc'
        · refine .inr (.inl ⟨by simp [LLBCSharp.ValStep.isBorrowed], hgu, fun u' v' hupd hty hgu' => ?_⟩)
          rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
          exact hup u' w' hw' hty hgu'
        · refine .inr (.inr ⟨by simp [LLBCSharp.ValStep.isBorrowed], n, hd, fun u' v' hupd hty hd' => ?_⟩)
          rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
          exact hup u' w' hw' hty hd'
      | borrowMut ℓ_c w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
        obtain ⟨⟨k, hk, hlt⟩, hb_c, hgw⟩ := hcar
        dsimp only [valCarrierRk, peelLoanShr] at hk
        by_cases hty_w : (w.ty == .int) = Bool.true
        · simp only [hty_w, ↓reduceIte] at hk
          have hw_int : w.ty = .int := beq_iff_eq.mp hty_w
          have hu_int : u.ty = .int := ty_eq_int_of_lookup_int hw_int hlook
          rcases valBipolar_lens w hgw hlook with ⟨hgu, hup⟩ | ⟨_, m, hc, hup⟩ | ⟨_, n, hd, hup⟩
          · refine .inr (.inl ⟨by simp [LLBCSharp.ValStep.isBorrowed], hgu, fun u' v' hupd hty_f hgu' => ?_⟩)
            rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
            have hw'_int : w'.ty = .int :=
              ty_eq_int_of_eqUpToRegions (hw_int ▸ eqUpToRegions_ty_of_valUpdate hw' hlook (hty_f hu_int))
            exact ⟨⟨k, by simp [valCarrierRk, peelLoanShr, hw'_int, hk], hlt⟩, hb_c, hup u' w' hw' (.inr hty_f) hgu'⟩
          · refine .inl ⟨fun hib => by simp [LLBCSharp.ValStep.isBorrowed] at hib,
              m, .inr (by simp [LLBCSharp.ValStep.isBorrowed]), hc, fun u' v' hupd hty_or hc' => ?_⟩
            rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
            rcases hty_or with h_eq | hty_f
            · cases vh' <;> simp [LLBCSharp.Hole.ValHole.prepend] at h_eq
            · have hw'_int : w'.ty = .int :=
                ty_eq_int_of_eqUpToRegions (hw_int ▸ eqUpToRegions_ty_of_valUpdate hw' hlook (hty_f hu_int))
              exact ⟨⟨k, by simp [valCarrierRk, peelLoanShr, hw'_int, hk], hlt⟩, hb_c, hup u' w' hw' hty_f hc'⟩
          · refine .inr (.inr ⟨by simp [LLBCSharp.ValStep.isBorrowed], n, hd, fun u' v' hupd hty_f hd' => ?_⟩)
            rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
            have hw'_int : w'.ty = .int :=
              ty_eq_int_of_eqUpToRegions (hw_int ▸ eqUpToRegions_ty_of_valUpdate hw' hlook (hty_f hu_int))
            exact ⟨⟨k, by simp [valCarrierRk, peelLoanShr, hw'_int, hk], hlt⟩, hb_c, hup u' w' hw' hty_f hd'⟩
        · simp [hty_w] at hk
      | pair _ _ | left _ _ | right _ _ =>
        obtain ⟨⟨k, hk, _⟩, _⟩ := hcar; simp [valCarrierRk, peelLoanShr] at hk
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

end

theorem valAbsSubGuard_lens {allowBot : Bool} {R : RankCtx} {As : List SAbs} {A : SAbs} :
    ∀ (v : SVal) {vh : LLBCSharp.ValHole} {u : SVal},
      ValAbsSubGuard allowBot R As A v → v.lookup vh = some u →
      ValAbsSubGuard allowBot R As A u ∧
      ∀ u' v', v.update vh u' = some v' →
        ValAbsSubGuard allowBot R As A u' →
        (∀ n, DeadLt allowBot R u n → DeadLt allowBot R u' n) →
        ValAbsSubGuard allowBot R As A v' := by
  intro v; induction v with
  | borrowMut ℓ w ih =>
    intro vh u hg hlook
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact ⟨hg, fun u' v' hupd hg' _ => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hg'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
      obtain ⟨hgu, hup⟩ := ih hg.2.2 hlook
      refine ⟨hgu, fun u' v' hupd hg' hd_imp => ?_⟩
      rw [LLBCSharp.Val.update_prepend] at hupd; simp at hupd; rcases hupd with ⟨w', hw', rfl⟩
      refine ⟨hg.1, fun n hn => ?_, hup u' w' hw' hg' hd_imp⟩
      rcases hg.2.1 n hn with hd | hblk
      · rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
        · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
          simp only [LLBCSharp.Val.update] at hw'; injection hw' with hEq'; subst hEq'
          exact .inl (hd_imp n hd)
        · rcases hd with ⟨k, hk, _⟩; rw [LLBCSharp.Val.lookup_prepend] at hlook
          cases w <;> simp [valDeadRk] at hk <;> cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlook
      · exact .inr hblk
  | pair a b iha ihb =>
    intro vh u hg hlook
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact ⟨hg, fun _ _ hupd hg' _ => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hg'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
      · obtain ⟨hgu, hup⟩ := iha hg.1 hlook
        exact ⟨hgu, fun u' v' hu hg' hd => by
          rw [LLBCSharp.Val.update_prepend] at hu; simp at hu
          rcases hu with ⟨a', ha', rfl⟩; exact ⟨hup u' a' ha' hg' hd, hg.2⟩⟩
      · obtain ⟨hgu, hup⟩ := ihb hg.2 hlook
        exact ⟨hgu, fun u' v' hu hg' hd => by
          rw [LLBCSharp.Val.update_prepend] at hu; simp at hu
          rcases hu with ⟨b', hb', rfl⟩; exact ⟨hg.1, hup u' b' hb' hg' hd⟩⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    intro vh u hg hlook
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact ⟨hg, fun _ _ hupd hg' _ => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hg'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
      obtain ⟨hgu, hup⟩ := ih hg hlook
      exact ⟨hgu, fun u' v' hu hg' hd => by
        rw [LLBCSharp.Val.update_prepend] at hu; simp at hu
        rcases hu with ⟨w', hw', rfl⟩; exact hup u' w' hw' hg' hd⟩
  | _ =>
    intro vh _ hg hlook
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup] at hlook; injection hlook with hEq; subst hEq
      exact ⟨hg, fun _ _ hupd hg' _ => by
        simp only [LLBCSharp.Val.update] at hupd; injection hupd with hEq'; exact hEq' ▸ hg'⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

/-! #### Stage B2-1: Master `set`, `mapAbs`, `hole_update`, & `ExpandSymSumStep` Lemmas -/

theorem list_any_set_eq {α : Type} {xs : List α} {idx : Nat} {x x' : α} {p : α → Bool}
    (hget : xs[idx]? = some x) (heq : p x' = p x) : (xs.set idx x').any p = xs.any p := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; simp [heq]
    | succ i => simp only [List.getElem?_cons_succ] at hget; simp [ih hget]

theorem valUpdate_containsLoanMut_eq {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (heq : u'.containsLoanMut ℓ = u.containsLoanMut ℓ) : v'.containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, iha ha' hlook]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, ihb hb' hlook]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsLoanMut]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem list_any_set_imp {α : Type} {xs : List α} {idx : Nat} {x x' : α} {p : α → Bool}
    (hget : xs[idx]? = some x) (himp : p x = Bool.true → p x' = Bool.true) :
    xs.any p = Bool.true → (xs.set idx x').any p = Bool.true := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.any_cons, List.set_cons_zero, Bool.or_eq_true]; exact Or.imp_left himp
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.any_cons, List.set_cons_succ, Bool.or_eq_true]; exact Or.imp_right (ih hget)

theorem valUpdate_containsBorrowMut_imp {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (himp : u.containsBorrowMut ℓ = Bool.true → u'.containsBorrowMut ℓ = Bool.true) :
    v.containsBorrowMut ℓ = Bool.true → v'.containsBorrowMut ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ himp
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩
        simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true]; exact Or.imp_left (iha ha' hlook)
      · rcases hupd with ⟨_, hb', rfl⟩
        simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true]; exact Or.imp_right (ihb hb' hlook)
  | borrowMut ℓ' _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ himp
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩
      simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true]; exact Or.imp_right (ih hw' hlook)
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ himp
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsBorrowMut]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ himp
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem ExtLoanPin.of_update {ℓ_ext : SLoan} {Ω Ω' : SState} {h : SHole} {u w : SVal}
    (hpin : ExtLoanPin ℓ_ext Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hnlm : w.containsLoanMut ℓ_ext = Bool.false) (hnls : w.containsLoanShr ℓ_ext = Bool.false)
    (hbm : u.containsBorrowMut ℓ_ext = Bool.true → w.containsBorrowMut ℓ_ext = Bool.true) :
    ExtLoanPin ℓ_ext Ω' := by
  refine ⟨fun hc => (containsLoanMut_of_update_imp hupd hc).elim hpin.1 (fun hw => by rw [hnlm] at hw; cases hw),
    fun hc => (containsLoanShr_of_update_imp hupd hc).elim hpin.2.1 (fun hw => by rw [hnls] at hw; cases hw), ?_⟩
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
  cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot
    obtain ⟨v_r', hv_upd, hr_upd⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt).mp hupd
    have hvr_imp := valUpdate_containsBorrowMut_imp hv_upd hroot.symm hbm
    cases hr : h.root
    · rename_i id₀; rw [hr] at hrt hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt hr_upd
      subst hr_upd
      rcases hpin.2.2 with ⟨id', v', hget, hc⟩ | habs
      · by_cases hid : id' == id₀
        · have heq := beq_iff_eq.mp hid; subst heq; rw [hrt] at hget; injection hget with h1; subst h1
          exact .inl ⟨id', v_r', by simp, hvr_imp hc⟩
        · exact .inl ⟨id', v', by simp [LLBCSharp.State.set_apply, hid, hget], hc⟩
      · exact .inr habs
    · rename_i aid idx
      have haid : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.absId? = some aid := by
        intro h0 heq; induction h0 with
        | id _ => simp [LLBCSharp.Hole.root] at heq
        | abs _ _ => simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.abs.injEq] at heq; exact heq.1 ▸ rfl
        | step _ _ ih => simpa [LLBCSharp.Hole.absId?] using ih heq
      have huniqAid : Ω.UniqueAbsAt aid := by simpa [LLBCSharp.Hole.UniqueAbsIn, haid hr] using huniq
      rw [hr] at hrt hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update] at hrt hr_upd
      cases hf : Ω.findAbs? aid <;> simp [hf] at hrt hr_upd
      rcases hr_upd with ⟨_, rfl⟩
      rcases hpin.2.2 with henv | ⟨B, hB, hc⟩
      · exact .inl henv
      · refine .inr ⟨_, List.mem_map_of_mem hB, ?_⟩
        by_cases hBid : B.absId == aid
        · have hBeq := eq_of_findAbs?_unique hf huniqAid hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte, LLBCSharp.RegionAbs.containsBorrowMut]
          exact list_any_set_imp hrt hvr_imp hc
        · simp [hBid, hc]

theorem bwd_none_of_valAbsSubGuard_containsLoanMut {allowBot : Bool} {R : RankCtx}
    {As : List SAbs} {A : SAbs} {v : SVal} {ℓ : SLoan}
    (hg : ValAbsSubGuard allowBot R As A v) (hc : v.containsLoanMut ℓ = Bool.true) :
    R.bwd ℓ = none := by
  induction v with
  | loanMut ℓ' _ => simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hc; exact hc ▸ hg
  | borrowMut _ _ ih => exact ih hg.2.2 hc
  | loanShr _ _ ih | left _ _ ih | right _ _ ih => exact ih hg hc
  | pair _ _ iha ihb => exact (Bool.or_eq_true _ _ |>.mp hc).elim (iha hg.1) (ihb hg.2)
  | _ => simp [LLBCSharp.Val.containsLoanMut] at hc

theorem valUpdate_valHasBorrowRes_false {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hpres : valHasBorrowRes u = Bool.false → valHasBorrowRes u' = Bool.false)
    (hv : valHasBorrowRes v = Bool.false) : valHasBorrowRes v' = Bool.false := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [valHasBorrowRes, Bool.or_eq_false_iff] at hv
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [valHasBorrowRes, iha ha' hlook hv.1, hv.2]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [valHasBorrowRes, hv.1, ihb hb' hlook hv.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [valHasBorrowRes] at hv ⊢; exact ih hw' hlook hv
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hpres (hlook ▸ hv)
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem ValidBipolarRank.of_set_unnamed {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState} {u : LLBCSharp.Unnamed} {w : SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hfresh : Ω (.unnamed u) = none)
    (hw : ValBipolarGuard allowBot R w)
    (hnoResW : 0 < cap → valHasBorrowRes w = Bool.false)
    (hextW : ∀ ℓ_ext, extLoan = some ℓ_ext → w.containsLoanMut ℓ_ext = Bool.false ∧ w.containsLoanShr ℓ_ext = Bool.false) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R (Ω.set (.unnamed u) w) where
  wf := hV.wf
  wfCap hpos := ⟨(hV.wfCap hpos).1, fun id v hv => by
    simp only [LLBCSharp.State.set_apply] at hv
    by_cases heq : id == .unnamed u
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hv; exact hv ▸ hnoResW hpos
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv; exact (hV.wfCap hpos).2 id v hv⟩
  deadOk x hx := by simpa [LLBCSharp.State.set_apply] using hV.deadOk x hx
  exDisj := hV.exDisj
  exMode := hV.exMode
  extMode := hV.extMode
  envOk id v hv := by
    simp only [LLBCSharp.State.set_apply] at hv
    by_cases heq : id == .unnamed u
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hv; exact .inr (.inr (hv ▸ hw))
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv; exact hV.envOk id v hv
  absValOk := hV.absValOk
  absProjOk := hV.absProjOk
  staticOk := hV.staticOk
  extLoanOk ℓ_ext hext := by
    obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    have ⟨hnlm, hnls⟩ := hextW ℓ_ext hext
    refine ⟨⟨fun hc => (containsLoanMut_of_update_imp (h := .id (.unnamed u)) rfl hc).elim hpin.1 (by simp [hnlm]),
      fun hc => (containsLoanShr_of_update_imp (h := .id (.unnamed u)) rfl hc).elim hpin.2.1 (by simp [hnls]), ?_⟩, hfs⟩
    rcases hpin.2.2 with ⟨id', v', hget, hc⟩ | habs
    · have hne : (id' == .unnamed u) = Bool.false := beq_false_of_ne fun h => by subst h; rw [hfresh] at hget; cases hget
      exact .inl ⟨id', v', by simp [LLBCSharp.State.set_apply, hne, hget], hc⟩
    · exact .inr habs

theorem ValidBipolarRank.of_mapAbs_same_rank {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState} (f : SAbs → SAbs)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hmeta : ∀ B ∈ Ω.abs, (f B).absId = B.absId ∧ (f B).waitsOn = B.waitsOn ∧ (f B).isStatic = B.isStatic)
    (hrk : ∀ B ∈ Ω.abs, ∀ n, absInRk R (f B) n ↔ absInRk R B n)
    (hvals : ∀ B ∈ Ω.abs, ∀ v ∈ (f B).vals, ValAbsElemGuard allowBot R Ω.abs B v)
    (hprojs : ∀ B ∈ Ω.abs, ∀ p ∈ (f B).projs, AbsProjGuard R Ω.abs B p)
    (hstat : ∀ B ∈ Ω.abs, B.isStatic = Bool.true → StaticAbsUnranked R (f B))
    (hextP : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext { Ω with abs := Ω.abs.map f }) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R { Ω with abs := Ω.abs.map f } := by
  have hblk : ∀ {B fuel n}, B ∈ Ω.abs →
      AbsBlocked (AbsAnchorLt R) Ω.abs fuel n B →
      AbsBlocked (AbsAnchorLt R) (Ω.abs.map f) fuel n (f B) := fun hB hb =>
    hb.congr_map (fun C hC ⟨j, hj, hlt⟩ => ⟨j, (hrk C hC j).mpr hj, hlt⟩)
      (fun X Y hX hY hw => by rw [(hmeta Y hY).1, (hmeta X hX).2.1]; exact hw) hB
  refine {
    wf := hV.wf, wfCap := hV.wfCap, deadOk := hV.deadOk, exDisj := hV.exDisj, exMode := hV.exMode,
    extMode := hV.extMode, envOk := hV.envOk
    absValOk := fun A' hA' v hv => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      rcases hvals B hB v hv with h1 | h2 | hsub
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
          (fun _ _ n hn => ⟨n, hn, id, fun ⟨fl, hf⟩ => ⟨fl, hblk hB hf⟩⟩) v))
    absProjOk := fun A' hA' p hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      have hp0 := hprojs B hB p hp
      cases p with
      | projBorrows _ _ _ => exact fun n hn => let ⟨fl, hf⟩ := hp0 n hn; ⟨fl, hblk hB hf⟩
      | pendingProjBorrows _ _ _ =>
        exact ⟨hp0.1, fun m hm => let ⟨h1, h2, fl, hf⟩ := hp0.2 m hm; ⟨h1, h2, fl, hblk hB hf⟩⟩
      | _ => trivial
    staticOk := fun A' hA' hs => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; rw [(hmeta B hB).2.2] at hs; exact hstat B hB hs
    extLoanOk := fun ℓ_ext hext => ⟨hextP ℓ_ext hext, (hV.extLoanOk ℓ_ext hext).2⟩ }

theorem ValidBipolarRank.of_hole_update_same_rank {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω Ω' : SState} {h : SHole} {u u' : SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h u' = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hty : h.insideBorrowedValue = Bool.false ∨ (u.ty = .int → LLBCSharp.EqUpToRegions u'.ty u.ty))
    (hcar : (h.insideBorrowedValue = Bool.true ∨ ∃ y, ex = some y ∧ h = .id (.var y)) →
      ∀ m, CarrierAt allowBot R m u → CarrierAt allowBot R m u')
    (hbip : ValBipolarGuard allowBot R u → ValBipolarGuard allowBot R u')
    (hdead : ∀ n, DeadLt allowBot R u n → DeadLt allowBot R u' n)
    (hsub : h.insideAbs = Bool.true → ∀ A ∈ Ω.abs, ValAbsSubGuard allowBot R Ω.abs A u → ValAbsSubGuard allowBot R Ω.abs A u')
    (hnotIgn : ∀ τ, u ≠ .ignored τ)
    (hnotBwdTop : h.insideAbs = Bool.true →
      ∀ ℓ τ, (u = .borrowMut ℓ (.ignored τ) ∨ u = .loanMut ℓ τ) → IsMutIntRefTy τ = Bool.true → R.bwd ℓ = none)
    (hfwdPres : h.insideAbs = Bool.true → ∀ ℓ, R.fwd ℓ ≠ none → u'.containsLoanMut ℓ = u.containsLoanMut ℓ)
    (hnoResPres : valHasBorrowRes u = Bool.false → valHasBorrowRes u' = Bool.false)
    (hextU : ∀ ℓ_ext, extLoan = some ℓ_ext →
      u'.containsLoanMut ℓ_ext = Bool.false ∧ u'.containsLoanShr ℓ_ext = Bool.false ∧
      (u.containsBorrowMut ℓ_ext = Bool.true → u'.containsBorrowMut ℓ_ext = Bool.true))
    (hnoNestedPres : h.insideAbs = Bool.true → valNoNestedLoanMut u = Bool.true →
      valNoNestedLoanMut u' = Bool.true := by intro _ _; simp [valNoNestedLoanMut]) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R Ω' := by
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h
  rw [hlook] at hroot
  cases hrt_look : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt_look] at hroot
  | some v_r =>
    rw [hrt_look, Option.bind_some] at hroot
    have hvh_look : v_r.lookup (LLBCSharp.holeToValHole h) = some u := hroot.symm
    obtain ⟨v_r', hv_upd, hr_upd⟩ :=
      (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt_look).mp hupd
    cases hr_eq : h.root with
    | id id₀ =>
      rw [hr_eq] at hrt_look hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update,
        Option.some.injEq] at hrt_look hr_upd
      subst hr_upd
      have hib_eq : (LLBCSharp.holeToValHole h).insideBorrowedValue = h.insideBorrowedValue :=
        holeToValHole_insideBorrowedValue h
      refine {
        wf := hV.wf, exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
        wfCap := fun hpos => ⟨(hV.wfCap hpos).1, fun id' v' hv' => by
          simp only [LLBCSharp.State.set_apply] at hv'
          by_cases hid : id' == id₀
          · have heq := beq_iff_eq.mp hid; subst heq
            simp only [hid, ↓reduceIte, Option.some.injEq] at hv'; subst hv'
            exact valUpdate_valHasBorrowRes_false hv_upd hvh_look hnoResPres ((hV.wfCap hpos).2 id' v_r hrt_look)
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hv'
            exact (hV.wfCap hpos).2 id' v' hv'⟩
        deadOk := fun x hx => by
          obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx
          simp only [LLBCSharp.State.set_apply]
          by_cases hid : LLBCSharp.Ident.var x == id₀
          · have hid_eq : id₀ = .var x := (beq_iff_eq.mp hid).symm; subst hid_eq
            rw [hrt_look] at hvd; injection hvd with hEq; subst hEq
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hdk
            rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h_here | ⟨δ, _, h_prep⟩
            · rw [h_here] at hvh_look hv_upd
              simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvh_look hv_upd
              subst hvh_look; subst hv_upd
              obtain ⟨m', hm', _⟩ := hdead (m + 1) ⟨m, hm, Nat.lt_succ_self m⟩
              simp [hm']
            · rw [h_prep, LLBCSharp.Val.lookup_prepend] at hvh_look
              cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_look
          · simp [hid, hvd, hdk]
        envOk := fun id' v' hv' => by
          simp only [LLBCSharp.State.set_apply] at hv'
          by_cases hid : id' == id₀
          · have hid_eq : id' = id₀ := beq_iff_eq.mp hid; subst hid_eq
            simp only [hid, ↓reduceIte, Option.some.injEq] at hv'; subst hv'
            rcases hV.envOk id' v_r hrt_look with h1 | ⟨⟨y, hy, rfl⟩, hcar_r⟩ | hg_r
            · exact .inl h1
            · refine .inr (.inl ⟨⟨y, hy, rfl⟩, ?_⟩)
              rcases carrierAt_lens v_r hcar_r hvh_look with
                ⟨hh, m, _, hc_u, hup⟩ | ⟨hib, hgu, hup⟩ | ⟨hib, n, hdu, hup⟩
              · have h_or : h.insideBorrowedValue = Bool.true ∨ ∃ y', ex = some y' ∧ h = .id (.var y') := by
                  cases hib_h : h.insideBorrowedValue
                  · refine .inr ⟨y, hy, ?_⟩
                    have hh := hh (by rw [hib_eq]; exact hib_h)
                    cases h with
                    | id _ => injection hr_eq with h1; exact congrArg LLBCSharp.Hole.id h1
                    | abs _ _ => simp [LLBCSharp.Hole.root] at hr_eq
                    | step _ _ => simp [LLBCSharp.holeToValHole] at hh
                  · exact .inl rfl
                refine hup u' v_r' hv_upd ?_ (hcar h_or m hc_u)
                exact hty.imp_left fun hfl => hh (by rw [hib_eq]; exact hfl)
              · rcases hty with hfl | hty'
                · rw [← hib_eq, hib] at hfl; cases hfl
                · exact hup u' v_r' hv_upd hty' (hbip hgu)
              · rcases hty with hfl | hty'
                · rw [← hib_eq, hib] at hfl; cases hfl
                · exact hup u' v_r' hv_upd hty' (hdead n hdu)
            · refine .inr (.inr ?_)
              rcases valBipolar_lens v_r hg_r hvh_look with
                ⟨hgu, hup⟩ | ⟨hib, m, hc_u, hup⟩ | ⟨hib, n, hdu, hup⟩
              · exact hup u' v_r' hv_upd (by rwa [hib_eq]) (hbip hgu)
              · rcases hty with hfl | hty'
                · rw [← hib_eq, hib] at hfl; cases hfl
                · exact hup u' v_r' hv_upd hty' (hcar (.inl (by rw [← hib_eq]; exact hib)) m hc_u)
              · rcases hty with hfl | hty'
                · rw [← hib_eq, hib] at hfl; cases hfl
                · exact hup u' v_r' hv_upd hty' (hdead n hdu)
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hv'; exact hV.envOk id' v' hv'
        absValOk := hV.absValOk, absProjOk := hV.absProjOk, staticOk := hV.staticOk
        extLoanOk := fun ℓ_ext hext =>
          let ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext; let ⟨h1, h2, h3⟩ := hextU ℓ_ext hext
          ⟨hpin.of_update hlook hupd huniq h1 h2 h3, hfs⟩ }
    | abs aid idx =>
      have hin_aid : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true ∧ h0.absId? = some aid := by
        intro h0 heq
        induction h0 with
        | id _ => simp [LLBCSharp.Hole.root] at heq
        | abs _ _ => simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.abs.injEq] at heq; exact ⟨rfl, heq.1 ▸ rfl⟩
        | step _ _ ih =>
          obtain ⟨h1, h2⟩ := ih heq
          exact ⟨by simp [LLBCSharp.Hole.insideAbs, h1], by simpa [LLBCSharp.Hole.absId?] using h2⟩
      have hinAbs := (hin_aid hr_eq).1
      have huniqAid : Ω.UniqueAbsAt aid := by simpa [LLBCSharp.Hole.UniqueAbsIn, (hin_aid hr_eq).2] using huniq
      have hpin_upd : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext Ω' := fun ℓ_ext hext =>
        let ⟨h1, h2, h3⟩ := hextU ℓ_ext hext
        (hV.extLoanOk ℓ_ext hext).1.of_update hlook hupd huniq h1 h2 h3
      rw [hr_eq] at hrt_look hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update] at hrt_look hr_upd
      cases hf : Ω.findAbs? aid with
      | none => simp [hf] at hrt_look
      | some A₀ =>
        rw [hf] at hrt_look hr_upd; simp only at hrt_look; simp at hr_upd
        rcases hr_upd with ⟨_, rfl⟩
        have hA₀_mem : A₀ ∈ Ω.abs := List.mem_of_find?_eq_some hf
        have hv_r_mem : v_r ∈ A₀.vals := List.mem_of_getElem? hrt_look
        have hsub_r : ValAbsSubGuard allowBot R Ω.abs A₀ v_r := by
          rcases hV.absValOk A₀ hA₀_mem v_r hv_r_mem with
            ⟨ℓ, τ, m, rfl, hb, _, hty_i⟩ | ⟨ℓ, τ, m, rfl, hb, _, hty_i⟩ | hsub_r
          · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h_here | ⟨δ, vh', h_prep⟩
            · rw [h_here] at hvh_look; injection hvh_look with hEq
              rw [hnotBwdTop hinAbs ℓ τ (.inl hEq.symm) hty_i] at hb; cases hb
            · rw [h_prep, LLBCSharp.Val.lookup_prepend] at hvh_look
              cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_look
              rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
              · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh_look
                exact False.elim (hnotIgn τ hvh_look.symm)
              · rw [LLBCSharp.Val.lookup_prepend] at hvh_look; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hvh_look
          · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h_here | ⟨δ, _, h_prep⟩
            · rw [h_here] at hvh_look; injection hvh_look with hEq
              rw [hnotBwdTop hinAbs ℓ τ (.inr hEq.symm) hty_i] at hb; cases hb
            · rw [h_prep, LLBCSharp.Val.lookup_prepend] at hvh_look; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_look
          · exact hsub_r
        obtain ⟨hsub_u, hsub_up⟩ := valAbsSubGuard_lens v_r hsub_r hvh_look
        have hsub_r' := hsub_up u' v_r' hv_upd (hsub hinAbs A₀ hA₀_mem hsub_u) hdead
        exact hV.of_mapAbs_same_rank (fun B => if B.absId == aid then { B with vals := A₀.vals.set idx v_r' } else B)
          (fun B _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
          (fun B hB n => by
            by_cases hBid : B.absId == aid
            · have hBeq := eq_of_findAbs?_unique hf huniqAid hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte]
              refine or_congr ⟨fun ⟨ℓ, hc, hn⟩ => ⟨ℓ, ?_, hn⟩, fun ⟨ℓ, hc, hn⟩ => ⟨ℓ, ?_, hn⟩⟩ Iff.rfl
              · rwa [LLBCSharp.RegionAbs.containsLoanMut, list_any_set_eq hrt_look
                  (valUpdate_containsLoanMut_eq hv_upd hvh_look (hfwdPres hinAbs ℓ (by simp [hn])))] at hc
              · rw [LLBCSharp.RegionAbs.containsLoanMut, list_any_set_eq hrt_look
                  (valUpdate_containsLoanMut_eq hv_upd hvh_look (hfwdPres hinAbs ℓ (by simp [hn])))]; exact hc
            · simp [hBid])
          (fun B hB v hv => by
            by_cases hBid : B.absId == aid
            · have hBeq := eq_of_findAbs?_unique hf huniqAid hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hv
              rcases List.mem_or_eq_of_mem_set hv with hv0 | rfl
              · exact hV.absValOk B hB v hv0
              · exact .inr (.inr hsub_r')
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV.absValOk B hB v hv)
          (fun B hB p hp => by
            by_cases hBid : B.absId == aid <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;>
              exact hV.absProjOk B hB p hp)
          (fun B hB hs => by
            by_cases hBid : B.absId == aid
            · have hBeq := eq_of_findAbs?_unique hf huniqAid hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte]
              obtain ⟨hml0, hnn0, hpr0⟩ := hV.staticOk B hB hs
              refine ⟨fun ℓ hc => ?_, fun w hw_m => ?_, hpr0⟩
              · have hfwd_n : R.fwd ℓ = none :=
                  Classical.byContradiction fun hne => by
                    rw [LLBCSharp.RegionAbs.containsLoanMut, list_any_set_eq hrt_look
                      (valUpdate_containsLoanMut_eq hv_upd hvh_look (hfwdPres hinAbs ℓ hne))] at hc
                    exact hne (hml0 ℓ hc).2
                obtain ⟨w, hw_m, hwc⟩ := List.any_eq_true.mp hc
                rcases List.mem_or_eq_of_mem_set hw_m with hw0 | rfl
                · exact hml0 ℓ (List.any_eq_true.mpr ⟨w, hw0, hwc⟩)
                · exact ⟨bwd_none_of_valAbsSubGuard_containsLoanMut hsub_r' hwc, hfwd_n⟩
              · rcases List.mem_or_eq_of_mem_set hw_m with hw0 | rfl
                · exact hnn0 w hw0
                · exact valUpdate_valNoNestedLoanMut hv_upd hvh_look (hnoNestedPres hinAbs) (hnn0 v_r hv_r_mem)
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV.staticOk B hB hs)
          hpin_upd

theorem ValidBipolarRank.sym_eq_none_of_lookup_nonMutInt {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω : SState} {h : SHole} {σ : SSymId} {τ : STy}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hlook : Ω.lookup h = some (.symB σ τ)) (hnon : IsMutIntRefTy τ = Bool.false) :
    R.sym σ = none := by
  have hnc : ∀ m, ¬ CarrierAt allowBot R m (.symB σ τ) := by
    rintro _ ⟨⟨_, hk, _⟩, _⟩; simp [valCarrierRk, peelLoanShr, hnon] at hk
  have hnd : ∀ n, ¬ DeadLt allowBot R (.symB σ τ) n := by rintro _ ⟨_, hm, _⟩; simp [valDeadRk] at hm
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
  cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot; have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some (.symB σ τ) := hroot.symm
    cases hr_eq : h.root with
    | id id₀ =>
      rw [hr_eq] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      rcases hV.envOk id₀ v_r hrt with ⟨x, hx, rfl⟩ | ⟨_, hcar_r⟩ | hg_r
      · obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
        obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh; simp [valDeadRk] at hm
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      · rcases carrierAt_lens v_r hcar_r hvh with ⟨_, m, _, hc, _⟩ | ⟨_, hgu, _⟩ | ⟨_, n, hd, _⟩
        · exact False.elim (hnc m hc)
        · exact hgu
        · exact False.elim (hnd n hd)
      · rcases valBipolar_lens v_r hg_r hvh with ⟨hgu, _⟩ | ⟨_, m, hc, _⟩ | ⟨_, n, hd, _⟩
        · exact hgu
        · exact False.elim (hnc m hc)
        · exact False.elim (hnd n hd)
    | abs aid _ =>
      rw [hr_eq] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      cases hf : Ω.findAbs? aid <;> simp [hf] at hrt
      rcases hV.absValOk _ (List.mem_of_find?_eq_some hf) v_r (List.mem_of_getElem? hrt) with
        ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | hsub_r
      · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, vh', h1⟩
        · rw [h0] at hvh; cases hvh
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
          rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
          · cases hvh
          · rw [LLBCSharp.Val.lookup_prepend] at hvh; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hvh
      · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; cases hvh
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      · exact (valAbsSubGuard_lens v_r hsub_r hvh).1

theorem valBipolarGuard_mkSym {allowBot : Bool} {R : RankCtx} {σ : SSymId} {τ : STy}
    (hs : R.sym σ = none) : ValBipolarGuard allowBot R (LLBCSharp.Val.mkSym σ τ) := by
  by_cases hb : τ.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, ValBipolarGuard, hs]

theorem valAbsSubGuard_mkSym {allowBot : Bool} {R : RankCtx} {As : List SAbs} {A : SAbs}
    {σ : SSymId} {τ : STy} (hs : R.sym σ = none) :
    ValAbsSubGuard allowBot R As A (LLBCSharp.Val.mkSym σ τ) := by
  by_cases hb : τ.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, ValAbsSubGuard, hs]

theorem ValidBipolarRank.of_flatMapProjs_unranked {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω : SState} (σ : SSymId) (g : SProj → List SProj)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω) (hσ : R.sym σ = none)
    (hg_other : ∀ p, (∀ τ Rr, p ≠ .projLoans σ τ Rr) → g p = [p])
    (hg_match : ∀ τ Rr q, q ∈ g (.projLoans σ τ Rr) →
      ∃ σ' τ' Rr', q = .projLoans σ' τ' Rr' ∧ R.sym σ' = none) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R
      { Ω with abs := Ω.abs.map (fun B => { B with projs := B.projs.flatMap g }) } := by
  have hmem_non : ∀ {B : SAbs} {q : SProj}, (∀ τ Rr, q ≠ .projLoans σ τ Rr) →
      (∀ σ' τ' Rr', q = .projLoans σ' τ' Rr' → R.sym σ' ≠ none) →
      (q ∈ B.projs.flatMap g ↔ q ∈ B.projs) := by
    intro B q hne hpl; constructor
    · intro hq; obtain ⟨p0, hp0, hpm⟩ := List.mem_flatMap.mp hq
      by_cases hm : ∃ τ Rr, p0 = .projLoans σ τ Rr
      · obtain ⟨τ, Rr, rfl⟩ := hm
        obtain ⟨σ', τ', Rr', rfl, hs'⟩ := hg_match τ Rr q hpm
        exact False.elim (hpl σ' τ' Rr' rfl hs')
      · rw [hg_other p0 (fun τ Rr h => hm ⟨τ, Rr, h⟩)] at hpm
        exact (List.mem_singleton.mp hpm) ▸ hp0
    · intro hq; exact List.mem_flatMap.mpr ⟨q, hq, by rw [hg_other q hne]; simp⟩
  refine hV.of_mapAbs_same_rank (fun B => { B with projs := B.projs.flatMap g })
    (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun B _ n => or_congr Iff.rfl (or_congr
      ⟨fun ⟨s, τ', Rr, hp, hr⟩ => ⟨s, τ', Rr, (hmem_non
          (fun _ _ h => by injection h with h1; rw [h1, hσ] at hr; cases hr)
          (fun _ _ _ h => by injection h with h1; simp [← h1, hr])).mp hp, hr⟩,
       fun ⟨s, τ', Rr, hp, hr⟩ => ⟨s, τ', Rr, (hmem_non
          (fun _ _ h => by injection h with h1; rw [h1, hσ] at hr; cases hr)
          (fun _ _ _ h => by injection h with h1; simp [← h1, hr])).mpr hp, hr⟩⟩
      ⟨fun ⟨ℓ, τ', Rr, hp, hr⟩ => ⟨ℓ, τ', Rr, (hmem_non (by rintro _ _ ⟨⟩) (by rintro _ _ _ ⟨⟩)).mp hp, hr⟩,
       fun ⟨ℓ, τ', Rr, hp, hr⟩ => ⟨ℓ, τ', Rr, (hmem_non (by rintro _ _ ⟨⟩) (by rintro _ _ _ ⟨⟩)).mpr hp, hr⟩⟩))
    (fun B hB v hv => hV.absValOk B hB v hv)
    (fun B hB p hp => by
      obtain ⟨p0, hp0, hpm⟩ := List.mem_flatMap.mp hp
      by_cases hm : ∃ τ Rr, p0 = .projLoans σ τ Rr
      · obtain ⟨τ, Rr, rfl⟩ := hm; obtain ⟨_, _, _, rfl, _⟩ := hg_match τ Rr p hpm; trivial
      · rw [hg_other p0 (fun τ Rr h => hm ⟨τ, Rr, h⟩)] at hpm
        exact hV.absProjOk B hB p ((List.mem_singleton.mp hpm) ▸ hp0))
    (fun B hB hs => by
      obtain ⟨hml, hnn, hpr⟩ := hV.staticOk B hB hs
      exact ⟨hml, hnn, by simp [hpr]⟩)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
      refine ⟨fun hc => hpin.1 (by
          rcases hc with h | ⟨B', hB', hb⟩
          · exact .inl h
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'; exact .inr ⟨B, hB, hb⟩),
        fun hc => hpin.2.1 (by
          rcases hc with h | ⟨B', hB', hb⟩
          · exact .inl h
          · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'; exact .inr ⟨B, hB, hb⟩),
        by
          rcases hpin.2.2 with h | ⟨B, hB, hb⟩
          · exact .inl h
          · exact .inr ⟨_, List.mem_map_of_mem hB, hb⟩⟩)

theorem ValidBipolarRank.of_expandSymSum {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R₀ : RankCtx} {Ω Ω' : SState}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan cap R₀ Ω) (hstep : ExpandSymSumStep Ω Ω') :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan cap R' Ω' := by
  obtain ⟨R, hV, _, hfreshS⟩ := hV₀.trim
  rcases hstep with ⟨h, σ, σ₀, τ₀, τ₁, Ω_mid, hlook, hfresh₀, hupd₀, huniq, _, rfl⟩
  have hσ_none : R.sym σ = none := hV.sym_eq_none_of_lookup_nonMutInt hlook rfl
  have hσ₀_none : R.sym σ₀ = none := hfreshS σ₀ hfresh₀
  have hmk_nl : ∀ ℓ, (LLBCSharp.Val.mkSym σ₀ τ₀).containsLoanMut ℓ = Bool.false ∧
      (LLBCSharp.Val.mkSym σ₀ τ₀).containsLoanShr ℓ = Bool.false := by
    intro ℓ; by_cases hb : τ₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsLoanShr]
  have hV_mid := hV.of_hole_update_same_rank hlook hupd₀ huniq
    (.inr fun _ => by simp [LLBCSharp.Val.ty]; exact .refl _)
    (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, IsMutIntRefTy] at hk)
    (fun _ => valBipolarGuard_mkSym hσ₀_none)
    (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
    (fun _ _ _ _ => valAbsSubGuard_mkSym hσ₀_none)
    (fun _ h => nomatch h) (fun _ _ _ h => by rcases h with h | h <;> cases h)
    (fun _ ℓ _ => by simp [LLBCSharp.Val.containsLoanMut, (hmk_nl ℓ).1])
    (fun _ => by by_cases hb : τ₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valHasBorrowRes])
    (fun ℓ_ext _ => ⟨(hmk_nl ℓ_ext).1, (hmk_nl ℓ_ext).2, fun h => nomatch h⟩)
  refine ⟨R, hV_mid.of_flatMapProjs_unranked σ (LLBCSharp.AbsProj.expandSymSumLeft σ σ₀ τ₀) hσ_none
    (fun p hp => ?_) (fun τ Rr q hq => ?_)⟩
  · cases p with
    | projLoans s t Rr =>
      have hne : (s == σ) = Bool.false := beq_false_of_ne (fun h => hp t Rr (h ▸ rfl))
      cases t <;> simp [LLBCSharp.AbsProj.expandSymSumLeft, hne]
    | _ => rfl
  · cases τ with
    | sum _ _ =>
      simp only [LLBCSharp.AbsProj.expandSymSumLeft, beq_self_eq_true, ↓reduceIte] at hq
      split at hq <;> simp at hq; subst hq; exact ⟨σ₀, _, Rr, rfl, hσ₀_none⟩
    | _ =>
      simp only [LLBCSharp.AbsProj.expandSymSumLeft, List.mem_singleton] at hq
      subst hq; exact ⟨σ, _, Rr, rfl, hσ_none⟩

/-! #### Stage B2-2: `ValidBipolarRank.of_reorg` Helpers -/

theorem containsBorrowMut_of_lookup {ℓ : SLoan} {Ω : SState} {h : SHole} {u : SVal}
    (hlook : Ω.lookup h = some u) (hc : u.containsBorrowMut ℓ = Bool.true) : Ω.containsBorrowMut ℓ := by
  induction h generalizing u with
  | id id' => exact .inl ⟨id', u, hlook, hc⟩
  | abs absId _ =>
    simp only [LLBCSharp.State.lookup] at hlook
    cases hf : Ω.findAbs? absId <;> simp [hf] at hlook
    exact .inr ⟨_, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hc⟩⟩
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; injection hlook with hEq; subst hEq
      exact ih hmatch (by simp [LLBCSharp.Val.containsBorrowMut, hc])

theorem ValidBipolarRank.dropExt {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω) :
    ValidBipolarRank allowBot deadVar ex none cap R Ω :=
  ValidBipolarRank.mk hV.wf hV.wfCap hV.deadOk hV.exDisj hV.exMode (fun h => nomatch h)
    hV.envOk hV.absValOk hV.absProjOk hV.staticOk (fun _ h => nomatch h)

theorem ValidBipolarRank.restoreExt {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var}
    {extLoan : Option SLoan} {cap : Nat} {R : RankCtx} {Ω : SState}
    (hV : ValidBipolarRank allowBot deadVar ex none cap R Ω)
    (hmode : extLoan.isSome = Bool.true → allowBot = Bool.false)
    (hext : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext Ω ∧ (R.fwd ℓ_ext).isSome = Bool.true) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R Ω :=
  ValidBipolarRank.mk hV.wf hV.wfCap hV.deadOk hV.exDisj hV.exMode hmode
    hV.envOk hV.absValOk hV.absProjOk hV.staticOk hext

theorem valHasBorrowRes_of_canEndMutBor {v : SVal}
    (hv : v.canEndMutBor = Bool.true) : valHasBorrowRes v = Bool.false := by
  induction v with
  | borrowRes _ _ | loanShr _ _ => simp [LLBCSharp.Val.canEndMutBor] at hv
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih =>
    exact ih (by simpa [LLBCSharp.Val.canEndMutBor] using hv)
  | pair _ _ iha ihb =>
    simp only [LLBCSharp.Val.canEndMutBor, Bool.and_eq_true] at hv
    simp [valHasBorrowRes, iha hv.1, ihb hv.2]
  | _ => rfl

theorem containsLoanMut_false_of_isPlainVal {v : SVal} (ℓ : SLoan)
    (hv : v.isPlainVal = Bool.true) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.containsLoanMut]

theorem isPlainVal_of_hasPlainTy {v : SVal} {τ : STy}
    (h : v.hasPlainTy τ = Bool.true) : v.isPlainVal = Bool.true :=
  LLBCSharp.Val.isPlainVal_of_hasPlainTy h

theorem hasNoLoansOrBorrows_of_isPlainVal {v : SVal}
    (h : v.isPlainVal = Bool.true) : v.hasNoLoansOrBorrows = Bool.true := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.hasNoLoansOrBorrows]

theorem isMutIntRefTy_of_carrierAt {allowBot : Bool} {R : RankCtx} {m : Nat} {v : SVal}
    (hc : CarrierAt allowBot R m v) : IsMutIntRefTy v.ty = Bool.true := by
  induction v with
  | loanShr _ _ ih => exact ih hc
  | loanMut _ τ | symB _ τ =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := hc
    dsimp only [valCarrierRk, peelLoanShr] at hk
    by_cases hi : IsMutIntRefTy τ <;> simp [hi] at hk; exact hi
  | borrowMut _ u =>
    obtain ⟨⟨k, hk, _⟩, _⟩ := hc
    dsimp only [valCarrierRk, peelLoanShr] at hk
    by_cases hi : (u.ty == .int) <;> simp [hi] at hk
    have hu : u.ty = .int := beq_iff_eq.mp hi; simp [LLBCSharp.Val.ty, hu, IsMutIntRefTy]
  | _ => obtain ⟨⟨k, hk, _⟩, _⟩ := hc; simp [valCarrierRk, peelLoanShr] at hk

theorem hole_eq_of_valHole_here :
    ∀ {h : SHole}, LLBCSharp.holeToValHole h = .here → h = LLBCSharp.Hole.ofRoot h.root
  | .id _, _ | .abs _ _, _ => rfl
  | .step _ _, hh => by simp [LLBCSharp.holeToValHole] at hh

theorem ValidBipolarRank.of_removeAbs_inactive {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω : SState} {A₀ : SAbs}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hA : Ω.findAbs? A₀.absId = some A₀) (huniq : Ω.UniqueAbsAt A₀.absId)
    (hwaits : A₀.waitsOn = []) (hnoIn : ∀ n, ¬ absInRk R A₀ n)
    (hnoExt : ∀ ℓ_ext, extLoan = some ℓ_ext → A₀.containsBorrowMut ℓ_ext = Bool.false) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R (Ω.removeAbs A₀.absId) := by
  have hnoAnc : ∀ n, ¬ AbsAnchorLt R n A₀ := fun _ ⟨m, hm, _⟩ => hnoIn m hm
  refine {
    wf := hV.wf, wfCap := hV.wfCap, deadOk := hV.deadOk, exDisj := hV.exDisj,
    exMode := hV.exMode, extMode := hV.extMode, envOk := hV.envOk
    absValOk := fun B hB v hv => by
      have hB₀ : B ∈ Ω.abs := by simp [LLBCSharp.State.removeAbs] at hB; exact hB.1
      rcases hV.absValOk B hB₀ v hv with h1 | h2 | hsub
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
          (fun _ _ n hn => ⟨n, hn, id, fun ⟨fl, hf⟩ =>
            ⟨fl, (AbsBlocked.of_removeAbs hA huniq hwaits hnoAnc hB₀ hf).2⟩⟩) v))
    absProjOk := fun B hB p hp => by
      have hB₀ : B ∈ Ω.abs := by simp [LLBCSharp.State.removeAbs] at hB; exact hB.1
      have hp0 := hV.absProjOk B hB₀ p hp
      cases p with
      | projBorrows _ _ _ =>
        exact fun n hn => let ⟨fl, hf⟩ := hp0 n hn; ⟨fl, (AbsBlocked.of_removeAbs hA huniq hwaits hnoAnc hB₀ hf).2⟩
      | pendingProjBorrows _ _ _ =>
        exact ⟨hp0.1, fun m hm => let ⟨h1, h2, fl, hf⟩ := hp0.2 m hm
          ⟨h1, h2, fl, (AbsBlocked.of_removeAbs hA huniq hwaits hnoAnc hB₀ hf).2⟩⟩
      | _ => trivial
    staticOk := fun B hB => hV.staticOk B (by simp [LLBCSharp.State.removeAbs] at hB; exact hB.1)
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      refine ⟨⟨fun hc => hpin.1 (hc.imp_right fun ⟨B, hB, hm⟩ =>
          ⟨B, by simp [LLBCSharp.State.removeAbs] at hB; exact hB.1, hm⟩),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨B, hB, hm⟩ =>
          ⟨B, by simp [LLBCSharp.State.removeAbs] at hB; exact hB.1, hm⟩), ?_⟩, hfs⟩
      rcases hpin.2.2 with henv | ⟨B, hB, hbm⟩
      · exact .inl henv
      · have hne : B.absId ≠ A₀.absId := fun heq => by
          rw [eq_of_findAbs?_unique hA huniq hB heq, hnoExt ℓ_ext hext] at hbm; cases hbm
        exact .inr ⟨B, by simp [LLBCSharp.State.removeAbs, hB, hne], hbm⟩ }

theorem ValidBipolarRank.of_endMutBorrow {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω Ω₁ Ω' : SState} {h_loan h_borrow : SHole} {ℓ : SLoan} {τ : STy} {v : SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hty : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω v) τ) :
    ValidBipolarRank allowBot deadVar ex extLoan cap R Ω' ∨ (∃ y, ex = some y ∧ DeadVar y Ω') := by
  have hdisj : h_loan.Disjoint h_borrow := LLBCSharp.disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
  have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [LLBCSharp.State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₁, hloan]
  have habs₁ : Ω₁.abs = Ω.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := by
    unfold LLBCSharp.Hole.UniqueAbsIn at huniq ⊢
    cases hid : h_loan.absId? with
    | none => trivial
    | some a => rw [hid] at huniq; simpa [LLBCSharp.State.UniqueAbsAt, habs₁] using huniq
  have hty_v : LLBCSharp.EqUpToRegions v.ty τ := LLBCSharp.eqUpToRegions_eraseRegions_left_iff.mp hty
  have hroot_b := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h_borrow; rw [hbor] at hroot_b
  cases hrt_b : Ω.lookup (LLBCSharp.Hole.ofRoot h_borrow.root) with
  | none => simp [hrt_b] at hroot_b
  | some v_rb =>
    rw [hrt_b, Option.bind_some] at hroot_b
    have hvh_b : v_rb.lookup (LLBCSharp.holeToValHole h_borrow) = some (.borrowMut ℓ v) := hroot_b.symm
    cases hrb_eq : h_borrow.root with
    | abs aid idx =>
      have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
        intro h0 h; induction h0 with
        | id _ => simp [LLBCSharp.Hole.root] at h
        | abs _ _ => rfl
        | step _ _ ih => exact ih h
      rw [hin hrb_eq] at hnotInAbs; cases hnotInAbs
    | id id₀ =>
      rw [hrb_eq] at hrt_b; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt_b
      by_cases hex_eq : ∃ y, ex = some y ∧ h_borrow = .id (.var y)
      · obtain ⟨y, hy, rfl⟩ := hex_eq
        have hget₁ : Ω₁.lookup (.id (.var y)) = some (.bot (.refMut 0 v.ty)) :=
          LLBCSharp.State.lookup_of_update hupd₁
        have hget' : Ω' (.var y) = some (.bot (.refMut 0 v.ty)) := by
          change Ω'.lookup (.id (.var y)) = _
          rw [LLBCSharp.State.lookup_of_update_disjoint hdisj hupd₂, hget₁]
        have hprojs_eq : ∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs, B'.projs = B.projs := by
          obtain ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, hru⟩ := LLBCSharp.IrisWP.State.update_eq_root_cases hupd₂
          · exact fun B' hB' => ⟨B', habs₁ ▸ hB', rfl⟩
          · cases hr : h_loan.root <;> rw [hr] at hru <;>
              simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.update] at hru
            · injection hru with hE; subst hE; exact fun B' hB' => ⟨B', habs₁ ▸ hB', rfl⟩
            · rename_i aid' _; cases hf : Ω₁.findAbs? aid' <;> simp [hf] at hru
              rcases hru with ⟨_, rfl⟩
              intro B' hB'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
              exact ⟨B, habs₁ ▸ hB, by split <;> rfl⟩
        have hstat_eq : ∀ B' ∈ Ω'.abs, B'.isStatic = Bool.true →
            (∀ w ∈ B'.vals, valNoNestedLoanMut w = Bool.true) ∧ B'.projs = [] := by
          have hroot_l := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω₁ h_loan; rw [hloan₁] at hroot_l
          cases hrt_l : Ω₁.lookup (LLBCSharp.Hole.ofRoot h_loan.root) with
          | none => simp [hrt_l] at hroot_l
          | some v_rl =>
            rw [hrt_l, Option.bind_some] at hroot_l
            obtain ⟨v_rl', hv_up, hr_up⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt_l).mp hupd₂
            cases hr : h_loan.root <;> rw [hr] at hrt_l hr_up <;>
              simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update] at hrt_l hr_up
            · injection hr_up with hE; subst hE
              exact fun B' hB' hs => ⟨(hV.staticOk B' (habs₁ ▸ hB') hs).2.1, (hV.staticOk B' (habs₁ ▸ hB') hs).2.2⟩
            · rename_i aid' idx'
              have hin_aid : ∀ {h0 : SHole}, h0.root = .abs aid' idx' → h0.insideAbs = Bool.true ∧ h0.absId? = some aid' := by
                intro h0 h; induction h0 with
                | id _ => simp [LLBCSharp.Hole.root] at h
                | abs _ _ => simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.abs.injEq] at h; exact ⟨rfl, h.1 ▸ rfl⟩
                | step _ _ ih => exact ⟨by simp [LLBCSharp.Hole.insideAbs, (ih h).1], by simpa [LLBCSharp.Hole.absId?] using (ih h).2⟩
              have huniqAid : Ω₁.UniqueAbsAt aid' := by simpa [LLBCSharp.Hole.UniqueAbsIn, (hin_aid hr).2] using huniq₁
              have hnn_v : valNoNestedLoanMut v = Bool.true :=
                valNoNestedLoanMut_of_isPlainVal (isPlainVal_of_hasPlainTy (hplain_abs (hin_aid hr).1))
              cases hf : Ω₁.findAbs? aid' <;> simp [hf] at hrt_l hr_up
              rcases hr_up with ⟨_, rfl⟩
              intro B' hB' hs
              obtain ⟨B, hB, hEqB⟩ := List.mem_map.mp hB'
              by_cases hBid : B.absId == aid'
              · have hBeq := eq_of_findAbs?_unique hf huniqAid hB (beq_iff_eq.mp hBid); subst hBeq
                simp only [hBid, ↓reduceIte] at hEqB; subst hEqB
                obtain ⟨_, hnn0, hpr0⟩ := hV.staticOk B (habs₁ ▸ hB) hs
                refine ⟨fun w hw => ?_, hpr0⟩
                rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                · exact hnn0 w hw0
                · exact valUpdate_valNoNestedLoanMut hv_up hroot_l.symm (fun _ => hnn_v)
                    (hnn0 v_rl (List.mem_of_getElem? hrt_l))
              · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEqB; subst hEqB
                exact ⟨(hV.staticOk B (habs₁ ▸ hB) hs).2.1, (hV.staticOk B (habs₁ ▸ hB) hs).2.2⟩
        refine .inr ⟨y, hy, deadVar_of_bot hget' (fun A' hA' ℓ' τ' Rr hp => ?_) hstat_eq⟩
        obtain ⟨B, hB, hpeq⟩ := hprojs_eq A' hA'
        exact (hV.absProjOk B hB (.pendingProjBorrows ℓ' τ' Rr) (hpeq ▸ hp)).1
      · rcases hV.envOk id₀ v_rb hrt_b with ⟨x, hx, rfl⟩ | ⟨⟨y, hy, rfl⟩, hcar_rb⟩ | hgb_rb
        · obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt_b] at hvd; injection hvd with hEq; subst hEq
          obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
          rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_borrow) with h0 | ⟨δ, _, h1⟩
          · rw [h0] at hvh_b; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh_b; subst hvh_b; simp [valDeadRk] at hm
          · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh_b; cases v_rb <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_b
        · rcases carrierAt_lens v_rb hcar_rb hvh_b with ⟨hh, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
          · have hhere := hh (by rw [holeToValHole_insideBorrowedValue]; exact hnotInBor)
            have hb_eq : h_borrow = .id (.var y) := by
              simpa [hrb_eq, LLBCSharp.Hole.ofRoot] using hole_eq_of_valHole_here hhere
            exact False.elim (hex_eq ⟨y, hy, hb_eq⟩)
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
        · have hgb_bor : ValBipolarGuard allowBot R (.borrowMut ℓ v) := by
            rcases valBipolar_lens v_rb hgb_rb hvh_b with ⟨hgu, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
            · exact hgu
            · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
            · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          have hpin' : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext Ω' ∧ (R.fwd ℓ_ext).isSome = Bool.true := by
            intro ℓ_ext hext; obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
            have hv_look : Ω.lookup (.step h_borrow .borrowMut) = some v := by simp [LLBCSharp.State.lookup, hbor]
            have hv_nlm : v.containsLoanMut ℓ_ext = Bool.false :=
              Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hv_look hc)
            have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
              Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hv_look hc)
            have hnlm₁ : ¬ Ω₁.containsLoanMut ℓ_ext := fun hc =>
              (containsLoanMut_of_update_imp hupd₁ hc).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut])
            have hnls₁ : ¬ Ω₁.containsLoanShr ℓ_ext := fun hc =>
              (containsLoanShr_of_update_imp hupd₁ hc).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr])
            have hnlm' : ¬ Ω'.containsLoanMut ℓ_ext := fun hc =>
              (containsLoanMut_of_update_imp hupd₂ hc).elim hnlm₁ (by simp [hv_nlm])
            have hnls' : ¬ Ω'.containsLoanShr ℓ_ext := fun hc =>
              (containsLoanShr_of_update_imp hupd₂ hc).elim hnls₁ (by simp [hv_nls])
            refine ⟨⟨hnlm', hnls', ?_⟩, hfs⟩
            by_cases hvbm : v.containsBorrowMut ℓ_ext = Bool.true
            · exact containsBorrowMut_of_lookup (LLBCSharp.State.lookup_of_update hupd₂) hvbm
            · have hne : ℓ ≠ ℓ_ext := hpin.ne_of_lookup_loanMut hloan
              have hpin₁ := hpin.of_update hbor hupd₁ (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
                rfl rfl (fun hc => by simp [LLBCSharp.Val.containsBorrowMut, hne.symm, hvbm] at hc)
              exact (hpin₁.of_update hloan₁ hupd₂ huniq₁ hv_nlm hv_nls (fun h => nomatch h)).2.2
          have hV₁ : ValidBipolarRank allowBot deadVar ex none cap R Ω₁ :=
            hV.dropExt.of_hole_update_same_rank hbor hupd₁
              (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (.inl hnotInBor)
              (fun h_or _ _ => by
                rcases h_or with h | h
                · rw [hnotInBor] at h; cases h
                · exact False.elim (hex_eq h))
              (fun _ => trivial) (fun _ h => nomatch h) (fun _ _ _ _ => trivial)
              (fun _ h => nomatch h) (fun h => by rw [hnotInAbs] at h; cases h)
              (fun h => by rw [hnotInAbs] at h; cases h) (fun _ => rfl) (fun _ h => nomatch h)
          have hv_noRes : valHasBorrowRes v = Bool.false := valHasBorrowRes_of_canEndMutBor hvalid
          dsimp only [ValBipolarGuard] at hgb_bor
          cases hb_ℓ : R.bwd ℓ with
          | some m =>
            rw [hb_ℓ] at hgb_bor; obtain ⟨hf_ℓ, hcr_v, hin_v⟩ := hgb_bor
            have hcv : CarrierAt allowBot R m v := ⟨hcr_v, hin_v⟩
            have hnotAbsL : h_loan.insideAbs = Bool.false := by
              cases hia : h_loan.insideAbs; · rfl
              have hpl := isPlainVal_of_hasPlainTy (hplain_abs hia)
              obtain ⟨k, hk, _⟩ := hcr_v; rw [valCarrierRk_eq_none_of_isPlainVal hpl] at hk; cases hk
            refine .inl ((hV₁.of_hole_update_same_rank hloan₁ hupd₂ huniq₁ (.inr fun _ => hty_v)
              (fun _ m' ⟨⟨k', hk', hlt'⟩, _⟩ => by
                dsimp only [valCarrierRk, peelLoanShr] at hk'
                have hty_m := isMutIntRefTy_of_eqUpToRegions hty_v
                rw [isMutIntRefTy_of_carrierAt hcv] at hty_m
                simp only [hty_m.symm, ↓reduceIte, hb_ℓ, Option.some.injEq] at hk'; subst hk'
                exact ⟨⟨hcr_v.choose, hcr_v.choose_spec.1, Nat.lt_trans hlt' hcr_v.choose_spec.2⟩, hin_v⟩)
              (fun hg => by simp [ValBipolarGuard, hb_ℓ] at hg)
              (fun _ ⟨_, hm', _⟩ => by simp [valDeadRk, hf_ℓ] at hm')
              (fun h => by rw [hnotAbsL] at h; cases h)
              (fun _ h => nomatch h) (fun h => by rw [hnotAbsL] at h; cases h)
              (fun h => by rw [hnotAbsL] at h; cases h) (fun _ => hv_noRes)
              (fun _ h => nomatch h)
              (fun h _ => by rw [hnotAbsL] at h; cases h)).restoreExt hV.extMode hpin')
          | none =>
            rw [hb_ℓ] at hgb_bor
            cases hf_ℓ : R.fwd ℓ with
            | some n =>
              obtain ⟨hab, τ_b, rfl⟩ := deadLt_bot_of_canEndMutBor (hgb_bor.1 n hf_ℓ) hvalid
              subst hab
              have hnotAbsL : h_loan.insideAbs = Bool.false := by
                cases hia : h_loan.insideAbs; · rfl
                have hpl := hplain_abs hia; cases τ <;> simp [LLBCSharp.Val.hasPlainTy] at hpl
              refine .inl ((hV₁.of_hole_update_same_rank hloan₁ hupd₂ huniq₁ (.inr fun _ => hty_v)
                (fun _ _ ⟨⟨_, hk', _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hb_ℓ] at hk')
                (fun _ => trivial)
                (fun n' ⟨m', hm', hlt'⟩ => by
                  simp only [valDeadRk, hf_ℓ, Option.some.injEq] at hm'; subst hm'
                  exact ⟨0, rfl, Nat.lt_trans (hV.wf.2.2.1 ℓ n hf_ℓ).1 hlt'⟩)
                (fun h => by rw [hnotAbsL] at h; cases h)
                (fun _ h => nomatch h) (fun h => by rw [hnotAbsL] at h; cases h)
                (fun h => by rw [hnotAbsL] at h; cases h) (fun _ => rfl)
                (fun _ h => nomatch h)).restoreExt hV.extMode hpin')
            | none =>
              have hgv := hgb_bor.2 hf_ℓ
              refine .inl ((hV₁.of_hole_update_same_rank hloan₁ hupd₂ huniq₁ (.inr fun _ => hty_v)
                (fun _ _ ⟨⟨_, hk', _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hb_ℓ] at hk')
                (fun _ => hgv)
                (fun _ ⟨_, hm', _⟩ => by simp [valDeadRk, hf_ℓ] at hm')
                (fun hin _ _ _ => valAbsSubGuard_of_hasNoLoansOrBorrows
                  (hasNoLoansOrBorrows_of_isPlainVal (isPlainVal_of_hasPlainTy (hplain_abs hin))))
                (fun _ h => nomatch h)
                (fun _ ℓ' _ h _ => by
                  rcases h with h | h
                  · cases h
                  · injection h with h1; exact h1 ▸ hb_ℓ)
                (fun hin ℓ' hne => by
                  have hne_ℓ : (ℓ' == ℓ) = Bool.false := beq_false_of_ne fun h => hne (h ▸ hf_ℓ)
                  have hnl := containsLoanMut_false_of_isPlainVal ℓ' (isPlainVal_of_hasPlainTy (hplain_abs hin))
                  simp [LLBCSharp.Val.containsLoanMut, hne_ℓ, hnl])
                (fun _ => hv_noRes)
                (fun _ h => nomatch h)
                (fun hin _ => valNoNestedLoanMut_of_isPlainVal (isPlainVal_of_hasPlainTy (hplain_abs hin)))).restoreExt hV.extMode hpin')

theorem state_update_overwrite_notAbs {Ω Ω₁ : SState} {h : SHole} {w₁ : SVal} (w₂ : SVal)
    (hna : h.insideAbs = Bool.false) (h₁ : Ω.update h w₁ = some Ω₁) :
    Ω₁.update h w₂ = Ω.update h w₂ := by
  induction h generalizing w₁ w₂ Ω₁ with
  | id i =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at h₁; subst h₁
    simp [LLBCSharp.State.update, LLBCSharp.State.set_set_self]
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hna
  | step h' δ ih =>
    simp only [LLBCSharp.Hole.insideAbs] at hna
    cases δ <;> simp only [LLBCSharp.State.update] at h₁ ⊢ <;> split at h₁ <;> try contradiction
    all_goals
      rename_i hmatch
      rw [LLBCSharp.State.lookup_of_update h₁]; dsimp only
      exact ih _ hna h₁

theorem state_update_exists_notAbs {Ω : SState} {h : SHole} {u : SVal} (w : SVal)
    (hna : h.insideAbs = Bool.false) (hlk : Ω.lookup h = some u) :
    ∃ Ω', Ω.update h w = some Ω' := by
  induction h generalizing u w with
  | id i => exact ⟨_, rfl⟩
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hna
  | step h' δ ih =>
    simp only [LLBCSharp.Hole.insideAbs] at hna
    cases δ <;> simp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hlk ⊢ <;>
      split at hlk <;> try contradiction
    all_goals rename_i hmatch; exact ih _ hna hmatch

theorem containsLoan_of_update_imp {ℓ : SLoan} {Ω Ω' : SState} {h : SHole} {w : SVal}
    (hupd : Ω.update h w = some Ω') (hc : Ω'.containsLoan ℓ) :
    Ω.containsLoan ℓ ∨ w.containsLoan ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id id₀ =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd
    rcases hc with ⟨id', v', hget, hv⟩ | habs
    · simp only [LLBCSharp.State.set_apply] at hget
      by_cases heq : id' == id₀
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hget; exact .inr (hget ▸ hv)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget; exact .inl (.inl ⟨id', v', hget, hv⟩)
    · exact .inl (.inr habs)
  | abs absId _ =>
    simp only [LLBCSharp.State.update] at hupd
    cases hf : Ω.findAbs? absId <;> simp [hf] at hupd
    rcases hupd with ⟨_, rfl⟩
    rcases hc with henv | ⟨B', hB', hBm⟩
    · exact .inl (.inl henv)
    · obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
      by_cases hId : B.absId == absId
      · simp only [hId, ↓reduceIte] at hEq; subst hEq
        rcases Bool.or_eq_true _ _ |>.mp hBm with hvals | hprojs
        · obtain ⟨v', hv'_mem, hv'⟩ := List.any_eq_true.mp hvals
          exact (List.mem_or_eq_of_mem_set hv'_mem).elim
            (fun hv0 => .inl (.inr ⟨_, List.mem_of_find?_eq_some hf,
              Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v', hv0, hv'⟩))⟩))
            (fun hEq' => .inr (hEq' ▸ hv'))
        · exact .inl (.inr ⟨B, hB, Bool.or_eq_true _ _ |>.mpr (.inr hprojs)⟩)
      · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hEq; exact .inl (.inr ⟨B, hB, hEq ▸ hBm⟩)
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      rcases ih hupd hc with hΩ | hw'
      · exact .inl hΩ
      · simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true] at hw'
        first
        | exact .inr hw'
        | exact hw'.elim .inr (fun h1 => .inl (LLBCSharp.State.containsLoan_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoan, h1])))
        | exact hw'.elim (fun h0 => .inl (LLBCSharp.State.containsLoan_of_lookup hmatch (by simp [LLBCSharp.Val.containsLoan, h0]))) .inr

theorem valHasBorrowRes_of_lookup {v : SVal} {vh : LLBCSharp.ValHole} {ℓ : SLoan} {τ : STy}
    (hlk : v.lookup vh = some (.borrowRes ℓ τ)) : valHasBorrowRes v = Bool.true := by
  induction v generalizing vh with
  | borrowRes _ _ => rfl
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      · simp [valHasBorrowRes, iha hlk]
      · simp [valHasBorrowRes, ihb hlk]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      exact ih hlk
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk

def valUsesRankedLoan (ℓ : SLoan) : SVal → Bool
  | .loanMut ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' w => (ℓ == ℓ') || valUsesRankedLoan ℓ w
  | .loanShr _ w | .left w _ | .right w _ => valUsesRankedLoan ℓ w
  | .pair a b => valUsesRankedLoan ℓ a || valUsesRankedLoan ℓ b
  | _ => Bool.false

theorem containsLoan_of_valUsesRankedLoan {ℓ : SLoan} {v : SVal}
    (h : valUsesRankedLoan ℓ v = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut _ _ | borrowRes _ _ => simpa [valUsesRankedLoan, LLBCSharp.Val.containsLoan] using h
  | borrowMut ℓ' w ih =>
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · simp only [beq_iff_eq] at h1; simp [LLBCSharp.Val.containsLoan, h1]
    · simp [LLBCSharp.Val.containsLoan, ih h2]
  | loanShr _ _ ih => simp [LLBCSharp.Val.containsLoan, ih h]
  | left _ _ ih | right _ _ ih => simpa [LLBCSharp.Val.containsLoan] using ih h
  | pair _ _ iha ihb =>
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · simp [LLBCSharp.Val.containsLoan, iha h1]
    · simp [LLBCSharp.Val.containsLoan, ihb h2]
  | _ => simp [valUsesRankedLoan] at h

theorem valUsesRankedLoan_false_of_containsLoan_false {ℓ : SLoan} {v : SVal}
    (h : v.containsLoan ℓ = Bool.false) : valUsesRankedLoan ℓ v = Bool.false :=
  Bool.eq_false_iff.mpr fun ht => by rw [containsLoan_of_valUsesRankedLoan ht] at h; cases h

theorem valUpdate_valUsesRankedLoan_eq {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (heq : valUsesRankedLoan ℓ u' = valUsesRankedLoan ℓ u) :
    valUsesRankedLoan ℓ v' = valUsesRankedLoan ℓ v := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [valUsesRankedLoan, iha ha' hlook]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [valUsesRankedLoan, ihb hb' hlook]
  | borrowMut ℓ' w ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; simp [valUsesRankedLoan, ih hw' hlook]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [valUsesRankedLoan]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, LLBCSharp.Val.lookup, Option.some.injEq] at hupd hlook; exact hupd ▸ hlook ▸ heq
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

def RankCtx.AgreeExceptRankedLoan (ℓ : SLoan) (R₁ R₂ : RankCtx) : Prop :=
  (∀ ℓ', ℓ' ≠ ℓ → R₁.bwd ℓ' = R₂.bwd ℓ' ∧ R₁.fwd ℓ' = R₂.fwd ℓ') ∧
  (∀ σ, R₁.sym σ = R₂.sym σ)

theorem valDeadRk_congr_except {allowBot : Bool} {ℓ : SLoan} {R₁ R₂ : RankCtx} {v : SVal}
    (hag : R₁.AgreeExceptRankedLoan ℓ R₂) (hno : valUsesRankedLoan ℓ v = Bool.false) :
    valDeadRk allowBot R₁.fwd v = valDeadRk allowBot R₂.fwd v := by
  cases v with
  | loanMut ℓ' _ =>
    have hne : ℓ' ≠ ℓ := fun h => by subst h; simp [valUsesRankedLoan] at hno
    exact (hag.1 ℓ' hne).2
  | _ => rfl

theorem valCarrierRk_congr_except {ℓ : SLoan} {R₁ R₂ : RankCtx} {v : SVal}
    (hag : R₁.AgreeExceptRankedLoan ℓ R₂) (hno : valUsesRankedLoan ℓ v = Bool.false) :
    valCarrierRk R₁ v = valCarrierRk R₂ v := by
  have hpeel : valUsesRankedLoan ℓ (peelLoanShr v) = Bool.false := by
    induction v with
    | loanShr _ _ ih => exact ih hno
    | _ => exact hno
  dsimp only [valCarrierRk]
  cases hu : peelLoanShr v <;> rw [hu] at hpeel <;> dsimp only
  · rename_i ℓ' _
    have hne : ℓ' ≠ ℓ := fun h => by subst h; simp [valUsesRankedLoan] at hpeel
    rw [(hag.1 ℓ' hne).1]
  · rename_i ℓ' _
    have hne : ℓ' ≠ ℓ := fun h => by subst h; simp [valUsesRankedLoan] at hpeel
    rw [(hag.1 ℓ' hne).2]
  · rename_i σ _; rw [hag.2 σ]

theorem valBipolar_and_inner_congr_except (allowBot : Bool) {ℓ : SLoan} {R₁ R₂ : RankCtx}
    (hag : R₁.AgreeExceptRankedLoan ℓ R₂) :
    ∀ v : SVal, valUsesRankedLoan ℓ v = Bool.false →
      (ValBipolarGuard allowBot R₁ v ↔ ValBipolarGuard allowBot R₂ v) ∧
      (ValCarrierInnerGuard allowBot R₁ v ↔ ValCarrierInnerGuard allowBot R₂ v)
  | .borrowMut ℓ' w, hno => by
    simp only [valUsesRankedLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    have hℓ' := hag.1 ℓ' (Ne.symm hno.1)
    have ih := valBipolar_and_inner_congr_except allowBot hag w hno.2
    refine ⟨?_, by dsimp only [ValCarrierInnerGuard]; rw [hℓ'.1, ih.1]⟩
    dsimp only [ValBipolarGuard]; rw [← hℓ'.1, ← hℓ'.2]
    cases R₁.bwd ℓ' <;> simp only [valCarrierRk_congr_except hag hno.2, DeadLt,
      valDeadRk_congr_except hag hno.2, ih.1, ih.2]
  | .loanShr _ w, hno => valBipolar_and_inner_congr_except allowBot hag w hno
  | .left w _, hno | .right w _, hno =>
    ⟨(valBipolar_and_inner_congr_except allowBot hag w hno).1, Iff.rfl⟩
  | .pair a b, hno => by
    simp only [valUsesRankedLoan, Bool.or_eq_false_iff] at hno
    exact ⟨and_congr (valBipolar_and_inner_congr_except allowBot hag a hno.1).1
      (valBipolar_and_inner_congr_except allowBot hag b hno.2).1, Iff.rfl⟩
  | .loanMut ℓ' _, hno | .borrowRes ℓ' _, hno => by
    simp only [valUsesRankedLoan, beq_eq_false_iff_ne] at hno
    have hℓ' := hag.1 ℓ' (Ne.symm hno)
    exact ⟨by dsimp only [ValBipolarGuard]; rw [hℓ'.1, hℓ'.2], Iff.rfl⟩
  | .symB σ _, _ => ⟨by dsimp only [ValBipolarGuard]; rw [hag.2 σ], Iff.rfl⟩
  | .lit _, _ | .rawPtr .., _ | .bot _, _ | .borrowShr _ _, _ | .sym _ _, _ | .ignored _, _ =>
    ⟨Iff.rfl, Iff.rfl⟩

theorem ValidBipolarRank.congr_except_loan {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {R₁ R₂ : RankCtx} {Ω : SState} (ℓ : SLoan)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R₁ Ω) (hwf₂ : R₂.wf)
    (hag : R₁.AgreeExceptRankedLoan ℓ R₂)
    (hnoEnv : ∀ id w, Ω id = some w → valUsesRankedLoan ℓ w = Bool.false)
    (hnoAbs : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (hneExt : ∀ ℓ_ext, extLoan = some ℓ_ext → ℓ_ext ≠ ℓ) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R₂ Ω := by
  have hagA : ∀ A ∈ Ω.abs, R₁.AgreeOnAbs R₂ A := fun A hA =>
    ⟨fun ℓ' hc => hag.1 ℓ' (fun h => by subst h; rw [hnoAbs A hA] at hc; cases hc),
     fun σ _ => hag.2 σ⟩
  refine {
    wf := hwf₂, wfCap := (fun h => nomatch h), exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
    deadOk := fun x hx =>
      let ⟨v, hv, hd⟩ := hV.deadOk x hx
      ⟨v, hv, valDeadRk_congr_except hag (hnoEnv _ v hv) ▸ hd⟩
    envOk := fun id v hv => by
      have hno := hnoEnv id v hv
      rcases hV.envOk id v hv with h1 | ⟨hy, ⟨k, hk, hlt⟩, hin⟩ | hg
      · exact .inl h1
      · exact .inr (.inl ⟨hy, ⟨k, valCarrierRk_congr_except hag hno ▸ hk, hlt⟩,
          (valBipolar_and_inner_congr_except allowBot hag v hno).2.mp hin⟩)
      · exact .inr (.inr ((valBipolar_and_inner_congr_except allowBot hag v hno).1.mp hg))
    absValOk := fun A hA v hv => by
      have hag_v : R₁.AgreeOnVal R₂ v :=
        ⟨fun ℓ' hc => (hagA A hA).1 ℓ' (Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩))),
         fun σ hc => (hagA A hA).2 σ (Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩)))⟩
      rcases hV.absValOk A hA v hv with ⟨ℓ', τ, m, rfl, hb, hf, hty⟩ | ⟨ℓ', τ, m, rfl, hb, hf, hty⟩ | hsub
      · have h0 := hag_v.1 ℓ' (by simp [LLBCSharp.Val.containsLoan])
        exact .inl ⟨ℓ', τ, m, rfl, h0.1 ▸ hb, h0.2 ▸ hf, hty⟩
      · have h0 := hag_v.1 ℓ' (by simp [LLBCSharp.Val.containsLoan])
        exact .inr (.inl ⟨ℓ', τ, m, rfl, h0.1 ▸ hb, h0.2 ▸ hf, hty⟩)
      · exact .inr (.inr (valAbsSubGuard_congr hagA hA v hag_v hsub))
    absProjOk := fun A hA p hp => by
      have hag_a := hagA A hA; have hp0 := hV.absProjOk A hA p hp
      cases p with
      | projBorrows σ _ _ =>
        intro n hn
        have hs : A.containsSym σ = Bool.true :=
          Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
        obtain ⟨f, hfb⟩ := hp0 n (hag_a.2 σ hs ▸ hn)
        exact ⟨f, hfb.mono_anchor_mem (fun B hB ⟨j, hj, hlt⟩ =>
          ⟨j, (absInRk_congr (hagA B hB) j).mp hj, hlt⟩) hA⟩
      | pendingProjBorrows ℓ' _ _ =>
        refine ⟨hp0.1, fun m hm => ?_⟩
        have hl : A.containsLoan ℓ' = Bool.true :=
          Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))
        obtain ⟨hi, hc, f, hfb⟩ := hp0.2 m ((hag_a.1 ℓ' hl).1 ▸ hm)
        exact ⟨hi, hc, f, hfb.mono_anchor_mem (fun B hB ⟨j, hj, hlt⟩ =>
          ⟨j, (absInRk_congr (hagA B hB) j).mp hj, hlt⟩) hA⟩
      | _ => trivial
    staticOk := fun A hA hs =>
      let hag_a := hagA A hA; let ⟨hml, hnn, hpr⟩ := hV.staticOk A hA hs
      ⟨fun ℓ' hc => let h0 := hag_a.1 ℓ' (LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut hc)
         ⟨h0.1 ▸ (hml ℓ' hc).1, h0.2 ▸ (hml ℓ' hc).2⟩, hnn, hpr⟩
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨hpin, (hag.1 ℓ_ext (hneExt ℓ_ext hext)).2 ▸ hfs⟩ }

def RankCtx.setBwd (R : RankCtx) (ℓ : SLoan) (n : Nat) : RankCtx :=
  { R with bwd := fun ℓ' => if ℓ' == ℓ then some n else R.bwd ℓ' }

def RankCtx.setFwd (R : RankCtx) (ℓ : SLoan) (n : Nat) : RankCtx :=
  { R with fwd := fun ℓ' => if ℓ' == ℓ then some n else R.fwd ℓ' }

theorem RankCtx.setBwd_wf {R : RankCtx} {ℓ : SLoan} {n : Nat}
    (hwf : R.wf) (hfwd : R.fwd ℓ = none) (hlt : n < R.bound) : (R.setBwd ℓ n).wf := by
  refine ⟨fun ℓ' hs => ?_, fun ℓ' k hk => ?_, hwf.2.2.1, hwf.2.2.2⟩
  · dsimp only [RankCtx.setBwd] at hs ⊢
    by_cases h : ℓ' == ℓ
    · exact (beq_iff_eq.mp h) ▸ hfwd
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hs; exact hwf.1 ℓ' hs
  · dsimp only [RankCtx.setBwd] at hk
    by_cases h : ℓ' == ℓ
    · simp only [h, ↓reduceIte, Option.some.injEq] at hk; exact hk ▸ hlt
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hk; exact hwf.2.1 ℓ' k hk

theorem RankCtx.setFwd_wf {R : RankCtx} {ℓ : SLoan} {n : Nat}
    (hwf : R.wf) (hbwd : R.bwd ℓ = none) (hpos : 0 < n) (hle : n ≤ R.bound) : (R.setFwd ℓ n).wf := by
  refine ⟨fun ℓ' hs => ?_, hwf.2.1, fun ℓ' k hk => ?_, hwf.2.2.2⟩
  · dsimp only [RankCtx.setFwd] at hs ⊢
    by_cases h : ℓ' == ℓ
    · rw [beq_iff_eq.mp h, hbwd] at hs; cases hs
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hwf.1 ℓ' hs
  · dsimp only [RankCtx.setFwd] at hk
    by_cases h : ℓ' == ℓ
    · simp only [h, ↓reduceIte, Option.some.injEq] at hk; exact hk ▸ ⟨hpos, hle⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hk; exact hwf.2.2.1 ℓ' k hk

theorem RankCtx.agreeExcept_setBwd (R : RankCtx) (ℓ : SLoan) (n : Nat) :
    R.AgreeExceptRankedLoan ℓ (R.setBwd ℓ n) :=
  ⟨fun ℓ' hne => ⟨by simp [RankCtx.setBwd, hne], rfl⟩, fun _ => rfl⟩

theorem RankCtx.agreeExcept_setFwd (R : RankCtx) (ℓ : SLoan) (n : Nat) :
    R.AgreeExceptRankedLoan ℓ (R.setFwd ℓ n) :=
  ⟨fun ℓ' hne => ⟨rfl, by simp [RankCtx.setFwd, hne]⟩, fun _ => rfl⟩

theorem valCarrierRk_le_bound {R : RankCtx} (hwf : R.wf) {v : SVal} {k : Nat}
    (hk : valCarrierRk R v = some k) : k ≤ R.bound := by
  dsimp only [valCarrierRk] at hk
  cases hp : peelLoanShr v <;> rw [hp] at hk <;> dsimp only at hk <;> try contradiction
  · split at hk <;> first | contradiction | exact Nat.le_of_lt (hwf.2.1 _ k hk)
  · split at hk <;> first | contradiction | exact (hwf.2.2.1 _ k hk).2
  · split at hk <;> first | contradiction | exact (hwf.2.2.2 _ k hk).2

theorem valDeadRk_le_bound {allowBot : Bool} {R : RankCtx} (hwf : R.wf) {v : SVal} {m : Nat}
    (hm : valDeadRk allowBot R.fwd v = some m) : m ≤ R.bound := by
  cases v <;> simp [valDeadRk] at hm
  · exact hm.2 ▸ Nat.zero_le _
  · exact (hwf.2.2.1 _ m hm).2

def MutLoanChoice (allowBot : Bool) (R : RankCtx) (ℓ : SLoan) (v v_r' : SVal)
    (P : ( Nat → Nat ) → RankCtx → SVal → Prop) : Prop :=
  (P id R v_r' ∧ ValBipolarGuard allowBot R (.borrowMut ℓ v)) ∨
  (∃ m, m < R.bound ∧
    let R' := (R.shift m).setBwd ℓ (m + 1)
    P (insertAbove m) R' v_r' ∧ ValBipolarGuard allowBot R' (.borrowMut ℓ v)) ∨
  (∃ m, m ≤ R.bound ∧
    let R' := (R.shift m).setFwd ℓ (m + 1)
    P (insertAbove m) R' v_r' ∧ ValBipolarGuard allowBot R' (.borrowMut ℓ v))

theorem MutLoanChoice.mapP {allowBot : Bool} {R : RankCtx} {ℓ : SLoan} {v v₁ v₂ : SVal}
    {P Q : (Nat → Nat) → RankCtx → SVal → Prop}
    (h1 : P id R v₁ → Q id R v₂)
    (h2 : ∀ m, m < R.bound → P (insertAbove m) ((R.shift m).setBwd ℓ (m + 1)) v₁ →
      Q (insertAbove m) ((R.shift m).setBwd ℓ (m + 1)) v₂)
    (h3 : ∀ m, m ≤ R.bound → P (insertAbove m) ((R.shift m).setFwd ℓ (m + 1)) v₁ →
      Q (insertAbove m) ((R.shift m).setFwd ℓ (m + 1)) v₂) :
    MutLoanChoice allowBot R ℓ v v₁ P → MutLoanChoice allowBot R ℓ v v₂ Q
  | .inl ⟨hp, hbv⟩ => .inl ⟨h1 hp, hbv⟩
  | .inr (.inl ⟨m, hlt, hp, hbv⟩) => .inr (.inl ⟨m, hlt, h2 m hlt hp, hbv⟩)
  | .inr (.inr ⟨m, hle, hp, hbv⟩) => .inr (.inr ⟨m, hle, h3 m hle hp, hbv⟩)

end LeanDev.LLBC.PanicUnwind.RejectEngine
