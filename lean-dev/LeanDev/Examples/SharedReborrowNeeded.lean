import LeanDev.Examples.Utils

/-!
# Where `Le-Reborrow-SharedLoan` (`StateRelITree.reborrowSharedLoan`) is needed

The executable ITree borrow checker (`Elab/{StateRelITree,TranslateITree}`, `Examples/Utils/ReorgAndStateRel`)
synthesizes `StateRelITree` derivations from the step language `StateRelStep`, using
`reborrowSharedLoan` / `reborrowSharedBorrow` alongside `reborrowMutBorAbs` / `reborrowMutLoanAbs`
to match the reborrow-shaped abstractions produced by `joinValAuto?` (`JoinCollapse.lean`):

* `loan^s ℓ₀ w₀` vs `loan^s ℓ₁ w₁` becomes `loan^s ℓ₂ σ` with `A{borrow^s ℓ₂, loan^s ℓ₀ w₀ | loan^s ℓ₁ w₁}`.
  On each side this is `Le-Reborrow-SharedLoan`.
* `borrow^s ℓ₀` vs `borrow^s ℓ₁` becomes `borrow^s ℓ₂` with `A{borrow^s ℓᵢ, loan^s ℓ₂ σᵢ}`.
  On each side this is `Le-Reborrow-SharedBorrow`.

In loops, the loop invariant must relate the loop-entry state, so `shr_either_in_loop` below
genuinely requires `StateRelITree.reborrowSharedLoan` (§2–§3) and is now **accepted** by the
executable checker and proven end-to-end Iris `.NotStuck`-adequate via `main` (§1).

```rust
fn shr_either_in_loop(b: bool) -> i32 {
    let x = 0; let y = 1;
    let mut p = &x;
    let mut c = 0;
    loop {
        if c == 10 { break; }
        c = c + 1;
        if b { p = &x; continue; } else { p = &y; continue; }
    }
    *p
}
```

§4 and §6 give nested-shared-loan variants (`q = &x.0; p = &x;` before the loop), where the
reborrowed value contains a nested loan (`v.allLoansShr ≠ []`) — also accepted by the checker via
nested `loanShr_fresh` joining. §5 lists all four one-step nested `StateRelITree.reborrowSharedLoan`
derivations (nested loan kept at the physical location, moved into the abstraction, split, and the
sibling keep/fresh case).
-/

namespace LeanDev.Examples.SharedReborrowNeeded
open LeanDev LeanDev.LLBC Ergonomics

set_option maxHeartbeats 2000000

/-! ## §1 The program, the checker's verdict, and `main` adequacy -/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def P : TypedVar := Var.of "p" (.ref 0 .int)
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

/-- `x = 0; y = 1; p = &x; c = 0;` -/
def prefixL : Stmt := seq [
  X.assign_to (i 0),
  Y.assign_to (i 1),
  P.assign_to (X.borrowed Shr),
  C.assign_to (i 0)]

/-- `if c == 10 { break } c = c + 1; if b { p = &x; continue } else { p = &y; continue }` -/
def bodyL : Stmt := seq [
  COND.assign_to (C.copied.eq (i 10)),
  ifthen COND.copied
    (break_n 0)
    (seq [
      C.assign_to (C.copied.add (i 1)),
      ifthen B.copied
        (seq [P.assign_to (X.borrowed Shr), continue_n 0])
        (seq [P.assign_to (Y.borrowed Shr), continue_n 0])])]

def loopDecl : FunDecl := {
  name := "shr_either_in_loop"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, C.decl, COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [prefixL, looping bodyL, RET_V.assign_to (.op P.deref.copied), ret]
}

def R1_MAIN : TypedVar := Var.of "r1" .int
def R2_MAIN : TypedVar := Var.of "r2" .int
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [R1_MAIN.decl, R2_MAIN.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call R1_MAIN "shr_either_in_loop" [b true],
    call R2_MAIN "shr_either_in_loop" [b false],
    C1_MAIN.assign_to (R1_MAIN.copied.eq (i 0)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (R2_MAIN.copied.eq (i 1)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [loopDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private theorem wp_bind_app {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R S : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {k : R → ITree (BaseE ⊕ₑ EmptyE) S} {Φ : S → IProp GF}
    (h : ⊢@{IProp GF} wpPure ⊤ t (fun r => wpPure ⊤ (k r) Φ)) :
    ⊢@{IProp GF} wpPure ⊤ (t.bind k) Φ := by
  wp_bind
  exact h

private theorem wp_bind_wand_app {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R S : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {k : R → ITree (BaseE ⊕ₑ EmptyE) S}
    {Ψ : R → IProp GF} {Φ : S → IProp GF} :
    ⊢@{IProp GF} (∀ r, Ψ r -∗ wpPure ⊤ (k r) Φ) -∗ wpPure ⊤ t Ψ -∗ wpPure ⊤ (t.bind k) Φ := by
  iintro Hk
  iintro Ht
  wp_bind
  iapply (wpWith_wand (Φ₁ := Ψ)) $$ [Hk]
  · iexact Hk
  · iexact Ht

private theorem wp_ret_wand {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (v : R) (Φ : R → IProp GF) :
    ⊢@{IProp GF} Φ v -∗ wpPure ⊤ (ITree.ret (E := BaseE ⊕ₑ EmptyE) v) Φ := by
  iintro H
  wp_pures
  iexact H

private theorem wp_ite_pos {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} {P : Prop} {inst : Decidable P} (h : P) {t f : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF} :
    ⊢@{IProp GF} wpPure ⊤ t Φ -∗ wpPure ⊤ (@ite _ P inst t f) Φ := by
  simp only [h, ↓reduceIte]
  iintro H
  iexact H

private theorem wp_ite_neg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} {P : Prop} {inst : Decidable P} (h : ¬ P) {t f : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp GF} :
    ⊢@{IProp GF} wpPure ⊤ f Φ -∗ wpPure ⊤ (@ite _ P inst t f) Φ := by
  simp only [h, ↓reduceIte]
  iintro H
  iexact H

private theorem wp_bind_ret_app {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R S : Type} {v : R} {k : R → ITree (BaseE ⊕ₑ EmptyE) S} {Φ : S → IProp GF} :
    ⊢@{IProp GF} wpPure ⊤ (k v) Φ -∗ wpPure ⊤ ((ITree.ret v).bind k) Φ := by
  iintro H
  wp_pures
  iexact H

private theorem wp_snd_beta {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {α β γ : Type} {x : α} {f : β → ITree (BaseE ⊕ₑ EmptyE) γ} {v : β} {Φ : γ → IProp GF} :
    ⊢@{IProp GF} wpPure ⊤ (f v) Φ -∗ wpPure ⊤ ((x, f).snd v) Φ := by
  iintro H
  iexact H

private theorem wp_bind_ret_right {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R S : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {k : R → S} :
    ⊢@{IProp GF} wpPure ⊤ t (fun _ => iprop(True)) -∗
      wpPure ⊤ (t.bind (fun x => ITree.ret (k x))) (fun _ => iprop(True)) := by
  iintro Ht
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun _ => iprop(True))) $$ [] Ht
  iintro %_ _
  wp_pures

private def invPure (b : Bool) (s : Bool × Int × Int × Int × Int × Bool × Int × Int × Int × Int) : Prop :=
  s.1 = b ∧ 0 ≤ s.2.1 ∧ (s.2.1 ≠ 0 → s.2.2.1 = if b then 0 else 1) ∧ s.2.2.2.1 = 0 ∧ s.2.2.2.2.1 = 1

private theorem invPure_mk {b : Bool} {s0 : Bool} {s1 s2 s3 s4 : Int}
    {rest : Bool × Int × Int × Int × Int} {back : LLBCSharp.BackClosure EmptyE}
    (h0 : s0 = b) (h1 : 0 ≤ s1) (h2 : s1 ≠ 0 → s2 = if b then 0 else 1) (h3 : s3 = 0) (h4 : s4 = 1) :
    invPure b ((s0, s1, s2, s3, s4, rest), back).1 :=
  ⟨h0, h1, h2, h3, h4⟩

theorem wp_shr_either_in_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (b : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (shr_either_in_loop b) (fun r => iprop(⌜r = if b then 0 else 1⌝)) := by
  dsimp only [shr_either_in_loop]
  apply wp_bind_app
  iapply (wpWith_wand (Φ₁ := fun exitSt =>
    iprop(⌜exitSt.1.2.2.2.1 = if b then 0 else 1⌝ ∗ ∀ vs, wpPure ⊤ (exitSt.2 vs) (fun _ => iprop(True)))))
  · iintro %exitSt ⟨%hret, Hback⟩
    iapply (wp_bind_wand_app (Ψ := fun _ => iprop(True)))
    · iintro %_ _
      iapply wp_ret_wand
      ipureintro
      exact hret
    · iapply Hback
  · iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤)
      (A := (Bool × Int × Int × Int × Int × Bool × Int × Int × Int × Int) × LLBCSharp.BackClosure EmptyE)
      (fun a => iprop(⌜invPure b a.1⌝ ∗ ∀ vs, wpPure ⊤ (a.2 vs) (fun _ => iprop(True)))) _ _)
    · iintro !> %a ⟨%hinv, Hback⟩
      rcases hinv with ⟨hb, hc0, hv2, hx, hy⟩
      by_cases h10 : a.1.2.1 = 10
      · iapply (wp_ite_pos h10)
        iapply wp_ret_wand
        isplitr
        · ipureintro
          exact hv2 (by omega)
        · iintro %vs
          iapply Hback
      · iapply (wp_ite_neg h10)
        by_cases hb' : a.1.1 = true
        · iapply (wp_ite_pos hb')
          iapply wp_ret_wand
          inext
          isplitr
          · ipureintro
            exact invPure_mk hb (by omega) (fun _ => by rw [← hb, hb']; exact hx) hx hy
          · iintro %vs
            iapply wp_snd_beta
            iapply wp_bind_ret_right
            iapply wp_bind_ret_right
            iapply wp_bind_ret_app
            iapply wp_bind_ret_right
            iapply Hback
        · iapply (wp_ite_neg hb')
          iapply wp_ret_wand
          inext
          isplitr
          · ipureintro
            have hbf : a.1.1 = false := Bool.eq_false_iff.mpr hb'
            exact invPure_mk hb (by omega) (fun _ => by rw [← hb, hbf]; exact hy) hx hy
          · iintro %vs
            iapply wp_snd_beta
            iapply wp_bind_ret_right
            iapply wp_bind_ret_app
            iapply wp_bind_ret_right
            iapply Hback
    · isplitr
      · ipureintro
        exact invPure_mk rfl (Int.le_refl 0) (fun h => absurd rfl h) rfl rfl
      · iintro %vs
        iapply wp_bind_ret_app
        iapply wp_bind_ret_app
        iapply wp_ret_wand
        ipureintro
        trivial

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 0⌝)))
  · iintro %r₁ %hr₁
    subst hr₁
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 1⌝)))
    · iintro %r₂ %hr₂
      subst hr₂
      wp_pures
      simp only [↓reduceIte]
      wp_pures
    · have h := wp_shr_either_in_loop (GF := GF) false
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h
  · have h := wp_shr_either_in_loop (GF := GF) true
    simp only [↓reduceIte] at h
    exact h

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_shr_either_in_loop : IO Unit := printExample "shr_either_in_loop" prog

end LeanDev.Examples.SharedReborrowNeeded

namespace LeanDev.Examples.SharedReborrowNeeded.Sharp
open LeanDev LeanDev.LLBCSharp
open LeanDev.ITree (EmptyE)

/-! ## §2 Loop-head state, the checker's candidate invariant, and `StateRel` search -/

def sDecl : LLBCSharp.FunDecl := LLBCSharp.toSymbolic loopDecl
def sProg : LLBCSharp.Prog := LLBCSharp.toSymbolic [loopDecl]

/-- The state reached by the checker at the loop head (after `x = 0; y = 1; p = &x; c = 0;`). -/
def Ω_head : State :=
  match sDecl.initStateAuto? with
  | some (_, Ω₀) =>
    match evalStmtAutoITree? (E := EmptyE) [] 200 sProg (fun _ => none) (R := Unit) Ω₀ (LLBCSharp.toSymbolic prefixL) sDecl.retVar with
    | some ((_, Ω) :: _, _) => (runStateRelStep? Ω .eraseAllAnons).getD Ω
    | _ => State.empty
  | none => State.empty

/-- Readable loop-head state: `x ↦ loan^s 0 0`, `p ↦ borrow^s 0`, `y ↦ 1`, `c ↦ 0`. -/
def Ω_start : State :=
  ((((((State.empty.set (.var "b") (.sym 0 .bool)).set (.var "c") (.lit (.int 0))).set (.var "cond")
    (.bot .bool)).set (.var "p") (.borrowShr 0 .int)).set (.var "ret") (.bot .int)).set (.var "x")
    (.loanShr 0 (.lit (.int 0)))).set (.var "y") (.lit (.int 1))

theorem Ω_head_eq : Ω_head = Ω_start := State.eq_of_stateBeq (by decide)

/-- The two `continue` states of one iteration from `Ω_start` (after `postReorgForLoopBody`):
    `p` borrows `x` (`then`) or `y` (`else`; the old loan on `x` has been ended). -/
def contStates : List State :=
  match evalStmtAutoITree? (E := EmptyE) [] 200 sProg (fun _ => none) (R := Unit) Ω_start (LLBCSharp.toSymbolic bodyL) sDecl.retVar with
  | some (S, _) => (S.filter (fun (p : Outcome × State) => p.1 == Outcome.cont 0)).map
      (fun p => clearVarsToTargetBot Ω_start (postReorgLoopBranchITree (E := EmptyE) (R := Unit) [] Ω_head p.1 p.2).1)
  | none => []

/-- The loop-invariant candidate computed by the checker (`widenStatePlainList` + `joinStateList?`,
    as in `synthesizeLoopInvariant?`). -/
def Ω_joinCand : Option State :=
  joinStateList? (widenStatePlainList Ω_start contStates).1 contStates

/-- Candidate invariant computed by `joinStateList?`: fresh shared loans `4` on `x` and `6` on `y`,
    both borrowed by loop abstraction `A2`, which lends `loan^s 2` (borrowed by `p`). -/
def A2 : RegionAbs :=
  { absId := 2, regions := [],
    vals := [.borrowShr 4 .int, .loanShr 2 (.sym 4 .int), .borrowShr 6 .int] }

def Ω_Jc : State :=
  (((((((State.empty.set (.var "b") (.sym 0 .bool)).set (.var "c") (.sym 3 .int)).set (.var "cond")
    (.bot .bool)).set (.var "p") (.borrowShr 2 .int)).set (.var "ret") (.bot .int)).set (.var "x")
    (.loanShr 4 (.sym 5 .int))).set (.var "y") (.loanShr 6 (.sym 6 .int))).pushAbs A2

theorem Ω_joinCand_eq : Ω_joinCand.map (·.stateBeq Ω_Jc) = some Bool.true := by decide

/-- **The checker's `StateRel` search now relates the loop head to the invariant** using
    `reborrowSharedLoan` in `StateRelStep`. -/
theorem stateRel_search_succeeds : (stateRelWithJoinITree? (E := EmptyE) (R := Unit) Ω_start Ω_Jc).isSome = Bool.true := by decide

/-- Explicit target invariant used for the step-by-step manual derivation in §3. -/
def A7 : RegionAbs :=
  { absId := 7, regions := [],
    vals := [.borrowShr 7 .int, .loanShr 1 (.sym 9 .int), .borrowShr 5 .int, .loanShr 3 (.sym 6 .int)] }

def Ω_J : State :=
  (((((((State.empty.set (.var "b") (.sym 0 .bool)).set (.var "c") (.sym 5 .int)).set (.var "cond")
    (.bot .bool)).set (.var "p") (.borrowShr 3 .int)).set (.var "ret") (.bot .int)).set (.var "x")
    (.loanShr 5 (.sym 7 .int))).set (.var "y") (.loanShr 7 (.sym 8 .int))).pushAbs A7

/-! ## §3 An explicit `StateRelITree Ω_start Ω_J` derivation (needs `reborrowSharedLoan` twice)

`c ↦ σ5`; **reborrow** `x`'s loan `0 → 5` (abstraction `A10 {borrow^s 5, loan^s 0 0}`); rename loan
`0 → 3`; `0 ↦ σ6` inside `A10`; fresh shared loan `1` on `y`; **reborrow** `1 → 7` (abstraction
`A11 {borrow^s 7, loan^s 1 1}`); `1 ↦ σ9` inside `A11`; merge `A11 ∪ A10 = A7`. -/

/-- Total version of `State.update` used to name intermediate states. -/
def upd (Ω : State) (h : Hole) (v : Val) : State := (Ω.update h v).getD Ω

theorem upd_spec {Ω : State} {h : Hole} {v : Val} (hs : (Ω.update h v).isSome = Bool.true := by decide) :
    Ω.update h v = some (upd Ω h v) := by
  unfold upd; cases hu : Ω.update h v with
  | none => rw [hu] at hs; cases hs
  | some _ => rfl

def hc : Hole := .id (.var "c")
def hx : Hole := .id (.var "x")
def hy : Hole := .id (.var "y")

def Ω₁ : State := upd Ω_start hc (.sym 5 .int)
def Ω₁x : State := upd Ω₁ hx (.loanShr 5 (.sym 7 .int))
def A10 : RegionAbs := { absId := 10, regions := [], vals := [.borrowShr 5 .int, .loanShr 0 (.lit (.int 0))] }
def Ω₂ : State := Ω₁x.pushAbs A10
/-- (`substLoanFast` is the kernel-reducible `substLoan`, see `State.substLoanFast_eq_substLoan`.) -/
def Ω₃ : State := Ω₂.substLoanFast 3 0
def Ω₄ : State := upd Ω₃ (.step (.abs 10 1) .loanShr) (.sym 6 .int)

theorem step₁ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω_start Ω₁ k k_l :=
  ⟨_, StateRelITree.toSymbolic (h := hc) (v := .lit (.int 0)) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.someHole rfl)⟩

/-- **`Le-Reborrow-SharedLoan` on `x`**: `x ↦ loan^s 0 0` becomes `x ↦ loan^s 5 σ7` plus
    `A10 {borrow^s 5, loan^s 0 0}` (core case: `v = 0`, `v.allLoansShr = []`). -/
theorem step₂ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₁ Ω₂ k k_l := by
  have h := StateRelITree.reborrowSharedLoan (Ω_l := Ω₁) (Ω₁ := Ω₁x) (Ω₂ := Ω₁x) (Ω₃ := Ω₁x)
    (k_r := k) (h_loan := hx) (ℓ₀ := 0) (ℓ₁ := 5)
    (v := .lit (.int 0)) (v_keep := .lit (.int 0)) (v_fresh := .sym 7 .int) (absId := 10) (regions := [])
    (by decide) (.sym rfl (State.freshSym_of_hasSym_false (by decide)))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
  exact ⟨_, h⟩

theorem step₃ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₂ Ω₃ k k_l := by
  rw [Ω₃, State.substLoanFast_eq_substLoan]
  exact ⟨_, StateRelITree.substLoan (State.freshLoan_of_hasLoan_false (by decide))
    (State.validSubstLoan_of_validSubstLoanBool (by decide))⟩

theorem step₄ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₃ Ω₄ k k_l :=
  ⟨_, StateRelITree.toSymbolic (v := .lit (.int 0)) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.noneHole rfl (.lit _))⟩

def Ω₅ : State := upd Ω₄ hy (.loanShr 1 (.lit (.int 1)))
def Ω₅y : State := upd Ω₅ hy (.loanShr 7 (.sym 8 .int))
def A11 : RegionAbs := { absId := 11, regions := [], vals := [.borrowShr 7 .int, .loanShr 1 (.lit (.int 1))] }
def Ω₆ : State := Ω₅y.pushAbs A11
def Ω₇ : State := upd Ω₆ (.step (.abs 11 1) .loanShr) (.sym 9 .int)
def A10f : RegionAbs := { absId := 10, regions := [], vals := [.borrowShr 5 .int, .loanShr 3 (.sym 6 .int)] }
def A11f : RegionAbs := { absId := 11, regions := [], vals := [.borrowShr 7 .int, .loanShr 1 (.sym 9 .int)] }
def Ω₈ : State := ((Ω₇.removeAbs A11f.absId).removeAbs A10f.absId).pushAbs A7

theorem step₅ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₄ Ω₅ k k_l :=
  ⟨_, StateRelITree.freshSharedLoan (h := .id (.var "y")) (v := .lit (.int 1)) (ℓ := 1) (by decide)
    (State.freshLoan_of_hasLoan_false (by decide)) upd_spec⟩

/-- **`Le-Reborrow-SharedLoan` on `y`**: `y ↦ loan^s 1 1` becomes `y ↦ loan^s 7 σ8` plus
    `A11 {borrow^s 7, loan^s 1 1}`. -/
theorem step₆ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₅ Ω₆ k k_l := by
  have h := StateRelITree.reborrowSharedLoan (Ω_l := Ω₅) (Ω₁ := Ω₅y) (Ω₂ := Ω₅y) (Ω₃ := Ω₅y)
    (k_r := k) (h_loan := hy) (ℓ₀ := 1) (ℓ₁ := 7)
    (v := .lit (.int 1)) (v_keep := .lit (.int 1)) (v_fresh := .sym 8 .int) (absId := 11) (regions := [])
    (by decide) (.sym rfl (State.freshSym_of_hasSym_false (by decide)))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
  exact ⟨_, h⟩

theorem step₇ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₆ Ω₇ k k_l :=
  ⟨_, StateRelITree.toSymbolic (v := .lit (.int 1)) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.noneHole rfl (.lit _))⟩

theorem step₈ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₇ Ω₈ k k_l :=
  ⟨_, StateRelITree.mergeAbs (A₀ := A11f) (A₁ := A10f) (A := A7) (by decide) (by decide) (by decide)
    (.mk (MergeAbs.union A11f A10f 7)) (hfreshAbs := State.freshAbsId_of_hasAbsId_false (by decide))
    (hnoDupShr := fun ℓ h₁ h₂ => by
      simp only [A10f, A7, RegionAbs.containsBorrowShrRes, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false, Bool.false_or, beq_iff_eq] at h₁ h₂
      subst h₁; simp at h₂)
    (hnoDupMut := fun ℓ h₁ _ => by
      simp [A11f, RegionAbs.containsLoanMut, Val.containsLoanMut] at h₁)
    (hnoUncancMut := fun ℓ h₁ _ => by
      simp [A11f, RegionAbs.containsLoanMut, Val.containsLoanMut] at h₁)⟩

theorem Ω₈_eq : Ω₈ = Ω_J := State.eq_of_stateBeq (by decide)

/-- **The loop head is related to the checker's own invariant candidate**, by a derivation that uses
    `StateRelITree.reborrowSharedLoan` twice (`step₂`, `step₆`). This is exactly the derivation that
    `solveStateRelSteps` cannot produce (`stateRel_search_fails`). Only the core case
    (`v.allLoansShr = []`) is needed here. -/
theorem stateRel_start_J (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω_start Ω_J k k_l := by
  obtain ⟨k₇, h₈⟩ := step₈ k
  obtain ⟨k₆, h₇⟩ := step₇ k₇
  obtain ⟨k₅, h₆⟩ := step₆ k₆
  obtain ⟨k₄, h₅⟩ := step₅ k₅
  obtain ⟨k₃, h₄⟩ := step₄ k₄
  obtain ⟨k₂, h₃⟩ := step₃ k₃
  obtain ⟨k₁, h₂⟩ := step₂ k₂
  obtain ⟨k₀, h₁⟩ := step₁ k₁
  rw [← Ω₈_eq]
  exact ⟨k₀, h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans (h₇.trans h₈))))))⟩

end LeanDev.Examples.SharedReborrowNeeded.Sharp

/-! ## §4 Nested-shared-loan variant (`v.allLoansShr ≠ []`)

```rust
fn nested_shr_loop(b: bool) -> i32 {
    let x = (0, 1); let y = (2, 3);
    let q = &x.0;      // nested loan:  x ↦ loan^s 1 (loan^s 0 0, 1),  q ↦ borrow^s 0
    let mut p = &x;    //               p ↦ borrow^s 1
    let mut c = 0;
    loop {
        if c == 10 { break; }
        c = c + 1;
        if b { p = &x; continue; } else { p = &y; continue; }
    }
    *q
}
```
At the loop head the value under the reborrowed loan `1` contains the nested loan `0`, which stays live
because `q` is used after the loop. Relating the head to any joined invariant needs
`reborrowSharedLoan` with `v = (loan^s 0 0, 1)`, i.e. `v.allLoansShr = [0] ≠ []`.
`joinValAuto?` has no case for nested loans under distinct outer loans (its `loan^s`/`loan^s` leaf
requires plain payloads), so already `joinStateList?` fails.
(Caveat: `p` is dead after this loop, so a declarative invariant could simply clear `p` without any
reborrow. §4 is a checker limitation, not an R1 counterexample. §6 makes `p` live after the loop.) -/

namespace LeanDev.Examples.SharedReborrowNeeded.Nested
open LeanDev LeanDev.LLBC Ergonomics

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" (.pair .int .int)
def Y : TypedVar := Var.of "y" (.pair .int .int)
def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def Q : TypedVar := Var.of "q" (.ref 0 .int)
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

def prefixL : Stmt := seq [
  X.assign_to (p (i 0) (i 1)),
  Y.assign_to (p (i 2) (i 3)),
  Q.assign_to ((X.field Fst).borrowed Shr),
  P.assign_to (X.borrowed Shr),
  C.assign_to (i 0)]

def bodyL : Stmt := seq [
  COND.assign_to (C.copied.eq (i 10)),
  ifthen COND.copied
    (break_n 0)
    (seq [
      C.assign_to (C.copied.add (i 1)),
      ifthen B.copied
        (seq [P.assign_to (X.borrowed Shr), continue_n 0])
        (seq [P.assign_to (Y.borrowed Shr), continue_n 0])])]

def nestedDecl : FunDecl := {
  name := "nested_shr_loop"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, Q.decl, C.decl, COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [prefixL, looping bodyL, RET_V.assign_to (.op Q.deref.copied), ret]
}

def prog : Prog := [nestedDecl]

set_option maxHeartbeats 2000000 in
/-- **The executable borrow checker accepts `nested_shr_loop`.** -/
theorem nestedDecl_accepted :
    (LLBCSharp.synthesizeFunSemITree? (E := LeanDev.ITree.EmptyE) (fun _ _ => none)
      (LLBCSharp.toSymbolic prog) (fun _ => none) (LLBCSharp.toSymbolic nestedDecl)).isSome = Bool.true :=
  rfl

end LeanDev.Examples.SharedReborrowNeeded.Nested

namespace LeanDev.Examples.SharedReborrowNeeded.Nested.Sharp
open LeanDev LeanDev.LLBCSharp
open LeanDev.ITree (EmptyE)

def sDecl : LLBCSharp.FunDecl := LLBCSharp.toSymbolic nestedDecl
def sProg : LLBCSharp.Prog := LLBCSharp.toSymbolic prog

/-- Loop head: `x ↦ loan^s 1 (loan^s 0 0, 1)`, `q ↦ borrow^s 0`, `p ↦ borrow^s 1`, `y ↦ (2, 3)`. -/
def Ω_head : State :=
  match sDecl.initStateAuto? with
  | some (_, Ω₀) =>
    match evalStmtAutoITree? (E := EmptyE) [] 200 sProg (fun _ => none) (R := Unit) Ω₀ (LLBCSharp.toSymbolic prefixL) sDecl.retVar with
    | some ((_, Ω) :: _, _) => (runStateRelStep? Ω .eraseAllAnons).getD Ω
    | _ => State.empty
  | none => State.empty

theorem Ω_head_x : Ω_head (.var "x") = some (.loanShr 1 (.pair (.loanShr 0 (.lit (.int 0))) (.lit (.int 1)))) := by
  decide

def contStates : List State :=
  match evalStmtAutoITree? (E := EmptyE) [] 200 sProg (fun _ => none) (R := Unit) Ω_head (LLBCSharp.toSymbolic bodyL) sDecl.retVar with
  | some (S, _) => (S.filter (fun (p : Outcome × State) => p.1 == Outcome.cont 0)).map
      (fun p => clearVarsToTargetBot Ω_head (postReorgLoopBranchITree (E := EmptyE) (R := Unit) [] Ω_head p.1 p.2).1)
  | none => []

/-- **The checker computes a joined invariant** for the nested variant via recursive `loanShr` joining. -/
theorem nested_join_succeeds :
    (joinStateList? (widenStatePlainList Ω_head contStates).1 contStates).isSome = Bool.true := by
  decide

end LeanDev.Examples.SharedReborrowNeeded.Nested.Sharp

/-! ## §5 The nested sub-cases of `StateRelITree.reborrowSharedLoan` are all derivable

On `x ↦ loan^s 1 (loan^s 0 0, 1)` (the nested loop head, without `y`/`c`), reborrowing `1 → 9` can
(a) leave the nested loan `0` at `x` (`loanShr_fresh`), (b) move it into the new abstraction
(`loanShr_keep`), or (c) split it into `0` (abstraction) and `4` (at `x`, `q`'s borrow rewritten;
`loanShr_split_keep`, as in `SharedReborrowSplit.lean`). (d) is the sibling keep/fresh shape of the
Hook B counterexample. All four are valid `StateRelITree` steps. The Option A Iris model proves only
the nested-loan cases (`stateRel_reborrowSharedLoan_general` in `StateRelReborrowLoan.lean`); (b)–(d) are now all proved unconditionally. -/

namespace LeanDev.Examples.SharedReborrowNeeded.NestedSteps
open LeanDev LeanDev.LLBCSharp
open LeanDev.ITree (EmptyE)
open LeanDev.Examples.SharedReborrowNeeded.Sharp (upd upd_spec hx)

/-- Computable discharge of `huniqInner` (no other copy of the inner loans outside `h`). -/
theorem uniqInner {Ω : State} {h : Hole} {ls : List Loan}
    (hb : ((Ω.update h (.lit .unit)).map fun Ω_c =>
      ls.all fun ℓ => !Ω_c.hasLoanShr ℓ && !Ω_c.hasLoanMut ℓ && !Ω_c.hasBorrowMut ℓ) = some Bool.true :=
      by decide) :
    ∀ Ω_c, Ω.update h (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ ls, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
  intro Ω_c hc ℓ' hmem
  rw [hc] at hb
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at hb
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hb ℓ' hmem
  exact ⟨State.not_containsLoanShr_of_hasLoanShr_false h₁, State.not_containsLoanMut_of_hasLoanMut_false h₂,
    State.not_containsBorrowMut_of_hasBorrowMut_false h₃⟩

def v₀ : Val := .pair (.loanShr 0 (.lit (.int 0))) (.lit (.int 1))

/-- `x ↦ loan^s 1 (loan^s 0 0, 1)`, `q ↦ borrow^s 0`, `p ↦ borrow^s 1`. -/
def Ω_n : State :=
  ((State.empty.set (.var "x") (.loanShr 1 v₀)).set (.var "q") (.borrowShr 0 .int)).set (.var "p")
    (.borrowShr 1 (.pair .int .int))

/-- (a) nested loan stays at `x`: `x ↦ loan^s 9 (loan^s 0 0, 1)`, `A{borrow^s 9, loan^s 1 (0, 1)}`. -/
theorem nested_fresh (k : ContITree EmptyE Unit) : ∃ Ω_r k_l, StateRelITree Ω_n Ω_r k k_l ∧
    Ω_r = (upd Ω_n hx (.loanShr 9 v₀)).pushAbs
      { absId := 20, regions := [], vals := [.borrowShr 9 (.pair .int .int), .loanShr 1 (.pair (.lit (.int 0)) (.lit (.int 1)))] } :=
  ⟨_, _, StateRelITree.reborrowSharedLoan (Ω_l := Ω_n) (Ω₁ := upd Ω_n hx (.loanShr 9 v₀))
    (Ω₂ := upd Ω_n hx (.loanShr 9 v₀)) (Ω₃ := upd Ω_n hx (.loanShr 9 v₀)) (k_r := k) (h_loan := hx)
    (ℓ₀ := 1) (ℓ₁ := 9) (v := v₀) (v_fresh := v₀) (absId := 20) (regions := [])
    (by decide) (.pair (.loanShr_fresh (.lit _)) (.lit _) (fun _ => Or.inl rfl))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner), rfl⟩

/-- (b) nested loan moved into the abstraction: `x ↦ loan^s 9 (0, 1)`, `A{borrow^s 9, loan^s 1 (loan^s 0 0, 1)}`. -/
theorem nested_keep (k : ContITree EmptyE Unit) : ∃ Ω_r k_l, StateRelITree Ω_n Ω_r k k_l ∧
    Ω_r = (upd Ω_n hx (.loanShr 9 (.pair (.lit (.int 0)) (.lit (.int 1))))).pushAbs
      { absId := 20, regions := [], vals := [.borrowShr 9 (.pair .int .int), .loanShr 1 v₀] } :=
  ⟨_, _, StateRelITree.reborrowSharedLoan (Ω_l := Ω_n)
    (Ω₁ := upd Ω_n hx (.loanShr 9 (.pair (.lit (.int 0)) (.lit (.int 1)))))
    (Ω₂ := upd Ω_n hx (.loanShr 9 (.pair (.lit (.int 0)) (.lit (.int 1)))))
    (Ω₃ := upd Ω_n hx (.loanShr 9 (.pair (.lit (.int 0)) (.lit (.int 1))))) (k_r := k) (h_loan := hx)
    (ℓ₀ := 1) (ℓ₁ := 9) (v := v₀) (v_keep := v₀) (absId := 20) (regions := [])
    (by decide) (.pair (.loanShr_keep (.lit _)) (.lit _) (fun _ => Or.inl rfl))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner), rfl⟩

def v₀split : Val := .pair (.loanShr 4 (.lit (.int 0))) (.lit (.int 1))
def hq : Hole := .id (.var "q")

/-- (c) split `0 ↦ (0, 4)` (`SharedReborrowSplit.lean`): `x ↦ loan^s 9 (loan^s 4 0, 1)`,
    `q ↦ borrow^s 4`, `A{borrow^s 9, loan^s 1 (loan^s 0 0, 1)}`. -/
theorem nested_split (k : ContITree EmptyE Unit) : ∃ Ω_r k_l, StateRelITree Ω_n Ω_r k k_l ∧
    Ω_r = (upd (upd Ω_n hx (.loanShr 9 v₀split)) hq (.borrowShr 4 .int)).pushAbs
      { absId := 20, regions := [], vals := [.borrowShr 9 (.pair .int .int), .loanShr 1 v₀] } :=
  ⟨_, _, StateRelITree.reborrowSharedLoan (Ω_l := Ω_n) (Ω₁ := upd Ω_n hx (.loanShr 9 v₀split))
    (Ω₂ := upd Ω_n hx (.loanShr 9 v₀split)) (k_r := k) (h_loan := hx)
    (ℓ₀ := 1) (ℓ₁ := 9) (v := v₀) (v_keep := v₀) (v_fresh := v₀split) (absId := 20) (regions := [])
    (by decide) (.pair (.loanShr_split_keep (ℓ_r := 4) (.lit _)) (.lit _) (fun _ => Or.inl rfl))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner)
    (hfreshSplits := by
      intro p hp
      have hp' : p = (0, 4) := by simpa using hp
      subst hp'
      exact State.freshLoan_of_hasLoan_false (by decide))
    (hneSplits := by decide)
    (hrewSplits := .cons (.step (.refl _) (h := hq) (by decide) upd_spec) (.nil _)), rfl⟩

def v_s : Val := .pair (.loanShr 2 (.lit (.int 42))) (.loanShr 3 (.lit (.int 7)))

/-- `x ↦ loan^s 1 (loan^s 2 42, loan^s 3 7)` with live borrows of both nested loans and of `1`. -/
def Ω_s : State :=
  (((State.empty.set (.var "x") (.loanShr 1 v_s)).set (.var "q2") (.borrowShr 2 .int)).set (.var "q3")
    (.borrowShr 3 .int)).set (.var "p") (.borrowShr 1 (.pair .int .int))

/-- (d) **sibling keep/fresh** (the Hook B counterexample shape): `loan^s 2` moves into the abstraction,
    `loan^s 3` stays at `x`: `x ↦ loan^s 9 (42, loan^s 3 7)`, `A{borrow^s 9, loan^s 1 (loan^s 2 42, 7)}`. -/
theorem sibling_keep_fresh (k : ContITree EmptyE Unit) : ∃ Ω_r k_l, StateRelITree Ω_s Ω_r k k_l ∧
    Ω_r = (upd Ω_s hx (.loanShr 9 (.pair (.lit (.int 42)) (.loanShr 3 (.lit (.int 7)))))).pushAbs
      { absId := 20, regions := [],
        vals := [.borrowShr 9 (.pair .int .int), .loanShr 1 (.pair (.loanShr 2 (.lit (.int 42))) (.lit (.int 7)))] } :=
  ⟨_, _, StateRelITree.reborrowSharedLoan (Ω_l := Ω_s)
    (Ω₁ := upd Ω_s hx (.loanShr 9 (.pair (.lit (.int 42)) (.loanShr 3 (.lit (.int 7))))))
    (Ω₂ := upd Ω_s hx (.loanShr 9 (.pair (.lit (.int 42)) (.loanShr 3 (.lit (.int 7))))))
    (Ω₃ := upd Ω_s hx (.loanShr 9 (.pair (.lit (.int 42)) (.loanShr 3 (.lit (.int 7))))))
    (k_r := k) (h_loan := hx) (ℓ₀ := 1) (ℓ₁ := 9) (v := v_s) (absId := 20) (regions := [])
    (by decide) (.pair (.loanShr_keep (.lit _)) (.loanShr_fresh (.lit _)) (fun _ => Or.inl rfl))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner), rfl⟩

/-- (e) **sibling fresh/fresh** (`q1 = &x.0; q2 = &x.1; p = &x`): both nested loans stay at `x`.
    Allowed by R2 (all nested loans on the physical side), ruled out by R1 and by the "single chain" R2'. -/
theorem sibling_fresh_fresh (k : ContITree EmptyE Unit) : ∃ Ω_r k_l, StateRelITree Ω_s Ω_r k k_l ∧
    Ω_r = (upd Ω_s hx (.loanShr 9 v_s)).pushAbs
      { absId := 20, regions := [],
        vals := [.borrowShr 9 (.pair .int .int), .loanShr 1 (.pair (.lit (.int 42)) (.lit (.int 7)))] } :=
  ⟨_, _, StateRelITree.reborrowSharedLoan (Ω_l := Ω_s) (Ω₁ := upd Ω_s hx (.loanShr 9 v_s))
    (Ω₂ := upd Ω_s hx (.loanShr 9 v_s)) (Ω₃ := upd Ω_s hx (.loanShr 9 v_s))
    (k_r := k) (h_loan := hx) (ℓ₀ := 1) (ℓ₁ := 9) (v := v_s) (v_fresh := v_s) (absId := 20) (regions := [])
    (by decide) (.pair (.loanShr_fresh (.lit _)) (.loanShr_fresh (.lit _)) (fun _ => Or.inl rfl))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner), rfl⟩

end LeanDev.Examples.SharedReborrowNeeded.NestedSteps

/-! ## §6 A program that R1 (`v.allLoansShr = []` on shared reborrows) genuinely rules out

```rust
fn nested_shr_loop2(b: bool) -> i32 {
    let x = (0, 1); let y = (2, 3);
    let q = &x.0;      // x ↦ loan^s 1 (loan^s 0 0, 1), q ↦ borrow^s 0
    let mut p = &x;    //                               p ↦ borrow^s 1
    let mut c = 0;
    loop {
        if c == 10 { break; }
        c = c + 1;
        if b { p = &x; continue; } else { p = &y; continue; }
    }
    (*p).1 + *q        // both `p` and `q` are live after the loop
}
```
Unlike §4 (whose `p` is dead after the loop, so an invariant may simply clear it), here every loop
invariant must keep **both** borrows live. The argument why R1 has no derivation:

1. `p` may point to `x` or to `y`. So in any invariant, `p` must borrow a loan `ℓ_p` lent by a region
   abstraction, which in turn borrows `x`'s and `y`'s (fresh) loans. Relating the loop head (where `p`
   borrows `x`'s loan `1`) to such an invariant must move `p`'s borrow into an abstraction.
2. The only rules that redirect a shared borrow into an abstraction while the loaned value stays in
   place are `reborrowSharedLoan` / `reborrowSharedBorrow` **on the loan `p` borrows**:
   - `moveValue` needs `hasOuterLoan = false`;
   - `freshMutLoan` + `toAbs` moves the whole of `x` under a `borrow^m` inside an abstraction. Then
     `p`'s loan sits under `x`'s mutable borrow on one path and under `y`'s on the other, so no common
     invariant exists (abstraction values cannot be coarsened through `loan^s`).
3. While `q` is live, `x`'s shared value contains a nested shared loan (the one `q` borrows, or the fresh
   one left at `x.0` by any reborrow of it, which is borrowed by the new abstraction). Removing it would
   require ending `q`'s borrow. So the value `v` under `p`'s loan always has `v.allLoansShr ≠ []`, and
   R1 blocks step 2.

Formally (below): the checker rejects the program (`nested2_rejected`). The loop head has
`v.allLoansShr = [0]` under every loan `p` can be reborrowed from (`nested2_head_blocks_R1`). An
invariant of the natural shape is reachable with **one nested `reborrowSharedLoan`** whose nested loan
stays at `x` (`loanShr_fresh`, allowed by R2, ruled out by R1): `nested2_start_inv`. The universal
statement "no R1 derivation exists" is left informal above: it is an induction over all `StateRelITree`
and `ReorgITree` constructors. -/

namespace LeanDev.Examples.SharedReborrowNeeded.Nested
open LeanDev LeanDev.LLBC Ergonomics

def decl2 : FunDecl := {
  name := "nested_shr_loop2"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, Q.decl, C.decl, COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [prefixL, looping bodyL,
    RET_V.assign_to ((P.deref.field Snd).copied.add Q.deref.copied), ret]
}

def prog2 : Prog := [decl2]

set_option maxHeartbeats 2000000 in
/-- **The executable borrow checker now accepts `nested_shr_loop2`** using nested `loanShr_fresh`
    shared reborrowing (which R1 would rule out). -/
theorem nested2_accepted :
    (LLBCSharp.synthesizeFunSemITree? (E := LeanDev.ITree.EmptyE) (fun _ _ => none)
      (LLBCSharp.toSymbolic prog2) (fun _ => none) (LLBCSharp.toSymbolic decl2)).isSome = Bool.true :=
  rfl

end LeanDev.Examples.SharedReborrowNeeded.Nested

namespace LeanDev.Examples.SharedReborrowNeeded.Nested2.Sharp
open LeanDev LeanDev.LLBCSharp
open LeanDev.ITree (EmptyE)
open LeanDev.Examples.SharedReborrowNeeded.Sharp (upd upd_spec hc hx hy)
open LeanDev.Examples.SharedReborrowNeeded.NestedSteps (uniqInner)

def sDecl : LLBCSharp.FunDecl := LLBCSharp.toSymbolic Nested.decl2
def sProg : LLBCSharp.Prog := LLBCSharp.toSymbolic Nested.prog2

def Ω_head : State :=
  match sDecl.initStateAuto? with
  | some (_, Ω₀) =>
    match evalStmtAutoITree? (E := EmptyE) [] 200 sProg (fun _ => none) (R := Unit) Ω₀ (LLBCSharp.toSymbolic Nested.prefixL) sDecl.retVar with
    | some ((_, Ω) :: _, _) => (runStateRelStep? Ω .eraseAllAnons).getD Ω
    | _ => State.empty
  | none => State.empty

/-- Value under `x`'s outer loan at the loop head: `(loan^s 0 0, 1)`. -/
def v₂ : Val := .pair (.loanShr 0 (.lit (.int 0))) (.lit (.int 1))

def Ω_start : State :=
  (((((((State.empty.set (.var "b") (.sym 0 .bool)).set (.var "c") (.lit (.int 0))).set (.var "cond")
    (.bot .bool)).set (.var "p") (.borrowShr 1 (.pair .int .int))).set (.var "q") (.borrowShr 0 .int)).set
    (.var "ret") (.bot .int)).set (.var "x") (.loanShr 1 v₂)).set (.var "y") (.pair (.lit (.int 2)) (.lit (.int 3)))

theorem Ω_head_eq : Ω_head = Ω_start := State.eq_of_stateBeq (by decide)

/-- **R1 blocks every shared reborrow of the loan `p` borrows at the loop head**: the loan sits at `x`
    and its value has a nested shared loan. -/
theorem nested2_head_blocks_R1 :
    Ω_start (.var "p") = some (.borrowShr 1 (.pair .int .int)) ∧
    ∀ ℓ₀ v, Ω_start.lookup hx = some (.loanShr ℓ₀ v) → ℓ₀ = 1 ∧ v.allLoansShr = [0] := by
  refine ⟨by decide, fun ℓ₀ v h => ?_⟩
  have h' : Ω_start.lookup hx = some (.loanShr 1 v₂) := by decide
  rw [h'] at h; injection h with h; injection h with h₁ h₂; subst h₁; subst h₂; exact ⟨rfl, rfl⟩

/-! ### An invariant of the natural shape, reached with one nested `reborrowSharedLoan`

`Ω_inv`: `x ↦ loan^s 5 (loan^s 0 σ10, σ11)` (the nested loan `0`, borrowed by `q`, stays at `x`),
`y ↦ loan^s 7 σ8`, `p ↦ borrow^s 3`, and `A12 {borrow^s 7, loan^s 2 σ9, borrow^s 5, loan^s 3 σ6}`.
This is the shape of §2's checker-computed invariant, plus the nested loan. -/

def pr : Ty := .pair .int .int
def vf₂ : Val := .pair (.loanShr 0 (.sym 10 .int)) (.sym 11 .int)
def Ω₁ : State := upd Ω_start hc (.sym 5 .int)
def Ω₁x : State := upd Ω₁ hx (.loanShr 5 vf₂)
def A10 : RegionAbs := { absId := 10, regions := [], vals := [.borrowShr 5 pr, .loanShr 1 (.pair (.lit (.int 0)) (.lit (.int 1)))] }
def Ω₂ : State := Ω₁x.pushAbs A10
def Ω₃ : State := Ω₂.substLoanFast 3 1
def Ω₄ : State := upd Ω₃ (.step (.abs 10 1) .loanShr) (.sym 6 pr)
def Ω₅ : State := upd Ω₄ hy (.loanShr 2 (.pair (.lit (.int 2)) (.lit (.int 3))))
def Ω₅y : State := upd Ω₅ hy (.loanShr 7 (.sym 8 pr))
def A11 : RegionAbs := { absId := 11, regions := [], vals := [.borrowShr 7 pr, .loanShr 2 (.pair (.lit (.int 2)) (.lit (.int 3)))] }
def Ω₆ : State := Ω₅y.pushAbs A11
def Ω₇ : State := upd Ω₆ (.step (.abs 11 1) .loanShr) (.sym 9 pr)
def A10f : RegionAbs := { absId := 10, regions := [], vals := [.borrowShr 5 pr, .loanShr 3 (.sym 6 pr)] }
def A11f : RegionAbs := { absId := 11, regions := [], vals := [.borrowShr 7 pr, .loanShr 2 (.sym 9 pr)] }
def A12 : RegionAbs :=
  { absId := 12, regions := [], vals := [.borrowShr 7 pr, .loanShr 2 (.sym 9 pr), .borrowShr 5 pr, .loanShr 3 (.sym 6 pr)] }
def Ω₈ : State := ((Ω₇.removeAbs A11f.absId).removeAbs A10f.absId).pushAbs A12

def Ω_inv : State :=
  ((((((((State.empty.set (.var "b") (.sym 0 .bool)).set (.var "c") (.sym 5 .int)).set (.var "cond")
    (.bot .bool)).set (.var "p") (.borrowShr 3 pr)).set (.var "q") (.borrowShr 0 .int)).set (.var "ret")
    (.bot .int)).set (.var "x") (.loanShr 5 vf₂)).set (.var "y") (.loanShr 7 (.sym 8 pr))).pushAbs A12

/-- **The nested reborrow (ruled out by R1, allowed by R2)**: `x ↦ loan^s 1 (loan^s 0 0, 1)` becomes
    `x ↦ loan^s 5 (loan^s 0 σ10, σ11)` plus `A10 {borrow^s 5, loan^s 1 (0, 1)}` (`loanShr_fresh` on `0`). -/
theorem n2step₂ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₁ Ω₂ k k_l :=
  ⟨_, StateRelITree.reborrowSharedLoan (Ω_l := Ω₁) (Ω₁ := Ω₁x) (Ω₂ := Ω₁x) (Ω₃ := Ω₁x)
    (k_r := k) (h_loan := hx) (ℓ₀ := 1) (ℓ₁ := 5) (v := v₂) (v_keep := .pair (.lit (.int 0)) (.lit (.int 1)))
    (v_fresh := vf₂) (absId := 10) (regions := []) (by decide)
    (.pair (.loanShr_fresh (.sym rfl (State.freshSym_of_hasSym_false (by decide))))
      (.sym rfl (State.freshSym_of_hasSym_false (by decide)))
      (fun σ => if h : σ = 11 then Or.inl (by subst h; rfl) else Or.inr (beq_eq_false_iff_ne.mpr h)))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)
    (huniqInner := uniqInner)⟩

theorem n2step₁ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω_start Ω₁ k k_l :=
  ⟨_, StateRelITree.toSymbolic (h := hc) (v := .lit (.int 0)) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.someHole rfl)⟩

theorem n2step₃ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₂ Ω₃ k k_l := by
  rw [Ω₃, State.substLoanFast_eq_substLoan]
  exact ⟨_, StateRelITree.substLoan (State.freshLoan_of_hasLoan_false (by decide))
    (State.validSubstLoan_of_validSubstLoanBool (by decide))⟩

theorem n2step₄ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₃ Ω₄ k k_l :=
  ⟨_, StateRelITree.toSymbolic (v := .pair (.lit (.int 0)) (.lit (.int 1))) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.noneHole rfl (.pair (.lit _) (.lit _)))⟩

theorem n2step₅ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₄ Ω₅ k k_l :=
  ⟨_, StateRelITree.freshSharedLoan (h := .id (.var "y")) (v := .pair (.lit (.int 2)) (.lit (.int 3)))
    (ℓ := 2) (by decide) (State.freshLoan_of_hasLoan_false (by decide)) upd_spec⟩

theorem n2step₆ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₅ Ω₆ k k_l :=
  ⟨_, StateRelITree.reborrowSharedLoan (Ω_l := Ω₅) (Ω₁ := Ω₅y) (Ω₂ := Ω₅y) (Ω₃ := Ω₅y)
    (k_r := k) (h_loan := hy) (ℓ₀ := 2) (ℓ₁ := 7) (v := .pair (.lit (.int 2)) (.lit (.int 3)))
    (v_keep := .pair (.lit (.int 2)) (.lit (.int 3))) (v_fresh := .sym 8 pr) (absId := 11) (regions := [])
    (by decide) (.sym rfl (State.freshSym_of_hasSym_false (by decide)))
    (State.freshLoan_of_hasLoan_false (by decide)) (State.freshAbsId_of_hasAbsId_false (by decide))
    upd_spec (State.not_containsLoanShr_of_hasLoanShr_false (by decide)) (.refl _) (.someHole rfl)⟩

theorem n2step₇ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₆ Ω₇ k k_l :=
  ⟨_, StateRelITree.toSymbolic (v := .pair (.lit (.int 2)) (.lit (.int 3))) (by decide) rfl
    (State.freshSym_of_hasSym_false (by decide)) upd_spec (.noneHole rfl (.pair (.lit _) (.lit _)))⟩

theorem n2step₈ (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω₇ Ω₈ k k_l :=
  ⟨_, StateRelITree.mergeAbs (A₀ := A11f) (A₁ := A10f) (A := A12) (by decide) (by decide) (by decide)
    (.mk (MergeAbs.union A11f A10f 12)) (hfreshAbs := State.freshAbsId_of_hasAbsId_false (by decide))
    (hnoDupShr := fun ℓ h₁ h₂ => by
      simp only [A10f, A12, RegionAbs.containsBorrowShrRes, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false, Bool.false_or, beq_iff_eq] at h₁ h₂
      subst h₁; simp at h₂)
    (hnoDupMut := fun ℓ h₁ _ => by simp [A11f, RegionAbs.containsLoanMut, Val.containsLoanMut] at h₁)
    (hnoUncancMut := fun ℓ h₁ _ => by simp [A11f, RegionAbs.containsLoanMut, Val.containsLoanMut] at h₁)⟩

theorem Ω₈_eq : Ω₈ = Ω_inv := State.eq_of_stateBeq (by decide)

/-- **The loop head of `nested_shr_loop2` is related to the natural invariant `Ω_inv`**, by a derivation
    whose only non-core shared reborrow is `n2step₂` (nested loan `0` kept at `x`). -/
theorem nested2_start_inv (k : ContITree EmptyE Unit) : ∃ k_l, StateRelITree Ω_start Ω_inv k k_l := by
  obtain ⟨k₇, h₈⟩ := n2step₈ k
  obtain ⟨k₆, h₇⟩ := n2step₇ k₇
  obtain ⟨k₅, h₆⟩ := n2step₆ k₆
  obtain ⟨k₄, h₅⟩ := n2step₅ k₅
  obtain ⟨k₃, h₄⟩ := n2step₄ k₄
  obtain ⟨k₂, h₃⟩ := n2step₃ k₃
  obtain ⟨k₁, h₂⟩ := n2step₂ k₂
  obtain ⟨k₀, h₁⟩ := n2step₁ k₁
  rw [← Ω₈_eq]
  exact ⟨k₀, h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans (h₇.trans h₈))))))⟩

end LeanDev.Examples.SharedReborrowNeeded.Nested2.Sharp
