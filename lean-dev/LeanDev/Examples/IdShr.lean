import LeanDev.Examples.Utils

namespace LeanDev.LLBC.IdShr
open LeanDev.LLBC Ergonomics

/-!
## Example: `id_shr` (Shared Reference Identity & Caller Field Reborrow)

```rust
fn id_shr<'a>(p: &'a (i32, i32)) -> &'a (i32, i32) {
    p
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let x = id_shr(move py);
    let z = &((*x).0);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def RET_ID : TypedVar := Var.of "ret" (.ref 0 (.pair .int .int))

def idShrDecl : FunDecl := {
  name := "id_shr"
  regions := [0]
  params := [P.decl]
  locals := []
  retVar := RET_ID
  retTy := .ref 0 (.pair .int .int)
  body := seq [
    RET_ID.assign_to P.moved,
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, X.decl, Z.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call X "id_shr" [PY.moved],
    Z.assign_to ((X.deref.field Fst).borrowed Shr),
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [idShrDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem idShrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic idShrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair idShrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

/-! ### Concrete Non-Vacuity Inhabitation for `id_shr` (`idShrDecl_wellTypedInput_inhabited`) -/

private abbrev τ_pair : LLBCSharp.Ty := .pair .int .int
private abbrev v₁₂ : LLBCSharp.Val := .pair (.lit (.int 1)) (.lit (.int 2))
private abbrev hv₁₂ : HLLC.Val := .pair (.lit (.int 1)) (.lit (.int 2))

private def idShrS₀ : LLBCSharp.EnvState :=
  ((LLBCSharp.EnvState.empty.set (.var "y") (.bot τ_pair)).set
    (.var "p") (.bot (.ref 0 τ_pair))).set (.var "ret") (.bot (.ref 0 τ_pair))

private theorem idShrS₀_wf : idShrS₀.WF := by
  refine ((LLBCSharp.EnvState.WF.empty.set_bot (.var "y") τ_pair
    (fun _ hw => by simp [LLBCSharp.EnvState.empty] at hw)).set_bot (.var "p") (.ref 0 τ_pair)
    (fun _ hw => by simp [LLBCSharp.EnvState.set, LLBCSharp.EnvState.empty, LLBCSharp.State.set_apply] at hw)).set_bot
    (.var "ret") (.ref 0 τ_pair) (fun _ hw ℓ => ?_)
  simp only [LLBCSharp.EnvState.set, LLBCSharp.EnvState.empty, LLBCSharp.State.set_apply] at hw
  repeat (split at hw; · cases hw; exact ⟨rfl, rfl⟩)
  simp at hw

private def idShrS_conc : LLBCSharp.EnvState :=
  let Ω₁ := (idShrS₀.Ω.set (.var "y") v₁₂).set (.unnamed 1) (.bot τ_pair)
  let ρ₁ : LLBCSharp.HLLCEnv := [(LLBCSharp.progVar "y", hv₁₂)]
  let Ω₂ := ((Ω₁.set (.var "y") (.loanShr 0 v₁₂)).set (.var "p") (.borrowShr 0 τ_pair)).set
    (.unnamed 2) (.bot (.ref 0 τ_pair))
  let ρ₂ := ρ₁.setOpt (LLBCSharp.progVar "p") (some hv₁₂)
  LLBCSharp.EnvState.ofState Ω₂ ρ₂

private theorem idShrS_conc_wf : idShrS_conc.WF := by
  have hstep₁ : LLBCSharp.StepEvalStmtEnv .llbc [] 1 idShrS₀
      (.assign (.var "y" τ_pair) (.op (.pair (.lit (.int 1)) (.lit (.int 2)))))
      (.done .unit (LLBCSharp.EnvState.ofState
        ((idShrS₀.Ω.set (.var "y") v₁₂).set (.unnamed 1) (.bot τ_pair))
        [(LLBCSharp.progVar "y", hv₁₂)])) :=
    .assign (.op (.pair (.const (.int 1)) (.const (.int 2)) (by intro _ h _; cases h)))
      (LLBCSharp.resolvePlace_of_resolvePlace? (h := .id (.var "y")) (by decide))
      (by decide) rfl rfl (by decide)
      (.isBot rfl (.active (by decide) rfl (.pair (.lit (.int 1) _) (.lit (.int 2) _))))
  have hWF₁ := LLBCSharp.StepEvalStmtEnv.preserves_wf idShrS₀_wf hstep₁
  let S₁ := LLBCSharp.EnvState.ofState
    ((idShrS₀.Ω.set (.var "y") v₁₂).set (.unnamed 1) (.bot τ_pair)) [(LLBCSharp.progVar "y", hv₁₂)]
  have hrv₂ : LLBCSharp.EvalRvalEnv .llbc S₁ (.sharedBorrow (.var "y" τ_pair)) (.borrowShr 0 τ_pair)
      (S₁.stepTo (S₁.Ω.set (.var "y") (.loanShr 0 v₁₂)) S₁.ρ) :=
    .sharedBorrow (v := v₁₂)
      (LLBCSharp.resolvePlace_of_resolvePlace? (h := .id (.var "y")) (by decide)) rfl rfl
      (Or.inr ⟨(fun _ _ h => by cases h),
        LLBCSharp.State.freshLoan_of_hasLoan_false (Ω := S₁.Ω) (ℓ := 0) (by decide), rfl⟩) rfl
  have hstep₂ := LLBCSharp.StepEvalStmtEnv.assign (m := .llbc) (prog := []) (n := 0)
    (p := .var "p" (.ref 0 τ_pair)) (v_p := .bot (.ref 0 τ_pair)) (u := 2) hrv₂
    (LLBCSharp.resolvePlace_of_resolvePlace? (h := .id (.var "p")) (by decide))
    rfl (by decide) rfl (by decide)
    (.isBot rfl (.active rfl rfl
      (.borrowShr τ_pair _ (w := v₁₂) (by decide) (.pair (.lit (.int 1)) (.lit (.int 2))))))
  exact LLBCSharp.StepEvalStmtEnv.preserves_wf hWF₁ hstep₂

private theorem idShrS_conc_apply (id : LLBCSharp.Ident) :
    idShrS_conc.Ω id =
      if id == .unnamed 2 then some (.bot (.ref 0 τ_pair))
      else if id == .var "p" then some (.borrowShr 0 τ_pair)
      else if id == .var "y" then some (.loanShr 0 v₁₂)
      else if id == .unnamed 1 then some (.bot τ_pair)
      else if id == .var "ret" then some (.bot (.ref 0 τ_pair))
      else none := by
  simp only [idShrS_conc, idShrS₀, LLBCSharp.EnvState.ofState, LLBCSharp.EnvState.set,
    LLBCSharp.EnvState.empty, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply]
  repeat (split; · rfl)
  simp_all

private theorem idShrS_conc_isConcrete : idShrS_conc.Ω.isConcrete := by
  refine ⟨rfl, fun id v h => ?_⟩
  rw [idShrS_conc_apply] at h
  repeat (split at h; · cases h; rfl)
  cases h

private def idShrSub : LLBCSharp.IdSubst :=
  { loan := (· + 1), sym := (· + 1), absId := (· + 1), unnamed := (· + 3), var := id }

private theorem idShrSub_inj : idShrSub.Injective :=
  { loan := fun _ _ h => Nat.add_right_cancel h
    sym := fun _ _ h => Nat.add_right_cancel h
    absId := fun _ _ h => Nat.add_right_cancel h
    unnamed := fun _ _ h => Nat.add_right_cancel h
    var := Function.injective_id }

private def idShrFrame (ℓ_ext : LLBCSharp.Loan) : LLBCSharp.State :=
  (((LLBCSharp.State.empty.set (.unnamed 1) (.bot τ_pair)).set
    (.var "y") (.loanShr 0 v₁₂)).set (.unnamed 2) (.bot (.ref 0 τ_pair))).pushAbs
    { absId := 0, regions := [0], vals := [.borrowShr 0 τ_pair, .loanShr (ℓ_ext + 1) (.sym 0 τ_pair)] }

private def idShrInit (id₀ : LLBCSharp.AbsId) (ℓ_ext ℓ_in : LLBCSharp.Loan)
    (σ_in : LLBCSharp.SymId) : LLBCSharp.State :=
  ((LLBCSharp.State.empty.set (.var "p") (.borrowShr ℓ_in τ_pair)).set
    (.var "ret") (.bot (.ref 0 τ_pair))).pushAbs
    { absId := id₀, regions := [0], vals := [.borrowShr ℓ_ext τ_pair, .loanShr ℓ_in (.sym σ_in τ_pair)] }

private theorem idShr_initSym_inv
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val}
    {paramVals : List LLBCSharp.Val} {Ω₀ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl idShrDecl) absIds A_ext paramVals Ω₀) :
    ∃ id₀ ℓ_ext ℓ_in σ_in, ℓ_in ≠ ℓ_ext ∧ Ω₀ = idShrInit id₀ ℓ_ext ℓ_in σ_in := by
  cases hinit with
  | mk hlen _ hext hparams hdisj hA_in _ _ =>
    rcases absIds with _ | ⟨id₀, _ | _⟩
    · simp [idShrDecl, LLBCSharp.toSymbolicFunDecl] at hlen
    · cases hext with
      | cons heh het _ =>
        cases het
        cases heh with
        | symbolic hnb => cases hnb
        | @shared _ _ ℓ_ext _ _ =>
          cases hparams with
          | cons hph hpt _ =>
            cases hpt
            cases hph with
            | symbolic hnb => cases hnb
            | @shared _ _ σ_in ℓ_in _ _ _ =>
              have hne : ℓ_in ≠ ℓ_ext := by
                intro heq; subst heq
                have hd := (hdisj ℓ_in ⟨0, .borrowShr ℓ_in (LLBCSharp.toSymbolicTy (Ty.int.pair Ty.int)),
                  by simp, by simp [LLBCSharp.Val.containsLoan]⟩).1
                simp [LLBCSharp.Val.containsLoan] at hd
              refine ⟨id₀, ℓ_ext, ℓ_in, σ_in, hne, ?_⟩
              subst hA_in; rfl
    · simp [idShrDecl, LLBCSharp.toSymbolicFunDecl] at hlen

private theorem idShr_not_init_borrowMut {id₀ ℓ_ext ℓ_in σ_in ℓ} :
    ¬ (idShrInit id₀ ℓ_ext ℓ_in σ_in).containsBorrowMut ℓ := by
  rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
  · simp only [idShrInit, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
    repeat (split at hid; · cases hid; cases hc)
    cases hid
  · simp only [idShrInit, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
    subst hA; simp [LLBCSharp.RegionAbs.containsBorrowMut, LLBCSharp.Val.containsBorrowMut] at hc

private theorem idShr_callFrameSubst {id₀ ℓ_ext ℓ_in σ_in} (hne : ℓ_in ≠ ℓ_ext) :
    LLBCSharp.CallFrameSubst idShrSub (idShrInit id₀ ℓ_ext ℓ_in σ_in) (idShrFrame ℓ_ext) where
  inj := idShrSub_inj
  var_eq := rfl
  freshSym σ := by
    rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
    · simp only [idShrFrame, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
      repeat (split at hid; · cases hid; cases hc)
      cases hid
    · simp only [idShrFrame, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
      subst hA; simp [idShrSub, LLBCSharp.RegionAbs.containsSym, LLBCSharp.Val.containsSym] at hc
  freshAbsId a := by
    rintro ⟨A, hA, hid⟩
    simp [idShrFrame, idShrSub, LLBCSharp.State.pushAbs] at hA hid
    subst hA; exact Nat.succ_ne_zero a hid.symm
  freshUnnamed u := by
    simp only [idShrFrame, idShrSub, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply]
    have h2 : (LLBCSharp.Ident.unnamed (u + 3) == .unnamed 2) = false := beq_false_of_ne (fun h => by injection h with h; nomatch h)
    have h1 : (LLBCSharp.Ident.unnamed (u + 3) == .unnamed 1) = false := beq_false_of_ne (fun h => by injection h with h; nomatch h)
    simp [h2, h1]
  disj_var x := by
    by_cases hx : x = "y"
    · subst hx; exact .inr (by simp [idShrInit, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply])
    · exact .inl (by simp [idShrFrame, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply, hx])
  extBorrow ℓ hnf := by
    have hℓ : ℓ = ℓ_ext := by
      rcases Classical.not_not.mp hnf with ⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩
      · simp only [idShrFrame, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
        repeat (split at hid; · cases hid; simp [idShrSub, LLBCSharp.Val.containsLoan] at hc)
        cases hid
      · simp only [idShrFrame, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
        subst hA
        simp only [idShrSub, LLBCSharp.RegionAbs.containsLoan, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, LLBCSharp.Val.containsLoan, beq_iff_eq] at hc
        rcases hc with h0 | heq
        · exact False.elim (Nat.succ_ne_zero ℓ h0)
        · exact Nat.add_right_cancel heq
    subst hℓ
    let A₀ : LLBCSharp.RegionAbs := { absId := id₀, regions := [0], vals := [.borrowShr ℓ τ_pair, .loanShr ℓ_in (.sym σ_in τ_pair)] }
    refine ⟨.inr (.inr ⟨A₀, by simp [A₀, idShrInit, LLBCSharp.State.pushAbs],
      by simp [A₀, LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes]⟩),
      ?_, ?_, (· = ℓ_in), Ne.symm hne, ?_, ?_, ?_⟩
    · rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
      · simp only [idShrInit, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
        repeat (split at hid; · cases hid; cases hc)
        cases hid
      · simp [idShrInit, LLBCSharp.State.pushAbs, LLBCSharp.RegionAbs.containsLoanMut] at hA hc
        subst hA; simp [LLBCSharp.Val.containsLoanMut] at hc
    · rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
      · simp only [idShrInit, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
        repeat (split at hid; · cases hid; cases hc)
        cases hid
      · simp only [idShrInit, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
        subst hA; simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr, hne.symm] at hc
    · intro x w ℓ' hw hc
      simp only [idShrInit, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hw
      split at hw
      · cases hw; cases hc
      · split at hw
        · cases hw; simpa [LLBCSharp.Val.containsLoan] using hc
        · cases hw
    · intro id w hw
      simp only [idShrInit, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hw
      repeat (split at hw; · cases hw; trivial)
      cases hw
    · intro A hA w hw
      simp only [idShrInit, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
      subst hA
      rcases List.mem_cons.mp hw with rfl | hw
      · trivial
      · rcases List.mem_singleton.mp hw with rfl; exact ⟨(fun _ _ hc => by cases hc), trivial⟩
  noLoanShr_f_of_borrowMut _ hb := False.elim (idShr_not_init_borrowMut (hb.mpr rfl))
  noLoanMut_f_of_borrowShrRes _ _ := by
    rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
    · simp only [idShrFrame, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
      repeat (split at hid; · cases hid; cases hc)
      cases hid
    · simp only [idShrFrame, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
      subst hA; simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut] at hc
  noBorrowMut_f _ _ := by
    rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
    · simp only [idShrFrame, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
      repeat (split at hid; · cases hid; cases hc)
      cases hid
    · simp only [idShrFrame, LLBCSharp.State.pushAbs, LLBCSharp.State.set_abs, LLBCSharp.State.empty_abs, List.nil_append, List.mem_singleton] at hA
      subst hA; simp [LLBCSharp.RegionAbs.containsBorrowMut, LLBCSharp.Val.containsBorrowMut] at hc
  noBorrowShrRes_f_of_borrowMut _ hb := False.elim (idShr_not_init_borrowMut (hb.mpr rfl))

/-- Concrete non-vacuity witness: `id_shr` has a well-typed concrete input state (`p = &y` where `y = (1, 2)`). -/
theorem idShrDecl_wellTypedInput_inhabited :
    ∃ Ω_llbc : LLBC.State, WellTypedInput idShrDecl Ω_llbc := by
  refine ⟨LLBCSharp.ofSymbolicState idShrS_conc.Ω, LLBCSharp.φ_top, idShrS_conc,
    fun sv hsv => LLBCSharp.φ_top_of_frame_ne_zero sv (by omega),
    LLBCSharp.StackRel.ofSymbolicState idShrS_conc_isConcrete, idShrS_conc_wf, ?_⟩
  intro absIds A_ext paramVals Ω₀ hinit
  obtain ⟨id₀, ℓ_ext, ℓ_in, σ_in, hne, rfl⟩ := idShr_initSym_inv hinit
  refine ⟨idShrFrame ℓ_ext, idShrSub, idShr_callFrameSubst hne,
    LLBCSharp.IdSubst.OrderPreserving.of_var_id_strictMono rfl (fun _ _ h => Nat.add_lt_add_right h 3),
    fun id w hid hb => ?_, ?_⟩
  · simp only [idShrFrame, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply] at hid
    repeat (split at hid; · cases hid; first | rfl | cases hb)
    cases hid
  let A_reb : LLBCSharp.RegionAbs :=
    { absId := 0, regions := [0], vals := [.borrowShr 0 τ_pair, .loanShr (ℓ_ext + 1) (.sym 0 τ_pair)] }
  let A_in : LLBCSharp.RegionAbs :=
    { absId := id₀ + 1, regions := [0], vals := [.borrowShr (ℓ_ext + 1) τ_pair, .loanShr (ℓ_in + 1) (.sym (σ_in + 1) τ_pair)] }
  let Ω₁ := idShrS_conc.Ω.set (.var "p") (.borrowShr (ℓ_ext + 1) τ_pair)
  let Ω₂ := (Ω₁.pushAbs A_reb).set (.var "p") (.borrowShr (ℓ_in + 1) τ_pair)
  have hstep := LLBCSharp.StateRelEnv.frame_sharedBorrow_arg
    (S := idShrS_conc) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (h_loan := .id (.var "y")) (h := .id (.var "p"))
    (ℓ₀ := 0) (ℓ_ext := ℓ_ext + 1) (ℓ_in := ℓ_in + 1) (v_shr := v₁₂) (σ_ext := 0) (σ_in := σ_in + 1)
    (τ := τ_pair) (absId_reb := 0) (absId_in := id₀ + 1) (ρ := 0) (r_reb := [0]) (r_in := [0])
    rfl rfl rfl rfl rfl rfl
    (by
      rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, _⟩)
      · rw [idShrS_conc_apply] at hid; repeat (split at hid; · cases hid; simp [LLBCSharp.Val.containsLoan] at hc)
        cases hid
      · cases hA)
    (by
      rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, _⟩)
      · rw [idShrS_conc_apply] at hid; repeat (split at hid; · cases hid; cases hc)
        cases hid
      · cases hA)
    (LLBCSharp.State.FreshAbsId.of_abs_nil rfl 0) rfl
    (by
      rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
      · simp only [Ω₁, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, idShrS_conc_apply] at hid
        split at hid
        · cases hid; simp [LLBCSharp.Val.containsLoan] at hc; exact hne hc
        · repeat (split at hid; · cases hid; simp [LLBCSharp.Val.containsLoan] at hc)
          cases hid
      · change A ∈ [A_reb] at hA; rw [List.mem_singleton] at hA; subst hA
        simp only [A_reb, LLBCSharp.RegionAbs.containsLoan, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, LLBCSharp.Val.containsLoan, beq_iff_eq] at hc
        rcases hc with h0 | heq
        · exact Nat.succ_ne_zero ℓ_in h0
        · exact hne (Nat.add_right_cancel heq))
    (by
      rintro (⟨id, v, hid, hc⟩ | ⟨A, hA, hc⟩)
      · simp only [Ω₁, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply, idShrS_conc_apply] at hid
        repeat (split at hid; · cases hid; cases hc)
        cases hid
      · change A ∈ [A_reb] at hA; rw [List.mem_singleton] at hA; subst hA
        simp [A_reb, LLBCSharp.RegionAbs.containsSym, LLBCSharp.Val.containsSym] at hc)
    (by
      rintro ⟨A, hA, hid⟩
      change A ∈ [A_reb] at hA; rw [List.mem_singleton] at hA; subst hA
      exact Nat.succ_ne_zero id₀ hid.symm)
    rfl
  obtain ⟨⟨_, hrel_env⟩, _⟩ := hstep
  have heq : Ω₂.pushAbs A_in =
      (idShrFrame ℓ_ext).union ((idShrInit id₀ ℓ_ext ℓ_in σ_in).applySubst idShrSub) := by
    rw [idShrInit, LLBCSharp.State.applySubst_pushAbs, LLBCSharp.State.applySubst_set idShrSub_inj,
      LLBCSharp.State.applySubst_set idShrSub_inj, LLBCSharp.State.applySubst_empty idShrSub_inj]
    apply LLBCSharp.State.ext
    · intro id
      simp only [Ω₂, Ω₁, idShrFrame, idShrSub, LLBCSharp.IdSubst.applyIdent, id_eq, LLBCSharp.Val.applySubst,
        LLBCSharp.State.union_apply, LLBCSharp.State.pushAbs_apply, LLBCSharp.State.set_apply,
        LLBCSharp.State.empty_apply, idShrS_conc_apply]
      by_cases hr : id = .var "ret"
      · subst hr; rfl
      · by_cases hp : id = .var "p"
        · subst hp; simp
        · simp only [beq_false_of_ne hr, beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]; rfl
    · rfl
  exact heq ▸ hrel_env.toStateRel

/-- Concrete non-vacuity corollary: `id_shr` has a concrete input state from which `prog_adequacy`
    guarantees `LLBCSafe`. -/
theorem idShrDecl_safe_inhabited :
    ∃ Ω_llbc : LLBC.State, WellTypedInput idShrDecl Ω_llbc ∧ LLBCSafe prog Ω_llbc idShrDecl.body := by
  obtain ⟨Ω_llbc, hwt⟩ := idShrDecl_wellTypedInput_inhabited
  exact ⟨Ω_llbc, hwt, (prog_adequacy idShrDecl (by simp [prog]) hwt).1⟩

def example_id_shr : IO Unit := printExample "id_shr" prog prog_hllc

end LeanDev.LLBC.IdShr
