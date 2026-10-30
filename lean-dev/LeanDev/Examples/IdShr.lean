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

end LeanDev.LLBC.IdShr

namespace LeanDev.LLBCSharp.IdShrProof
open LeanDev.LLBCSharp
open LeanDev.LLBC.IdShr (idShrDecl mainDecl prog)

private theorem freshLoan_of_check {Ω : State} {ℓ : Loan}
    (h : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun (_, v) => !v.containsLoan ℓ) &&
          Ω.abs.all (fun A => !A.containsLoan ℓ)) = true) :
    Ω.FreshLoan ℓ := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAv⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
    have := h.1 (id, v) hmem
    simp [hv] at this
  · have := h.2 A hA
    simp [hAv] at this

private theorem freshSym_of_check {Ω : State} {σ : SymId}
    (h : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun (_, v) => !v.containsSym σ) &&
          Ω.abs.all (fun A => !A.containsSym σ)) = true) :
    Ω.FreshSym σ := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAv⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
    have := h.1 (id, v) hmem
    simp [hv] at this
  · have := h.2 A hA
    simp [hAv] at this

private theorem validSubstLoan_of_check {Ω : State} {ℓ : Loan}
    (h : (((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun (_, v) => v.containsLoanShr ℓ) ||
           Ω.abs.any (fun A => A.containsLoanShr ℓ)) &&
          (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun (_, v) => !v.containsLoanMut ℓ && !v.containsBorrowMut ℓ) &&
          Ω.abs.all (fun A => !A.containsLoanMut ℓ && !A.containsBorrowMut ℓ)) = true) :
    Ω.ValidSubstLoan ℓ := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hshr, hmut_env⟩, hmut_abs⟩
  refine Or.inr ⟨?_, ?_, ?_⟩
  · rcases hshr with ⟨⟨id, v⟩, hmem, hv⟩ | ⟨A, hA, hAv⟩
    · exact Or.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem, hv⟩
    · exact Or.inr ⟨A, hA, hAv⟩
  · rintro (⟨id, v, hget, hv⟩ | ⟨A, hA, hAv⟩)
    · have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hget
      have := (hmut_env (id, v) hmem).1; simp [hv] at this
    · have := (hmut_abs A hA).1; simp [hAv] at this
  · rintro (⟨id, v, hget, hv⟩ | ⟨A, hA, hAv⟩)
    · have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hget
      have := (hmut_env (id, v) hmem).2; simp [hv] at this
    · have := (hmut_abs A hA).2; simp [hAv] at this

private theorem not_containsBorrowShrRes_of_check {Ω : State} {ℓ : Loan}
    (h : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun (_, v) => !v.containsBorrowShrRes ℓ) &&
          Ω.abs.all (fun A => !A.containsBorrowShrRes ℓ)) = true) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  rintro (⟨id, v, hget, hv⟩ | ⟨A, hA, hAv⟩)
  · have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hget
    have := h.1 (id, v) hmem; simp [hv] at this
  · have := h.2 A hA; simp [hAv] at this

private theorem symEval_seq_unit {prog : Prog} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
    (h₀ : SymEvalStmt prog Ω₀ s₀ [(.unit, Ω₁)])
    (h₁ : SymEvalStmt prog Ω₁ s₁ S) :
    SymEvalStmt prog Ω₀ (.seq s₀ s₁) S := by
  refine .seq h₀ ?_
  have hc := SymEvalCont.consUnit h₁ (.nil s₁)
  simpa using hc

theorem idShrDecl_borrowChecks :
    BorrowChecks (toSymbolic prog) (toSymbolic idShrDecl) := by
  let fd := toSymbolic idShrDecl
  let A_ext : RegionVar → List Val := fun ρ => if ρ == 0 then [.borrowShr 0] else []
  let A_out_p : RegionVar → List Val := fun ρ => if ρ == 0 then [.loanShr 1 (.sym 0 (.pair .int .int))] else []
  let paramVals : List Val := [.borrowShr 1]
  let Ω₀ := fd.initSymState paramVals
    (([0].zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_p ρ }))
  have hinit : InitSym fd [0] A_ext paramVals Ω₀ := by
    refine .mk rfl (by decide) ?_ ?_ ?_ rfl (by decide) (by decide)
    · have hext1 : InitExtern State.empty (.ref 0 (.pair .int .int)) A_ext :=
        .shared rfl (freshLoan_of_check (by decide))
      simpa [fd, idShrDecl, toSymbolicFunDecl, LLBC.IdShr.P, toSymbolicVarTy, toSymbolicTy] using
        InitExternList.cons hext1 InitExternList.nil (by intro ℓ _ ⟨_, _, hw, _⟩; exact List.not_mem_nil hw)
    · have hproj1 : ProjOutput State.empty (.ref 0 (.pair .int .int)) (.borrowShr 1) A_out_p :=
        .shared rfl (freshSym_of_check (by decide)) (freshLoan_of_check (by decide))
      have hprojList : ProjOutputList State.empty [.ref 0 (.pair .int .int)] paramVals (fun ρ => A_out_p ρ ++ []) :=
        ProjOutputList.cons hproj1 ProjOutputList.nil
          ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; exact List.not_mem_nil hw⟩,
           fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; exact List.not_mem_nil hw⟩⟩
      simpa [fd, idShrDecl, toSymbolicFunDecl, LLBC.IdShr.P, toSymbolicVarTy, toSymbolicTy] using hprojList
    · intro ℓ ⟨ρ, w, hw, hloan⟩
      simp only [A_ext] at hw
      by_cases hρ : ρ = 0
      · subst hρ; simp at hw; subst hw; simp [Val.containsLoan] at hloan; subst hloan
        refine ⟨rfl, ?_⟩
        rintro ⟨ρ', w', hw', h'⟩
        by_cases hρ' : ρ' = 0
        · subst hρ'; simp [A_out_p] at hw'; subst hw'; simp [Val.containsLoan] at h'
        · simp [A_out_p, beq_iff_eq, hρ'] at hw'
      · rw [ite_eq_right (by simp [hρ])] at hw; exact False.elim (List.not_mem_nil hw)
  let Ω₁_step := (Ω₀.set (.var "p") (.bot (.ref 0 (.pair .int .int))))
  let Ω' := ((Ω₁_step.set (.var "ret") (.borrowShr 1)).set (.unnamed 0) (.bot (.ref 0 (.pair .int .int))))
  have heval : SymEvalStmt (toSymbolic prog) Ω₀ fd.body [(.ret, Ω')] := by
    have hbody : fd.body = Stmt.seq (Stmt.seq Stmt.skip (.assign (.var "ret" (.ref 0 (.pair .int .int))) (.op (.move (.var "p" (.ref 0 (.pair .int .int))))))) .ret := rfl
    rw [hbody]
    refine symEval_seq_unit (symEval_seq_unit (.skip Ω₀) ?_) (.ret Ω')
    refine .assign
      (.op (.move (.base (by dsimp [Ω₀, fd, idShrDecl, toSymbolicFunDecl, LLBC.IdShr.P, LLBC.IdShr.RET_ID, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
        (by decide) (by decide) rfl rfl))
      (.base (by dsimp [Ω₁_step, Ω₀, fd, idShrDecl, toSymbolicFunDecl, LLBC.IdShr.P, LLBC.IdShr.RET_ID, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  let A_out_ret : RegionVar → List Val := fun ρ => if ρ == 0 then [.loanShr 2 (.sym 1 (.pair .int .int))] else []
  let A_sig : List RegionAbs := ([0].zip fd.regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ })
  let Ω₁ := fd.finalSymState (.borrowShr 2) A_sig
  have hfinal : FinalSym fd [0] A_ext Ω₀ Ω' Ω₁ := by
    refine .mk ?_ ?_ rfl
    · exact .shared rfl (freshSym_of_check (by decide)) (freshLoan_of_check (by decide))
    · exact .shared rfl (freshSym_of_check (by decide)) (freshLoan_of_check (by decide))
  have hrel : StateRel Ω' Ω₁ := by
    have h1 : StateRel Ω' ((Ω'.erase (.unnamed 0)).pushAbsList []) :=
      .toAbs (v := .bot (.ref 0 (.pair .int .int))) (by decide) (.empty rfl) (by decide) (by intro _ h; cases h)
    let Ω_s1 := ((Ω'.erase (.unnamed 0)).pushAbsList [])
    let Ω_s2 := Ω_s1.updateAbsVals 0 [.borrowShr 0, .loanShr 1 (.sym 1 (.pair .int .int))]
    have h2 : StateRel Ω_s1 Ω_s2 :=
      .toSymbolic (h := .step (.abs 0 1) .loanShr) (v := .sym 0 (.pair .int .int)) (σ := 1) (τ := .pair .int .int)
        (by decide) rfl (freshSym_of_check (by decide)) rfl rfl rfl (by decide)
    let Ω_s3 := Ω_s2.substLoan 2 1
    have h3 : StateRel Ω_s2 Ω_s3 :=
      .substLoan (freshLoan_of_check (by decide)) (validSubstLoan_of_check (by decide))
    have h4 : StateRel Ω_s3 Ω₁ := by
      have hp : StateRel Ω_s3 (Ω_s3.updateAbsVals 0 [.loanShr 2 (.sym 1 (.pair .int .int)), .borrowShr 0]) :=
        .absPerm (A := { absId := 0, regions := [0], vals := [.borrowShr 0, .loanShr 2 (.sym 1 (.pair .int .int))] })
          (by decide) (List.Perm.swap _ _ _) (by decide)
      have heq : Ω_s3.updateAbsVals 0 [.loanShr 2 (.sym 1 (.pair .int .int)), .borrowShr 0] = Ω₁ := by
        apply State.ext
        · intro id
          dsimp [Ω_s3, Ω_s2, Ω_s1, Ω', Ω₁_step, Ω₀, Ω₁, fd, idShrDecl, toSymbolicFunDecl, LLBC.IdShr.P, LLBC.IdShr.RET_ID, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, FunDecl.finalSymState, State.bindVars, State.bindBotVars]
          rw [State.substLoan_apply]
          by_cases h1 : id = .var "ret"
          · subst h1; decide
          · by_cases h2 : id = .var "p"
            · subst h2; decide
            · by_cases h3 : id = .unnamed 0
              · subst h3; decide
              · simp [toSymbolicVarTy, State.bindBotVars, State.erase_apply, State.set_apply, h1, h2, h3]
                simp [paramVals, State.bindVars, State.set_apply, h2]
        · rfl
      rwa [heq] at hp
    exact .trans h1 (.trans h2 (.trans h3 h4))
  exact ⟨[0], A_ext, paramVals, Ω₀, [(.ret, Ω')], hinit, heval, fun res hres => by
    simp only [List.mem_singleton] at hres
    subst hres
    exact Or.inr ⟨Ω', Ω₁, rfl, hfinal, hrel⟩⟩

private theorem stateRel_erase_unnamed {Ω : State} {u : Unnamed} {v : Val}
    (hlook : Ω (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows = true) :
    StateRel Ω (Ω.erase (.unnamed u)) := by
  have h := StateRel.toAbs hlook (.empty hplain) (by decide) (by intro _ h; cases h)
  have heq : (Ω.erase (.unnamed u)).pushAbsList [] = Ω.erase (.unnamed u) := by
    apply State.ext
    · intro _; rfl
    · simp [State.pushAbsList]
  exact heq ▸ h

private theorem stateRel_clear_var {Ω : State} {x : Var} {τ : Ty} {v : Val}
    (hlook : Ω (.var x) = some v)
    (hnoLoan : v.hasOuterLoan = false)
    (hplain : v.hasNoLoansOrBorrows = true)
    (hsize : v.sizeof = τ.sizeof)
    (hfresh : Ω (.unnamed 0) = none) :
    StateRel Ω (Ω.set (.var x) (.bot τ)) := by
  have h1 : StateRel Ω ((Ω.set (.var x) (.bot τ)).set (.unnamed 0) v) :=
    .moveValue (h := .id (.var x)) hlook hnoLoan rfl rfl rfl (by simp [State.set_apply, hfresh]) hsize
  have h2 : StateRel ((Ω.set (.var x) (.bot τ)).set (.unnamed 0) v)
      (((Ω.set (.var x) (.bot τ)).set (.unnamed 0) v).erase (.unnamed 0)) :=
    stateRel_erase_unnamed (by simp [State.set_apply]) hplain
  have heq : (((Ω.set (.var x) (.bot τ)).set (.unnamed 0) v).erase (.unnamed 0)) = Ω.set (.var x) (.bot τ) :=
    State.erase_set_of_none (by simp [State.set_apply, hfresh]) v
  rw [heq] at h2
  exact .trans h1 h2

theorem mainDecl_borrowChecks :
    BorrowChecks (toSymbolic prog) (toSymbolic mainDecl) := by
  let fd := toSymbolic mainDecl
  let A_ext : RegionVar → List Val := fun _ => []
  let Ω₀ := fd.initSymState []
    (([0].zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := [] }))
  have hinit : InitSym fd [0] A_ext [] Ω₀ := by
    refine .mk (A_out_params := fun _ => []) rfl (by decide) ?_ ?_ (by intro ℓ ⟨_, _, hw, _⟩; exact False.elim (List.not_mem_nil hw)) rfl (by decide) (by decide)
    · simpa [fd, mainDecl, toSymbolicFunDecl] using InitExternList.nil (Ω := State.empty)
    · simpa [fd, mainDecl, toSymbolicFunDecl] using ProjOutputList.nil (Ω := State.empty)
  -- Step 1: y := (1, 2)
  let Ω₁ := (Ω₀.set (.var "y") (.pair (.lit (.int 1)) (.lit (.int 2)))).set (.unnamed 0) (.bot (.pair .int .int))
  have hs₁ : SymEvalStmt (toSymbolic prog) Ω₀
      (.assign (.var "y" (.pair .int .int)) (.op (.pair (.lit (.int 1)) (.lit (.int 2))))) [(.unit, Ω₁)] := by
    refine .assign
      (.op (.pair (.const (.int 1)) (.const (.int 2)) (by intro σ h; simp [Val.containsSym] at h)))
      (.base (by dsimp [Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  -- Step 2: py := &y
  let Ω₂ := ((Ω₁.set (.var "y") (.loanShr 0 (.pair (.lit (.int 1)) (.lit (.int 2))))).set (.var "py") (.borrowShr 0)).set (.unnamed 1) (.bot (.ref 0 (.pair .int .int)))
  have hs₂ : SymEvalStmt (toSymbolic prog) Ω₁
      (.assign (.var "py" (.ref 0 (.pair .int .int))) (.sharedBorrow (.var "y" (.pair .int .int)))) [(.unit, Ω₂)] := by
    refine .assign
      (.sharedBorrow
        (.base (by dsimp [Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
        (by decide)
        rfl
        (Or.inr ⟨by rintro ℓ₀ v'' ⟨⟩, freshLoan_of_check (by decide), rfl⟩)
        rfl
        (by decide))
      (.base (by dsimp [Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  -- Step 3: x := id_shr(move py)
  let Ω₂_n := Ω₂.set (.var "py") (.bot (.ref 0 (.pair .int .int)))
  let A_call : RegionAbs := { absId := 1, regions := [0], vals := [.borrowShr 0, .loanShr 1 (.sym 0 (.pair .int .int))] }
  let Ω₂_abs := Ω₂_n.pushAbsList [A_call]
  let Ω₃ := (Ω₂_abs.set (.var "x") (.borrowShr 1)).set (.unnamed 2) (.bot (.ref 0 (.pair .int .int)))
  have hs₃ : SymEvalStmt (toSymbolic prog) Ω₂
      (.call (.var "x" (.ref 0 (.pair .int .int))) "id_shr" [.move (.var "py" (.ref 0 (.pair .int .int)))]) [(.unit, Ω₃)] := by
    have hinst : InstSig Ω₂_n [0] [.ref 0 (.pair .int .int)] [.borrowShr 0] (.ref 0 (.pair .int .int)) [A_call] (.borrowShr 1) := by
      refine .mk (absIds := [1]) (A_in := fun _ => [.borrowShr 0])
        (A_out := fun ρ' => if (ρ' == 0) = true then [Val.loanShr 1 (.sym 0 (.pair .int .int))] else [])
        rfl (by decide) ?_ ?_ ?_ ?_ ?_
      · intro id hid; simp at hid; subst hid
        rintro ⟨A, hA, hid1⟩
        simp [Ω₂_n, Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.pushAbsList, State.set] at hA
        subst hA; simp at hid1
      · exact .cons (.shared (by decide) rfl (h_loan := .id (.var "y")) (v_shr := .pair (.lit (.int 1)) (.lit (.int 2))) (by decide) rfl rfl) .nil
      · intro ρ hρ; simp at hρ; subst hρ
        exact .cons (.shared rfl) .nil
      · exact .shared (Ω := Ω₂_n) (ρ := 0) (σ := 0) (ℓ := 1) (τ := .pair .int .int) rfl (freshSym_of_check (by decide)) (freshLoan_of_check (by decide))
      · intro v hv ℓ hℓ; simp at hv; subst hv
        simp [Val.containsBorrowShrRes] at hℓ; subst hℓ
        exact ⟨.id (.var "y"), .pair (.lit (.int 1)) (.lit (.int 2)), by decide⟩
    refine .callSymbolic
      (fd := toSymbolic idShrDecl)
      rfl
      (.cons (.move (.base (by dsimp [Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
        (by decide) (by decide) rfl rfl) (.nil _))
      hinst
      rfl
      (.base (by dsimp [Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  -- Step 4: z := &((*x).0)
  let Ω₃_exp := Ω₃.updateAbsVals 1 [.borrowShr 0, .loanShr 1 (.pair (.sym 1 .int) (.sym 2 .int))]
  let Ω₄ := ((Ω₃_exp.updateAbsVals 1 [.borrowShr 0, .loanShr 1 (.pair (.loanShr 2 (.sym 1 .int)) (.sym 2 .int))]).set (.var "z") (.borrowShr 2)).set (.unnamed 3) (.bot (.ref 0 .int))
  have hs₄ : SymEvalStmt (toSymbolic prog) Ω₃
      (.assign (.var "z" (.ref 0 .int)) (.sharedBorrow (.proj (.deref (.var "x" (.ref 0 (.pair .int .int)))) .fst))) [(.unit, Ω₄)] := by
    refine .reorg
      (.expandPair (Or.inr rfl) (h := .step (.abs 1 1) .loanShr) (σ := 0) (τ₀ := .int) (τ₁ := .int) (σ₀ := 1) (σ₁ := 2)
        (by decide) (freshSym_of_check (by decide)) (freshSym_of_check (by decide)) (by decide) rfl (by decide))
      ?_
    refine .assign (Ω'' := (Ω₃_exp.updateAbsVals 1 [.borrowShr 0, .loanShr 1 (.pair (.loanShr 2 (.sym 1 .int)) (.sym 2 .int))]).set (.var "z") (.borrowShr 2)) (v_p := .bot (.ref 0 .int))
      (.sharedBorrow (v := .sym 1 .int) (ℓ := 2) (Ω' := Ω₃_exp.updateAbsVals 1 [.borrowShr 0, .loanShr 1 (.pair (.loanShr 2 (.sym 1 .int)) (.sym 2 .int))])
        (.projPairFst (v₀ := .sym 1 .int) (v₁ := .sym 2 .int)
          (.sharedLoan (Ω := Ω₃_exp) (ℓ := 1) (v := .pair (.sym 1 .int) (.sym 2 .int))
            (.sub (.derefSharedBorrow (Ω := Ω₃_exp) (ℓ := 1) (v := .pair (.sym 1 .int) (.sym 2 .int))
              (.sub (.base (by dsimp [Ω₃_exp, Ω₃, Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide)))
              (by decide)
              (h_loan := .abs 1 1)
              (by decide)))
            (by decide))
          (by decide))
        (by decide)
        rfl
        (Or.inr ⟨by rintro ℓ₀ v'' ⟨⟩, freshLoan_of_check (by decide), rfl⟩)
        rfl
        (by decide))
      (.base (by dsimp [Ω₃_exp, Ω₃, Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  -- Step 5: ret := ()
  let Ω₅ := (Ω₄.set (.var "ret") (.lit .unit)).set (.unnamed 4) (.bot .unit)
  have hs₅ : SymEvalStmt (toSymbolic prog) Ω₄
      (.assign (.var "ret" .unit) (.op (.lit .unit))) [(.unit, Ω₅)] := by
    refine .assign
      (.op (.const .unit))
      (.base (by dsimp [Ω₄, Ω₃_exp, Ω₃, Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, State.bindVars, State.bindBotVars, State.inDom]; decide))
      (by decide)
      (by decide)
      rfl
      (by decide)
  -- Step 6: ret (reorganize all borrows, loans, and abstractions, then return)
  let Ω_r1 := Ω₅.set (.var "x") .bot
  let Ω_r2 := Ω_r1.set (.var "z") .bot
  let Ω_r3 := Ω_r2.updateAbsVals 1 [.borrowShr 0, .loanShr 1 (.pair (.sym 1 .int) (.sym 2 .int))]
  let Ω_r4 := Ω_r3.updateAbsVals 1 [.borrowShr 0, .pair (.sym 1 .int) (.sym 2 .int)]
  let Ω_r5 := (Ω_r4.removeAbs 1).set (.unnamed 5) (.borrowShr 0)
  let Ω_r6 := Ω_r5.set (.unnamed 5) .bot
  let Ω'_def := Ω_r6.set (.var "y") (.pair (.lit (.int 1)) (.lit (.int 2)))
  obtain ⟨Ω', hs₆, hΩ'⟩ : ∃ Ω', SymEvalStmt (toSymbolic prog) Ω₅ .ret [(.ret, Ω')] ∧ Ω' = Ω'_def := by
    constructor
    constructor
    · refine .reorg (.endSharedReservedBorrow (h := .id (.var "x")) (h_loan := .abs 1 1) (ℓ := 1) (v' := .pair (.loanShr 2 (.sym 1 .int)) (.sym 2 .int)) (by decide) (Or.inl rfl) rfl rfl (by decide) rfl) ?_
      refine .reorg (.endSharedReservedBorrow (h := .id (.var "z")) (h_loan := .step (.step (.abs 1 1) .loanShr) .fst) (ℓ := 2) (v' := .sym 1 .int) (by decide) (Or.inl rfl) rfl rfl (by decide) rfl) ?_
      refine .reorg (.endSharedLoan (h := .step (.step (.abs 1 1) .loanShr) .fst) (ℓ := 2) (v := .sym 1 .int) (by decide) (not_containsBorrowShrRes_of_check (by decide)) rfl (by intro _; exact freshLoan_of_check (by decide)) (by decide)) ?_
      refine .reorg (.endSharedLoan (h := .abs 1 1) (ℓ := 1) (v := .pair (.sym 1 .int) (.sym 2 .int)) (by decide) (not_containsBorrowShrRes_of_check (by decide)) rfl (by intro _; exact freshLoan_of_check (by decide)) (by decide)) ?_
      refine .reorg (.endAbstraction (A := { absId := 1, regions := [0], vals := [.borrowShr 0, .pair (.sym 1 .int) (.sym 2 .int)] }) (Or.inr rfl) (hA := by decide) (.sharedBorrow (u := 5) (by decide) (.plain rfl (.nil _))) (by decide)) ?_
      refine .reorg (.endSharedReservedBorrow (h := .id (.unnamed 5)) (h_loan := .id (.var "y")) (ℓ := 0) (v' := .pair (.lit (.int 1)) (.lit (.int 2))) (by decide) (Or.inl rfl) rfl rfl (by decide) rfl) ?_
      refine .reorg (.endSharedLoan (h := .id (.var "y")) (ℓ := 0) (v := .pair (.lit (.int 1)) (.lit (.int 2))) (by decide) (not_containsBorrowShrRes_of_check (by decide)) rfl (by intro h; cases h) (by decide)) ?_
      exact .ret _
    · apply State.ext
      · intro _; simp [Ω'_def, Ω_r6, Ω_r5, Ω_r4, Ω_r3, Ω_r2, Ω_r1, State.get?, State.set, State.removeAbs, State.updateAbsVals]
      · simp [Ω'_def, Ω_r6, Ω_r5, Ω_r4, Ω_r3, Ω_r2, Ω_r1, Ω₅, Ω₄, Ω₃_exp, Ω₃, Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, A_call, State.set, State.removeAbs, State.updateAbsVals, State.pushAbsList]
  -- Combine all 6 statements
  have heval : SymEvalStmt (toSymbolic prog) Ω₀ fd.body [(.ret, Ω')] := by
    have hbody : fd.body =
      Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq Stmt.skip
        (.assign (.var "y" (.pair .int .int)) (.op (.pair (.lit (.int 1)) (.lit (.int 2))))))
        (.assign (.var "py" (.ref 0 (.pair .int .int))) (.sharedBorrow (.var "y" (.pair .int .int)))))
        (.call (.var "x" (.ref 0 (.pair .int .int))) "id_shr" [.move (.var "py" (.ref 0 (.pair .int .int)))]))
        (.assign (.var "z" (.ref 0 .int)) (.sharedBorrow (.proj (.deref (.var "x" (.ref 0 (.pair .int .int)))) .fst))))
        (.assign (.var "ret" .unit) (.op (.lit .unit))))
        .ret := rfl
    rw [hbody]
    exact symEval_seq_unit (symEval_seq_unit (symEval_seq_unit (symEval_seq_unit (symEval_seq_unit (symEval_seq_unit
      (.skip Ω₀) hs₁) hs₂) hs₃) hs₄) hs₅) hs₆
  -- FinalSym
  let A_sig : List RegionAbs := ([0].zip fd.regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] })
  let Ω_final := fd.finalSymState (.sym 3 .unit) A_sig
  have hfinal : FinalSym fd [0] A_ext Ω₀ Ω' Ω_final := by
    rw [hΩ']
    refine .mk (A_out_ret := fun _ => []) ?_ ?_ rfl
    · exact .symbolic rfl (freshSym_of_check (by decide))
    · exact .symbolic rfl (freshSym_of_check (by decide))
  -- StateRel Ω' Ω_final: erase unnameds 0..5, clear y, x, z, convert ret ↦ () to ret ↦ σ 3
  have hrel : StateRel Ω' Ω_final := by
    rw [hΩ']
    let Ω_e0 := Ω'_def.erase (.unnamed 0)
    let Ω_e1 := Ω_e0.erase (.unnamed 1)
    let Ω_e2 := Ω_e1.erase (.unnamed 2)
    let Ω_e3 := Ω_e2.erase (.unnamed 3)
    let Ω_e4 := Ω_e3.erase (.unnamed 4)
    let Ω_e5 := Ω_e4.erase (.unnamed 5)
    have he0 : StateRel Ω'_def Ω_e0 := stateRel_erase_unnamed (v := .bot (.pair .int .int)) (by decide) rfl
    have he1 : StateRel Ω_e0 Ω_e1 := stateRel_erase_unnamed (v := .bot (.ref 0 (.pair .int .int))) (by decide) rfl
    have he2 : StateRel Ω_e1 Ω_e2 := stateRel_erase_unnamed (v := .bot (.ref 0 (.pair .int .int))) (by decide) rfl
    have he3 : StateRel Ω_e2 Ω_e3 := stateRel_erase_unnamed (v := .bot (.ref 0 .int)) (by decide) rfl
    have he4 : StateRel Ω_e3 Ω_e4 := stateRel_erase_unnamed (v := .bot .unit) (by decide) rfl
    have he5 : StateRel Ω_e4 Ω_e5 := stateRel_erase_unnamed (v := .bot) (by decide) rfl
    let Ω_cy := Ω_e5.set (.var "y") (.bot (.pair .int .int))
    have hcy : StateRel Ω_e5 Ω_cy :=
      stateRel_clear_var (v := .pair (.lit (.int 1)) (.lit (.int 2))) (by decide) rfl rfl rfl (by decide)
    let Ω_cx := Ω_cy.set (.var "x") (.bot (.ref 0 (.pair .int .int)))
    have hcx : StateRel Ω_cy Ω_cx :=
      stateRel_clear_var (v := .bot) (by decide) rfl rfl rfl (by decide)
    let Ω_cz := Ω_cx.set (.var "z") (.bot (.ref 0 .int))
    have hcz : StateRel Ω_cx Ω_cz :=
      stateRel_clear_var (v := .bot) (by decide) rfl rfl rfl (by decide)
    have hsym : StateRel Ω_cz Ω_final := by
      have hs : StateRel Ω_cz (Ω_cz.set (.var "ret") (.sym 3 .unit)) :=
        .toSymbolic (h := .id (.var "ret")) (v := .lit .unit) (σ := 3) (τ := .unit)
          (by decide) rfl (freshSym_of_check (by decide)) rfl rfl rfl (by decide)
      have heq : Ω_cz.set (.var "ret") (.sym 3 .unit) = Ω_final := by
        apply State.ext
        · intro id
          dsimp [Ω_cz, Ω_cx, Ω_cy, Ω_e5, Ω_e4, Ω_e3, Ω_e2, Ω_e1, Ω_e0, Ω'_def, Ω_r6, Ω_r5, Ω_r4, Ω_r3, Ω_r2, Ω_r1, Ω₅, Ω₄, Ω₃_exp, Ω₃, Ω₂_abs, Ω₂_n, Ω₂, Ω₁, Ω₀, Ω_final, fd, mainDecl, toSymbolicFunDecl, LLBC.IdShr.Y, LLBC.IdShr.PY, LLBC.IdShr.X, LLBC.IdShr.Z, LLBC.IdShr.RET_MAIN, toSymbolicVarTy, toSymbolicTy, FunDecl.initSymState, FunDecl.finalSymState, State.bindVars, State.bindBotVars]
          by_cases h1 : id = .var "ret"
          · subst h1; decide
          · by_cases h2 : id = .var "y"
            · subst h2; decide
            · by_cases h3 : id = .var "py"
              · subst h3; decide
              · by_cases h4 : id = .var "x"
                · subst h4; decide
                · by_cases h5 : id = .var "z"
                  · subst h5; decide
                  · by_cases hu0 : id = .unnamed 0
                    · subst hu0; decide
                    · by_cases hu1 : id = .unnamed 1
                      · subst hu1; decide
                      · by_cases hu2 : id = .unnamed 2
                        · subst hu2; decide
                        · by_cases hu3 : id = .unnamed 3
                          · subst hu3; decide
                          · by_cases hu4 : id = .unnamed 4
                            · subst hu4; decide
                            · by_cases hu5 : id = .unnamed 5
                              · subst hu5; decide
                              · simp [State.erase_apply, State.set_apply, State.bindVars, State.bindBotVars, h1, h2, h3, h4, h5, hu0, hu1, hu2, hu3, hu4, hu5]
        · rfl
      rwa [heq] at hs
    exact .trans he0 (.trans he1 (.trans he2 (.trans he3 (.trans he4 (.trans he5 (.trans hcy (.trans hcx (.trans hcz hsym))))))))
  exact ⟨[0], A_ext, [], Ω₀, [(.ret, Ω')], hinit, heval, fun res hres => by
    simp only [List.mem_singleton] at hres
    subst hres
    exact Or.inr ⟨Ω', Ω_final, rfl, hfinal, hrel⟩⟩

end LeanDev.LLBCSharp.IdShrProof

namespace LeanDev.LLBC.IdShr
open LeanDev.LLBC Ergonomics

theorem idShrDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic idShrDecl) :=
  LLBCSharp.IdShrProof.idShrDecl_borrowChecks

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.IdShrProof.mainDecl_borrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_pair idShrDecl_borrowChecks mainDecl_borrowChecks

def example_id_shr : IO Unit := printExample "id_shr" prog

end LeanDev.LLBC.IdShr
