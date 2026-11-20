/-
  End-to-End Safe + Unsafe Program Linking (`LinkedProg`) on Top of `PL.Iris` & `LLBC.Iris`:
  1. `LLBC.FunSig.toHLLCDecl`, `LLBC.FunSig.toHLLCMagicDecl`, and `HLLC.FunWellTyped`.
  2. `ExternFun` (`hllcBody?` or `.magic`), `LinkedProg`, `ExternFun.WellFormed`, and
     `linkedProg_progWellTyped`.
  3. `ExternFnBodySound` and ergonomic unfolding constructors `externFnBodySound_of_magic` and
     `externFnBodySound_of_hllcBody`.
  4. Whole-program Löb fixpoint `linkedProg_fnSpecs_sound` via `LLBC.Iris.wp_pl_prog_specs` and
     `LLBCSharp.IrisWP.fn_body_sound_sym`.
  5. Closed entry-point transfer (`linkedProg_hllc_wpWith_to_pl_wp`,
     `linkedProg_hllc_wpWith_to_pl_wp_plain`) and end-to-end `PL` adequacy
     (`pl_safe_of_linkedProg_wp_gen`, `pl_safe_of_linkedProg_wp_plain_gen`,
     `pl_not_panic_of_linked_hllc_wp`, `pl_adequate_unit_of_linkedProg_wp_gen`,
     `pl_adequate_unit_of_linked_hllc_wp`, `pl_adequate_unit_of_linked_pure_hllc_wp`).
-/
import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Extern
import LeanDev.LLBCSharp.IrisWP.FnSound
import LeanDev.Adequacy

namespace LeanDev

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

/-! ## 1. `LLBC.FunSig` → `HLLC.FunDecl` Declarations, Magic Stubs & Typing -/

/-- Compile an external `LLBC.FunSig` into an `HLLC.FunDecl` with the erased sharp parameter and
    return types from `sig.toSymbolicStub` and the given `HLLC.Expr` `body`. -/
def LLBC.FunSig.toHLLCDecl (sig : LLBC.FunSig) (body : HLLC.Expr) : HLLC.FunDecl :=
  let fd_sym := sig.toSymbolicStub
  let params := fd_sym.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ))
  let retTy := LLBCSharp.eraseReturnTy fd_sym
  { name   := sig.name
    params := params
    retTy  := retTy
    body   := body }

/-- Compile an external bodyless `LLBC.FunSig` into an `HLLC.FunDecl` whose body is a single
    `.magic magicOp retTy params` call returning the erased sharp return type. -/
def LLBC.FunSig.toHLLCMagicDecl (sig : LLBC.FunSig)
    (magicOp : HLLC.MagicName := sig.name) : HLLC.FunDecl :=
  let fd_sym := sig.toSymbolicStub
  let params := fd_sym.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ))
  let retTy := LLBCSharp.eraseReturnTy fd_sym
  sig.toHLLCDecl (.magic magicOp retTy (params.map (fun (x, _) => .var x)))

namespace LLBC.FunSig

@[simp]
theorem toHLLCDecl_name (sig : LLBC.FunSig) (body : HLLC.Expr) :
    (sig.toHLLCDecl body).name = sig.name := rfl

@[simp]
theorem toHLLCDecl_params (sig : LLBC.FunSig) (body : HLLC.Expr) :
    (sig.toHLLCDecl body).params =
      sig.toSymbolicStub.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ)) :=
  rfl

@[simp]
theorem toHLLCDecl_retTy (sig : LLBC.FunSig) (body : HLLC.Expr) :
    (sig.toHLLCDecl body).retTy = LLBCSharp.eraseReturnTy sig.toSymbolicStub := rfl

@[simp]
theorem toHLLCDecl_body (sig : LLBC.FunSig) (body : HLLC.Expr) :
    (sig.toHLLCDecl body).body = body := rfl

@[simp]
theorem toHLLCMagicDecl_name (sig : LLBC.FunSig) (magicOp : HLLC.MagicName) :
    (sig.toHLLCMagicDecl magicOp).name = sig.name := rfl

@[simp]
theorem toHLLCMagicDecl_params (sig : LLBC.FunSig) (magicOp : HLLC.MagicName) :
    (sig.toHLLCMagicDecl magicOp).params =
      sig.toSymbolicStub.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ)) :=
  rfl

@[simp]
theorem toHLLCMagicDecl_retTy (sig : LLBC.FunSig) (magicOp : HLLC.MagicName) :
    (sig.toHLLCMagicDecl magicOp).retTy = LLBCSharp.eraseReturnTy sig.toSymbolicStub := rfl

@[simp]
theorem toHLLCMagicDecl_body (sig : LLBC.FunSig) (magicOp : HLLC.MagicName) :
    (sig.toHLLCMagicDecl magicOp).body =
      .magic magicOp (LLBCSharp.eraseReturnTy sig.toSymbolicStub)
        ((sig.toSymbolicStub.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ))).map
          (fun (x, _) => .var x)) := rfl

private theorem argsHaveType_vars_of_nodup {prog : HLLC.Prog} :
    ∀ {Γ Δ : HLLC.TyEnv},
      (∀ x τ, (x, τ) ∈ Δ → HLLC.TyEnv.lookup? Γ x = some τ) →
      HLLC.ArgsHaveType prog Γ (Δ.map (fun (x, _) => .var x)) (Δ.map Prod.snd)
  | _, [] => fun _ => .nil
  | _, (x, τ) :: _ => fun hlook =>
    .cons (.var (hlook x τ (List.mem_cons_self ..)))
      (argsHaveType_vars_of_nodup (fun y σ hy => hlook y σ (List.mem_cons_of_mem _ hy)))

private theorem tyEnv_lookup?_of_nodup :
    ∀ {Γ : HLLC.TyEnv}, (Γ.map Prod.fst).Nodup →
      ∀ x τ, (x, τ) ∈ Γ → HLLC.TyEnv.lookup? Γ x = some τ
  | [], _, _, _, hm => by cases hm
  | (y, σ) :: rest, hnd, x, τ, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with hEq | htl
    · cases hEq; simp
    · have hne : y ≠ x := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(x, τ), htl, rfl⟩)
      rw [HLLC.TyEnv.lookup?_cons_ne hne]
      exact tyEnv_lookup?_of_nodup hnd.2 x τ htl

private theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | _ :: xs, h => by
    simp only [List.nodup_cons, List.map_cons] at h ⊢
    refine ⟨fun hm => ?_, nodup_map_of_inj hinj h.2⟩
    rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
    exact h.1 (hinj _ _ heq ▸ ha)

/-- Under duplicate-free parameter names, `sig.toHLLCMagicDecl magicOp` is unconditionally
    well-typed in any `HLLC.Prog` via `HLLC.HasType.magic`. -/
theorem toHLLCMagicDecl_funWellTyped (prog_hllc : HLLC.Prog) (sig : LLBC.FunSig)
    (magicOp : HLLC.MagicName := sig.name)
    (hnodup : (sig.params.map Prod.fst).Nodup) :
    HLLC.FunWellTyped prog_hllc (sig.toHLLCMagicDecl magicOp) := by
  unfold HLLC.FunWellTyped
  have hnd_vars : ((sig.toHLLCMagicDecl magicOp).params.map Prod.fst).Nodup := by
    have hEq : (sig.toHLLCMagicDecl magicOp).params.map Prod.fst =
        (sig.params.map Prod.fst).map LLBCSharp.progVar := by
      simp [toHLLCMagicDecl, LLBC.FunSig.toSymbolicStub, List.map_map, Function.comp_def]
    rw [hEq]
    exact nodup_map_of_inj (fun _ _ h => LLBCSharp.progVar_inj.mp h) hnodup
  exact .magic (argsHaveType_vars_of_nodup (tyEnv_lookup?_of_nodup hnd_vars))

end LLBC.FunSig

/-! ## 2. `ExternFun`, `LinkedProg`, and Well-Typedness -/

/-- Specification and low-level `PL` implementation of an external (`unsafe`) function.
    When `hllcBody?` is `some body`, the external function is modeled directly in `HLLC` by
    `ef.sig.toHLLCDecl body`; when `none`, it defaults to `ef.sig.toHLLCMagicDecl ef.magicOp`. -/
structure ExternFun where
  sig       : LLBC.FunSig
  magicOp   : HLLC.MagicName := sig.name
  hllcBody? : Option HLLC.Expr := none
  plDecl    : PL.FunDecl

/-- Build the `HLLC.FunDecl` modeling an external function `ef`. -/
def ExternFun.toHLLCDecl (ef : ExternFun) : HLLC.FunDecl :=
  match ef.hllcBody? with
  | none      => ef.sig.toHLLCMagicDecl ef.magicOp
  | some body => ef.sig.toHLLCDecl body

@[simp]
theorem ExternFun.toHLLCDecl_name (ef : ExternFun) :
    ef.toHLLCDecl.name = ef.sig.name := by
  unfold ExternFun.toHLLCDecl
  cases ef.hllcBody? <;> rfl

@[simp]
theorem ExternFun.toHLLCDecl_params (ef : ExternFun) :
    ef.toHLLCDecl.params =
      ef.sig.toSymbolicStub.params.map (fun (x, τ) => (LLBCSharp.progVar x, LLBCSharp.eraseTySharp τ)) := by
  unfold ExternFun.toHLLCDecl
  cases ef.hllcBody? <;> rfl

@[simp]
theorem ExternFun.toHLLCDecl_retTy (ef : ExternFun) :
    ef.toHLLCDecl.retTy = LLBCSharp.eraseReturnTy ef.sig.toSymbolicStub := by
  unfold ExternFun.toHLLCDecl
  cases ef.hllcBody? <;> rfl

/-- A linked program combining borrow-checked safe `LLBC` functions and external `PL` functions
    carrying `LLBC` signatures and `HLLC` specifications. -/
structure LinkedProg where
  safeFuns   : LLBC.Prog
  externFuns : List ExternFun

/-- Structural well-formedness of an external function: `PL` signature match, duplicate-free
    regions, and duplicate-free parameter names. -/
def ExternFun.WellFormed (ef : ExternFun) : Prop :=
  ef.plDecl.MatchesLLBCSig ef.sig ∧
  ef.sig.regions.Nodup ∧
  (ef.sig.params.map Prod.fst).Nodup

namespace LinkedProg

def toSymbolicProg (lp : LinkedProg) : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg lp.safeFuns ++ lp.externFuns.map (fun ef => ef.sig.toSymbolicStub)

def toPLProg (lp : LinkedProg) : PL.Prog :=
  PL.compileProg lp.safeFuns ++ lp.externFuns.map (·.plDecl)

def toHLLCProgRaw (lp : LinkedProg) (safeHLLCRaw : HLLC.Prog) : HLLC.Prog :=
  safeHLLCRaw ++ lp.externFuns.map ExternFun.toHLLCDecl

def allSigs (lp : LinkedProg) : List LLBC.FunSig :=
  lp.safeFuns.map LLBC.FunDecl.sig ++ lp.externFuns.map (·.sig)

def findSig? (lp : LinkedProg) (fn : LLBC.FunName) : Option LLBC.FunSig :=
  lp.allSigs.find? (·.name == fn)

end LinkedProg

/-! ## 3. Pure Lookup & Name-Disjointness Helpers -/

private theorem not_mem_of_nodup_append_left {α : Type _} {xs ys : List α} {a : α}
    (hnd : (xs ++ ys).Nodup) (hy : a ∈ ys) : a ∉ xs := by
  intro hx
  induction xs with
  | nil => cases hx
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hnd.1 (.inr hy)
    · exact ih hnd.2 hxt

private theorem find?_none_of_not_mem_map {α β : Type _} [BEq β] [LawfulBEq β]
    {xs : List α} {f : α → β} {k : β} (hnot : k ∉ xs.map f) :
    xs.find? (fun a => f a == k) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.find?_cons, beq_false_of_ne (Ne.symm hnot.1)]
    exact ih hnot.2

private theorem borrowChecksHLLC_list_map_name {prog₀ : LLBCSharp.Prog} {prog_hllc₀ : HLLC.Prog}
    {fs : LLBCSharp.Prog} {hs : HLLC.Prog}
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC prog₀ prog_hllc₀) fs hs) :
    hs.map HLLC.FunDecl.name = fs.map LLBCSharp.FunDecl.name := by
  induction hbc with
  | nil => rfl
  | cons h _ ih =>
    have hname := (LLBCSharp.IrisWP.BorrowChecksHLLC.fd_hllc_sig h).1
    simp [hname, ih]

private theorem borrowChecksHLLC_list_findFun? {prog₀ : LLBCSharp.Prog} {prog_hllc₀ : HLLC.Prog}
    {safeFuns : LLBC.Prog} {safeHLLCRaw : HLLC.Prog}
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC prog₀ prog_hllc₀)
      (LLBCSharp.toSymbolicProg safeFuns) safeHLLCRaw)
    {fn : LLBC.FunName} {fd_sym : LLBCSharp.FunDecl}
    (hfind : (LLBCSharp.toSymbolicProg safeFuns).findFun? fn = some fd_sym) :
    ∃ fd fd_hllc,
      safeFuns.findFun? fn = some fd ∧
      fd_sym = LLBCSharp.toSymbolicFunDecl fd ∧
      safeHLLCRaw.findFun? fn = some fd_hllc ∧
      LLBCSharp.BorrowChecksHLLC prog₀ prog_hllc₀ (LLBCSharp.toSymbolicFunDecl fd) fd_hllc := by
  have go : ∀ {ps : List LLBC.FunDecl} {hs : List HLLC.FunDecl},
      List.Forall₂ (LLBCSharp.BorrowChecksHLLC prog₀ prog_hllc₀) (ps.map LLBCSharp.toSymbolicFunDecl) hs →
      (ps.map LLBCSharp.toSymbolicFunDecl).find? (fun d => d.name == fn) = some fd_sym →
      ∃ fd fd_hllc,
        ps.find? (fun d => d.name == fn) = some fd ∧
        fd_sym = LLBCSharp.toSymbolicFunDecl fd ∧
        hs.find? (fun d => d.name == fn) = some fd_hllc ∧
        LLBCSharp.BorrowChecksHLLC prog₀ prog_hllc₀ (LLBCSharp.toSymbolicFunDecl fd) fd_hllc := by
    intro ps hs hf; induction ps generalizing hs with
    | nil => intro h; simp at h
    | cons d ds ih =>
      cases hs with
      | nil => cases hf
      | cons dh dhs =>
        cases hf with
        | cons hbc_d hfa_tl =>
          have hname_h := (LLBCSharp.IrisWP.BorrowChecksHLLC.fd_hllc_sig hbc_d).1
          have hname_s : (LLBCSharp.toSymbolicFunDecl d).name = d.name := rfl
          intro h
          simp only [List.map_cons, List.find?_cons, hname_s] at h
          by_cases heq : d.name == fn
          · simp only [heq] at h; cases h
            refine ⟨d, dh, by simp [heq], rfl, ?_, hbc_d⟩
            simp [hname_h, heq]
          · simp only [heq] at h
            obtain ⟨fd, fd_hllc, hp, hs_eq, hh, hbc'⟩ := ih hfa_tl h
            refine ⟨fd, fd_hllc, by simp [heq, hp], hs_eq, ?_, hbc'⟩
            simp [hname_h, heq, hh]
  exact go hbc hfind

private theorem allSigs_map_name (lp : LinkedProg) :
    lp.allSigs.map (·.name) =
      lp.safeFuns.map LLBC.FunDecl.name ++ lp.externFuns.map (fun ef => ef.sig.name) := by
  simp [LinkedProg.allSigs, List.map_append, List.map_map, Function.comp_def]

private theorem toPLProg_map_name (lp : LinkedProg) :
    lp.toPLProg.map PL.FunDecl.name =
      lp.safeFuns.map LLBC.FunDecl.name ++ lp.externFuns.map (fun ef => ef.plDecl.name) := by
  simp [LinkedProg.toPLProg, PL.compileProg, List.map_append, List.map_map, Function.comp_def,
    PL.compileFunDecl]

private theorem toPLProg_nodup (lp : LinkedProg)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext : ∀ ef ∈ lp.externFuns, ef.plDecl.name = ef.sig.name) :
    (lp.toPLProg.map PL.FunDecl.name).Nodup := by
  rw [toPLProg_map_name]
  have hmap : lp.externFuns.map (fun ef => ef.plDecl.name) =
      lp.externFuns.map (fun ef => ef.sig.name) :=
    List.map_congr_left fun ef hef => hext ef hef
  rw [hmap]
  rwa [← allSigs_map_name]

private theorem find_externFun_stub {efs : List ExternFun} {fn : LLBC.FunName} {fd : LLBCSharp.FunDecl}
    (hfind : (efs.map (fun ef => ef.sig.toSymbolicStub)).find? (fun d => d.name == fn) = some fd) :
    ∃ ef ∈ efs, ef.sig.name = fn ∧ fd = ef.sig.toSymbolicStub := by
  induction efs with
  | nil => simp at hfind
  | cons ef rest ih =>
    simp only [List.map_cons, List.find?_cons, LLBC.FunSig.toSymbolicStub_name] at hfind
    cases heq : ef.sig.name == fn
    · rw [heq] at hfind
      obtain ⟨ef', hm', hnm, hfd⟩ := ih hfind
      exact ⟨ef', List.mem_cons_of_mem _ hm', hnm, hfd⟩
    · rw [heq] at hfind; cases hfind
      exact ⟨ef, List.mem_cons_self .., beq_iff_eq.mp heq, rfl⟩

private theorem find?_extern_hllc_of_mem {efs : List ExternFun} {ef : ExternFun}
    (hnd : (efs.map (fun e => e.sig.name)).Nodup) (hmem : ef ∈ efs) :
    (efs.map ExternFun.toHLLCDecl).find?
      (fun d => d.name == ef.sig.name) = some ef.toHLLCDecl := by
  induction efs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.find?_cons, ExternFun.toHLLCDecl_name]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

private theorem find?_extern_pl_of_mem {efs : List ExternFun} {ef : ExternFun}
    (hnd : (efs.map (fun e => e.sig.name)).Nodup)
    (hnames : ∀ e ∈ efs, e.plDecl.name = e.sig.name) (hmem : ef ∈ efs) :
    (efs.map (·.plDecl)).find? (fun d => d.name == ef.sig.name) = some ef.plDecl := by
  induction efs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.find?_cons, hnames hd (List.mem_cons_self ..)]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 (fun e he => hnames e (List.mem_cons_of_mem _ he)) htl]

private theorem findFun?_toPLProg_safe (lp : LinkedProg) {fd : LLBC.FunDecl}
    (hfind : lp.safeFuns.findFun? fd.name = some fd) :
    lp.toPLProg.findFun? fd.name = some (PL.compileFunDecl fd) := by
  simp only [LinkedProg.toPLProg, PL.Prog.findFun?, List.find?_append]
  have hc : (PL.compileProg lp.safeFuns).findFun? fd.name = some (PL.compileFunDecl fd) := by
    rw [PL.compileProg_findFun?, hfind]; rfl
  change ((PL.compileProg lp.safeFuns).findFun? fd.name).or _ = _
  rw [hc]; rfl

private theorem findFun?_toPLProg_extern (lp : LinkedProg)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hnames : ∀ ef ∈ lp.externFuns, ef.plDecl.name = ef.sig.name)
    {ef : ExternFun} (hmem : ef ∈ lp.externFuns) :
    lp.toPLProg.findFun? ef.sig.name = some ef.plDecl := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hnot_safe : ef.sig.name ∉ lp.safeFuns.map LLBC.FunDecl.name :=
    not_mem_of_nodup_append_left hnd_all (List.mem_map_of_mem hmem)
  have hsafe_none : (PL.compileProg lp.safeFuns).find? (fun d => d.name == ef.sig.name) = none := by
    refine find?_none_of_not_mem_map (f := PL.FunDecl.name) ?_
    simpa [PL.compileProg, List.map_map, Function.comp_def, PL.compileFunDecl] using hnot_safe
  simp only [LinkedProg.toPLProg, PL.Prog.findFun?, List.find?_append, hsafe_none, Option.none_or]
  exact find?_extern_pl_of_mem (List.nodup_append.mp hnd_all).2.1 hnames hmem

private theorem findFun?_toHLLCProgRaw_extern (lp : LinkedProg) (safeHLLCRaw : HLLC.Prog)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    {ef : ExternFun} (hmem : ef ∈ lp.externFuns) :
    (lp.toHLLCProgRaw safeHLLCRaw).findFun? ef.sig.name = some ef.toHLLCDecl := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hnot_safe : ef.sig.name ∉ lp.safeFuns.map LLBC.FunDecl.name :=
    not_mem_of_nodup_append_left hnd_all (List.mem_map_of_mem hmem)
  have hmap_safe : safeHLLCRaw.map HLLC.FunDecl.name = lp.safeFuns.map LLBC.FunDecl.name := by
    rw [borrowChecksHLLC_list_map_name hbc]
    simp [LLBCSharp.toSymbolicProg, List.map_map, Function.comp_def, LLBCSharp.toSymbolicFunDecl]
  have hsafe_none : safeHLLCRaw.find? (fun d => d.name == ef.sig.name) = none :=
    find?_none_of_not_mem_map (f := HLLC.FunDecl.name) (hmap_safe ▸ hnot_safe)
  simp only [LinkedProg.toHLLCProgRaw, HLLC.Prog.findFun?, List.find?_append, hsafe_none, Option.none_or]
  exact find?_extern_hllc_of_mem (List.nodup_append.mp hnd_all).2.1 hmem

private theorem linkedProg_progSigsMatch (lp : LinkedProg) (safeHLLCRaw : HLLC.Prog)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw) :
    LLBCSharp.ProgSigsMatch lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw) := by
  intro fn fd hfind
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hfind
  cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == fn) with
  | some fd_s =>
    rw [hsafe, Option.some_or] at hfind; cases hfind
    obtain ⟨_, fd_hllc, _, hsym_eq, hfind_h, hbc_fd⟩ := borrowChecksHLLC_list_findFun? hbc hsafe
    obtain ⟨_, hparams, hret, _, _⟩ := LLBCSharp.IrisWP.BorrowChecksHLLC.fd_hllc_sig hbc_fd
    refine ⟨fd_hllc, ?_, ?_, ?_⟩
    · simp only [LinkedProg.toHLLCProgRaw, HLLC.Prog.findFun?, List.find?_append]
      change (safeHLLCRaw.findFun? fn).or _ = _
      rw [hfind_h]; rfl
    · rw [hsym_eq, hparams, List.map_map]; rfl
    · rw [hsym_eq, hret]
  | none =>
    rw [hsafe, Option.none_or] at hfind
    obtain ⟨ef, hef_mem, rfl, rfl⟩ := find_externFun_stub hfind
    refine ⟨ef.toHLLCDecl,
      findFun?_toHLLCProgRaw_extern lp safeHLLCRaw hnodup hbc hef_mem, ?_, ?_⟩
    · simp [List.map_map, Function.comp_def]
    · simp

/-- Whole linked-program HLLC well-typedness combining borrow-checked safe functions and
    external function HLLC declarations (either `.magic` stubs or explicit `hllcBody?` models). -/
theorem linkedProg_progWellTyped (lp : LinkedProg) (safeHLLCRaw : HLLC.Prog)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hext_nodup : ∀ ef ∈ lp.externFuns, (ef.sig.params.map Prod.fst).Nodup)
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef) :
    HLLC.ProgWellTyped (lp.toHLLCProgRaw safeHLLCRaw) := by
  have hsig := linkedProg_progSigsMatch lp safeHLLCRaw hnodup hbc
  intro fd_hllc hmem
  simp only [LinkedProg.toHLLCProgRaw, List.mem_append, List.mem_map] at hmem
  rcases hmem with hsafe | ⟨ef, hef_mem, rfl⟩
  · have go : ∀ {fs : LLBCSharp.Prog} {hs : HLLC.Prog},
        List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw)) fs hs →
        fd_hllc ∈ hs → HLLC.FunWellTyped (lp.toHLLCProgRaw safeHLLCRaw) fd_hllc := by
      intro fs hs hrel hm
      induction hrel with
      | nil => cases hm
      | cons hhd _ ih =>
        rcases List.mem_cons.mp hm with rfl | htl
        · exact LLBCSharp.borrowChecksHLLC_funWellTyped hsig hhd
        · exact ih htl
    exact go hbc hsafe
  · unfold ExternFun.toHLLCDecl
    cases hb : ef.hllcBody? with
    | none =>
      exact LLBC.FunSig.toHLLCMagicDecl_funWellTyped _ ef.sig ef.magicOp (hext_nodup ef hef_mem)
    | some body =>
      exact hext_wt ef hef_mem body hb

/-! ## 4. External Body Soundness (`ExternFnBodySound`) & Magic Unfolding -/

/-- `PL`-level call-body verification obligation matching `LLBC.Iris.wp_pl_prog_specs` for an
    external function `ef` inside a linked program `lp` under magic table `MSpecs`. -/
def ExternFnBodySound {hlc : HasLC} (st : Stuckness) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (lp : LinkedProg) (prog_hllc_raw : HLLC.Prog)
    (MSpecs : HLLC.Iris.MagicSpecs GF) (ef : ExternFun) : Prop :=
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) lp.toSymbolicProg prog_hllc_raw),
    i.fnName = ef.sig.name →
    i.fd = ef.sig.toSymbolicStub →
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ LLBCSharp.IrisWP.ProgFnSpecs st E lp.toSymbolicProg prog_hllc_raw -∗
      LLBCSharp.IrisWP.funSpecPre E i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = ef.plDecl.locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              (ef.plDecl.params.zip paramBlocks ++
                (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz ef.plDecl.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
            (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body)) @ st ; E
          {{ LLBCSharp.IrisWP.funSpecPost E i }}

private theorem lookup?_zip_of_nodup :
    ∀ {xs : List LLBC.Var} {vs : List HLLC.Val},
      xs.Nodup → xs.length = vs.length →
      ∀ x hv, (x, hv) ∈ xs.zip vs → LLBCSharp.HLLCEnv.lookup? (xs.zip vs) x = some hv
  | [], _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | y :: xs, w :: vs, hnd, hlen, x, hv, hm => by
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hEq | htl
    · cases hEq; simp [LLBCSharp.HLLCEnv.lookup?]
    · have hx_mem : x ∈ xs := (List.of_mem_zip htl).1
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hx_mem)
      simp only [List.zip_cons_cons, LLBCSharp.HLLCEnv.lookup?, hne, ↓reduceIte]
      exact lookup?_zip_of_nodup hnd.2 (Nat.succ.inj hlen) x hv htl

private theorem map_var_substMany_zip_eq_valExprs :
    ∀ {xs : List LLBC.Var} {vs : List HLLC.Val} (ρ : LLBCSharp.HLLCEnv),
      xs.length = vs.length →
      (∀ x hv, (x, hv) ∈ xs.zip vs → ρ.lookup? x = some hv) →
      (xs.map HLLC.Expr.var).map (fun e => e.substMany ρ) = HLLC.Iris.EctxItem.valExprs vs
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | x :: xs, v :: vs, ρ, hlen, hlook => by
    simp only [List.map_cons, HLLC.Iris.EctxItem.valExprs, List.cons.injEq]
    refine ⟨LLBCSharp.IrisWP.substMany_var_of_lookup?_some (hlook x v (List.mem_cons_self ..)), ?_⟩
    exact map_var_substMany_zip_eq_valExprs ρ (Nat.succ.inj hlen)
      (fun y w hy => hlook y w (List.mem_cons_of_mem _ hy))

private theorem wpWith_call_magicDecl {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset} {prog_hllc : HLLC.Prog}
    {sig : LLBC.FunSig} {magicOp : HLLC.MagicName} {vs : List HLLC.Val} {Φ : HLLC.Iris.Post GF}
    (hfind : prog_hllc.findFun? sig.name = some (sig.toHLLCMagicDecl magicOp))
    (hnd : (sig.params.map Prod.fst).Nodup)
    (hlen : sig.params.length = vs.length) :
    HLLC.Iris.wpWith MSpecs E prog_hllc (.call sig.name (vs.map HLLC.Expr.val)) Φ =
      MSpecs.run magicOp (LLBCSharp.eraseReturnTy sig.toSymbolicStub) E vs Φ := by
  have hparams_len : (sig.toHLLCMagicDecl magicOp).params.length = vs.length := by
    simpa [LLBC.FunSig.toHLLCMagicDecl] using hlen
  have hval_exprs : vs.map HLLC.Expr.val = HLLC.Iris.EctxItem.valExprs vs := rfl
  rw [hval_exprs, HLLC.Iris.wpWith_call_vals hfind hparams_len Φ]
  dsimp only [LLBC.FunSig.toHLLCMagicDecl, LLBC.FunSig.toHLLCDecl, LLBC.FunSig.toSymbolicStub]
  rw [LLBCSharp.IrisWP.substMany_magic]
  have hnd_pv : (sig.params.map (fun (x, _) => LLBCSharp.progVar x)).Nodup := by
    have hEq : sig.params.map (fun (x, _) => LLBCSharp.progVar x) =
        (sig.params.map Prod.fst).map LLBCSharp.progVar := by
      simp [List.map_map, Function.comp_def]
    rw [hEq]
    exact LLBC.FunSig.nodup_map_of_inj (fun _ _ h => LLBCSharp.progVar_inj.mp h) hnd
  have hlen_pv : (sig.params.map (fun (x, _) => LLBCSharp.progVar x)).length = vs.length := by
    simpa using hlen
  have h1 :
      ((List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
          (sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)))).map
        (fun (x, _) => HLLC.Expr.var x)) =
      (sig.params.map (fun (x, _) => LLBCSharp.progVar x)).map HLLC.Expr.var := by
    simp [List.map_map, Function.comp_def]
  have h2 :
      (List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
          (sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)))).map Prod.fst =
      sig.params.map (fun (x, _) => LLBCSharp.progVar x) := by
    simp [List.map_map, Function.comp_def]
  have hsimps :
      ((List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
          (sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)))).map
        (fun (x, _) => HLLC.Expr.var x)).map
        (fun e => e.substMany
          (((List.map (fun x => (LLBCSharp.progVar x.1, LLBCSharp.eraseTySharp x.2))
              (sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)))).map Prod.fst).zip vs)) =
      HLLC.Iris.EctxItem.valExprs vs := by
    rw [h1, h2]
    exact map_var_substMany_zip_eq_valExprs _ hlen_pv (lookup?_zip_of_nodup hnd_pv hlen_pv)
  rw [hsimps, HLLC.Iris.wpWith_magic_valExprs]

/-- Ergonomic constructor for `ExternFnBodySound`: automatically unfolds the `HLLC` `.call`
    in `funSpecPre E i` one step through `ef.sig.toHLLCMagicDecl ef.magicOp` so the `PL`
    implementation proof receives
    `MSpecs.run ef.magicOp (LLBCSharp.eraseReturnTy ef.sig.toSymbolicStub) E i.arg_hvs i.Ψ_hllc`
    directly. -/
theorem externFnBodySound_of_magic {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg} {prog_hllc_raw : HLLC.Prog} {MSpecs : HLLC.Iris.MagicSpecs GF}
    {ef : ExternFun}
    (hfind_hllc : prog_hllc_raw.findFun? ef.sig.name = some (ef.sig.toHLLCMagicDecl ef.magicOp))
    (hnodup_params : (ef.sig.params.map Prod.fst).Nodup)
    (hbody : ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) lp.toSymbolicProg prog_hllc_raw),
      i.fnName = ef.sig.name →
      i.fd = ef.sig.toSymbolicStub →
      ∀ (u_anons : List LLBC.Unnamed),
        i.arg_llbcs.length = ef.sig.params.length →
        i.arg_hvs.length = ef.sig.params.length →
        u_anons.length = ef.sig.params.length →
        List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
          ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
        LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
          ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
            fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
        ⊢@{IProp GF}
          LLBC.Iris.LLBCInv -∗
          LLBC.Iris.ownPLProg lp.toPLProg -∗
          □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ { mspecs := MSpecs } lp.toSymbolicProg prog_hllc_raw -∗
          ([∗list] p ∈ i.arg_pls.zip (i.arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) -∗
          LLBCSharp.IrisWP.rawShrTokBag (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
          MSpecs.run ef.magicOp (LLBCSharp.eraseReturnTy ef.sig.toSymbolicStub) E i.arg_hvs i.Ψ_hllc -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = i.arg_pls.length ∧
              localBlocks'.length = ef.plDecl.locals.length ∧
              (∀ x, calleeEnv x =
                PL.lookupVarBlock
                  (ef.plDecl.params.zip paramBlocks ++
                    (ef.plDecl.retVar, retBlock) ::
                      (ef.plDecl.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
            (retBlock ↦sz ef.plDecl.retSz) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body)) @ st ; E
              {{ @LLBCSharp.IrisWP.funSpecPost hlc E GF _ { mspecs := MSpecs } lp.toSymbolicProg prog_hllc_raw i }}) :
    ExternFnBodySound st E lp prog_hllc_raw MSpecs ef := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  intro i hi_fn hi_fd
  iintro #Hinv #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  unfold LLBCSharp.IrisWP.funSpecPre
  icases Hpre with ⟨%u_anons, ⟨%hl_llbc, %hl_hvs, %hl_u, %htm, %hshr⟩, Hargs, Htoks, Hwp⟩
  have hps_len : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
    simp [LLBC.FunSig.toSymbolicStub]
  rw [hi_fd, hps_len] at hl_llbc hl_hvs hl_u
  rw [hi_fd] at htm hshr
  irevert Hwp; rw [hi_fn]; dsimp only [HLLC.Iris.wpM]
  rw [wpWith_call_magicDecl hfind_hllc hnodup_params hl_hvs.symm]
  iintro Hwp
  iapply (hbody i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr) $$
    Hinv Hprog Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-- Ergonomic constructor for `ExternFnBodySound` when `ef` specifies a direct `HLLC.Expr` `body`
    (`ef.sig.toHLLCDecl body`): automatically unfolds the `HLLC` `.call` in `funSpecPre E i` one
    step so the `PL` implementation proof receives
    `HLLC.Iris.wpM E prog_hllc_raw (body.substMany ((ef.sig.toHLLCDecl body).params.map Prod.fst |>.zip i.arg_hvs)) i.Ψ_hllc`
    directly. -/
theorem externFnBodySound_of_hllcBody {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg} {prog_hllc_raw : HLLC.Prog} {MSpecs : HLLC.Iris.MagicSpecs GF}
    {ef : ExternFun} {body : HLLC.Expr}
    (hfind_hllc : prog_hllc_raw.findFun? ef.sig.name = some (ef.sig.toHLLCDecl body))
    (hbody : ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) lp.toSymbolicProg prog_hllc_raw),
      i.fnName = ef.sig.name →
      i.fd = ef.sig.toSymbolicStub →
      ∀ (u_anons : List LLBC.Unnamed),
        i.arg_llbcs.length = ef.sig.params.length →
        i.arg_hvs.length = ef.sig.params.length →
        u_anons.length = ef.sig.params.length →
        List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
          ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
        LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
          ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
            fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
        ⊢@{IProp GF}
          LLBC.Iris.LLBCInv -∗
          LLBC.Iris.ownPLProg lp.toPLProg -∗
          □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ { mspecs := MSpecs } lp.toSymbolicProg prog_hllc_raw -∗
          ([∗list] p ∈ i.arg_pls.zip (i.arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) -∗
          LLBCSharp.IrisWP.rawShrTokBag (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
          @HLLC.Iris.wpM hlc GF _ { mspecs := MSpecs } E prog_hllc_raw
            (body.substMany ((ef.sig.toHLLCDecl body).params.map Prod.fst |>.zip i.arg_hvs))
            i.Ψ_hllc -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = i.arg_pls.length ∧
              localBlocks'.length = ef.plDecl.locals.length ∧
              (∀ x, calleeEnv x =
                PL.lookupVarBlock
                  (ef.plDecl.params.zip paramBlocks ++
                    (ef.plDecl.retVar, retBlock) ::
                      (ef.plDecl.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
            (retBlock ↦sz ef.plDecl.retSz) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body)) @ st ; E
              {{ @LLBCSharp.IrisWP.funSpecPost hlc E GF _ { mspecs := MSpecs } lp.toSymbolicProg prog_hllc_raw i }}) :
    ExternFnBodySound st E lp prog_hllc_raw MSpecs ef := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  intro i hi_fn hi_fd
  iintro #Hinv #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  unfold LLBCSharp.IrisWP.funSpecPre
  icases Hpre with ⟨%u_anons, ⟨%hl_llbc, %hl_hvs, %hl_u, %htm, %hshr⟩, Hargs, Htoks, Hwp⟩
  have hps_len : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
    simp [LLBC.FunSig.toSymbolicStub]
  rw [hi_fd, hps_len] at hl_llbc hl_hvs hl_u
  rw [hi_fd] at htm hshr
  have hdecl_len : (ef.sig.toHLLCDecl body).params.length = i.arg_hvs.length := by
    simpa [LLBC.FunSig.toHLLCDecl, LLBC.FunSig.toSymbolicStub] using hl_hvs.symm
  have hval_exprs : i.arg_hvs.map HLLC.Expr.val = HLLC.Iris.EctxItem.valExprs i.arg_hvs := rfl
  irevert Hwp
  rw [hi_fn, hval_exprs]
  dsimp only [HLLC.Iris.wpM]
  rw [HLLC.Iris.wpWith_call_vals hfind_hllc hdecl_len i.Ψ_hllc]
  dsimp only [LLBC.FunSig.toHLLCDecl_body]
  iintro Hwp
  iapply (hbody i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr) $$
    Hinv Hprog Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-! ## 5. Whole-Program Mutual Fixpoint (`linkedProg_fnSpecs_sound`) -/

/-- Combine borrow-checked safe functions (`fn_body_sound_sym`) and externally verified
    `PL` functions (`ExternFnBodySound`) via `LLBC.Iris.wp_pl_prog_specs`. -/
theorem linkedProg_fnSpecs_sound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {lp : LinkedProg} {safeHLLCRaw : HLLC.Prog} {MSpecs : HLLC.Iris.MagicSpecs GF}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hext_sound : ∀ ef ∈ lp.externFuns,
      ExternFnBodySound st E lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ { mspecs := MSpecs } lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw) := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hregions : ∀ fn fd_s, lp.toSymbolicProg.findFun? fn = some fd_s → fd_s.regions.Nodup := by
    intro fn fd_s hf
    simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hf
    cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == fn) with
    | some _ =>
      rw [hsafe, Option.some_or] at hf; cases hf
      obtain ⟨_, _, _, rfl, _, _, _, _, _, _, _, _, hinit, _⟩ := borrowChecksHLLC_list_findFun? hbc hsafe
      exact LLBCSharp.IrisWP.InitSym.nodup_regions hinit
    | none =>
      rw [hsafe, Option.none_or] at hf
      obtain ⟨ef, hef_mem, _, rfl⟩ := find_externFun_stub hf
      exact (hext_wf ef hef_mem).2.1
  refine LLBC.Iris.wp_pl_prog_specs (plProg := lp.toPLProg) fun i => ?_
  have hi_find := i.hfd
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hi_find
  cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == i.fnName) with
  | some _ =>
    rw [hsafe, Option.some_or] at hi_find; cases hi_find
    obtain ⟨fd, fd_hllc, hfind_safe, hi_fd, hfind_raw, hbc_fd⟩ :=
      borrowChecksHLLC_list_findFun? hbc hsafe
    rcases hbc_fd with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hbc' : LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw)
        (LLBCSharp.toSymbolicFunDecl fd) fd_hllc :=
      ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hfind_hllc : (lp.toHLLCProgRaw safeHLLCRaw).findFun? i.fnName = some fd_hllc := by
      simp only [LinkedProg.toHLLCProgRaw, HLLC.Prog.findFun?, List.find?_append]
      change (safeHLLCRaw.findFun? i.fnName).or _ = _
      rw [hfind_raw]; rfl
    have hfind_pl : lp.toPLProg.findFun? i.fnName = some (PL.compileFunDecl fd) := by
      have hi_nm : i.fd.name = i.fnName :=
        beq_iff_eq.mp (by simpa using List.find?_some i.hfd)
      have hnm : i.fnName = fd.name := by
        rw [← hi_nm, hi_fd]; rfl
      rw [hnm]
      exact findFun?_toPLProg_safe lp (hnm ▸ hfind_safe)
    have hp_len : (PL.compileFunDecl fd).params.length = i.arg_pls.length := by
      have h1 : (PL.compileFunDecl fd).params.length = (LLBCSharp.toSymbolicFunDecl fd).params.length := by
        simp [PL.compileFunDecl, LLBCSharp.toSymbolicFunDecl]
      exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
    refine ⟨PL.compileFunDecl fd, hfind_pl, hp_len,
      (LLBCSharp.IrisWP.InitSym.nodup_plCompileFunDecl hinit).2.2, ?_⟩
    iintro #Hinv _ #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    have hsound := LLBCSharp.IrisWP.fn_body_sound_sym (st := st) hsub hregions hi_fd hfind_hllc hbc'
    rw [show fd.retTy.sizeof = (PL.compileFunDecl fd).retSz from rfl,
      show i.arg_pls = LLBCSharp.IrisWP.funSpecArgs i from rfl] at hsound
    iapply hsound $$ Hinv Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
  | none =>
    rw [hsafe, Option.none_or] at hi_find
    obtain ⟨ef, hef_mem, hfn_eq, hi_fd⟩ := find_externFun_stub hi_find
    have hwf_ef := hext_wf ef hef_mem
    have hpl_match := hwf_ef.1
    have hfind_pl : lp.toPLProg.findFun? i.fnName = some ef.plDecl := by
      rw [← hfn_eq]
      exact findFun?_toPLProg_extern lp hnodup
        (fun e he => (hext_wf e he).1.1) hef_mem
    have hp_len : ef.plDecl.params.length = i.arg_pls.length := by
      have hps : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
        simp [LLBC.FunSig.toSymbolicStub]
      exact hpl_match.2.1.trans (hps.symm.trans (hi_fd ▸ i.hlen_pls.symm))
    refine ⟨ef.plDecl, hfind_pl, hp_len, hpl_match.2.2.2, ?_⟩
    exact hext_sound ef hef_mem i hfn_eq.symm hi_fd

/-! ## 6. Closed Entry-Point Transfer & End-to-End `PL` Adequacy -/

private theorem findSig?_cases {lp : LinkedProg} {fn : LLBC.FunName} {sig : LLBC.FunSig}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hfind : lp.findSig? fn = some sig) :
    sig.name = fn ∧
    ((∃ fd ∈ lp.safeFuns, lp.safeFuns.findFun? fn = some fd ∧ fd.sig = sig) ∨
     (∃ ef ∈ lp.externFuns, ef.sig = sig)) := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hnm : sig.name = fn := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  refine ⟨hnm, ?_⟩
  simp only [LinkedProg.allSigs, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨fd, hfd_mem, rfl⟩ | ⟨ef, hef_mem, rfl⟩
  · have hnd_safe : (lp.safeFuns.map LLBC.FunDecl.name).Nodup := by
      rw [allSigs_map_name] at hnodup
      exact (List.nodup_append.mp hnodup).1
    exact .inl ⟨fd, hfd_mem, hnm ▸ findFun?_of_mem_of_nodup hnd_safe hfd_mem, rfl⟩
  · exact .inr ⟨ef, hef_mem, rfl⟩

private theorem findFun?_toSymbolicProg_of_safe {lp : LinkedProg} {fn : LLBC.FunName} {fd : LLBC.FunDecl}
    (hfind : lp.safeFuns.findFun? fn = some fd) :
    lp.toSymbolicProg.findFun? fn = some (LLBCSharp.toSymbolicFunDecl fd) := by
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append]
  have hs : (LLBCSharp.toSymbolicProg lp.safeFuns).findFun? fn =
      some (LLBCSharp.toSymbolicFunDecl fd) := by
    rw [LLBCSharp.toSymbolicProg_findFun?, hfind]; rfl
  change ((LLBCSharp.toSymbolicProg lp.safeFuns).findFun? fn).or _ = _
  rw [hs]; rfl

private theorem findFun?_toSymbolicProg_of_extern {lp : LinkedProg}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) {ef : ExternFun} (hmem : ef ∈ lp.externFuns) :
    lp.toSymbolicProg.findFun? ef.sig.name = some ef.sig.toSymbolicStub := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hnot_safe : ef.sig.name ∉ lp.safeFuns.map LLBC.FunDecl.name :=
    not_mem_of_nodup_append_left hnd_all (List.mem_map_of_mem hmem)
  have hsafe_none : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == ef.sig.name) = none := by
    refine find?_none_of_not_mem_map (f := LLBCSharp.FunDecl.name) ?_
    simpa [LLBCSharp.toSymbolicProg, List.map_map, Function.comp_def, LLBCSharp.toSymbolicFunDecl] using hnot_safe
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append, hsafe_none, Option.none_or]
  have go : ∀ {efs : List ExternFun},
      (efs.map (fun e => e.sig.name)).Nodup → ef ∈ efs →
      (efs.map (fun e => e.sig.toSymbolicStub)).find? (fun d => d.name == ef.sig.name) =
        some ef.sig.toSymbolicStub := by
    intro efs hnd hm; induction efs with
    | nil => nomatch hm
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.find?_cons, LLBC.FunSig.toSymbolicStub_name]
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
        simp [beq_false_of_ne hne, ih hnd.2 htl]
  exact go (List.nodup_append.mp hnd_all).2.1 hmem

private theorem linkedProg_hllc_call_nil_wt {lp : LinkedProg} {safeHLLCRaw : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = []) :
    ∃ τ_ret, HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) [] (.call sig.name []) τ_ret := by
  obtain ⟨_, hcases⟩ := findSig?_cases hnodup hfind_sig
  rcases hcases with ⟨fd, _, hfind_safe, hsig_eq⟩ | ⟨ef, hef_mem, hsig_eq⟩
  · have hfd_nm : fd.name = sig.name := by simpa using congrArg LLBC.FunSig.name hsig_eq
    have hfd_ps : fd.params = [] := by simpa using (congrArg LLBC.FunSig.params hsig_eq).trans hparams
    have hs : (LLBCSharp.toSymbolicProg lp.safeFuns).findFun? sig.name =
        some (LLBCSharp.toSymbolicFunDecl fd) := by
      rw [LLBCSharp.toSymbolicProg_findFun?, hfind_safe]; rfl
    obtain ⟨w_fd, fd_hllc, _, hsym_eq, hfind_raw, hbc_fd⟩ := borrowChecksHLLC_list_findFun? hbc hs
    have hfind_hllc : (lp.toHLLCProgRaw safeHLLCRaw).findFun? sig.name = some fd_hllc := by
      simp only [LinkedProg.toHLLCProgRaw, HLLC.Prog.findFun?, List.find?_append]
      change (safeHLLCRaw.findFun? sig.name).or _ = _
      rw [hfind_raw]; rfl
    have hps_nil : fd_hllc.params.map Prod.snd = [] := by
      have hps := (LLBCSharp.IrisWP.BorrowChecksHLLC.fd_hllc_sig hbc_fd).2.1
      have hsym_ps : (LLBCSharp.toSymbolicFunDecl w_fd).params = [] := by
        rw [← hsym_eq]; simp [LLBCSharp.toSymbolicFunDecl, hfd_ps]
      rw [hps, hsym_ps]
      rfl
    exact ⟨fd_hllc.retTy, .call hfind_hllc (by rw [hps_nil]; exact .nil)⟩
  · have hef_nm : ef.sig.name = sig.name := congrArg LLBC.FunSig.name hsig_eq
    have hef_ps : ef.sig.params = [] := (congrArg LLBC.FunSig.params hsig_eq).trans hparams
    have hfind_hllc : (lp.toHLLCProgRaw safeHLLCRaw).findFun? sig.name =
        some ef.toHLLCDecl :=
      hef_nm ▸ findFun?_toHLLCProgRaw_extern lp safeHLLCRaw hnodup hbc hef_mem
    have hps_nil : ef.toHLLCDecl.params.map Prod.snd = [] := by
      simp [LLBC.FunSig.toSymbolicStub, hef_ps]
    exact ⟨_, .call hfind_hllc (by rw [hps_nil]; exact .nil)⟩

mutual
  private theorem noMagic_expr_magicRetValid {P : HLLC.MagicName → HLLC.Ty → Prop} :
      ∀ e : HLLC.Expr, e.hasNoMagic = Bool.true → HLLC.Expr.MagicRetValid P e
    | .val v, hv => noMagic_val_magicRetValid v hv
    | .var _, _ | .panic, _ => trivial
    | .unop _ e, h | .fst e, h | .snd e, h | .inl e, h | .inr e, h | .lam _ e, h =>
      noMagic_expr_magicRetValid e h
    | .binop _ e₀ e₁, h | .pair e₀ e₁, h | .app e₀ e₁, h | .letIn _ e₀ e₁, h | .loop e₀ _ e₁, h => by
      simp only [HLLC.Expr.hasNoMagic, Bool.and_eq_true] at h
      exact ⟨noMagic_expr_magicRetValid e₀ h.1, noMagic_expr_magicRetValid e₁ h.2⟩
    | .matchSum e _ e₀ _ e₁, h | .ite e e₀ e₁, h => by
      simp only [HLLC.Expr.hasNoMagic, Bool.and_eq_true] at h
      exact ⟨noMagic_expr_magicRetValid e h.1.1,
        noMagic_expr_magicRetValid e₀ h.1.2, noMagic_expr_magicRetValid e₁ h.2⟩
    | .call _ args, h => noMagicList_magicRetValid args h
    | .magic _ _ _, h | .ub, h => by simp [HLLC.Expr.hasNoMagic] at h

  private theorem noMagicList_magicRetValid {P : HLLC.MagicName → HLLC.Ty → Prop} :
      ∀ es : List HLLC.Expr, HLLC.Expr.hasNoMagicList es = Bool.true → HLLC.Expr.MagicRetValidList P es
    | [], _ => trivial
    | e :: es, h => by
      simp only [HLLC.Expr.hasNoMagicList, Bool.and_eq_true] at h
      exact ⟨noMagic_expr_magicRetValid e h.1, noMagicList_magicRetValid es h.2⟩

  private theorem noMagic_val_magicRetValid {P : HLLC.MagicName → HLLC.Ty → Prop} :
      ∀ v : HLLC.Val, v.hasNoMagic = Bool.true → HLLC.Val.MagicRetValid P v
    | .lit _, _ | .rawPtr _ _, _ => trivial
    | .pair v₀ v₁, h => by
      simp only [HLLC.Val.hasNoMagic, Bool.and_eq_true] at h
      exact ⟨noMagic_val_magicRetValid v₀ h.1, noMagic_val_magicRetValid v₁ h.2⟩
    | .inl v, h | .inr v, h => noMagic_val_magicRetValid v h
    | .lam _ b, h => noMagic_expr_magicRetValid b h
end

/-- Helper showing `HLLC.Prog.MagicRetValid` for `lp.toHLLCProgRaw safeHLLCRaw` whenever
    `safeHLLCRaw` is magic-free and every external function satisfies `P` on its `.magic` stub
    or `MagicRetValid P` on its explicit `hllcBody?`. -/
theorem linkedProg_magicRetValid_of_noMagic {lp : LinkedProg} {safeHLLCRaw : HLLC.Prog}
    {P : HLLC.MagicName → HLLC.Ty → Prop}
    (hsafe : ∀ fd ∈ safeHLLCRaw, fd.body.hasNoMagic = Bool.true)
    (hext : ∀ ef ∈ lp.externFuns,
      match ef.hllcBody? with
      | none      => P ef.magicOp (LLBCSharp.eraseReturnTy ef.sig.toSymbolicStub)
      | some body => HLLC.Expr.MagicRetValid P body) :
    HLLC.Prog.MagicRetValid P (lp.toHLLCProgRaw safeHLLCRaw) := by
  intro fd hmem
  simp only [LinkedProg.toHLLCProgRaw, List.mem_append, List.mem_map] at hmem
  rcases hmem with h_safe | ⟨ef, hef_mem, rfl⟩
  · exact noMagic_expr_magicRetValid fd.body (hsafe fd h_safe)
  · have he := hext ef hef_mem
    unfold ExternFun.toHLLCDecl
    cases hb : ef.hllcBody? with
    | none =>
      rw [hb] at he
      simp only [LLBC.FunSig.toHLLCMagicDecl_body, HLLC.Expr.MagicRetValid]
      refine ⟨he, noMagicList_magicRetValid _ ?_⟩
      simp only [LLBC.FunSig.toSymbolicStub_params, List.map_map, Function.comp_def]
      induction ef.sig.params with
      | nil => rfl
      | cons _ _ ih => simpa [HLLC.Expr.hasNoMagicList, HLLC.Expr.hasNoMagic] using ih
    | some body =>
      rw [hb] at he
      exact he

theorem linkedProg_hllc_wpWith_call_nil_to_raw {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset}
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_nodup : ∀ ef ∈ lp.externFuns, (ef.sig.params.map Prod.fst).Nodup)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw) := by simp)
    (φ : HLLC.Iris.RtVal → Prop)
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef) :
    HLLC.Iris.wpWith MSpecs (GF := GF) E prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)) ⊢
      HLLC.Iris.wpWith MSpecs E (lp.toHLLCProgRaw safeHLLCRaw) (.call sig.name [])
        (fun r₁ => iprop(⌜∃ r₂, HLLC.SimRtValStar r₁ r₂ ∧ φ r₂⌝)) := by
  rcases hprog with rfl | rfl
  · exact HLLC.Iris.wpWith_mono fun r => BI.pure_mono fun h => ⟨r, .refl r, h⟩
  · have hprog_wt := linkedProg_progWellTyped lp safeHLLCRaw hnodup hbc hext_nodup hext_wt
    obtain ⟨τ_ret, hwt_call⟩ := linkedProg_hllc_call_nil_wt hnodup hbc hfind_sig hparams
    have hsimp_call : HLLC.simplify (.call sig.name []) = .call sig.name [] := by
      rw [HLLC.simplify_call, List.map_nil, HLLC.simplifyHead_eq]
    have h := HLLC.wpWith_simplify_symm_pure (GF := GF) (E := E) hprog_wt hwt_call hmagic hmagic_prog
      (by simp) φ
    rwa [hsimp_call] at h

private theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy t) = t := by
  induction t <;> simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy]

private theorem hasMutBorrows_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasMutBorrows = Bool.false := by
  induction τ <;> simp_all [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.hasMutBorrows]

/-- Closed entry-point `HLLC` `wpWith` to `PL` `WP` transfer for any 0-arg function `sig`
    (safe or external) in a `LinkedProg`. -/
theorem linkedProg_hllc_wpWith_to_pl_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hext_sound : ∀ ef ∈ lp.externFuns,
      ExternFnBodySound st E lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw) := by simp)
    (φ : HLLC.Iris.RtVal → Prop)
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      HLLC.Iris.wpWith MSpecs E prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call sig.name []) @ st ; E {{ w,
        ⌜w = .eff .panic ∧ φ .panic⌝ ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (r₂ : HLLC.Iris.RtVal),
          ⌜w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            HLLC.SimRtValStar (.val (if (sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows) && !sig.regions.isEmpty then hv_ret.pair (LLBCSharp.mkTupleVal backHVs) else hv_ret)) r₂ ∧ φ r₂⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret) }} := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  have hret_sz : (LLBCSharp.toSymbolicTy sig.retTy).sizeof = sig.retTy.sizeof := by
    have := LLBCSharp.IrisWP.sizeof_toLLBCTy (LLBCSharp.toSymbolicTy sig.retTy)
    rw [toLLBCTy_toSymbolicTy_eq sig.retTy] at this
    exact this.symm
  obtain ⟨hnm, hcases⟩ := findSig?_cases hnodup hfind_sig
  have hex_sym : ∃ fd_sym : LLBCSharp.FunDecl,
      lp.toSymbolicProg.findFun? sig.name = some fd_sym ∧
      fd_sym.params = [] ∧
      fd_sym.regions = sig.regions ∧
      fd_sym.retTy = LLBCSharp.toSymbolicTy sig.retTy ∧
      fd_sym.emitBack = sig.emitBack := by
    rcases hcases with ⟨fd, _, hfind_safe, hsig_eq⟩ | ⟨ef, hef_mem, hef_eq⟩
    · refine ⟨LLBCSharp.toSymbolicFunDecl fd, findFun?_toSymbolicProg_of_safe hfind_safe, ?_, ?_, ?_, ?_⟩
      · have hps : fd.params = [] := by
          have := congrArg LLBC.FunSig.params hsig_eq
          simpa using this.trans hparams
        simp [LLBCSharp.toSymbolicFunDecl, hps]
      · have hrg : fd.regions = sig.regions := by
          have := congrArg LLBC.FunSig.regions hsig_eq
          simpa using this
        simp [LLBCSharp.toSymbolicFunDecl, hrg]
      · have hrt : fd.retTy = sig.retTy := by
          have := congrArg LLBC.FunSig.retTy hsig_eq
          simpa using this
        simp [LLBCSharp.toSymbolicFunDecl, hrt]
      · have heb : Bool.false = sig.emitBack := by
          have := congrArg LLBC.FunSig.emitBack hsig_eq
          simpa using this
        simpa [LLBCSharp.toSymbolicFunDecl] using heb
    · rw [← hef_eq] at hparams ⊢
      refine ⟨ef.sig.toSymbolicStub, findFun?_toSymbolicProg_of_extern hnodup hef_mem, ?_, rfl, rfl, rfl⟩
      simp [LLBC.FunSig.toSymbolicStub, hparams]
  obtain ⟨fd_sym, hfd_sym, hfd_params, hfd_regions, hfd_retTy, hfd_emitBack⟩ := hex_sym
  let idx : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw) :=
    { fnName := sig.name
      fd := fd_sym
      hfd := hfd_sym
      arg_pls := []
      arg_llbcs := []
      arg_hvs := []
      shrArgs := []
      hlen_pls := by simp [hfd_params]
      Ψ_hllc := fun r₁ => iprop(⌜∃ r₂, HLLC.SimRtValStar r₁ r₂ ∧ φ r₂⌝) }
  iintro #Hinv #Hprog Hwp
  ihave #Hall := linkedProg_fnSpecs_sound (st := st) hsub hnodup hext_wf hbc hext_sound $$ Hinv Hprog
  ihave Hwp_raw := linkedProg_hllc_wpWith_call_nil_to_raw hnodup (fun ef he => (hext_wf ef he).2.2)
    hbc hprog hfind_sig hparams hmagic hmagic_prog φ hext_wt $$ Hwp
  ihave Hpre : LLBCSharp.IrisWP.funSpecPre E idx $$ [Hwp_raw]
  · unfold LLBCSharp.IrisWP.funSpecPre; iexists []
    isplitl []
    · ipureintro; dsimp only [idx]; rw [hfd_params]; exact ⟨rfl, rfl, rfl, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, List.map]; iexact Hwp_raw
  iapply _root_.Iris.wp_fupd
  iapply (_root_.Iris.wp_mono (Φ := LLBCSharp.IrisWP.funSpecPost E idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold LLBCSharp.IrisWP.funSpecPost LLBCSharp.FunDecl.hasMutSignature; dsimp only [idx]
      rw [hfd_params, hfd_regions, hfd_retTy, hfd_emitBack]
      simp only [List.any_nil, Bool.or_false]
      iintro ⟨%v_ret_llbc, %_, %hv_ret, %backHVs, %_, ⟨%hlen_vs, %_, %_, %htm, %_, %_⟩, #Hvc, _, _, Hfupd, _⟩
      imod Hfupd with ⟨%r₂, %hsim, %hφ⟩
      imodintro; iright
      iexists vs_ret, v_ret_llbc, hv_ret, backHVs, r₂
      isplitl []
      · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hsim, hφ⟩
      · iexact Hvc
    | eff eff =>
      cases eff with
      | panic =>
        unfold LLBCSharp.IrisWP.funSpecPost; dsimp only [idx]
        iintro Hfupd; imod Hfupd with ⟨%r₂, %hsim, %hφ⟩
        cases hsim; imodintro; ileft; ipureintro; exact ⟨rfl, hφ⟩
      | ret | brk _ | cont _ =>
        unfold LLBCSharp.IrisWP.funSpecPost; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show (PL.Iris.Expr.call sig.name []) =
        PL.Iris.Expr.call (LLBCSharp.IrisWP.funSpecFn idx)
          (PL.Iris.EctxItem.valExprs (LLBCSharp.IrisWP.funSpecArgs idx)) from rfl]
    irevert Hall; unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.AllFnSpecs; iintro #Hall
    iapply Hall $$ %idx Hpre

private theorem simVal_eq_of_noLam : ∀ {v₁ v₂ : HLLC.Val}, HLLC.SimVal v₁ v₂ →
    LLBCSharp.hllcValHasNoLam v₁ = Bool.true → v₁ = v₂
  | _, _, .lit _, _ | _, _, .rawPtr _ _, _ => rfl
  | _, _, .pair h₀ h₁, hno => by
    simp only [LLBCSharp.hllcValHasNoLam, Bool.and_eq_true] at hno
    rw [simVal_eq_of_noLam h₀ hno.1, simVal_eq_of_noLam h₁ hno.2]
  | _, _, .inl h₀, hno => by simp only [LLBCSharp.hllcValHasNoLam] at hno; rw [simVal_eq_of_noLam h₀ hno]
  | _, _, .inr h₀, hno => by simp only [LLBCSharp.hllcValHasNoLam] at hno; rw [simVal_eq_of_noLam h₀ hno]
  | _, _, .lam _ _, hno => by simp [LLBCSharp.hllcValHasNoLam] at hno

private theorem simValStar_eq_of_noLam {v₁ v₂ : HLLC.Val} (h : HLLC.SimValStar v₁ v₂)
    (hno : LLBCSharp.hllcValHasNoLam v₁ = Bool.true) : v₁ = v₂ := by
  induction h with
  | refl _ => rfl
  | step h₁ _ ih =>
    have heq := simVal_eq_of_noLam h₁ hno; subst heq; exact ih hno

private theorem ownPlainVal_hasNoLam {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : LLBCSharp.IrisWP.OwnPlainVal v_llbc hv) :
    LLBCSharp.hllcValHasNoLam hv = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.hllcValHasNoLam, ih₀, ih₁]
  | left _ ih | right _ ih => exact ih

private theorem hasValConcretizes_to_valConcretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (addrof : LLBC.Loan → PL.Addr) :
    LLBC.Iris.HasValConcretizes (GF := GF) v vs ⊢ ⌜LLBC.Iris.ValConcretizes addrof v vs⌝ := by
  induction hp generalizing vs with
  | lit _ | rawPtr _ _ => exact .rfl
  | pair h₀ h₁ ih₀ ih₁ =>
    dsimp only [LLBC.Iris.HasValConcretizes]
    iintro ⟨%vs₀, %vs₁, %heq, H₀, H₁⟩
    icases ih₀ $$ H₀ with %hc₀; icases ih₁ $$ H₁ with %hc₁
    ipureintro; exact ⟨vs₀, vs₁, heq, hc₀, hc₁⟩
  | left _ ih =>
    dsimp only [LLBC.Iris.HasValConcretizes]
    iintro ⟨%vs₀, %pad, ⟨%heq, %hpad⟩, H₀⟩
    icases ih $$ H₀ with %hc₀
    ipureintro; exact ⟨vs₀, pad, heq, hc₀, hpad⟩
  | right _ ih =>
    dsimp only [LLBC.Iris.HasValConcretizes]
    iintro ⟨%vs₀, %pad, ⟨%heq, %hpad⟩, H₀⟩
    icases ih $$ H₀ with %hc₀
    ipureintro; exact ⟨vs₀, pad, heq, hc₀, hpad⟩

/-- Plain-return specialization of `linkedProg_hllc_wpWith_to_pl_wp`. -/
theorem linkedProg_hllc_wpWith_to_pl_wp_plain {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hext_sound : ∀ ef ∈ lp.externFuns,
      ExternFnBodySound st E lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw) := by simp)
    (φ : HLLC.Iris.RtVal → Prop)
    (hnot_panic : ¬ φ .panic)
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      HLLC.Iris.wpWith MSpecs E prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call sig.name []) @ st ; E {{ w,
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
          w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
          LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
          LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
          φ (.val hv_ret)⌝ }} := by
  iintro #Hinv #Hprog Hwp
  ihave Hwp_e := linkedProg_hllc_wpWith_to_pl_wp (st := st) hsub hnodup hext_wf hbc hext_sound
    hprog hfind_sig hparams hmagic hmagic_prog φ hext_wt $$ Hinv Hprog Hwp
  have hnm := hasMutBorrows_false_of_hasBorrows_false hnb
  iapply (_root_.Iris.wp_mono (fun w => by
    iintro (⟨_, %hφ⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, %r₂, ⟨%hw, %hlen, %htm, %hsim, %hφ⟩, Hvc⟩)
    · exact False.elim (hnot_panic hφ)
    · simp only [hno_emit, hnm, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsim
      have hp := htm.inv_plain hnb
      icases hasValConcretizes_to_valConcretizes hp.to_ownPlainVal (fun _ => default) $$ Hvc with %hvc
      cases hsim with
      | val hsv =>
        have heq := simValStar_eq_of_noLam hsv (ownPlainVal_hasNoLam hp.to_ownPlainVal)
        subst heq; ipureintro; exact ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

/-! ## 7. End-to-End `PL` Adequacy for `LinkedProg` -/

abbrev initPLProgRtState (plProg : PL.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Mem) }

abbrev PLCallPostSig (sig : LLBC.FunSig) (φ : HLLC.Iris.RtVal → Prop) :
    PL.Iris.RtVal → Prop := fun w =>
  (w = .eff .panic ∧ φ .panic) ∨
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (r₂ : HLLC.Iris.RtVal),
    w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
    LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
    HLLC.SimRtValStar (.val (if (sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows) && !sig.regions.isEmpty then hv_ret.pair (LLBCSharp.mkTupleVal backHVs) else hv_ret)) r₂ ∧ φ r₂

abbrev PLCallPostPlainSig (sig : LLBC.FunSig) (φ : HLLC.Iris.RtVal → Prop) :
    PL.Iris.RtVal → Prop := fun w =>
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
    w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
    LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
    φ (.val hv_ret)

abbrev PLSafeLinkedCall (lp : LinkedProg) (sig : LLBC.FunSig) (φ : HLLC.Iris.RtVal → Prop) : Prop :=
  _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
    (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostPlainSig sig φ v)

private theorem plProg_findFun?_of_mem_of_nodup {plProg : PL.Prog}
    (hnodup : (plProg.map PL.FunDecl.name).Nodup) {plFd : PL.FunDecl} (hmem : plFd ∈ plProg) :
    plProg.findFun? plFd.name = some plFd := by
  induction plProg with
  | nil => simp at hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem_ds
    · simp [PL.Prog.findFun?]
    · have hne : d.name ≠ plFd.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hmem_ds)
      simp only [PL.Prog.findFun?, List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup.2 hmem_ds

private theorem ownPLProg_of_fnEnvMap_local {GF : BundledGFunctors} [LLBC.Iris.LLBCGS .hasLC GF]
    {plProg : PL.Prog} (hnodup : (plProg.map PL.FunDecl.name).Nodup) :
    ([∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv plProg, (f ↦fn fd)) ⊢@{IProp GF}
      LLBC.Iris.ownPLProg plProg := by
  have go : ∀ {fns : PL.Iris.FnEnv} {ps : PL.Prog},
      (∀ plFd ∈ ps, Iris.Std.PartialMap.get? (M := PL.Iris.FnEnvF) fns plFd.name = some plFd) →
      ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ⊢@{IProp GF} LLBC.Iris.ownPLProg ps := by
    intro fns ps hsub
    induction ps with
    | nil => iintro _; iapply LLBC.Iris.ownPLProg_nil.2; itrivial
    | cons plFd rest ih =>
      iintro #Hmap
      have hget := hsub plFd (List.mem_cons_self ..)
      ihave #Hfd := BigSepM.bigSepM_lookup (M := PL.Iris.FnEnvF) hget $$ Hmap
      ihave #Hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) $$ Hmap
      iapply (LLBC.Iris.ownPLProg_cons plFd rest).2
      iframe Hfd Hrest
  refine go fun plFd hmem => ?_
  rw [PL.Iris.Prog.get?_toFnEnv]
  exact plProg_findFun?_of_mem_of_nodup hnodup hmem

/-- General custom-`GF` adequacy for `LinkedProg`: supports allocating custom ghost invariants
    inside `|={⊤}=>` before choosing `MSpecs : HLLC.Iris.MagicSpecs GF`, concluding `.NotStuck`
    Iris adequacy for any 0-arg entry point `sig`. -/
theorem pl_safe_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (φ : HLLC.Iris.RtVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : HLLC.Iris.MagicSpecs GF)
          (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs),
          ⌜(∀ ef ∈ lp.externFuns,
              ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef) ∧
            HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw)⌝ ∗
          HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostSig sig φ v) := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine LLBC.Iris.llbc_adequacy_empty (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    (PL.Iris.Expr.call sig.name []) (PLCallPostSig sig φ) (fun [LLBC.Iris.LLBCGS .hasLC GF] => ?_)
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap_local hnd_pl $$ Hfns
  iapply _root_.Iris.fupd_wp
  imod Hinit $$ Hinv with ⟨%MSpecs, %hmagic, ⟨%hext_sound, %hmagic_prog⟩, Hwp_h⟩
  imodintro
  ihave Hwp_e := linkedProg_hllc_wpWith_to_pl_wp (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
    hnodup hext_wf hbc hext_sound hprog hfind_sig hparams hmagic hmagic_prog φ hext_wt $$ Hinv Hprog Hwp_h
  iapply (_root_.Iris.wp_mono (fun w => by
    iintro (%hp | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, %r₂, %h, _⟩)
    · ipureintro; exact .inl hp
    · ipureintro; exact .inr ⟨vs_ret, v_ret_llbc, hv_ret, backHVs, r₂, h⟩)) $$ Hwp_e

/-- `pl_safe_of_linkedProg_wp_gen` specialized to plain return values (`PLCallPostPlainSig`)
    under arbitrary ghost functor bundle `GF`, concluding `PLSafeLinkedCall`. -/
theorem pl_safe_of_linkedProg_wp_plain_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (φ : HLLC.Iris.RtVal → Prop)
    (hnot_panic : ¬ φ .panic := by nofun)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : HLLC.Iris.MagicSpecs GF)
          (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs),
          ⌜(∀ ef ∈ lp.externFuns,
              ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef) ∧
            HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw)⌝ ∗
          HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    PLSafeLinkedCall lp sig φ := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine LLBC.Iris.llbc_adequacy_empty (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    (PL.Iris.Expr.call sig.name []) (PLCallPostPlainSig sig φ) (fun [LLBC.Iris.LLBCGS .hasLC GF] => ?_)
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap_local hnd_pl $$ Hfns
  iapply _root_.Iris.fupd_wp
  imod Hinit $$ Hinv with ⟨%MSpecs, %hmagic, ⟨%hext_sound, %hmagic_prog⟩, Hwp_h⟩
  imodintro
  iapply linkedProg_hllc_wpWith_to_pl_wp_plain (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
    hnodup hext_wf hbc hext_sound hprog hfind_sig hparams hnb hmagic hmagic_prog φ hnot_panic
    hext_wt hno_emit $$ Hinv Hprog Hwp_h

/-- Stateless / `LLBCS` end-to-end adequacy theorem for linked programs: concludes `.NotStuck`
    adequacy, small-step panic-freedom, and `PLCallPostPlainSig sig φ`. -/
theorem pl_not_panic_of_linked_hllc_wp
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Iris.MagicSpecs LLBC.Iris.LLBCS)
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef)
    (hmagic : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs)
    (hmagic_prog : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Prog.MagicRetValid (@hmagic inst).validRet (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {φ : HLLC.Iris.RtVal → Prop}
    (hnot_panic : ¬ φ .panic := by nofun)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜φ r⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    PLSafeLinkedCall lp sig φ := by
  refine pl_safe_of_linkedProg_wp_plain_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc hprog hfind_sig hparams hnb φ hnot_panic (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_) hext_wt hno_emit
  iintro _
  imodintro
  iexists (@MSpecs inferInstance), (@hmagic inferInstance)
  isplitl []
  · ipureintro; exact ⟨hext_sound, @hmagic_prog inferInstance⟩
  · iapply (@hwp inferInstance)

/-- Concrete-literal Iris `.NotStuck` adequacy for `LinkedProg` under arbitrary `GF`. -/
theorem pl_adequate_lit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : HLLC.Iris.MagicSpecs GF)
          (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs),
          ⌜(∀ ef ∈ lp.externFuns,
              ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef) ∧
            HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw)⌝ ∗
          HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜r = .val (.lit l)⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_safe_of_linkedProg_wp_plain_gen (GF := GF) hnodup hext_wf hbc hprog hfind_sig
    hparams hnb (fun r => r = .val (.lit l)) (by nofun) Hinit hext_wt hno_emit
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, hw, _, hp, hvc, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc (HLLC.Iris.RtVal.val.inj hφ)

/-- Direct Iris `.NotStuck` adequacy for a `()`-returning entry point (such as `main`) in a `LinkedProg`. -/
theorem pl_adequate_unit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : HLLC.Iris.MagicSpecs GF)
          (hmagic : HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs),
          ⌜(∀ ef ∈ lp.externFuns,
              ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef) ∧
            HLLC.Prog.MagicRetValid hmagic.validRet (lp.toHLLCProgRaw safeHLLCRaw)⌝ ∗
          HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜r = .unit⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc hprog .unit hfind_sig
    hparams hnb Hinit hext_wt hno_emit

/-- Stateless (`LLBCS`) Iris `.NotStuck` adequacy for a `()`-returning entry point in a `LinkedProg`. -/
theorem pl_adequate_unit_of_linked_hllc_wp
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Iris.MagicSpecs LLBC.Iris.LLBCS)
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound .NotStuck ⊤ lp (lp.toHLLCProgRaw safeHLLCRaw) MSpecs ef)
    (hmagic : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Iris.MagicSpecs.SimCompatible (lp.toHLLCProgRaw safeHLLCRaw) MSpecs)
    (hmagic_prog : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      HLLC.Prog.MagicRetValid (@hmagic inst).validRet (lp.toHLLCProgRaw safeHLLCRaw))
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wpWith MSpecs ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜r = .unit⌝)))
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  have had := pl_not_panic_of_linked_hllc_wp hnodup hext_wf hbc hprog MSpecs
    hext_sound hmagic hmagic_prog hfind_sig hparams hnb (by nofun) hwp hext_wt hno_emit
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, hw, _, hp, hvc, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc (HLLC.Iris.RtVal.val.inj hφ)

/-- Magic-free stateless (`LLBCS`) Iris `.NotStuck` adequacy for a `()`-returning entry point in a
    `LinkedProg`: instantiates `MSpecs := HLLC.Iris.MagicSpecs.empty`, `SimCompatible.empty`, and
    `magicRetValid_top` automatically so linked programs whose external functions use direct
    `HLLC.Expr` bodies (e.g. with `.ub`) need zero `MagicSpecs` plumbing. -/
theorem pl_adequate_unit_of_linked_pure_hllc_wp
    {lp : LinkedProg} {safeHLLCRaw prog_hllc : HLLC.Prog}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : List.Forall₂ (LLBCSharp.BorrowChecksHLLC lp.toSymbolicProg (lp.toHLLCProgRaw safeHLLCRaw))
      (LLBCSharp.toSymbolicProg lp.safeFuns) safeHLLCRaw)
    (hext_wt : ∀ ef ∈ lp.externFuns, ∀ body, ef.hllcBody? = some body →
      HLLC.HasType (lp.toHLLCProgRaw safeHLLCRaw) (ef.sig.toHLLCDecl body).params
        body (ef.sig.toHLLCDecl body).retTy := by
      intro ef hef body hb
      repeat (cases hef with | head => cases hb | tail _ hef => ?_)
      cases hef)
    (hprog : prog_hllc = lp.toHLLCProgRaw safeHLLCRaw ∨
      prog_hllc = HLLC.simplifyProg (lp.toHLLCProgRaw safeHLLCRaw))
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck ⊤ lp
        (lp.toHLLCProgRaw safeHLLCRaw) (HLLC.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call sig.name []) (fun r => iprop(⌜r = .unit⌝)))
    (hno_emit : sig.emitBack = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linked_hllc_wp hnodup hext_wf hbc hprog
    (fun [_] => HLLC.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    hext_sound
    (fun [_] => HLLC.Iris.MagicSpecs.SimCompatible.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) _)
    (fun [_] fd _ => fd.body.magicRetValid_top)
    hfind_sig hparams hnb hwp hext_wt hno_emit

end LeanDev
