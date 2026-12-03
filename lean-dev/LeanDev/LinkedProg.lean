/-
  End-to-End Safe + Unsafe Program Linking (`LinkedProg`) on Top of `PL.Iris` & `ITree.Iris`:
  1. `ExternFun Eff`, `ExternFun.ofFnLean`, `ExternFun.WellFormed`, and `LinkedProg Eff`
     (with open `SemAdtEnv` defaulting to `SemAdtEnv.empty`).
  2. Pure lookup, `Nodup`, and `LinkedProg.fnEnv` helpers.
  3. `ExternFnBodySound` (parameterized by `[LLBC.Iris.LLBCBaseGS hlc GF]`, thread-indexed
     `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`, quantified over `γt`, `E` with
     `↑LLBC.Iris.syncN ⊆ E`) and ergonomic constructors `externFnBodySound_of_fSem`,
     `externFnBodySound_of_fnLean`, `externFnBodySound_of_const_*`, and `externFnBodySound_of_pure_fnLean`.
  4. Whole-program Löb fixpoint `linkedProg_fnSpecs_quant_sound` & `linkedProg_fnSpecs_sound`
     combining `LLBCSharp.IrisWP.fn_body_sound_sym` and `ExternFnBodySound`.
  5. Closed entry-point transfer (`linkedProg_itree_wpWith_to_pl_wp`,
     `linkedProg_itree_wpWith_to_pl_wp_plain`) and end-to-end `PL` adequacy
     (`pl_safe_of_linkedProg_wp_gen`, `pl_safe_of_linkedProg_wp_plain_gen`,
     `pl_not_panic_of_linked*_itree_wp`, `pl_adequate_lit_of_linkedProg_wp_gen`,
     `pl_adequate_unit_of_linkedProg_wp_gen`, `pl_adequate_*_of_linked*_itree_wp`).
-/
import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Extern
import LeanDev.LLBCSharp.IrisWP.FnSound

namespace LeanDev

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

/-! ## 1. `ExternFun` & `LinkedProg` -/

/-- Specification, `ITree` semantic stub (`fSem : LLBCSharp.FnSem Eff`), and low-level `PL`
    implementation (`plDecl`) of an external (`unsafe`) function. -/
structure ExternFun (Eff : LeanDev.ITree.Effect) where
  sig    : LLBC.FunSig
  plDecl : PL.FunDecl
  fSem   : LLBCSharp.FnSem Eff

/-- Build an `ExternFun Eff` directly from a typed Lean model
    `fLean : LLBCSharp.FnLean Eff sig.toSymbolicStub`. -/
def ExternFun.ofFnLean {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLean Eff sig.toSymbolicStub) : ExternFun Eff :=
  { sig := sig, plDecl := plDecl, fSem := LLBCSharp.wrapFnToSem sig.toSymbolicStub fLean }

@[simp]
theorem ExternFun.ofFnLean_sig {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLean Eff sig.toSymbolicStub) :
    (ExternFun.ofFnLean sig plDecl fLean).sig = sig := rfl

@[simp]
theorem ExternFun.ofFnLean_plDecl {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLean Eff sig.toSymbolicStub) :
    (ExternFun.ofFnLean sig plDecl fLean).plDecl = plDecl := rfl

@[simp]
theorem ExternFun.ofFnLean_fSem {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLean Eff sig.toSymbolicStub) :
    (ExternFun.ofFnLean sig plDecl fLean).fSem =
      LLBCSharp.wrapFnToSem sig.toSymbolicStub fLean := rfl

/-- Structural well-formedness of an external function: `PL` signature match (`MatchesLLBCSig`)
    and duplicate-free region parameters. -/
def ExternFun.WellFormed {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) : Prop :=
  ef.plDecl.MatchesLLBCSig ef.sig ∧
  ef.sig.regions.Nodup

/-- Decidable Stage 1a flatness & region well-formedness check for an external function signature:
    empty `nestedInnerRegions`, all parameter/return regions declared in `sig.regions`, and no
    self-nested mutable borrows. -/
def ExternFun.isFlatWF {Eff : LeanDev.ITree.Effect} (ef : ExternFun Eff) : Bool :=
  let fd_s := ef.sig.toSymbolicStub
  fd_s.nestedInnerRegions.isEmpty &&
  fd_s.params.all (fun p => p.2.allRegions.all (fun ρ => fd_s.regions.contains ρ)) &&
  fd_s.retTy.allRegions.all (fun ρ => fd_s.regions.contains ρ) &&
  !LLBCSharp.hasSelfNestedMut fd_s.params fd_s.retTy

/-- A linked program combining borrow-checked safe `LLBC` functions (`safeFuns` with ITree
    semantics `safeFnEnv`), external `PL` functions (`externFuns`) carrying `LLBC` signatures
    and ITree specifications `fSem`, and an open semantic ADT environment `adtEnv`
    (defaulting to `SemAdtEnv.empty`). -/
structure LinkedProg (Eff : LeanDev.ITree.Effect) where
  externFuns : List (ExternFun Eff)
  safeFuns   : LLBC.Prog
  safeFnEnv  : LLBCSharp.FnEnv Eff
  adtEnv     : ∀ {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF], LLBC.Iris.SemAdtEnv hlc GF :=
    fun {_ _ _} => LLBC.Iris.SemAdtEnv.empty
  adtEnv_wf  : ∀ {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF],
    LLBC.Iris.WellFormedSemAdtEnv (adtEnv (hlc := hlc) (GF := GF)) :=
    by intro _ _ _; exact LLBC.Iris.WellFormedSemAdtEnv.empty

namespace LinkedProg

def toSymbolicProg {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg lp.safeFuns ++ lp.externFuns.map (fun ef => ef.sig.toSymbolicStub)

def toPLProg {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : PL.Prog :=
  PL.compileProg lp.safeFuns ++ lp.externFuns.map (·.plDecl)

def allSigs {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : List LLBC.FunSig :=
  lp.safeFuns.map LLBC.FunDecl.sig ++ lp.externFuns.map (·.sig)

def findSig? {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) (fn : LLBC.FunName) :
    Option LLBC.FunSig :=
  lp.allSigs.find? (·.name == fn)

/-- Combined ITree function environment mapping external functions to `ef.fSem` and falling back
    to `lp.safeFnEnv` for safe (and remaining) names. -/
def fnEnv {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : LLBCSharp.FnEnv Eff :=
  fun nm =>
    match lp.externFuns.find? (·.sig.name == nm) with
    | some ef => some ef.fSem
    | none    => lp.safeFnEnv nm

end LinkedProg

/-! ## 3. Pure Lookup, `Nodup`, & `fnEnv` Helpers -/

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

private theorem allSigs_map_name {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) :
    lp.allSigs.map (·.name) =
      lp.safeFuns.map LLBC.FunDecl.name ++ lp.externFuns.map (fun ef => ef.sig.name) := by
  simp [LinkedProg.allSigs, List.map_append, List.map_map, Function.comp_def]

private theorem toPLProg_map_name {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) :
    lp.toPLProg.map PL.FunDecl.name =
      lp.safeFuns.map LLBC.FunDecl.name ++ lp.externFuns.map (fun ef => ef.plDecl.name) := by
  simp [LinkedProg.toPLProg, PL.compileProg, List.map_append, List.map_map, Function.comp_def,
    PL.compileFunDecl]

private theorem toPLProg_nodup {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext : ∀ ef ∈ lp.externFuns, ef.plDecl.name = ef.sig.name) :
    (lp.toPLProg.map PL.FunDecl.name).Nodup := by
  rw [toPLProg_map_name]
  have hmap : lp.externFuns.map (fun ef => ef.plDecl.name) =
      lp.externFuns.map (fun ef => ef.sig.name) :=
    List.map_congr_left fun ef hef => hext ef hef
  rw [hmap]
  rwa [← allSigs_map_name]

private theorem find_externFun_stub {Eff : LeanDev.ITree.Effect} {efs : List (ExternFun Eff)}
    {fn : LLBC.FunName} {fd : LLBCSharp.FunDecl}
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

private theorem find?_extern_of_mem {Eff : LeanDev.ITree.Effect} {efs : List (ExternFun Eff)}
    {ef : ExternFun Eff} (hnd : (efs.map (fun e => e.sig.name)).Nodup) (hmem : ef ∈ efs) :
    efs.find? (fun e => e.sig.name == ef.sig.name) = some ef := by
  induction efs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

theorem LinkedProg.fnEnv_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (hnd : (lp.externFuns.map (fun e => e.sig.name)).Nodup)
    {ef : ExternFun Eff} (hmem : ef ∈ lp.externFuns) :
    lp.fnEnv ef.sig.name = some ef.fSem := by
  simp [LinkedProg.fnEnv, find?_extern_of_mem hnd hmem]

@[simp]
theorem LinkedProg.fnEnv_safe_of_not_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    {nm : LLBC.FunName} (hnot : nm ∉ lp.externFuns.map (fun e => e.sig.name)) :
    lp.fnEnv nm = lp.safeFnEnv nm := by
  simp [LinkedProg.fnEnv, find?_none_of_not_mem_map hnot]

theorem LinkedProg.fnEnv_safe {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    {fd : LLBC.FunDecl} (hmem : fd ∈ lp.safeFuns) :
    lp.fnEnv fd.name = lp.safeFnEnv fd.name := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  refine lp.fnEnv_safe_of_not_extern fun hbad => ?_
  exact (not_mem_of_nodup_append_left hnd_all hbad) (List.mem_map_of_mem hmem)

private theorem mem_toPLProg_of_safe {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    {fd : LLBC.FunDecl} (hmem : fd ∈ lp.safeFuns) :
    PL.compileFunDecl fd ∈ lp.toPLProg :=
  List.mem_append_left _ (List.mem_map_of_mem hmem)

private theorem mem_toPLProg_of_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    {ef : ExternFun Eff} (hmem : ef ∈ lp.externFuns) :
    ef.plDecl ∈ lp.toPLProg :=
  List.mem_append_right _ (List.mem_map_of_mem hmem)

@[reducible]
private def lpGS {hlc : HasLC} {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : LLBC.Iris.LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := lp.adtEnv
  adtEnv_wf := lp.adtEnv_wf

/-! ## 4. External Body Soundness (`ExternFnBodySound`) & Typed `FnLean` Unfolding -/

/-- `PL`-level call-body verification obligation matching `LLBC.Iris.lwp_call_invoke` for an
    external function `ef` inside a linked program `lp` under thread-indexed magic specs
    `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`.
    Quantified over all `(γt : LLBC.ThreadId)` and `(E : CoPset)` with `↑LLBC.Iris.syncN ⊆ E`,
    exposing the quantified mutually-recursive `□ (∀ γt' E', ⌜↑syncN ⊆ E'⌝ -∗ ProgFnSpecs ...)`
    assumption so `spawn`/`scope` and recursive externals can invoke functions on any thread/mask. -/
def ExternFnBodySound {hlc : HasLC} (st : Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff) (ef : ExternFun Eff) : Prop :=
  let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
  ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
    ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
      i.fnName = ef.sig.name →
      i.fd = ef.sig.toSymbolicStub →
      ⊢@{IProp GF}
        LLBC.Iris.ownPLProg lp.toPLProg -∗
        □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
            @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
              lp.toSymbolicProg lp.fnEnv) -∗
        @LLBCSharp.IrisWP.funSpecPreBody hlc γt E GF _ Eff { mspecs := MSpecs γt }
          lp.toSymbolicProg lp.fnEnv i -∗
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
          LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
              (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
            st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
              lp.toSymbolicProg i)

private theorem shrTokMatch_split_append
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {l₀ l₁ : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal)}
    (h : LLBCSharp.IrisWP.ShrTokMatch xs (l₀ ++ l₁)) :
    ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧
      LLBCSharp.IrisWP.ShrTokMatch xs₀ l₀ ∧ LLBCSharp.IrisWP.ShrTokMatch xs₁ l₁ := by
  induction l₀ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons a l₀ ih =>
    cases h with
    | @cons x _ xs' _ hx hrest =>
      obtain ⟨xs₀, xs₁, rfl, hm₀, hm₁⟩ := ih hrest
      exact ⟨x :: xs₀, xs₁, rfl, .cons hx hm₀, hm₁⟩

theorem tyMatches_and_shrTokMatch_valHasType :
    ∀ {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : LLBCSharp.DataVal}
      {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)},
      LLBCSharp.IrisWP.TyMatchesLLBC τ v_llbc hv →
      LLBCSharp.IrisWP.ShrTokMatch xs (LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv) →
      LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData τ)
  | _, _, _, _, .plain _ hp, _ => hp.valHasType
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁, xs, .pair htm₀ htm₁, hshr => by
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨_, _, _, hshr₀, hshr₁⟩ := shrTokMatch_split_append hshr
    exact .pair (tyMatches_and_shrTokMatch_valHasType htm₀ hshr₀)
      (tyMatches_and_shrTokMatch_valHasType htm₁ hshr₁)
  | .sum _ _, .left _ _, .inl _, _, .left htm₀ _, hshr =>
    .inl (tyMatches_and_shrTokMatch_valHasType htm₀ hshr)
  | .sum _ _, .right _ _, .inr _, _, .right htm₁ _, hshr =>
    .inr (tyMatches_and_shrTokMatch_valHasType htm₁ hshr)
  | .adt _, .adt _ _ _ _, .adt _ _, _, .adt _ heq hmv _, _ => by
    cases heq; exact .adt rfl hmv
  | .refMut _ _, .borrowMut _ _, _, _, .mut _ hp, _ => hp.valHasType
  | .refMut _ _, .borrowMut _ _, _, _, .mutProj _ _ hs, _ => hs.valHasType
  | .ref _ _, .borrowShr _, _, _, .shr hnb, hshr => by
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    cases hshr with
    | cons hx _ =>
      have hxt := hx.2.2.1
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hxt
      exact hxt.valHasType
  | .ref _ _, .borrowShr _, _, _, .shrProj _ _ hty, _ => hty

theorem forall2_tyMatches_and_shrTokMatch_valHasType :
    ∀ {params : List (LLBCSharp.Var × LLBCSharp.Ty)}
      {v_llbcs : List LLBC.Val} {hvs : List LLBCSharp.DataVal}
      {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)},
      v_llbcs.length = params.length →
      hvs.length = params.length →
      List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        params (v_llbcs.zip hvs) →
      LLBCSharp.IrisWP.ShrTokMatch shrArgs
        ((params.zip (v_llbcs.zip hvs)).flatMap fun q =>
          LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
      List.Forall₂ (fun τ dv => LLBCSharp.DataValHasTy dv (LLBCSharp.eraseTyData τ))
        (params.map Prod.snd) hvs
  | [], [], [], _, _, _, _, _ => .nil
  | _ :: _, [], _, _, h, _, _, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by cases h
  | [], _ :: _, _, _, h, _, _, _ => by cases h
  | [], [], _ :: _, _, _, h, _, _ => by cases h
  | (_, _) :: ps, v :: vs, hv :: hvs, shrArgs, hl₁, hl₂, htm, hshr => by
    simp only [List.zip_cons_cons, List.flatMap_cons] at htm hshr
    cases htm with
    | cons hhd htl =>
      obtain ⟨_, _, _, hshr₀, hshr₁⟩ := shrTokMatch_split_append hshr
      exact .cons (tyMatches_and_shrTokMatch_valHasType hhd hshr₀)
        (forall2_tyMatches_and_shrTokMatch_valHasType
          (Nat.succ.inj hl₁) (Nat.succ.inj hl₂) htl hshr₁)

/-- Ergonomic constructor for `ExternFnBodySound` (thread-indexed `MSpecs`): unpacks
    `funSpecPreBody`, resolves `lp.fnEnv` at `ef.sig.name` to `ef.fSem`, and hands the `LWP γt`
    body verification proof detached `ownVal γt` arguments, `rawShrTokBag γt`, and
    `LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree`. -/
theorem externFnBodySound_of_fSem {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_llbcs.length = ef.sig.params.length →
          i.arg_hvs.length = ef.sig.params.length →
          List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
            ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
          LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
            ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
              fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
          ⊢@{IProp GF}
            LLBC.Iris.ownPLProg lp.toPLProg -∗
            □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                  lp.toSymbolicProg lp.fnEnv) -∗
            ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
              ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
            LLBCSharp.IrisWP.rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
            LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree -∗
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
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  intro γt E hsub
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  intro i hi_fn hi_fd
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  unfold LLBCSharp.IrisWP.funSpecPreBody
  icases Hpre with ⟨%f_sem, ⟨%hfind, %hl_llbc, %hl_hvs, %htm, %hshr⟩, Hargs, Htoks, Hwp⟩
  have hps_len : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
    simp [LLBC.FunSig.toSymbolicStub]
  rw [hi_fd, hps_len] at hl_llbc hl_hvs
  rw [hi_fd] at htm hshr
  rw [hi_fn, hfind_sem] at hfind
  cases hfind
  iapply (hbody γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr) $$
    Hprog Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-- Ergonomic constructor for `ExternFnBodySound` (thread-indexed `MSpecs`) when
    `ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean`: automatically unpacks
    `funSpecPreBody`, recovers typed Lean arguments `args : LLBCSharp.EraseTuple ...`,
    and hands the `LWP γt` body proof `wpWith (MSpecs γt) E i.Φ_panic (fLean args) ...`. -/
theorem externFnBodySound_of_fnLean {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (args : LLBCSharp.EraseTuple (ef.sig.toSymbolicStub.params.map Prod.snd)),
            i.arg_llbcs.length = ef.sig.params.length →
            i.arg_hvs.length = ef.sig.params.length →
            i.arg_hvs = LLBCSharp.toDataTuple (ef.sig.toSymbolicStub.params.map Prod.snd) args →
            List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
              ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
            LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
              ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
                fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                    lp.toSymbolicProg lp.fnEnv) -∗
              ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
                ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
              LLBCSharp.IrisWP.rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
              LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic (fLean args)
                (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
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
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  refine externFnBodySound_of_fSem hfind_sem
    fun γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr => ?_
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  have hhasTy := forall2_tyMatches_and_shrTokMatch_valHasType
    (by simpa [LLBC.FunSig.toSymbolicStub] using hl_llbc)
    (by simpa [LLBC.FunSig.toSymbolicStub] using hl_hvs) htm hshr
  obtain ⟨args, hargs_eq⟩ := LLBCSharp.exists_toDataTuple_of_forall2_hasTy hhasTy
  have hwp_step :
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree ⊢
        LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic (fLean args)
          (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) := by
    rw [hsem, ← hargs_eq, LLBCSharp.wrapFnToSem_toDataTuple, LeanDev.ITree.Iris.wpWith_bind_eq]
    simp only [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hwp
    iapply (LeanDev.ITree.Iris.wpWith_wand_fupd (MSpecs := MSpecs γt) (M := E)) $$ [] [] Hwp
    · iintro Hp; imodintro; iexact Hp
    · iintro %r Hr; iexact Hr
  iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  ihave Hwp' := hwp_step $$ Hwp
  iapply (hbody γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq.symm htm hshr) $$
    Hprog Hall Hargs Htoks Hwp' %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-- Non-thread-indexed specialization of `externFnBodySound_of_fSem` for libraries whose
    `MSpecs : MagicSpecs GF Eff` does not depend on `γt`. -/
theorem externFnBodySound_of_const_fSem {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_llbcs.length = ef.sig.params.length →
          i.arg_hvs.length = ef.sig.params.length →
          List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
            ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
          LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
            ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
              fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
          ⊢@{IProp GF}
            LLBC.Iris.ownPLProg lp.toPLProg -∗
            □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs }
                  lp.toSymbolicProg lp.fnEnv) -∗
            ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
              ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
            LLBCSharp.IrisWP.rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
            LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree -∗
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
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st (fun _ => MSpecs) lp ef :=
  externFnBodySound_of_fSem hfind_sem hbody

/-- Non-thread-indexed specialization of `externFnBodySound_of_fnLean` for libraries whose
    `MSpecs : MagicSpecs GF Eff` does not depend on `γt`. -/
theorem externFnBodySound_of_const_fnLean {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (args : LLBCSharp.EraseTuple (ef.sig.toSymbolicStub.params.map Prod.snd)),
            i.arg_llbcs.length = ef.sig.params.length →
            i.arg_hvs.length = ef.sig.params.length →
            i.arg_hvs = LLBCSharp.toDataTuple (ef.sig.toSymbolicStub.params.map Prod.snd) args →
            List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
              ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
            LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
              ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
                fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs }
                    lp.toSymbolicProg lp.fnEnv) -∗
              ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
                ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
              LLBCSharp.IrisWP.rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
              LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (fLean args)
                (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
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
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st (fun _ => MSpecs) lp ef :=
  externFnBodySound_of_fnLean hfind_sem hsem hbody

/-- `EmptyE` (`MagicSpecs.empty`) specialization of `externFnBodySound_of_const_fnLean`. -/
theorem externFnBodySound_of_pure_fnLean {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    {ef : ExternFun LeanDev.ITree.EmptyE}
    {fLean : LLBCSharp.FnLean LeanDev.ITree.EmptyE ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := LeanDev.ITree.EmptyE) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (args : LLBCSharp.EraseTuple (ef.sig.toSymbolicStub.params.map Prod.snd)),
            i.arg_llbcs.length = ef.sig.params.length →
            i.arg_hvs.length = ef.sig.params.length →
            i.arg_hvs = LLBCSharp.toDataTuple (ef.sig.toSymbolicStub.params.map Prod.snd) args →
            List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
              ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
            LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
              ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
                fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ LeanDev.ITree.EmptyE
                    { mspecs := LeanDev.ITree.Iris.MagicSpecs.empty } lp.toSymbolicProg lp.fnEnv) -∗
              ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
                ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) -∗
              LLBCSharp.IrisWP.rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
              @LeanDev.ITree.Iris.wpPureWith hlc GF (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _
                E i.Φ_panic (fLean args)
                (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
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
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ LeanDev.ITree.EmptyE
                    { mspecs := LeanDev.ITree.Iris.MagicSpecs.empty (hlc := hlc) (GF := GF) }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := hlc) (GF := GF)) lp ef :=
  externFnBodySound_of_const_fnLean
    (MSpecs := LeanDev.ITree.Iris.MagicSpecs.empty (hlc := hlc) (GF := GF))
    hfind_sem hsem hbody

/-! ## 5. Whole-Program Mutual Fixpoint (`linkedProg_fnSpecs_quant_sound` & `linkedProg_fnSpecs_sound`) -/

private theorem findFun?_safe_of_find?_symbolic {safeFuns : LLBC.Prog} {fn : LLBC.FunName}
    {fd_s : LLBCSharp.FunDecl}
    (hfind : (LLBCSharp.toSymbolicProg safeFuns).findFun? fn = some fd_s) :
    ∃ fd ∈ safeFuns, safeFuns.findFun? fn = some fd ∧ fd_s = LLBCSharp.toSymbolicFunDecl fd := by
  rw [LLBCSharp.toSymbolicProg_findFun?] at hfind
  match hsf : safeFuns.findFun? fn with
  | none => simp [hsf] at hfind
  | some fd =>
    simp only [hsf, Option.map_some, Option.some.injEq] at hfind
    exact ⟨fd, List.mem_of_find?_eq_some hsf, rfl, hfind.symm⟩

private theorem wp_pl_call_invoke_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn plFd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧
          localBlocks'.length = plFd.locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              (plFd.params.zip paramBlocks ++
                (plFd.retVar, retBlock) ::
                  (plFd.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) @ s; E {{ Φ }}) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  iintro Hfn Hcont
  iapply _root_.Iris.ProgramLogic.wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap plFd argVals hlen hnodup
  have Hred : _root_.Iris.ProgramLogic.BaseStep.Reducible
      (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock plFd.retSz
      (PL.Iris.toRuntimeStmt calleeEnv plFd.body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact _root_.Iris.ProgramLogic.EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := _root_.Iris.ProgramLogic.EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := LLBC.Iris.initCallFrame_calleeEnv hinit hlen_p
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

private theorem lwp_pl_call_invoke_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn plFd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧
          localBlocks'.length = plFd.locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              (plFd.params.zip paramBlocks ++
                (plFd.retVar, retBlock) ::
                  (plFd.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E Φ) -∗
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro #Hfn Hbody Hth
  iapply (wp_pl_call_invoke_env hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs Hth

private theorem concreteAbsInterpG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val))
    (v_back : LLBCSharp.BackClosure Eff) (pureShr : Bool) :
    @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ Eff inst₁ γt E loansIn borrowsOut shrIn shrOut v_back pureShr =
    @LLBCSharp.IrisWP.ConcreteAbsInterpG hlc GF _ Eff inst₂ γt E loansIn borrowsOut shrIn shrOut v_back pureShr := by
  unfold LLBCSharp.IrisWP.ConcreteAbsInterpG LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

private theorem concreteAbsInterpProjG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (r : LLBCSharp.RegionVar) (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOutKP : List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × LLBCSharp.IrisWP.ShrList)))
    (projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val))
    (v_back : LLBCSharp.BackClosure Eff) (pureShr : Bool) :
    @LLBCSharp.IrisWP.ConcreteAbsInterpProjG hlc GF _ Eff inst₁ γt E r loansIn projMutIn projShrIn
      borrowsOutKP projMutOut projShrOut shrIn shrOut v_back pureShr =
    @LLBCSharp.IrisWP.ConcreteAbsInterpProjG hlc GF _ Eff inst₂ γt E r loansIn projMutIn projShrIn
      borrowsOutKP projMutOut projShrOut shrIn shrOut v_back pureShr := by
  unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

private theorem funSpecPre_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    {prog : LLBCSharp.Prog} (fnEnv : LLBCSharp.FnEnv Eff) :
    @LLBCSharp.IrisWP.funSpecPre hlc γt E GF _ Eff inst₁ prog fnEnv =
    @LLBCSharp.IrisWP.funSpecPre hlc γt E GF _ Eff inst₂ prog fnEnv := by
  funext i; unfold LLBCSharp.IrisWP.funSpecPre LeanDev.ITree.Iris.wpMWith
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

private theorem funSpecPost_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    {prog : LLBCSharp.Prog} :
    @LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff inst₁ prog =
    @LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff inst₂ prog := by
  funext i r
  cases r with
  | val vs =>
    simp only [LLBCSharp.IrisWP.funSpecPost,
      concreteAbsInterpG_congr_mspecs inst₁ inst₂ hm,
      concreteAbsInterpProjG_congr_mspecs inst₁ inst₂ hm]
  | eff e => cases e <;> rfl

private theorem progFnSpecs_congr_mspecs {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv Eff) :
    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt st E GF _ Eff inst₁ prog fnEnv =
    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt st E GF _ Eff inst₂ prog fnEnv := by
  unfold LLBCSharp.IrisWP.ProgFnSpecs
  rw [funSpecPre_congr_mspecs inst₁ inst₂ hm, funSpecPost_congr_mspecs inst₁ inst₂ hm]

/-- Thread- and mask-quantified whole-program Löb fixpoint combining borrow-checked safe
    functions (`LLBCSharp.IrisWP.fn_body_sound_sym`) and externally verified `PL` functions
    (`ExternFnBodySound`), instantiating `LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf`. -/
theorem linkedProg_fnSpecs_quant_sound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (_hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st MSpecs lp ef)
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ (∀ (γt : LLBC.ThreadId) (E : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt st E GF _ Eff { mspecs := MSpecs γt }
          lp.toSymbolicProg lp.fnEnv) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  have hregions : ∀ fn fd_s, lp.toSymbolicProg.findFun? fn = some fd_s → fd_s.regions.Nodup := by
    intro fn fd_s hf
    simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hf
    cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == fn) with
    | some fd_sym =>
      rw [hsafe, Option.some_or] at hf; cases hf
      obtain ⟨fd, hmem, _, rfl⟩ := findFun?_safe_of_find?_symbolic hsafe
      obtain ⟨f_sem, _, _, _, _, _, _, _, _, hinit, _⟩ := hbc fd hmem
      exact LLBCSharp.IrisWP.InitSym.nodup_regions hinit
    | none =>
      rw [hsafe, Option.none_or] at hf
      obtain ⟨ef, hef_mem, _, rfl⟩ := find_externFun_stub hf
      exact (hext_wf ef hef_mem).2
  have hflat_prog : ∀ fn fd_s, lp.toSymbolicProg.findFun? fn = some fd_s →
      fd_s.nestedInnerRegions = [] ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.allRegions, ρ ∈ fd_s.regions) ∧
      LLBCSharp.hasSelfNestedMut fd_s.params fd_s.retTy = Bool.false := by
    intro fn fd_s hf
    simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hf
    cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == fn) with
    | some fd_sym =>
      rw [hsafe, Option.some_or] at hf; cases hf
      obtain ⟨fd, hmem, _, rfl⟩ := findFun?_safe_of_find?_symbolic hsafe
      obtain ⟨f_sem, _, _, _, _, _, _, _, _, hinit, _, _, hregs_p, hregs_r, _, _, _, hflat⟩ :=
        hbc fd hmem
      exact ⟨hflat, hregs_p, hregs_r, hinit.hasSelfNestedMut_false⟩
    | none =>
      rw [hsafe, Option.none_or] at hf
      obtain ⟨ef, hef_mem, _, rfl⟩ := find_externFun_stub hf
      have hflat_ef := List.all_eq_true.mp hext_flat ef hef_mem
      dsimp only [ExternFun.isFlatWF] at hflat_ef
      simp only [Bool.and_eq_true] at hflat_ef
      rcases hflat_ef with ⟨⟨⟨hni_empty, hp_all⟩, hr_all⟩, hself⟩
      refine ⟨List.isEmpty_iff.mp hni_empty, ?_, ?_, ?_⟩
      · intro p hp_mem ρ hρ_mem
        exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hp_all p hp_mem) ρ hρ_mem)
      · intro ρ hρ_mem
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hr_all ρ hρ_mem)
      · simpa using hself
  iintro #Hprog
  iloeb as IH
  iintro !> %γt %E %hsub
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
  iintro %i Hpre
  have hi_find := i.hfd
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hi_find
  cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == i.fnName) with
  | some fd_sym =>
    rw [hsafe, Option.some_or] at hi_find; cases hi_find
    obtain ⟨fd, hmem, _, hi_fd⟩ := findFun?_safe_of_find?_symbolic hsafe
    obtain ⟨f_sem, hfind_sem_fd, hbc_fd⟩ := hbc fd hmem
    rcases hbc_fd with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hbc' : LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem :=
      ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hi_nm : i.fd.name = i.fnName :=
      beq_iff_eq.mp (by simpa using List.find?_some i.hfd)
    have hnm : i.fnName = fd.name := by rw [← hi_nm, hi_fd]; rfl
    have hp_len : (PL.compileFunDecl fd).params.length = i.arg_pls.length := by
      have h1 : (PL.compileFunDecl fd).params.length =
          (LLBCSharp.toSymbolicFunDecl fd).params.length := by
        simp [PL.compileFunDecl, LLBCSharp.toSymbolicFunDecl]
      exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
    have hnd_pl : ((PL.compileFunDecl fd).params ++ (PL.compileFunDecl fd).retVar ::
        (PL.compileFunDecl fd).locals.map Prod.fst).Nodup :=
      (LLBCSharp.IrisWP.InitSym.nodup_plCompileFunDecl hinit).2.2
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup lp.toPLProg (mem_toPLProg_of_safe lp hmem) $$ Hprog
    have hfn_name : (PL.compileFunDecl fd).name = i.fnName := hnm.symm
    have Hfn_rw : ((PL.compileFunDecl fd).name ↦fn PL.compileFunDecl fd) ⊢@{IProp GF}
        (i.fnName ↦llbc_fn fd) := by
      rw [hfn_name]; exact .rfl
    ihave #Hfn' : (i.fnName ↦llbc_fn fd) $$ []
    · iapply Hfn_rw; iexact Hfn
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
    iapply (LLBC.Iris.lwp_call_invoke hp_len hnd_pl) $$ Hfn'
    unfold LLBCSharp.IrisWP.funSpecPre
    icases Hpre with ⟨%f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    ihave #IH_γt : □ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv $$ []
    · iintro !>
      unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
      iintro %j Hpre_j
      dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
      iapply IH $$ %γt %E [//] %j
      irevert Hpre_j; unfold LLBCSharp.IrisWP.funSpecPre; iintro $
    have hsound := LLBCSharp.IrisWP.fn_body_sound_sym (γt := γt) (st := st) hsub hregions hi_fd
      (hnm.symm ▸ hfind_sem_fd) hbc' hflat_prog
    rw [show LLBC.Iris.toRuntimeStmt calleeEnv fd.body =
        PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body from rfl]
    iapply hsound $$ IH_γt [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    unfold LLBCSharp.IrisWP.funSpecPreBody
    iexists f_sem'
    isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp
  | none =>
    rw [hsafe, Option.none_or] at hi_find
    obtain ⟨ef, hef_mem, hfn_eq, hi_fd⟩ := find_externFun_stub hi_find
    have hwf_ef := hext_wf ef hef_mem
    have hpl_match := hwf_ef.1
    have hp_len : ef.plDecl.params.length = i.arg_pls.length := by
      have hps : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
        simp [LLBC.FunSig.toSymbolicStub]
      exact hpl_match.2.1.trans (hps.symm.trans (hi_fd ▸ i.hlen_pls.symm))
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup lp.toPLProg (mem_toPLProg_of_extern lp hef_mem) $$ Hprog
    have hfn_name : ef.plDecl.name = i.fnName := hpl_match.1.trans hfn_eq
    have Hfn_rw : (ef.plDecl.name ↦fn ef.plDecl) ⊢@{IProp GF} (i.fnName ↦fn ef.plDecl) := by
      rw [hfn_name]
    ihave #Hfn' : (i.fnName ↦fn ef.plDecl) $$ []
    · iapply Hfn_rw; iexact Hfn
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
    iapply (lwp_pl_call_invoke_env hp_len hpl_match.2.2.2) $$ Hfn'
    unfold LLBCSharp.IrisWP.funSpecPre
    icases Hpre with ⟨%f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    have hext := hext_sound ef hef_mem γt E hsub i hfn_eq.symm hi_fd
    iapply hext $$ Hprog [] [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    · iintro !> %γt' %E' %hsub'
      unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
      iintro %j Hpre_j
      dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
      iapply IH $$ %γt' %E' [//] %j
      irevert Hpre_j; unfold LLBCSharp.IrisWP.funSpecPre; iintro $
    unfold LLBCSharp.IrisWP.funSpecPreBody
    iexists f_sem'
    isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp

/-- Fixed-`(γt, E, MSpecs)` specialization of `linkedProg_fnSpecs_quant_sound`. -/
theorem linkedProg_fnSpecs_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    [instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st (fun _ => instM.mspecs) lp ef)
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecs hlc γt st E GF _ Eff
          { mspecs := instM.mspecs, pureShr := instM.pureShr } lp.toSymbolicProg lp.fnEnv := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  iintro #Hprog
  ihave #Hq := linkedProg_fnSpecs_quant_sound (st := st) (fun _ => instM.mspecs)
    hnodup hext_wf hbc hext_sound hext_flat $$ Hprog
  iintro !>
  rw [progFnSpecs_congr_mspecs { mspecs := instM.mspecs, pureShr := instM.pureShr }
    { mspecs := instM.mspecs } rfl]
  iapply Hq $$ %γt %E %hsub

/-! ## 6. Closed Entry-Point Transfer & Plain-Return Specialization -/

private theorem findFun?_of_mem_of_nodup {prog : LLBC.Prog}
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup) {fd : LLBC.FunDecl} (hmem : fd ∈ prog) :
    prog.findFun? fd.name = some fd := by
  induction prog with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [LLBC.Prog.findFun?]
    · have hne : d.name ≠ fd.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [LLBC.Prog.findFun?, List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem findSig?_cases {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    {fn : LLBC.FunName} {sig : LLBC.FunSig}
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

private theorem findFun?_toSymbolicProg_of_safe {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    {fn : LLBC.FunName} {fd : LLBC.FunDecl}
    (hfind : lp.safeFuns.findFun? fn = some fd) :
    lp.toSymbolicProg.findFun? fn = some (LLBCSharp.toSymbolicFunDecl fd) := by
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append]
  have hs : (LLBCSharp.toSymbolicProg lp.safeFuns).findFun? fn =
      some (LLBCSharp.toSymbolicFunDecl fd) := by
    rw [LLBCSharp.toSymbolicProg_findFun?, hfind]; rfl
  change ((LLBCSharp.toSymbolicProg lp.safeFuns).findFun? fn).or _ = _
  rw [hs]; rfl

private theorem findFun?_toSymbolicProg_of_extern {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) {ef : ExternFun Eff} (hmem : ef ∈ lp.externFuns) :
    lp.toSymbolicProg.findFun? ef.sig.name = some ef.sig.toSymbolicStub := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hnot_safe : ef.sig.name ∉ lp.safeFuns.map LLBC.FunDecl.name :=
    not_mem_of_nodup_append_left hnd_all (List.mem_map_of_mem hmem)
  have hsafe_none :
      (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == ef.sig.name) = none := by
    refine find?_none_of_not_mem_map (f := LLBCSharp.FunDecl.name) ?_
    simpa [LLBCSharp.toSymbolicProg, List.map_map, Function.comp_def,
      LLBCSharp.toSymbolicFunDecl] using hnot_safe
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append,
    hsafe_none, Option.none_or]
  have go : ∀ {efs : List (ExternFun Eff)},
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

private theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy t) = t := by
  induction t <;> simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy]

/-- Closed entry-point `ITree` `wpWith` to `PL` `LWP γt` transfer for any 0-arg function `sig`
    (safe or external) in a `LinkedProg Eff`. -/
theorem linkedProg_itree_wpWith_to_pl_wp {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Φ_panic : IProp GF) (Ψ : LLBCSharp.FnRetData Eff → IProp GF)
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic (f_sem []) Ψ -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        (⌜w = .eff .panic⌝ ∗ Φ_panic) ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
            (backHVs : List (LLBCSharp.BackClosure Eff)),
          ⌜w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            backHVs.length =
              (if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows
               then sig.regions.length else 0)⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret ∗
          Ψ (hv_ret,
            if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows
            then backHVs else [])))) := by
  letI instLLBC : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  let instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff :=
    @LeanDev.ITree.Iris.HasMagicSpecs.mk hlc GF (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) Eff
      (MSpecs γt) Bool.true
  have hret_sz : (LLBCSharp.toSymbolicTy sig.retTy).sizeof = sig.retTy.sizeof := by
    have := LLBCSharp.IrisWP.sizeof_toLLBCTy (LLBCSharp.toSymbolicTy sig.retTy)
    rw [toLLBCTy_toSymbolicTy_eq sig.retTy] at this
    exact this.symm
  obtain ⟨_, hcases⟩ := findSig?_cases hnodup hfind_sig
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
  let idx : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
    { fnName := sig.name
      fd := fd_sym
      hfd := hfd_sym
      arg_pls := []
      arg_llbcs := []
      arg_hvs := []
      shrArgs := []
      hlen_pls := by simp [hfd_params]
      Φ_panic := Φ_panic
      Ψ_itree := Ψ }
  iintro #Hprog Hwp
  ihave #Hall_q := linkedProg_fnSpecs_quant_sound (st := st) MSpecs hnodup hext_wf hbc hext_sound hext_flat $$ Hprog
  ihave Hpre : @LLBCSharp.IrisWP.funSpecPre hlc γt E GF instLLBC Eff instM lp.toSymbolicProg lp.fnEnv idx $$ [Hwp]
  · unfold LLBCSharp.IrisWP.funSpecPre
    iexists f_sem
    isplitl []
    · ipureintro; dsimp only [idx]; rw [hfd_params]
      exact ⟨hfind_sem, rfl, rfl, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, LeanDev.ITree.Iris.wpMWith]; iapply BI.later_intro; iexact Hwp
  iapply LLBC.Iris.lwp_fupd
  iapply (LLBC.Iris.lwp_mono (Φ := @LLBCSharp.IrisWP.funSpecPost hlc γt E GF instLLBC Eff instM lp.toSymbolicProg idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold LLBCSharp.IrisWP.funSpecPost LLBCSharp.FunDecl.hasMutSignature; dsimp only [idx]
      rw [hfd_params, hfd_regions, hfd_retTy, hfd_emitBack]
      simp only [List.any_nil, Bool.or_false]
      iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%hlen_vs, %_, %_, %_, %htm, %hlen_b, %_⟩,
        Hown, _, Hfupd, _⟩
      imod Hfupd
      imodintro; iright
      iexists vs_ret, v_ret_llbc, hv_ret, backHVs
      isplitl []
      · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hlen_b⟩
      · unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩; iframe Hvc Hfupd
    | eff eff =>
      cases eff with
      | panic =>
        unfold LLBCSharp.IrisWP.funSpecPost; dsimp only [idx]
        iintro Hfupd; imod Hfupd; imodintro; ileft
        isplit; · ipureintro; rfl
        · iexact Hfupd
      | ret | brk _ | cont _ =>
        unfold LLBCSharp.IrisWP.funSpecPost; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show (PL.Iris.Expr.call sig.name []) =
        PL.Iris.Expr.call (LLBCSharp.IrisWP.funSpecFn idx)
          (PL.Iris.EctxItem.valExprs (LLBCSharp.IrisWP.funSpecArgs idx)) from rfl]
    ihave Hall := Hall_q $$ %γt %E [//]
    irevert Hall; unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs; iintro Hall
    iapply Hall $$ %idx Hpre

private theorem adequate_mono {s : _root_.Iris.Stuckness}
    {e₁ : PL.Iris.Expr} {σ₁ : PL.Iris.RtState} {φ ψ : PL.Iris.RtVal → PL.Iris.RtState → Prop}
    (had : _root_.Iris.ProgramLogic.adequate s e₁ σ₁ φ)
    (himp : ∀ v σ, φ v σ → ψ v σ) :
    _root_.Iris.ProgramLogic.adequate s e₁ σ₁ ψ where
  adequate_result t₂ σ₂ v₂ hs := himp v₂ σ₂ (had.adequate_result t₂ σ₂ v₂ hs)
  adequate_not_stuck := had.adequate_not_stuck

private theorem plCallPostPlain_eq_lit {τ : LLBC.Ty} {l : LLBC.Lit} {w : PL.Iris.RtVal}
    {vs_ret : PL.PLVal} {v_ret_llbc : LLBC.Val} {hv_ret : LLBCSharp.DataVal}
    (hw : w = .val vs_ret)
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_ret_llbc hv_ret)
    (hvc : LLBC.PlainValConcretizes v_ret_llbc vs_ret)
    (hlit : hv_ret = .lit l) :
    w = .val [.lit (PL.compileLit l)] := by
  subst hw hlit
  have hpv := hp.to_ownPlainVal
  cases hpv with
  | lit _ =>
    dsimp only [LLBC.PlainValConcretizes] at hvc
    subst hvc
    rfl

/-- Plain-return specialization of `linkedProg_itree_wpWith_to_pl_wp` under panic-free `ITree` `wp`,
    producing pure `LLBC.PlainValConcretizes v_ret_llbc vs_ret`. -/
theorem linkedProg_itree_wpWith_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wp (MSpecs γt) E (f_sem []) (fun r => iprop(⌜φ r.1⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
          w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
          LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          φ hv_ret⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpGS lp
  iintro #Hprog Hwp
  ihave Hwp_e := linkedProg_itree_wpWith_to_pl_wp (γt := γt) (st := st) (MSpecs := MSpecs)
    hsub hnodup hext_wf hbc hext_sound hfind_sig hparams hfind_sem iprop(False)
    (fun r => iprop(⌜φ r.1⌝)) hext_flat $$ Hprog Hwp
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (⟨_, Hfalse⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, _⟩, Hvc, %hφ⟩)
    · iexfalso; iexact Hfalse
    · have hp := htm.inv_plain hnb
      icases (LLBC.Iris.hasValConcretizes_iff_plain
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
      ipureintro; exact ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

/-! ## 7. End-to-End `PL` Adequacy for `LinkedProg` -/

abbrev initPLProgRtState (plProg : PL.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Iris.RtMem) }

abbrev PLCallPostITreeSig {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (φ_panic : Prop) (φ : LLBCSharp.FnRetData Eff → Prop) : PL.Iris.RtVal → Prop := fun w =>
  (w = .eff .panic ∧ φ_panic) ∨
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
      (backHVs : List (LLBCSharp.BackClosure Eff)),
    w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
    LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
    backHVs.length =
      (if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows
       then sig.regions.length else 0) ∧
    φ (hv_ret,
      if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasMutBorrows
      then backHVs else [])

abbrev PLCallPostITreePlainSig (sig : LLBC.FunSig) (φ : LLBCSharp.DataVal → Prop) :
    PL.Iris.RtVal → Prop := fun w =>
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
    w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
    LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
    φ hv_ret

abbrev PLSafeLinkedITreeCall {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (sig : LLBC.FunSig) (φ : LLBCSharp.DataVal → Prop) : Prop :=
  _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
    (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v)

private theorem pl_adequacy_lwp
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp;
      ⊢@{IProp GF} LLBC.Iris.ownPLProg lp.toPLProg -∗
        LLBC.Iris.LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck e
      (initPLProgRtState lp.toPLProg) (fun v _ => φ v) := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := GF) .NotStuck e
    (initPLProgRtState lp.toPLProg) φ ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC GF :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC GF :=
    lpGS lp
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := GF) with ⟨%γt, Hth⟩
  ihave Hσ' : PL.Iris.PLStateInterp (initPLProgRtState lp.toPLProg) $$ [Hσ]
  · iexact Hσ
  ihave Hfns' : ([∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv lp.toPLProg, (f ↦fn fd)) $$ [Hfns]
  · iexact Hfns
  ihave #Hprog : LLBC.Iris.ownPLProg lp.toPLProg $$ [Hfns']
  · iapply (LLBC.Iris.ownPLProg_of_toFnEnv lp.toPLProg hnd_pl); iexact Hfns'
  ihave Hwp_l : LLBC.Iris.LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝)) $$ [Hprog]
  · iapply (@Hwp instBase γt) $$ Hprog
  ihave Hwp' : WP e @ Stuckness.NotStuck; ⊤ {{ v, LLBC.Iris.LLBCThread γt ∗ ⌜φ v⌝ }} $$ [Hwp_l Hth]
  · irevert Hwp_l; unfold LLBC.Iris.LWP; iintro Hwp_l; iapply Hwp_l $$ Hth
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []
  iframe Hσ'
  iapply wp_wand $$ Hwp'
  iintro %v ⟨_, %hφ⟩
  ipureintro; exact hφ

private theorem wp_unit_to_wp_bind_litUnit {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (E : CoPset)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff}
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, []))) :
    LeanDev.ITree.Iris.wp MSpecs E (f_main ()) (fun r => iprop(⌜r = ()⌝)) ⊢
      LeanDev.ITree.Iris.wp MSpecs E (f_sem []) (fun r => iprop(⌜r.1 = .lit .unit⌝)) := by
  dsimp only [LeanDev.ITree.Iris.wp]
  rw [hsem_eq, LeanDev.ITree.Iris.wpWith_bind_eq]
  simp only [LeanDev.ITree.Iris.wpWith_ret]
  iintro Hwp
  iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := MSpecs) (M := E)) $$ [] Hwp
  iintro %r _
  imodintro
  ipureintro
  trivial

/-- General custom-`GF` adequacy for `LinkedProg`: supports allocating custom ghost invariants
    inside `|={⊤}=>` before choosing thread-indexed `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`,
    instantiating `LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf`, and concluding `.NotStuck` Iris adequacy
    for any 0-arg entry point `sig`. -/
theorem pl_safe_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_panic : Prop) (φ : LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWith (MSpecs γt) ⊤ iprop(⌜φ_panic⌝) (f_sem [])
            (fun r => iprop(⌜φ r⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreeSig sig φ_panic φ v) := by
  refine pl_adequacy_lwp hnodup hext_wf (PL.Iris.Expr.call sig.name [])
    (PLCallPostITreeSig sig φ_panic φ) (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp
  iintro #Hprog
  iapply LLBC.Iris.LUpd_lwp
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, %hext_sound, Hwp_h⟩
  imodintro
  iframe Hth
  ihave Hwp_e := linkedProg_itree_wpWith_to_pl_wp (γt := γt) (st := .NotStuck) (E := ⊤)
    CoPset.subseteq_top hnodup hext_wf hbc hext_sound
    hfind_sig hparams hfind_sem iprop(⌜φ_panic⌝) (fun r => iprop(⌜φ r⌝)) hext_flat $$ Hprog Hwp_h
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (⟨%hw, %hp⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, %hlen_b⟩, _, %hφ⟩)
    · ipureintro; exact .inl ⟨hw, hp⟩
    · ipureintro; exact .inr ⟨vs_ret, v_ret_llbc, hv_ret, backHVs, hw, hlen, htm, hlen_b, hφ⟩)) $$ Hwp_e

/-- `pl_safe_of_linkedProg_wp_gen` specialized to panic-free plain return values
    (`PLCallPostITreePlainSig`) under arbitrary ghost functor bundle `GF`,
    concluding `PLSafeLinkedITreeCall`. -/
theorem pl_safe_of_linkedProg_wp_plain_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem []) (fun r => iprop(⌜φ r.1⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    PLSafeLinkedITreeCall lp sig φ := by
  refine pl_adequacy_lwp hnodup hext_wf (PL.Iris.Expr.call sig.name [])
    (PLCallPostITreePlainSig sig φ) (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp
  iintro #Hprog
  iapply LLBC.Iris.LUpd_lwp
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, %hext_sound, Hwp_h⟩
  imodintro
  iframe Hth
  iapply linkedProg_itree_wpWith_to_pl_wp_plain (γt := γt) (st := .NotStuck) (E := ⊤)
    CoPset.subseteq_top hnodup hext_wf hbc hext_sound
    hfind_sig hparams hnb hfind_sem φ hext_flat $$ Hprog Hwp_h

/-- Alias for `pl_safe_of_linkedProg_wp_plain_gen`. -/
abbrev pl_adequate_of_linkedProg_wp_gen := @pl_safe_of_linkedProg_wp_plain_gen

/-- `LLBCS` end-to-end adequacy for linked programs with thread-indexed `MSpecs`. -/
theorem pl_not_panic_of_linked_thread_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {φ : LLBCSharp.DataVal → Prop}
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_sem []) (fun r => iprop(⌜φ r.1⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    PLSafeLinkedITreeCall lp sig φ := by
  refine pl_safe_of_linkedProg_wp_plain_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc hfind_sig hparams hnb hfind_sem φ
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt => ?_)
    hext_flat
  imodintro
  iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact @hext_sound inst
  · iapply (@hwp inst γt)

/-- `LLBCS` end-to-end adequacy for linked programs with thread-independent `MSpecs`. -/
theorem pl_not_panic_of_linked_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (fun _ => @MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {φ : LLBCSharp.DataVal → Prop}
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp (@MSpecs inst) ⊤ (f_sem []) (fun r => iprop(⌜φ r.1⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    PLSafeLinkedITreeCall lp sig φ :=
  pl_not_panic_of_linked_thread_itree_wp hnodup hext_wf hbc
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => @MSpecs inst)
    hext_sound hfind_sig hparams hnb hfind_sem
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => @hwp inst)
    hext_flat

/-- Concrete-literal Iris `.NotStuck` adequacy for `LinkedProg` under arbitrary `GF`. -/
theorem pl_adequate_lit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem []) (fun r => iprop(⌜r.1 = .lit l⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_safe_of_linkedProg_wp_plain_gen (GF := GF) hnodup hext_wf hbc
    hfind_sig hparams hnb hfind_sem (fun hv => hv = .lit l) Hinit hext_flat
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, hw, _, hp, hvc, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc hφ

/-- Simplify `LLBCSharp.wrapFnToSem fd f_lean []` to `ITree.bind (f_main ()) (fun () => .ret (.lit .unit, []))`
    for 0-arg unit-returning functions whose `f_lean` is heterogeneously equal to `f_main`
    (typically `HEq.rfl` on concrete signatures). -/
theorem wrapFnToSem_nil_unit_eq {Eff : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {f_lean : LLBCSharp.FnLean Eff fd}
    {f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit}
    (hp : fd.params = []) (hmut : fd.hasMutSignature = Bool.false) (hrt : fd.retTy = .unit)
    (hf : HEq f_lean f_main) :
    LLBCSharp.wrapFnToSem fd f_lean [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])) := by
  rcases fd with ⟨name, regions, params, retTy, emitBack, body⟩
  simp only at hp hrt
  subst hp hrt
  simp only [LLBCSharp.FunDecl.hasMutSignature, List.any_nil, Bool.or_false,
    LLBCSharp.Ty.hasMutBorrows] at hmut
  subst hmut
  cases hf
  unfold LLBCSharp.wrapFnToSem LLBCSharp.ofDataTuple
  dsimp only
  congr 1

/-- Direct Iris `.NotStuck` adequacy for a `()`-returning entry point (such as `main`) in a
    `LinkedProg Eff` under custom `GF` and thread-indexed `MSpecs`. -/
theorem pl_adequate_unit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc
    .unit hfind_sig hparams hnb hfind_sem (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, %hext_sound, Hwp_u⟩
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact hext_sound
  · iapply wp_unit_to_wp_bind_litUnit (MSpecs γt) ⊤ f_main hsem_eq $$ Hwp_u

/-- `LLBCS` Iris `.NotStuck` adequacy for a `()`-returning entry point in a `LinkedProg Eff`
    with thread-indexed `MSpecs`. -/
theorem pl_adequate_unit_of_linked_thread_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc hfind_sig hparams hnb f_main hfind_sem hsem_eq
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt => ?_)
    hext_flat
  imodintro; iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact @hext_sound inst
  · iapply (@hwp inst γt)

/-- `LLBCS` Iris `.NotStuck` adequacy for a `()`-returning entry point in a `LinkedProg Eff`
    with thread-independent `MSpecs`. -/
theorem pl_adequate_unit_of_linked_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (fun _ => @MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp (@MSpecs inst) ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linked_thread_itree_wp hnodup hext_wf hbc
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => @MSpecs inst)
    hext_sound hfind_sig hparams hnb f_main hfind_sem hsem_eq
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => @hwp inst)
    hext_flat

/-- Magic-free `LLBCS` (`Eff := EmptyE`) Iris `.NotStuck` adequacy for a `()`-returning
    entry point in a `LinkedProg`: instantiates `MSpecs := LeanDev.ITree.Iris.MagicSpecs.empty`
    automatically so linked programs using `EmptyE` need zero `MagicSpecs` plumbing. -/
theorem pl_adequate_unit_of_linked_pure_itree_wp
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linked_itree_wp hnodup hext_wf hbc
    (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    hext_sound hfind_sig hparams hnb f_main hfind_sem hsem_eq (fun [_] => hwp) hext_flat

/-- Magic-free `LLBCS` (`Eff := EmptyE`) Iris `.NotStuck` adequacy for any literal-returning
    entry point in a `LinkedProg`. -/
theorem pl_adequate_lit_of_linked_pure_itree_wp
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_sem []) (fun r => iprop(⌜r.1 = .lit l⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc l hfind_sig hparams hnb hfind_sem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => ?_)
    hext_flat
  imodintro
  iexists (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
  isplitl []
  · ipureintro; exact hext_sound
  · iapply hwp

private theorem wpPure_bind_lit_eq {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {α : Type} (toLit : α → LLBC.Lit) (a : α)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) α)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE}
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind t (fun x => .ret (.lit (toLit x), [])))
    (hwp : ⊢@{IProp GF} LeanDev.ITree.Iris.wpPure ⊤ t (fun r => iprop(⌜r = a⌝))) :
    ⊢@{IProp GF}
      LeanDev.ITree.Iris.wpPure ⊤ (f_sem []) (fun r => iprop(⌜r.1 = .lit (toLit a)⌝)) := by
  dsimp only [LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wp] at hwp ⊢
  rw [hsem_eq, LeanDev.ITree.Iris.wpWith_bind_eq]
  simp only [LeanDev.ITree.Iris.wpWith_ret]
  ihave Hwp := hwp
  iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := LeanDev.ITree.Iris.MagicSpecs.empty) (M := ⊤))
    $$ [] Hwp
  iintro %x %hx; subst hx; imodintro; ipureintro; rfl

/-- Magic-free `LLBCS` (`Eff := EmptyE`) Iris `.NotStuck` adequacy for an `int`-returning
    entry point in a `LinkedProg`. -/
theorem pl_adequate_int_of_linked_pure_itree_wp
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (n : Int) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun m => .ret (.lit (.int m), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) :=
  pl_adequate_lit_of_linked_pure_itree_wp hnodup hext_wf hbc hext_sound (.int n)
    hfind_sig hparams hnb hfind_sem
    (fun [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] =>
      wpPure_bind_lit_eq .int n (f_main ()) hsem_eq (@hwp inst))
    hext_flat

/-- Magic-free `LLBCS` (`Eff := EmptyE`) Iris `.NotStuck` adequacy for a `bool`-returning
    entry point in a `LinkedProg`. -/
theorem pl_adequate_bool_of_linked_pure_itree_wp
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck
        (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (b : Bool) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Bool)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun c => .ret (.lit (.bool c), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = b⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit (.bool b))]) :=
  pl_adequate_lit_of_linked_pure_itree_wp hnodup hext_wf hbc hext_sound (.bool b)
    hfind_sig hparams hnb hfind_sem
    (fun [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] =>
      wpPure_bind_lit_eq .bool b (f_main ()) hsem_eq (@hwp inst))
    hext_flat

end LeanDev
