/-
  End-to-End Safe + Unsafe Program Linking (`LinkedProg`) on Top of `PL.Iris` & `ITree.Iris`:
  1. `ExternFun Eff`, `ExternFun.ofFnLean`, `ExternFun.WellFormed`, and `LinkedProg Eff`.
  2. Pure lookup, `Nodup`, and `LinkedProg.fnEnv` helpers.
  3. `ExternFnBodySound` and ergonomic constructors `externFnBodySound_of_fSem` and
     `externFnBodySound_of_fnLean`.
  4. Whole-program Löb fixpoint `linkedProg_fnSpecs_sound` combining
     `LLBCSharp.IrisWP.fn_body_sound_sym` (via `LLBCSharp.IrisWP.stateRelITree_sound`)
     and `ExternFnBodySound` via `LLBC.Iris.wp_pl_call_invoke`.
  5. Closed entry-point transfer (`linkedProg_itree_wpWith_to_pl_wp`,
     `linkedProg_itree_wpWith_to_pl_wp_plain`) and end-to-end `PL` adequacy
     (`pl_safe_of_linkedProg_wp_gen`, `pl_safe_of_linkedProg_wp_plain_gen`,
     `pl_not_panic_of_linked_itree_wp`, `pl_adequate_lit_of_linkedProg_wp_gen`,
     `pl_adequate_unit_of_linkedProg_wp_gen`, `pl_adequate_unit_of_linked_itree_wp`,
     `pl_adequate_unit_of_linked_pure_itree_wp`).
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

/-- A linked program combining borrow-checked safe `LLBC` functions (`safeFuns` with ITree
    semantics `safeFnEnv`) and external `PL` functions (`externFuns`) carrying `LLBC` signatures
    and ITree specifications `fSem`. -/
structure LinkedProg (Eff : LeanDev.ITree.Effect) where
  externFuns : List (ExternFun Eff)
  safeFuns   : LLBC.Prog
  safeFnEnv  : LLBCSharp.FnEnv Eff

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

private theorem find?_extern_pl_of_mem {Eff : LeanDev.ITree.Effect} {efs : List (ExternFun Eff)}
    {ef : ExternFun Eff} (hnd : (efs.map (fun e => e.sig.name)).Nodup)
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

private theorem findFun?_toPLProg_safe {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    {fd : LLBC.FunDecl} (hfind : lp.safeFuns.findFun? fd.name = some fd) :
    lp.toPLProg.findFun? fd.name = some (PL.compileFunDecl fd) := by
  simp only [LinkedProg.toPLProg, PL.Prog.findFun?, List.find?_append]
  have hc : (PL.compileProg lp.safeFuns).findFun? fd.name = some (PL.compileFunDecl fd) := by
    rw [PL.compileProg_findFun?, hfind]; rfl
  change ((PL.compileProg lp.safeFuns).findFun? fd.name).or _ = _
  rw [hc]; rfl

private theorem findFun?_toPLProg_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hnames : ∀ ef ∈ lp.externFuns, ef.plDecl.name = ef.sig.name)
    {ef : ExternFun Eff} (hmem : ef ∈ lp.externFuns) :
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

/-! ## 4. External Body Soundness (`ExternFnBodySound`) & Typed `FnLean` Unfolding -/

/-- `PL`-level call-body verification obligation matching `LLBC.Iris.wp_pl_call_invoke` for an
    external function `ef` inside a linked program `lp` under magic specs `MSpecs`.
    Takes `LLBCSharp.IrisWP.funSpecPreBody E lp.fnEnv i` (without `▷`, already stripped by `iintro !>`). -/
def ExternFnBodySound {hlc : HasLC} (st : Stuckness) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff) (ef : ExternFun Eff) : Prop :=
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
  ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
    i.fnName = ef.sig.name →
    i.fd = ef.sig.toSymbolicStub →
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ LLBCSharp.IrisWP.ProgFnSpecs st E lp.toSymbolicProg lp.fnEnv -∗
      LLBCSharp.IrisWP.funSpecPreBody E lp.fnEnv i -∗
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
  | .refMut _ _, .borrowMut _ _, _, _, .mut _ hp, _ => hp.valHasType
  | .ref _ _, .borrowShr _, _, _, .shr _, hshr => by
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    cases hshr with
    | cons hx _ => exact hx.2.2.1.valHasType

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

/-- Ergonomic constructor for `ExternFnBodySound`: unpacks `funSpecPreBody`, resolves `lp.fnEnv`
    at `ef.sig.name` to `ef.fSem`, and hands the `PL` body verification proof the well-typedness
    metadata plus `LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree`
    directly. -/
theorem externFnBodySound_of_fSem {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hbody : ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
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
          □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ Eff { mspecs := MSpecs }
              lp.toSymbolicProg lp.fnEnv -∗
          ([∗list] p ∈ i.arg_pls.zip (i.arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) -∗
          LLBCSharp.IrisWP.rawShrTokBag (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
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
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body)) @ st ; E
              {{ @LLBCSharp.IrisWP.funSpecPost hlc E GF _ Eff { mspecs := MSpecs }
                  lp.toSymbolicProg i }}) :
    ExternFnBodySound st E MSpecs lp ef := by
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
  intro i hi_fn hi_fd
  iintro #Hinv #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  unfold LLBCSharp.IrisWP.funSpecPreBody
  icases Hpre with ⟨%u_anons, %f_sem, ⟨%hfind, %hl_llbc, %hl_hvs, %hl_u, %htm, %hshr⟩, Hargs, Htoks, Hwp⟩
  have hps_len : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
    simp [LLBC.FunSig.toSymbolicStub]
  rw [hi_fd, hps_len] at hl_llbc hl_hvs hl_u
  rw [hi_fd] at htm hshr
  rw [hi_fn, hfind_sem] at hfind
  cases hfind
  iapply (hbody i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr) $$
    Hinv Hprog Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-- Ergonomic constructor for `ExternFnBodySound` when `ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean`
    (for instance when built with `ExternFun.ofFnLean sig plDecl fLean`): automatically unpacks
    `funSpecPreBody`, recovers typed Lean arguments `args : LLBCSharp.EraseTuple ...` satisfying
    `i.arg_hvs = LLBCSharp.toDataTuple ... args`, and hands the `PL` body proof
    `LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (fLean args) (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))`. -/
theorem externFnBodySound_of_fnLean {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hbody : ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
      i.fnName = ef.sig.name →
      i.fd = ef.sig.toSymbolicStub →
      ∀ (u_anons : List LLBC.Unnamed)
        (args : LLBCSharp.EraseTuple (ef.sig.toSymbolicStub.params.map Prod.snd)),
        i.arg_llbcs.length = ef.sig.params.length →
        i.arg_hvs.length = ef.sig.params.length →
        u_anons.length = ef.sig.params.length →
        i.arg_hvs = LLBCSharp.toDataTuple (ef.sig.toSymbolicStub.params.map Prod.snd) args →
        List.Forall₂ (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
          ef.sig.toSymbolicStub.params (i.arg_llbcs.zip i.arg_hvs) →
        LLBCSharp.IrisWP.ShrTokMatch i.shrArgs
          ((ef.sig.toSymbolicStub.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
            fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) →
        ⊢@{IProp GF}
          LLBC.Iris.LLBCInv -∗
          LLBC.Iris.ownPLProg lp.toPLProg -∗
          □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ Eff { mspecs := MSpecs }
              lp.toSymbolicProg lp.fnEnv -∗
          ([∗list] p ∈ i.arg_pls.zip (i.arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) -∗
          LLBCSharp.IrisWP.rawShrTokBag (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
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
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
                (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body)) @ st ; E
              {{ @LLBCSharp.IrisWP.funSpecPost hlc E GF _ Eff { mspecs := MSpecs }
                  lp.toSymbolicProg i }}) :
    ExternFnBodySound st E MSpecs lp ef := by
  refine externFnBodySound_of_fSem hfind_sem fun i hi_fn hi_fd u_anons hl_llbc hl_hvs hl_u htm hshr => ?_
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
  have hhasTy := forall2_tyMatches_and_shrTokMatch_valHasType
    (by simpa [LLBC.FunSig.toSymbolicStub] using hl_llbc)
    (by simpa [LLBC.FunSig.toSymbolicStub] using hl_hvs) htm hshr
  obtain ⟨args, hargs_eq⟩ := LLBCSharp.exists_toDataTuple_of_forall2_hasTy hhasTy
  have hwp_step :
      LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (ef.fSem i.arg_hvs) i.Ψ_itree ⊢
        LeanDev.ITree.Iris.wpWith MSpecs E i.Φ_panic (fLean args)
          (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) := by
    rw [hsem, ← hargs_eq, LLBCSharp.wrapFnToSem_toDataTuple, LeanDev.ITree.Iris.wpWith_bind_eq]
    simp only [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hwp
    iapply (LeanDev.ITree.Iris.wpWith_wand_fupd (MSpecs := MSpecs) (M := E)) $$ [] [] Hwp
    · iintro Hp; imodintro; iexact Hp
    · iintro %r Hr; iexact Hr
  iintro #Hinv #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  ihave Hwp' := hwp_step $$ Hwp
  iapply (hbody i hi_fn hi_fd u_anons args hl_llbc hl_hvs hl_u hargs_eq.symm htm hshr) $$
    Hinv Hprog Hall Hargs Htoks Hwp' %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks

/-! ## 5. Whole-Program Mutual Fixpoint (`linkedProg_fnSpecs_sound`) -/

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

/-- Combine borrow-checked safe functions (`LLBCSharp.IrisWP.fn_body_sound_sym`) and
    externally verified `PL` functions (`ExternFnBodySound`) via `iloeb` and
    `LLBC.Iris.wp_pl_call_invoke`, stripping `▷` cleanly from `funSpecPre` before dispatching
    `LLBCSharp.IrisWP.funSpecPreBody` to both branches. -/
theorem linkedProg_fnSpecs_sound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st E MSpecs lp ef) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecs hlc st E GF _ Eff { mspecs := MSpecs }
          lp.toSymbolicProg lp.fnEnv := by
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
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
  iintro #Hinv #Hprog
  iloeb as IH
  iintro !>
  unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.AllFnSpecs
  iintro %i Hpre
  have hi_find := i.hfd
  simp only [LinkedProg.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hi_find
  cases hsafe : (LLBCSharp.toSymbolicProg lp.safeFuns).find? (fun d => d.name == i.fnName) with
  | some fd_sym =>
    rw [hsafe, Option.some_or] at hi_find; cases hi_find
    obtain ⟨fd, hmem, hfind_safe, hi_fd⟩ := findFun?_safe_of_find?_symbolic hsafe
    obtain ⟨f_sem, hfind_sem_fd, hbc_fd⟩ := hbc fd hmem
    rcases hbc_fd with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hbc' : LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem :=
      ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
    have hi_nm : i.fd.name = i.fnName :=
      beq_iff_eq.mp (by simpa using List.find?_some i.hfd)
    have hnm : i.fnName = fd.name := by rw [← hi_nm, hi_fd]; rfl
    have hfind_pl : lp.toPLProg.findFun? i.fnName = some (PL.compileFunDecl fd) := by
      rw [hnm]; exact findFun?_toPLProg_safe lp (hnm ▸ hfind_safe)
    have hp_len : (PL.compileFunDecl fd).params.length = i.arg_pls.length := by
      have h1 : (PL.compileFunDecl fd).params.length =
          (LLBCSharp.toSymbolicFunDecl fd).params.length := by
        simp [PL.compileFunDecl, LLBCSharp.toSymbolicFunDecl]
      exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
    have hnd_pl : ((PL.compileFunDecl fd).params ++ (PL.compileFunDecl fd).retVar ::
        (PL.compileFunDecl fd).locals.map Prod.fst).Nodup :=
      (LLBCSharp.IrisWP.InitSym.nodup_plCompileFunDecl hinit).2.2
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup hfind_pl $$ Hprog
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
    iapply (LLBC.Iris.wp_pl_call_invoke hp_len hnd_pl) $$ Hfn
    unfold LLBCSharp.IrisWP.funSpecPre
    icases Hpre with ⟨%u_anons, %f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    have hsound := LLBCSharp.IrisWP.fn_body_sound_sym (st := st) hsub hregions hi_fd (hnm.symm ▸ hfind_sem_fd) hbc'
    dsimp only [LLBCSharp.IrisWP.ProgFnSpecs] at hsound
    unfold LLBC.Iris.AllFnSpecs LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      LLBCSharp.IrisWP.funSpecPre at hsound
    rw [show fd.retTy.sizeof = (PL.compileFunDecl fd).retSz from rfl] at hsound
    iapply hsound $$ Hinv IH [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    unfold LLBCSharp.IrisWP.funSpecPreBody
    iexists u_anons, f_sem'
    isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp
  | none =>
    rw [hsafe, Option.none_or] at hi_find
    obtain ⟨ef, hef_mem, hfn_eq, hi_fd⟩ := find_externFun_stub hi_find
    have hwf_ef := hext_wf ef hef_mem
    have hpl_match := hwf_ef.1
    have hfind_pl : lp.toPLProg.findFun? i.fnName = some ef.plDecl := by
      rw [← hfn_eq]
      exact findFun?_toPLProg_extern lp hnodup (fun e he => (hext_wf e he).1.1) hef_mem
    have hp_len : ef.plDecl.params.length = i.arg_pls.length := by
      have hps : ef.sig.toSymbolicStub.params.length = ef.sig.params.length := by
        simp [LLBC.FunSig.toSymbolicStub]
      exact hpl_match.2.1.trans (hps.symm.trans (hi_fd ▸ i.hlen_pls.symm))
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup hfind_pl $$ Hprog
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs]
    iapply (LLBC.Iris.wp_pl_call_invoke hp_len hpl_match.2.2.2) $$ Hfn
    unfold LLBCSharp.IrisWP.funSpecPre
    icases Hpre with ⟨%u_anons, %f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    have hext := hext_sound ef hef_mem i hfn_eq.symm hi_fd
    dsimp only [LLBCSharp.IrisWP.ProgFnSpecs] at hext
    unfold LLBC.Iris.AllFnSpecs LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      LLBCSharp.IrisWP.funSpecPre at hext
    iapply hext $$ Hinv Hprog IH [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    unfold LLBCSharp.IrisWP.funSpecPreBody
    iexists u_anons, f_sem'
    isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp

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

private theorem hasMutBorrows_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasMutBorrows = Bool.false := by
  induction τ <;> simp_all [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.hasMutBorrows]


/-- Closed entry-point `ITree` `wpWith` to `PL` `WP` transfer for any 0-arg function `sig`
    (safe or external) in a `LinkedProg Eff`. Bridges `wpWith MSpecs E Φ_panic (f_sem []) Ψ`
    into `funSpecPre` via `BI.later_intro`. -/
theorem linkedProg_itree_wpWith_to_pl_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st E MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Φ_panic : IProp GF) (Ψ : LLBCSharp.FnRetData Eff → IProp GF) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic (f_sem []) Ψ -∗
      WP (PL.Iris.Expr.call sig.name []) @ st ; E {{ w,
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
            then backHVs else [])) }} := by
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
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
  iintro #Hinv #Hprog Hwp
  ihave #Hall := linkedProg_fnSpecs_sound (st := st) hsub hnodup hext_wf hbc hext_sound $$
    Hinv Hprog
  ihave Hpre : LLBCSharp.IrisWP.funSpecPre E lp.fnEnv idx $$ [Hwp]
  · unfold LLBCSharp.IrisWP.funSpecPre
    iexists [], f_sem
    isplitl []
    · ipureintro; dsimp only [idx]; rw [hfd_params]
      exact ⟨hfind_sem, rfl, rfl, rfl, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, List.map]; iapply BI.later_intro; iexact Hwp
  iapply _root_.Iris.wp_fupd
  iapply (_root_.Iris.wp_mono (Φ := LLBCSharp.IrisWP.funSpecPost E idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold LLBCSharp.IrisWP.funSpecPost LLBCSharp.FunDecl.hasMutSignature; dsimp only [idx]
      rw [hfd_params, hfd_regions, hfd_retTy, hfd_emitBack]
      simp only [List.any_nil, Bool.or_false]
      iintro ⟨%v_ret_llbc, %_, %hv_ret, %backHVs, %_, ⟨%hlen_vs, %_, %_, %htm, %hlen_b, %_⟩,
        Hvc, _, _, Hfupd, _⟩
      imod Hfupd
      imodintro; iright
      iexists vs_ret, v_ret_llbc, hv_ret, backHVs
      isplitl []
      · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hlen_b⟩
      · iframe Hvc Hfupd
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
    irevert Hall; unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.AllFnSpecs; iintro #Hall
    iapply Hall $$ %idx Hpre

private theorem tyMatches_inv_plain {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val}
    {hv : LLBCSharp.DataVal} (h : LLBCSharp.IrisWP.TyMatchesLLBC τ v_llbc hv)
    (hnb : τ.hasBorrows = Bool.false) :
    LLBCSharp.IrisWP.OwnPlainValTy τ v_llbc hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | «mut» _ _ | shr _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem hasValConcretizes_to_valConcretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} {hv : LLBCSharp.DataVal} {vs : PL.PLVal}
    (hp : LLBCSharp.IrisWP.OwnPlainVal v hv) (addrof : LLBC.Loan → PL.Addr) :
    LLBC.Iris.HasValConcretizes (GF := GF) v vs ⊢ ⌜LLBC.Iris.ValConcretizes addrof v vs⌝ := by
  induction hp generalizing vs with
  | lit _ | rawPtr _ _ => exact .rfl
  | extern _ _ _ =>
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ValConcretizes]
    iintro %hest
    ipureintro
    exact hest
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
    (hvc : LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret)
    (hlit : hv_ret = .lit l) :
    w = .val [.lit (PL.compileLit l)] := by
  subst hw hlit
  have hpv := hp.to_ownPlainVal
  cases hpv with
  | lit _ =>
    cases hvc
    rfl

/-- Plain-return specialization of `linkedProg_itree_wpWith_to_pl_wp` under panic-free `ITree` `wp`. -/
theorem linkedProg_itree_wpWith_to_pl_wp_plain {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySound st E MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wp MSpecs E (f_sem []) (fun r => iprop(⌜φ r.1⌝)) -∗
      WP (PL.Iris.Expr.call sig.name []) @ st ; E {{ w,
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
          w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
          LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
          LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
          φ hv_ret⌝ }} := by
  iintro #Hinv #Hprog Hwp
  ihave Hwp_e := linkedProg_itree_wpWith_to_pl_wp (st := st) hsub hnodup hext_wf hbc
    hext_sound hfind_sig hparams hfind_sem iprop(False) (fun r => iprop(⌜φ r.1⌝)) $$
    Hinv Hprog Hwp
  iapply (_root_.Iris.wp_mono (fun w => by
    iintro (⟨_, Hfalse⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, _⟩, Hvc, %hφ⟩)
    · iexfalso; iexact Hfalse
    · have hp := tyMatches_inv_plain htm hnb
      icases hasValConcretizes_to_valConcretizes hp.to_ownPlainVal (fun _ => default) $$ Hvc with %hvc
      ipureintro; exact ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

/-! ## 7. End-to-End `PL` Adequacy for `LinkedProg` -/

abbrev initPLProgRtState (plProg : PL.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Mem) }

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
    LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
    φ hv_ret

abbrev PLSafeLinkedITreeCall {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff)
    (sig : LLBC.FunSig) (φ : LLBCSharp.DataVal → Prop) : Prop :=
  _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
    (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v)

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
    inside `|={⊤}=>` before choosing `MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff`, concluding
    `.NotStuck` Iris adequacy for any 0-arg entry point `sig`. -/
theorem pl_safe_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_panic : Prop) (φ : LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck ⊤ MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWith MSpecs ⊤ iprop(⌜φ_panic⌝) (f_sem [])
            (fun r => iprop(⌜φ r⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreeSig sig φ_panic φ v) := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine LLBC.Iris.llbc_adequacy_empty (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    (PL.Iris.Expr.call sig.name []) (PLCallPostITreeSig sig φ_panic φ)
    (fun [LLBC.Iris.LLBCGS .hasLC GF] => ?_)
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap_local hnd_pl $$ Hfns
  iapply _root_.Iris.fupd_wp
  imod Hinit $$ Hinv with ⟨%MSpecs, %hext_sound, Hwp_h⟩
  imodintro
  ihave Hwp_e := linkedProg_itree_wpWith_to_pl_wp (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
    hnodup hext_wf hbc hext_sound
    hfind_sig hparams hfind_sem iprop(⌜φ_panic⌝) (fun r => iprop(⌜φ r⌝)) $$ Hinv Hprog Hwp_h
  iapply (_root_.Iris.wp_mono (fun w => by
    iintro (⟨%hw, %hp⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, %hlen_b⟩, _, %hφ⟩)
    · ipureintro; exact .inl ⟨hw, hp⟩
    · ipureintro; exact .inr ⟨vs_ret, v_ret_llbc, hv_ret, backHVs, hw, hlen, htm, hlen_b, hφ⟩)) $$ Hwp_e

/-- `pl_safe_of_linkedProg_wp_gen` specialized to panic-free plain return values
    (`PLCallPostITreePlainSig`) under arbitrary ghost functor bundle `GF`,
    concluding `PLSafeLinkedITreeCall`. -/
theorem pl_safe_of_linkedProg_wp_plain_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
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
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck ⊤ MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp MSpecs ⊤ (f_sem []) (fun r => iprop(⌜φ r.1⌝))) :
    PLSafeLinkedITreeCall lp sig φ := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine LLBC.Iris.llbc_adequacy_empty (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    (PL.Iris.Expr.call sig.name []) (PLCallPostITreePlainSig sig φ)
    (fun [LLBC.Iris.LLBCGS .hasLC GF] => ?_)
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap_local hnd_pl $$ Hfns
  iapply _root_.Iris.fupd_wp
  imod Hinit $$ Hinv with ⟨%MSpecs, %hext_sound, Hwp_h⟩
  imodintro
  iapply linkedProg_itree_wpWith_to_pl_wp_plain (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
    hnodup hext_wf hbc hext_sound
    hfind_sig hparams hnb hfind_sem φ $$ Hinv Hprog Hwp_h

/-- Alias for `pl_safe_of_linkedProg_wp_plain_gen`. -/
abbrev pl_adequate_of_linkedProg_wp_gen := @pl_safe_of_linkedProg_wp_plain_gen

/-- Stateless (`LLBCS`) end-to-end adequacy theorem for linked programs: concludes `.NotStuck`
    adequacy and `PLCallPostITreePlainSig sig φ` from panic-free `ITree` `wp`. -/
theorem pl_not_panic_of_linked_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound .NotStuck ⊤ MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {φ : LLBCSharp.DataVal → Prop}
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp MSpecs ⊤ (f_sem []) (fun r => iprop(⌜φ r.1⌝))) :
    PLSafeLinkedITreeCall lp sig φ := by
  refine pl_safe_of_linkedProg_wp_plain_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc hfind_sig hparams hnb hfind_sem φ
    (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_)
  iintro _
  imodintro
  iexists (@MSpecs inferInstance)
  isplitl []
  · ipureintro; exact hext_sound
  · iapply (@hwp inferInstance)

/-- Concrete-literal Iris `.NotStuck` adequacy for `LinkedProg` under arbitrary `GF`. -/
theorem pl_adequate_lit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck ⊤ MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp MSpecs ⊤ (f_sem []) (fun r => iprop(⌜r.1 = .lit l⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_safe_of_linkedProg_wp_plain_gen (GF := GF) hnodup hext_wf hbc
    hfind_sig hparams hnb hfind_sem (fun hv => hv = .lit l) Hinit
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

/-- Direct Iris `.NotStuck` adequacy for a `()`-returning entry point (such as `main`) in a `LinkedProg Eff`
    under custom `GF`. -/
theorem pl_adequate_unit_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGpreS .hasLC GF]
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
    (Hinit : ∀ [LLBC.Iris.LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ |={⊤}=>
        ∃ (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck ⊤ MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp MSpecs ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc
    .unit hfind_sig hparams hnb hfind_sem (fun [LLBC.Iris.LLBCGS .hasLC GF] => ?_)
  iintro Hinv
  imod Hinit $$ Hinv with ⟨%MSpecs, %hext_sound, Hwp_u⟩
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact hext_sound
  · iapply wp_unit_to_wp_bind_litUnit MSpecs ⊤ f_main hsem_eq $$ Hwp_u

/-- Stateless (`LLBCS`) Iris `.NotStuck` adequacy for a `()`-returning entry point in a `LinkedProg Eff`. -/
theorem pl_adequate_unit_of_linked_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound .NotStuck ⊤ MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp MSpecs ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc hfind_sig hparams hnb f_main hfind_sem hsem_eq
    (fun [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] => ?_)
  iintro _; imodintro; iexists (@MSpecs inferInstance)
  isplitl []
  · ipureintro; exact hext_sound
  · iapply (@hwp inferInstance)

/-- Magic-free stateless (`LLBCS`, `Eff := EmptyE`) Iris `.NotStuck` adequacy for a `()`-returning
    entry point in a `LinkedProg`: instantiates `MSpecs := LeanDev.ITree.Iris.MagicSpecs.empty`
    automatically so linked programs using `EmptyE` need zero `MagicSpecs` plumbing. -/
theorem pl_adequate_unit_of_linked_pure_itree_wp
    {lp : LinkedProg LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (hext_sound : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns,
      ExternFnBodySound (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) .NotStuck ⊤
        (LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hsem_eq : f_sem [] =
      LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linked_itree_wp hnodup hext_wf hbc
    (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    hext_sound hfind_sig hparams hnb f_main hfind_sem hsem_eq hwp

end LeanDev
