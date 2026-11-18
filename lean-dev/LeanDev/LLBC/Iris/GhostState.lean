/-
  Hole Address Resolution, Loan Counting,
  High-Level Points-To Resources (`loc ↦llbc{dq} v`, `bi ↦var{dq} v`, `u ↦anon{dq} v`,
  `ℓ ↦shr{dq} n`, `f ↦llbc_fn fd`), and the Big Invariant (`LLBCInvBody`, `LLBCInv`)
  for `LLBC.Iris`.
-/
import LeanDev.LLBC.Iris.Syntax
import LeanDev.PL.Iris.GhostState
import LeanDev.PL.Iris.WeakestPre
import Iris.Instances.Lib.Invariants

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

namespace LeanDev.LLBC.Iris

/-! ## Section 1: Hole Address Resolution (`holeAddr?`, `valHoleAddr?`) -/

/-- Resolve the physical `PL.Addr` (if any) of an `RtHole` in `Ω : RtStateLLBC` under `addrof`. -/
def holeAddr? (addrof : Loan → PL.Addr) (Ω : RtStateLLBC) : RtHole → Option PL.Addr
  | .id (.block bi) => some ⟨bi, 0⟩
  | .id (.anon _) => none
  | .step h .fst => holeAddr? addrof Ω h
  | .step h .snd =>
    match Ω.lookup h with
    | some (.pair v₀ _) => (holeAddr? addrof Ω h).map (·.shift v₀.sizeof)
    | _ => none
  | .step h .left => (holeAddr? addrof Ω h).map (·.shift 1)
  | .step h .right => (holeAddr? addrof Ω h).map (·.shift 1)
  | .step h .borrowMut =>
    match Ω.lookup h with
    | some (.borrowMut ℓ _) => some (addrof ℓ)
    | _ => none
  | .step h .loanShr => holeAddr? addrof Ω h
  | .step h .loc => holeAddr? addrof Ω h

/-- Resolve the physical `PL.Addr` (if any) of a relative `ValHole` inside `v : Val`
    starting from root address `a_root : Option PL.Addr`. -/
def valHoleAddr? (addrof : Loan → PL.Addr) (v : Val) (a_root : Option PL.Addr) :
    ValHole → Option PL.Addr
  | .here => a_root
  | .step vh .fst => valHoleAddr? addrof v a_root vh
  | .step vh .snd =>
    match v.lookup vh with
    | some (.pair v₀ _) => (valHoleAddr? addrof v a_root vh).map (·.shift v₀.sizeof)
    | _ => none
  | .step vh .left => (valHoleAddr? addrof v a_root vh).map (·.shift 1)
  | .step vh .right => (valHoleAddr? addrof v a_root vh).map (·.shift 1)
  | .step vh .borrowMut =>
    match v.lookup vh with
    | some (.borrowMut ℓ _) => some (addrof ℓ)
    | _ => none
  | .step vh .loanShr => valHoleAddr? addrof v a_root vh
  | .step vh .loc => valHoleAddr? addrof v a_root vh

/-- Agreement between `holeAddr?` on `(RtHole.id loc).append vh` and `valHoleAddr?` on `v`. -/
theorem holeAddr?_id_append {addrof : Loan → PL.Addr} {Ω : RtStateLLBC} {loc : RtLoc} {v : Val}
    (hlook : Ω loc = some v) (vh : ValHole) :
    holeAddr? addrof Ω ((RtHole.id loc).append vh) = valHoleAddr? addrof v loc.toAddr? vh := by
  have hbase : Ω.lookup (.id loc) = some v := hlook
  induction vh with
  | here => cases loc <;> rfl
  | step vh δ ih =>
    cases δ <;>
      simp [RtHole.append, holeAddr?, valHoleAddr?, RtStateLLBC.lookup_append hbase vh, ih]

/-! ### Stability of `valHoleAddr?` Under Non-Prefix / Disjoint Updates -/

/-- Size of the first component of a pair value (`none` if not a pair). -/
def _root_.LeanDev.LLBC.Val.fstSizeOpt : Val → Option Nat
  | .pair v₀ _ => some v₀.sizeof
  | _ => none

/-- Loan identifier of a `.borrowMut` value (`none` if not a `.borrowMut`). -/
def _root_.LeanDev.LLBC.Val.borrowMutLoanOpt : Val → Option Loan
  | .borrowMut ℓ _ => some ℓ
  | _ => none

theorem fstSizeOpt_borrowMutLoanOpt_of_update_step {u u' u₁ w₁ : Val} {vh : ValHole} {δ : ValStep}
    (hlook : u.lookup (.step vh δ) = some u₁)
    (hupd : u.update (.step vh δ) w₁ = some u')
    (hsize : w₁.sizeof = u₁.sizeof) :
    u'.fstSizeOpt = u.fstSizeOpt ∧ u'.borrowMutLoanOpt = u.borrowMutLoanOpt := by
  induction vh generalizing δ u₁ w₁ u' with
  | here =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      cases hlook
      simp only [Val.lookup, Option.some.injEq] at hupd
      subst hupd
      simp [Val.fstSizeOpt, Val.borrowMutLoanOpt, hsize]
  | step vh₀ δ₀ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook
      rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])

theorem isPrefixOf_iff_append {vh₁ vh₂ : ValHole} :
    vh₁.IsPrefixOf vh₂ ↔ ∃ vh : ValHole, vh₂ = vh₁.append vh := by
  rw [← ValHole.hole_id_append_isPrefixOf_iff (.unnamed 0), Hole.isPrefixOf_iff_append]
  constructor
  · rintro ⟨vh, heq⟩
    rw [Hole.append_assoc] at heq
    exact ⟨vh, ValHole.hole_append_inj (.id (.unnamed 0)) heq⟩
  · rintro ⟨vh, rfl⟩
    exact ⟨vh, (Hole.append_assoc (.id (.unnamed 0)) vh₁ vh).symm⟩

theorem update_append_inv {v v' u w : Val} {vh₁ : ValHole}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole)
    (hupd : v.update (vh₁.append vh₂) w = some v') :
    ∃ u', u.update vh₂ w = some u' ∧ v.update vh₁ u' = some v' := by
  let id₀ : Ident := .unnamed 0
  let Ω₀ : State := State.empty.set id₀ v
  let Ω' : State := State.empty.set id₀ v'
  have hlook₀ : Ω₀.lookup (.id id₀) = some v := by simp [Ω₀, State.lookup]
  have hlook_h₁ : Ω₀.lookup ((Hole.id id₀).append vh₁) = some u := by
    rw [State.lookup_append hlook₀ vh₁, hlook]
  have hupd_s : Ω₀.update (((Hole.id id₀).append vh₁).append vh₂) w = some Ω' := by
    rw [Hole.append_assoc, State.update_append hlook₀ (vh₁.append vh₂) hupd]
    simp [Ω₀, Ω', State.update, State.set_set_self]
  obtain ⟨u', hu', hupd_h₁⟩ := State.update_append_inv hlook_h₁ vh₂ hupd_s
  obtain ⟨v'', hv'', hset⟩ := State.update_append_inv hlook₀ vh₁ hupd_h₁
  have heq : v'' = v' := by
    simp only [State.update, Option.some.injEq] at hset
    have h_app := congrArg (fun Ω : State => Ω id₀) hset
    simpa [Ω', State.set_self] using h_app
  subst heq
  exact ⟨u', hu', hv''⟩

theorem lookup_fstSizeOpt_borrowMutLoanOpt_of_not_isPrefixOf
    {v v' u₁ w₁ : Val} {vh₁ vh : ValHole}
    (hnot : ¬ vh₁.IsPrefixOf vh)
    (hlook : v.lookup vh₁ = some u₁)
    (hupd : v.update vh₁ w₁ = some v')
    (hsize : w₁.sizeof = u₁.sizeof) :
    (v'.lookup vh).bind Val.fstSizeOpt = (v.lookup vh).bind Val.fstSizeOpt ∧
    (v'.lookup vh).bind Val.borrowMutLoanOpt = (v.lookup vh).bind Val.borrowMutLoanOpt := by
  by_cases hp : vh.IsPrefixOf vh₁
  · obtain ⟨vh_rem, rfl⟩ := isPrefixOf_iff_append.mp hp
    cases vh_rem with
    | here => exact False.elim (hnot (ValHole.isPrefixOf_refl vh))
    | step vh_sub δ =>
      cases hlook_vh : v.lookup vh with
      | none =>
        have hlook_app := State.lookup_append_none
          (Ω := State.empty.set (.unnamed 0) v) (h := (Hole.id (.unnamed 0)).append vh)
        have hlook₀ : (State.empty.set (.unnamed 0) v).lookup (.id (.unnamed 0)) = some v := by
          simp [State.lookup]
        have hnone := hlook_app (by rw [State.lookup_append hlook₀, hlook_vh]) (.step vh_sub δ)
        rw [Hole.append_assoc, State.lookup_append hlook₀, hlook] at hnone
        cases hnone
      | some u =>
        have hlook_sub : u.lookup (.step vh_sub δ) = some u₁ := by
          rw [← Val.lookup_append v hlook_vh (.step vh_sub δ)]; exact hlook
        obtain ⟨u', hu', hv'⟩ := update_append_inv hlook_vh (.step vh_sub δ) hupd
        have hlook_v' : v'.lookup vh = some u' := Val.lookup_of_update hv'
        obtain ⟨hfst, hbor⟩ := fstSizeOpt_borrowMutLoanOpt_of_update_step hlook_sub hu' hsize
        rw [hlook_v']
        exact ⟨hfst, hbor⟩
  · have hdisj : vh₁.Disjoint vh := ⟨hnot, hp⟩
    rw [Val.lookup_of_update_disjoint hdisj hupd]
    exact ⟨rfl, rfl⟩

/-- Updating `v` at `vh₁` with `w₁.sizeof = u₁.sizeof` preserves `valHoleAddr?` at any `vh₂`
    for which `¬ vh₁.IsPrefixOf vh₂`. -/
theorem valHoleAddr?_of_update_not_isPrefixOf
    {addrof : Loan → PL.Addr} {a_root : Option PL.Addr}
    {v v' u₁ w₁ : Val} {vh₁ vh₂ : ValHole}
    (hnot : ¬ vh₁.IsPrefixOf vh₂)
    (hlook : v.lookup vh₁ = some u₁)
    (hupd : v.update vh₁ w₁ = some v')
    (hsize : w₁.sizeof = u₁.sizeof) :
    valHoleAddr? addrof v' a_root vh₂ = valHoleAddr? addrof v a_root vh₂ := by
  induction vh₂ with
  | here => rfl
  | step vh δ ih =>
    have hnot_vh : ¬ vh₁.IsPrefixOf vh := fun hp => hnot (Or.inr hp)
    have h_ih := ih hnot_vh
    obtain ⟨hfst, hbor⟩ := lookup_fstSizeOpt_borrowMutLoanOpt_of_not_isPrefixOf hnot_vh hlook hupd hsize
    cases δ with
    | fst | left | right | loanShr | loc =>
      simp [valHoleAddr?, h_ih]
    | snd =>
      have h_snd : ∀ w : Val,
          (match w.lookup vh with
           | some (.pair v₀ _) => (valHoleAddr? addrof w a_root vh).map (·.shift v₀.sizeof)
           | _ => none) =
          ((w.lookup vh).bind Val.fstSizeOpt).bind
            (fun sz => (valHoleAddr? addrof w a_root vh).map (·.shift sz)) := by
        intro w
        cases w.lookup vh with
        | none => rfl
        | some u => cases u <;> rfl
      dsimp only [valHoleAddr?]
      rw [h_snd v', h_snd v, hfst, h_ih]
    | borrowMut =>
      have h_bor : ∀ w : Val,
          (match w.lookup vh with
           | some (.borrowMut ℓ _) => some (addrof ℓ)
           | _ => none) =
          ((w.lookup vh).bind Val.borrowMutLoanOpt).map addrof := by
        intro w
        cases w.lookup vh with
        | none => rfl
        | some u => cases u <;> rfl
      dsimp only [valHoleAddr?]
      rw [h_bor v', h_bor v, hbor]

theorem valHoleAddr?_of_update_disjoint
    {addrof : Loan → PL.Addr} {a_root : Option PL.Addr}
    {v v' u₁ w₁ : Val} {vh₁ vh₂ : ValHole}
    (hdisj : vh₁.Disjoint vh₂)
    (hlook : v.lookup vh₁ = some u₁)
    (hupd : v.update vh₁ w₁ = some v')
    (hsize : w₁.sizeof = u₁.sizeof) :
    valHoleAddr? addrof v' a_root vh₂ = valHoleAddr? addrof v a_root vh₂ :=
  valHoleAddr?_of_update_not_isPrefixOf hdisj.1 hlook hupd hsize

/-! ## Section 3: `LoanMapF` -/

/-- Finite map container from `LLBC.Loan` to values `V` (`LawfulFiniteMap` via `Iris.Std.HeapInstances`). -/
abbrev LoanMapF := fun V => Std.ExtTreeMap LLBC.Loan V compare

/-! ## Section 4: Ghost State Typeclasses (`LLBCGpreS`, `LLBCGS`) and Canonical `LLBCS` -/

/-- Pre-initialization ghost functors for `LLBC.Iris`, extending `PL.Iris.PLGpreS` with:
    1. `loc_pre`: ghost map `RtLoc ⇀_fin LLBC.Val` for high-level `LLBC` locations,
    2. `addr_pre`: ghost map `LLBC.Loan ⇀_fin PL.Addr` for persistent loan addresses. -/
class LLBCGpreS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends PL.Iris.PLGpreS hlc GF where
  loc_pre : GhostMapG GF RtLoc LLBC.Val RtStateF
  addr_pre : GhostMapG GF LLBC.Loan PL.Addr LoanMapF

attribute [reducible, instance] LLBCGpreS.loc_pre
attribute [reducible, instance] LLBCGpreS.addr_pre

/-- Ghost state for `LLBC.Iris`, extending `PL.Iris.PLGS` with `locName` and `addrName`. -/
class LLBCGS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends LLBCGpreS hlc GF, PL.Iris.PLGS hlc GF where
  locName : GName
  addrName : GName

/-- Canonical `BundledGFunctors` bundle for `LLBC.Iris` (extending `PLS` at indices 7 and 8). -/
def LLBCS : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView PL.FunName (Agree (DiscreteO PL.FunDecl)) PL.Iris.FnEnvF)⟩
  | 5 => ⟨constOF (HeapView PL.BlockId (Agree (DiscreteO Nat)) PL.MemF)⟩
  | 6 => ⟨constOF (HeapView PL.Addr (Agree (DiscreteO PL.Cell)) PL.Iris.AddrMapF)⟩
  | 7 => ⟨constOF (HeapView RtLoc (Agree (DiscreteO LLBC.Val)) RtStateF)⟩
  | 8 => ⟨constOF (HeapView LLBC.Loan (Agree (DiscreteO PL.Addr)) LoanMapF)⟩
  | _ => ⟨constOF Unit⟩

instance instLLBCGpreS_LLBCS : LLBCGpreS HasLC.hasLC LLBCS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨⟨6, rfl⟩⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  addr_pre := ⟨⟨8, rfl⟩⟩

/-! ## Section 5: High-Level Ghost Resources (`↦llbc`, `↦var`, `↦anon`, `↦shr`, `↦llbc_fn`) -/

section Resources

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- **High-level location points-to** `loc ↦llbc{dq} v`:
    asserts ownership of fraction `dq` of runtime location `loc : RtLoc` holding `v : LLBC.Val`. -/
def pointsToLoc (loc : RtLoc) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  (LLBCGS.locName GF) ↪◯MAP[loc]{dq} v

notation:50 loc:50 " ↦llbc{" dq "} " v:50 => pointsToLoc loc dq v
notation:50 loc:50 " ↦llbc " v:50 => pointsToLoc loc (DFrac.own 1) v

/-- **High-level variable block points-to** `bi ↦var{dq} v`:
    asserts ownership of fraction `dq` of local variable block `bi : PL.BlockId` holding `v : LLBC.Val`. -/
def pointsToVar (bi : PL.BlockId) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  pointsToLoc (.block bi) dq v

notation:50 bi:50 " ↦var{" dq "} " v:50 => pointsToVar bi dq v
notation:50 bi:50 " ↦var " v:50 => pointsToVar bi (DFrac.own 1) v

/-- **High-level anonymous variable points-to** `u ↦anon{dq} v`:
    asserts ownership of fraction `dq` of anonymous variable `u : LLBC.Unnamed` holding `v : LLBC.Val`. -/
def pointsToAnon (u : LLBC.Unnamed) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  pointsToLoc (.anon u) dq v

notation:50 u:50 " ↦anon{" dq "} " v:50 => pointsToAnon u dq v
notation:50 u:50 " ↦anon " v:50 => pointsToAnon u (DFrac.own 1) v

/-- **Persistent `LLBC` function points-to** `f ↦llbc_fn fd`:
    asserts that function `f` is bound to `PL.compileFunDecl fd` in the runtime function environment. -/
def pointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) : IProp GF :=
  PL.Iris.pointsToFn f (PL.compileFunDecl fd)

notation:50 f:50 " ↦llbc_fn " fd:50 => pointsToLLBCFn f fd

/-! ### Algebraic Instances & Lemmas for `pointsToLoc`, `pointsToVar`, `pointsToAnon`, `pointsToLLBCFn` -/

instance instTimelessPointsToLoc (loc : RtLoc) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (loc ↦llbc{dq} v) := by
  unfold pointsToLoc; infer_instance

instance instPersistentPointsToLocDiscard (loc : RtLoc) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (loc ↦llbc{.discard} v) := by
  unfold pointsToLoc; infer_instance

instance instFractionalPointsToLoc (loc : RtLoc) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => loc ↦llbc{.own q} v) :=
  inferInstanceAs (Fractional (fun q => (LLBCGS.locName GF) ↪◯MAP[loc]{.own q} v))

instance instAsFractionalPointsToLoc (loc : RtLoc) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (loc ↦llbc{.own q} v) ioΦ (fun q => loc ↦llbc{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional ((LLBCGS.locName GF) ↪◯MAP[loc]{.own q} v) ioΦ
      (fun q => (LLBCGS.locName GF) ↪◯MAP[loc]{.own q} v) ioq q)

instance (priority := high) instFramePointsToLoc (p : Bool) (loc : RtLoc) (v : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (loc ↦llbc{.own q₁} v) (loc ↦llbc{.own q₂} v) (loc ↦llbc{.own r} v) :=
  frame_fractional (fun q => loc ↦llbc{.own q} v) q₁ q₂ r

theorem pointsToLoc_agree {loc : RtLoc} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    (loc ↦llbc{dq₁} v₁) ∗ (loc ↦llbc{dq₂} v₂) ⊢@{IProp GF} ⌜v₁ = v₂⌝ := by
  unfold pointsToLoc; iapply ghost_map_elem_agree

theorem pointsToLoc_combine {loc : RtLoc} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (loc ↦llbc{dq₁} v₁) -∗ (loc ↦llbc{dq₂} v₂) -∗
      (loc ↦llbc{dq₁ • dq₂} v₁) ∗ ⌜v₁ = v₂⌝ := by
  unfold pointsToLoc; iapply ghost_map_elem_combine

theorem pointsToLoc_ne {loc₁ loc₂ : RtLoc} {dq : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (loc₁ ↦llbc v₁) -∗ (loc₂ ↦llbc{dq} v₂) -∗ ⌜loc₁ ≠ loc₂⌝ := by
  unfold pointsToLoc; iapply ghost_map_elem_ne

theorem pointsToLoc_persist {loc : RtLoc} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} (loc ↦llbc{dq} v) ==∗ (loc ↦llbc{.discard} v) := by
  unfold pointsToLoc; iapply ghost_map_elem_persist

instance instTimelessPointsToVar (bi : PL.BlockId) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (bi ↦var{dq} v) := by
  unfold pointsToVar; infer_instance

instance instPersistentPointsToVarDiscard (bi : PL.BlockId) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (bi ↦var{.discard} v) := by
  unfold pointsToVar; infer_instance

instance instFractionalPointsToVar (bi : PL.BlockId) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => bi ↦var{.own q} v) :=
  inferInstanceAs (Fractional (fun q => (RtLoc.block bi) ↦llbc{.own q} v))

instance instAsFractionalPointsToVar (bi : PL.BlockId) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (bi ↦var{.own q} v) ioΦ (fun q => bi ↦var{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional ((RtLoc.block bi) ↦llbc{.own q} v) ioΦ
      (fun q => (RtLoc.block bi) ↦llbc{.own q} v) ioq q)

instance (priority := high) instFramePointsToVar (p : Bool) (bi : PL.BlockId) (v : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (bi ↦var{.own q₁} v) (bi ↦var{.own q₂} v) (bi ↦var{.own r} v) :=
  frame_fractional (fun q => bi ↦var{.own q} v) q₁ q₂ r

theorem pointsToVar_agree {bi : PL.BlockId} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    (bi ↦var{dq₁} v₁) ∗ (bi ↦var{dq₂} v₂) ⊢@{IProp GF} ⌜v₁ = v₂⌝ :=
  pointsToLoc_agree

theorem pointsToVar_combine {bi : PL.BlockId} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (bi ↦var{dq₁} v₁) -∗ (bi ↦var{dq₂} v₂) -∗
      (bi ↦var{dq₁ • dq₂} v₁) ∗ ⌜v₁ = v₂⌝ :=
  pointsToLoc_combine

theorem pointsToVar_ne {bi₁ bi₂ : PL.BlockId} {dq : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (bi₁ ↦var v₁) -∗ (bi₂ ↦var{dq} v₂) -∗ ⌜bi₁ ≠ bi₂⌝ := by
  unfold pointsToVar
  iintro H₁ H₂
  icases pointsToLoc_ne $$ H₁ H₂ with %hne
  ipureintro
  exact fun h => hne (congrArg RtLoc.block h)

theorem pointsToVar_persist {bi : PL.BlockId} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} (bi ↦var{dq} v) ==∗ (bi ↦var{.discard} v) :=
  pointsToLoc_persist

instance instTimelessPointsToAnon (u : LLBC.Unnamed) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (u ↦anon{dq} v) := by
  unfold pointsToAnon; infer_instance

instance instPersistentPointsToAnonDiscard (u : LLBC.Unnamed) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (u ↦anon{.discard} v) := by
  unfold pointsToAnon; infer_instance

instance instFractionalPointsToAnon (u : LLBC.Unnamed) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => u ↦anon{.own q} v) :=
  inferInstanceAs (Fractional (fun q => (RtLoc.anon u) ↦llbc{.own q} v))

instance instAsFractionalPointsToAnon (u : LLBC.Unnamed) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (u ↦anon{.own q} v) ioΦ (fun q => u ↦anon{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional ((RtLoc.anon u) ↦llbc{.own q} v) ioΦ
      (fun q => (RtLoc.anon u) ↦llbc{.own q} v) ioq q)

instance (priority := high) instFramePointsToAnon (p : Bool) (u : LLBC.Unnamed) (v : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (u ↦anon{.own q₁} v) (u ↦anon{.own q₂} v) (u ↦anon{.own r} v) :=
  frame_fractional (fun q => u ↦anon{.own q} v) q₁ q₂ r

theorem pointsToAnon_agree {u : LLBC.Unnamed} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    (u ↦anon{dq₁} v₁) ∗ (u ↦anon{dq₂} v₂) ⊢@{IProp GF} ⌜v₁ = v₂⌝ :=
  pointsToLoc_agree

theorem pointsToAnon_combine {u : LLBC.Unnamed} {dq₁ dq₂ : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (u ↦anon{dq₁} v₁) -∗ (u ↦anon{dq₂} v₂) -∗
      (u ↦anon{dq₁ • dq₂} v₁) ∗ ⌜v₁ = v₂⌝ :=
  pointsToLoc_combine

theorem pointsToAnon_ne {u₁ u₂ : LLBC.Unnamed} {dq : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (u₁ ↦anon v₁) -∗ (u₂ ↦anon{dq} v₂) -∗ ⌜u₁ ≠ u₂⌝ := by
  unfold pointsToAnon
  iintro H₁ H₂
  icases pointsToLoc_ne $$ H₁ H₂ with %hne
  ipureintro
  exact fun h => hne (congrArg RtLoc.anon h)

theorem pointsToAnon_persist {u : LLBC.Unnamed} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} (u ↦anon{dq} v) ==∗ (u ↦anon{.discard} v) :=
  pointsToLoc_persist

instance instTimelessPointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) :
    BI.Timeless (PROP := IProp GF) (f ↦llbc_fn fd) := by
  unfold pointsToLLBCFn; infer_instance

instance instPersistentPointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) :
    BI.Persistent (PROP := IProp GF) (f ↦llbc_fn fd) := by
  unfold pointsToLLBCFn; infer_instance

/-- **Persistent `LLBC` program function-table ownership** `ownLLBCProg prog`:
    owns persistent `f ↦fn fd` points-tos for all compiled functions in `PL.compileProg prog`. -/
def ownLLBCProg (prog : LLBC.Prog) : IProp GF :=
  [∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv (PL.compileProg prog), (f ↦fn fd)

instance instTimelessOwnLLBCProg (prog : LLBC.Prog) :
    BI.Timeless (PROP := IProp GF) (ownLLBCProg prog) := by
  unfold ownLLBCProg; infer_instance

instance instPersistentOwnLLBCProg (prog : LLBC.Prog) :
    BI.Persistent (PROP := IProp GF) (ownLLBCProg prog) := by
  unfold ownLLBCProg; infer_instance

/-- Look up any function `prog.findFun? f = some fd` inside `ownLLBCProg prog` to obtain `f ↦llbc_fn fd`. -/
theorem ownLLBCProg_lookup {prog : LLBC.Prog} {f : FunName} {fd : LLBC.FunDecl}
    (hfind : prog.findFun? f = some fd) :
    ownLLBCProg prog ⊢@{IProp GF} (f ↦llbc_fn fd) := by
  have hget :
      Iris.Std.PartialMap.get? (M := PL.Iris.FnEnvF)
        (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) f =
      some (PL.compileFunDecl fd) := by
    rw [PL.Iris.Prog.get?_toFnEnv, PL.compileProg_findFun?, hfind]
    rfl
  unfold ownLLBCProg pointsToLLBCFn
  exact BigSepM.bigSepM_lookup (M := PL.Iris.FnEnvF) hget

/-- **Persistent loan address token** `ℓ ↦addr a`:
    witnesses that loan `ℓ : LLBC.Loan` is permanently located at physical address `a : PL.Addr`. -/
def loanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) : IProp GF :=
  (LLBCGS.addrName GF) ↪◯MAP[ℓ]{.discard} a

notation:50 ℓ:50 " ↦addr " a:50 => loanAddrTok ℓ a

instance instTimelessLoanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) :
    BI.Timeless (PROP := IProp GF) (ℓ ↦addr a) := by
  unfold loanAddrTok; infer_instance

instance instPersistentLoanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) :
    BI.Persistent (PROP := IProp GF) (ℓ ↦addr a) := by
  unfold loanAddrTok; infer_instance

theorem loanAddrTok_agree {ℓ : LLBC.Loan} {a₁ a₂ : PL.Addr} :
    (ℓ ↦addr a₁) ∗ (ℓ ↦addr a₂) ⊢@{IProp GF} ⌜a₁ = a₂⌝ := by
  unfold loanAddrTok; iapply ghost_map_elem_agree

theorem loanAddrTok_lookup {m_addr : LoanMapF PL.Addr} {ℓ : LLBC.Loan} {a : PL.Addr} :
    ⊢@{IProp GF} ((LLBCGS.addrName GF) ↪●MAP m_addr) -∗ (ℓ ↦addr a) -∗
      ⌜Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a⌝ := by
  unfold loanAddrTok; iapply ghost_map_lookup

/-- Persistent witness that `vh : ValHole` inside `v_loc` at `loc` resolves to physical address `a`. -/
def HasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) : ValHole → PL.Addr → IProp GF
  | .here, a => iprop(⌜loc.toAddr? = some a⌝)
  | .step vh .fst, a => HasHoleAddr loc v_loc vh a
  | .step vh .snd, a =>
    match v_loc.lookup vh with
    | some (.pair v₀ _) => iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift v₀.sizeof⌝)
    | _ => iprop(False)
  | .step vh .left, a =>
    iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .right, a =>
    iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .borrowMut, a =>
    match v_loc.lookup vh with
    | some (.borrowMut ℓ _) => iprop(ℓ ↦addr a)
    | _ => iprop(False)
  | .step vh .loanShr, a => HasHoleAddr loc v_loc vh a
  | .step vh .loc, a => HasHoleAddr loc v_loc vh a

instance instTimelessHasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (HasHoleAddr loc v_loc vh a)
  | .here, _ => by unfold HasHoleAddr; infer_instance
  | .step vh .fst, a => instTimelessHasHoleAddr loc v_loc vh a
  | .step vh .snd, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instTimelessHasHoleAddr loc v_loc vh a₀
    split <;> infer_instance
  | .step vh .left, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instTimelessHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .right, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instTimelessHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddr]
    split <;> infer_instance
  | .step vh .loanShr, a => instTimelessHasHoleAddr loc v_loc vh a
  | .step vh .loc, a => instTimelessHasHoleAddr loc v_loc vh a

instance instPersistentHasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Persistent (PROP := IProp GF) (HasHoleAddr loc v_loc vh a)
  | .here, _ => by unfold HasHoleAddr; infer_instance
  | .step vh .fst, a => instPersistentHasHoleAddr loc v_loc vh a
  | .step vh .snd, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instPersistentHasHoleAddr loc v_loc vh a₀
    split <;> infer_instance
  | .step vh .left, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instPersistentHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .right, a => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instPersistentHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddr]
    split <;> infer_instance
  | .step vh .loanShr, a => instPersistentHasHoleAddr loc v_loc vh a
  | .step vh .loc, a => instPersistentHasHoleAddr loc v_loc vh a

theorem hasHoleAddr_valHoleAddr? {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {loc : RtLoc} {v_loc : LLBC.Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} ((LLBCGS.addrName GF) ↪●MAP m_addr) -∗
      HasHoleAddr loc v_loc vh a -∗
      ⌜valHoleAddr? addrof v_loc loc.toAddr? vh = some a⌝ := by
  induction vh generalizing a with
  | here =>
    dsimp only [HasHoleAddr, valHoleAddr?]
    iintro _ %ha; ipureintro; exact ha
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc =>
      dsimp only [HasHoleAddr, valHoleAddr?]
      exact ih
    | snd =>
      dsimp only [HasHoleAddr, valHoleAddr?]
      cases v_loc.lookup vh with
      | none => iintro _ H; iexfalso; iexact H
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          iintro Hauth ⟨%a₀, H₀, %ha⟩
          icases ih $$ Hauth H₀ with %h₀
          ipureintro; simp [h₀, ha]
        | _ => iintro _ H; iexfalso; iexact H
    | left | right =>
      dsimp only [HasHoleAddr, valHoleAddr?]
      iintro Hauth ⟨%a₀, H₀, %ha⟩
      icases ih $$ Hauth H₀ with %h₀
      ipureintro; simp [h₀, ha]
    | borrowMut =>
      dsimp only [HasHoleAddr, valHoleAddr?]
      cases v_loc.lookup vh with
      | none => iintro _ H; iexfalso; iexact H
      | some u =>
        cases u with
        | borrowMut ℓ v =>
          iintro Hauth Htok
          icases loanAddrTok_lookup $$ Hauth Htok with %hget
          ipureintro; simp [haddr ℓ a hget]
        | _ => iintro _ H; iexfalso; iexact H

/-! ### Separating-Conjunction Value Cell Ownership (`valCells`, `valCellsNoAddr`, `valCellsOpt`) -/

/-- Separating-conjunction physical cell ownership of an `LLBC.Val` at address `a : PL.Addr`. -/
def valCells (addrof : Loan → PL.Addr) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l         => iprop(a ↦cell .lit (PL.compileLit l))
  | .bot τ         => iprop(∃ vs, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs))
  | .pair v₀ v₁    => iprop(valCells addrof a v₀ ∗ valCells addrof (a.shift v₀.sizeof) v₁)
  | .left v τ₁     =>
      iprop((a ↦cell .false) ∗ valCells addrof (a.shift 1) v ∗
        (∃ pad, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad)))
  | .right v τ₀    =>
      iprop((a ↦cell .true) ∗ valCells addrof (a.shift 1) v ∗
        (∃ pad, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad)))
  | .loanMut ℓ _   => iprop(⌜addrof ℓ = a⌝)
  | .loanShr ℓ _   => iprop(⌜addrof ℓ = a⌝)
  | .borrowMut ℓ v => iprop((a ↦cell .ptr (addrof ℓ)) ∗ valCells addrof (addrof ℓ) v)
  | .borrowShr ℓ   => iprop(a ↦cell .ptr (addrof ℓ))
  | .borrowRes ℓ   => iprop(a ↦cell .ptr (addrof ℓ))
  | .loc _ _ | .ptr _ => iprop(False)

/-- Separating-conjunction physical cell ownership of an `LLBC.Val` without a direct address (`a = none`). -/
def valCellsNoAddr (addrof : Loan → PL.Addr) : LLBC.Val → IProp GF
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ => iprop(True)
  | .pair v₀ v₁    => iprop(valCellsNoAddr addrof v₀ ∗ valCellsNoAddr addrof v₁)
  | .left v _ | .right v _ => valCellsNoAddr addrof v
  | .borrowMut ℓ v => valCells addrof (addrof ℓ) v
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _ => iprop(False)

/-- Optional-address physical cell ownership (`some a` uses `valCells`, `none` uses `valCellsNoAddr`). -/
def valCellsOpt (addrof : Loan → PL.Addr) : Option PL.Addr → LLBC.Val → IProp GF
  | some a, v => valCells addrof a v
  | none, v   => valCellsNoAddr addrof v

@[simp] theorem valCellsOpt_some (addrof : Loan → PL.Addr) (a : PL.Addr) (v : LLBC.Val) :
    valCellsOpt (GF := GF) addrof (some a) v = valCells addrof a v := rfl

@[simp] theorem valCellsOpt_none (addrof : Loan → PL.Addr) (v : LLBC.Val) :
    valCellsOpt (GF := GF) addrof none v = valCellsNoAddr addrof v := rfl

instance instTimelessValCells (addrof : Loan → PL.Addr) :
    (v : LLBC.Val) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (valCells addrof a v)
  | .lit _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowShr _, _ | .borrowRes _, _
  | .loc _ _, _ | .ptr _, _ => by unfold valCells; infer_instance
  | .pair v₀ v₁, a => by
    dsimp only [valCells]
    haveI := instTimelessValCells addrof v₀ a
    haveI := instTimelessValCells addrof v₁ (a.shift v₀.sizeof)
    infer_instance
  | .left v _, a => by
    dsimp only [valCells]
    haveI := instTimelessValCells addrof v (a.shift 1)
    infer_instance
  | .right v _, a => by
    dsimp only [valCells]
    haveI := instTimelessValCells addrof v (a.shift 1)
    infer_instance
  | .borrowMut ℓ v, a => by
    dsimp only [valCells]
    haveI := instTimelessValCells addrof v (addrof ℓ)
    infer_instance

instance instTimelessValCellsNoAddr (addrof : Loan → PL.Addr) :
    (v : LLBC.Val) → BI.Timeless (PROP := IProp GF) (valCellsNoAddr addrof v)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _ => by unfold valCellsNoAddr; infer_instance
  | .pair v₀ v₁ => by
    dsimp only [valCellsNoAddr]
    haveI := instTimelessValCellsNoAddr addrof v₀
    haveI := instTimelessValCellsNoAddr addrof v₁
    infer_instance
  | .left v _ | .right v _ => instTimelessValCellsNoAddr addrof v
  | .borrowMut _ _ => by unfold valCellsNoAddr; infer_instance

instance instTimelessValCellsOpt (addrof : Loan → PL.Addr) (a_opt : Option PL.Addr) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (valCellsOpt addrof a_opt v) := by
  cases a_opt <;> dsimp only [valCellsOpt] <;> infer_instance

/-- **Hole focusing (`valCellsOpt_lookup_acc`)**:
    focuses on any `vh : ValHole` (outside shared loans: `vh.insideSharedValue = false`)
    with `v_root.lookup vh = some u`, yielding
    `valCellsOpt addrof (valHoleAddr? addrof v_root a_root vh) u` and a closing wand
    for any replacement `w` with `w.sizeof = u.sizeof`. -/
theorem valCellsOpt_lookup_acc {addrof : Loan → PL.Addr}
    {a_root : Option PL.Addr} {v_root u : LLBC.Val} (vh : ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    valCellsOpt addrof a_root v_root ⊢@{IProp GF}
      valCellsOpt addrof (valHoleAddr? addrof v_root a_root vh) u ∗
      (∀ w v_root',
        ⌜w.sizeof = u.sizeof ∧ v_root.update vh w = some v_root'⌝ -∗
        valCellsOpt addrof (valHoleAddr? addrof v_root a_root vh) w -∗
        valCellsOpt addrof a_root v_root') := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    dsimp only [valHoleAddr?]
    iintro Hroot
    iframe Hroot
    iintro %w %v_root' ⟨%_, %hupd⟩ Hw
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    iexact Hw
  | step vh δ ih =>
    cases δ with
    | fst =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [valHoleAddr?]
      cases h_a : valHoleAddr? addrof v_root a_root vh with
      | none =>
        rw [h_a] at h_ih
        dsimp only [valCellsOpt, valCellsNoAddr] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Hu, Hv₁⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair w v₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCellsNoAddr]; iframe Hw Hv₁
      | some a =>
        rw [h_a] at h_ih
        dsimp only [valCellsOpt, valCells] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Hu, Hv₁⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair w v₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; rw [hsz]; iframe Hw Hv₁
    | snd =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      simp only [valHoleAddr?, hmatch]
      cases h_a : valHoleAddr? addrof v_root a_root vh with
      | none =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCellsNoAddr] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Hv₀, Hu⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair v₀ w) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCellsNoAddr]; iframe Hv₀ Hw
      | some a =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCells] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Hv₀, Hu⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair v₀ w) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; iframe Hv₀ Hw
    | left =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [valHoleAddr?]
      cases h_a : valHoleAddr? addrof v_root a_root vh with
      | none =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCellsNoAddr] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨Hp, Hclose⟩
        iframe Hp
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.left w τ₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCellsNoAddr]; iexact Hw
      | some a =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCells] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Htag, Hu, Hpad⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.left w τ₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; rw [hsz]; iframe Htag Hw Hpad
    | right =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [valHoleAddr?]
      cases h_a : valHoleAddr? addrof v_root a_root vh with
      | none =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCellsNoAddr] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨Hp, Hclose⟩
        iframe Hp
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.right w τ₀) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCellsNoAddr]; iexact Hw
      | some a =>
        rw [h_a] at h_ih
        dsimp only [Option.map, valCellsOpt, valCells] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Htag, Hu, Hpad⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.right w τ₀) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; rw [hsz]; iframe Htag Hw Hpad
    | borrowMut =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      simp only [valHoleAddr?, hmatch]
      cases h_a : valHoleAddr? addrof v_root a_root vh with
      | none =>
        rw [h_a] at h_ih
        dsimp only [valCellsOpt, valCellsNoAddr] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨Hp, Hclose⟩
        iframe Hp
        iintro %w %v_root' ⟨%_, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
        · ipureintro; exact ⟨rfl, hupd⟩
        · dsimp only [valCellsNoAddr]; iexact Hw
      | some a =>
        rw [h_a] at h_ih
        dsimp only [valCellsOpt, valCells] at h_ih ⊢
        iintro Hroot
        icases h_ih $$ Hroot with ⟨⟨Hptr, Hu⟩, Hclose⟩
        iframe Hu
        iintro %w %v_root' ⟨%_, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
        · ipureintro; exact ⟨rfl, hupd⟩
        · dsimp only [valCells]; iframe Hptr Hw
    | loanShr =>
      simp [ValHole.insideSharedValue, ValStep.isShared] at hnotShr
    | loc =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      cases h_a : valHoleAddr? addrof v_root a_root vh <;>
        (rw [h_a] at h_ih; dsimp only [valCellsOpt, valCells, valCellsNoAddr] at h_ih ⊢;
         iintro Hroot; icases h_ih $$ Hroot with ⟨Hp, _⟩; iexfalso; iexact Hp)

/-! ### Reorganization Transitions on `valCellsOpt` -/

theorem valCellsOpt_borrowMut_to_bot {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty} (hτ : τ.sizeof = 1) :
    valCellsOpt addrof a_opt (.borrowMut ℓ v) ⊢@{IProp GF}
      valCellsOpt addrof a_opt (.bot τ) ∗ valCells addrof (addrof ℓ) v := by
  cases a_opt with
  | none =>
    dsimp only [valCellsOpt, valCellsNoAddr]
    iintro Hv; iframe Hv
  | some a =>
    dsimp only [valCellsOpt, valCells]
    iintro ⟨Hptr, Hv⟩
    iframe Hv
    iexists [.ptr (addrof ℓ)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
    iframe Hptr
    ipureintro; exact hτ.symm

theorem valCellsOpt_loanMut_to_val {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {τ : Ty} {v : LLBC.Val} :
    valCellsOpt addrof a_opt (.loanMut ℓ τ) ∗ valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      valCellsOpt addrof a_opt v := by
  cases a_opt with
  | none =>
    dsimp only [valCellsOpt, valCellsNoAddr]
    iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | some a =>
    dsimp only [valCellsOpt, valCells]
    iintro ⟨%ha, Hv⟩
    subst ha
    iexact Hv

theorem valCellsOpt_borrowShrRes_to_bot {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty}
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ) (hτ : τ.sizeof = 1) :
    valCellsOpt addrof a_opt v ⊢@{IProp GF}
      valCellsOpt addrof a_opt (.bot τ) := by
  rcases hv with rfl | rfl <;> cases a_opt with
  | none =>
    dsimp only [valCellsOpt, valCellsNoAddr]
    iintro _; itrivial
  | some a =>
    dsimp only [valCellsOpt, valCells]
    iintro Hptr
    iexists [.ptr (addrof ℓ)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
    iframe Hptr
    ipureintro; exact hτ.symm

theorem valCellsOpt_loanShr_to_val {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {v₀ v : LLBC.Val} :
    valCellsOpt addrof a_opt (.loanShr ℓ v₀) ∗ valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      valCellsOpt addrof a_opt v := by
  cases a_opt with
  | none =>
    dsimp only [valCellsOpt, valCellsNoAddr]
    iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | some a =>
    dsimp only [valCellsOpt, valCells]
    iintro ⟨%ha, Hv⟩
    subst ha
    iexact Hv

theorem valCellsOpt_loanShr_to_loanMut {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty} :
    valCellsOpt addrof a_opt (.loanShr ℓ v) ⊢@{IProp GF}
      valCellsOpt addrof a_opt (.loanMut ℓ τ) := by
  cases a_opt <;> dsimp only [valCellsOpt, valCells, valCellsNoAddr] <;> iintro $

theorem valCellsOpt_borrowRes_to_borrowMut {addrof : Loan → PL.Addr}
    {a_opt : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} :
    valCellsOpt addrof a_opt (.borrowRes ℓ) ∗ valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      valCellsOpt addrof a_opt (.borrowMut ℓ v) := by
  cases a_opt with
  | none =>
    dsimp only [valCellsOpt, valCellsNoAddr]
    iintro ⟨_, Hv⟩; iexact Hv
  | some a =>
    dsimp only [valCellsOpt, valCells]
    iintro ⟨Hptr, Hv⟩; iframe Hptr Hv

/-! ### Loan-Free Value Splitting (`ValConcretizes` and `valCells_iff_concretizes`) -/

/-- Concrete flat cell-list representation `vs : PL.PLVal` of a loan-free `LLBC.Val` under `addrof`. -/
def ValConcretizes (addrof : Loan → PL.Addr) : LLBC.Val → PL.PLVal → Prop
  | .lit l, vs => vs = [.lit (PL.compileLit l)]
  | .bot τ, vs => vs.length = τ.sizeof
  | .pair v₀ v₁, vs =>
    ∃ vs₀ vs₁, vs = vs₀ ++ vs₁ ∧ ValConcretizes addrof v₀ vs₀ ∧ ValConcretizes addrof v₁ vs₁
  | .left v τ₁, vs =>
    ∃ vs₀ pad, vs = .false :: (vs₀ ++ pad) ∧
      ValConcretizes addrof v vs₀ ∧ pad.length = τ₁.sizeof - v.sizeof
  | .right v τ₀, vs =>
    ∃ vs₀ pad, vs = .true :: (vs₀ ++ pad) ∧
      ValConcretizes addrof v vs₀ ∧ pad.length = τ₀.sizeof - v.sizeof
  | .borrowMut ℓ _, vs => vs = [.ptr (addrof ℓ)]
  | .borrowShr ℓ, vs => vs = [.ptr (addrof ℓ)]
  | .borrowRes ℓ, vs => vs = [.ptr (addrof ℓ)]
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _ => False

theorem ValConcretizes.length_eq {addrof : Loan → PL.Addr} {v : LLBC.Val} {vs : PL.PLVal}
    (h : ValConcretizes addrof v vs) :
    vs.length = v.sizeof := by
  induction v generalizing vs with
  | lit l => subst h; rfl
  | bot τ => exact h
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases h with ⟨vs₀, vs₁, rfl, h₀, h₁⟩
    simp [Val.sizeof, ih₀ h₀, ih₁ h₁]
  | left v τ₁ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    have hlen₀ := ih h₀
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | right v τ₀ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    have hlen₀ := ih h₀
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | borrowMut _ _ | borrowShr _ | borrowRes _ => subst h; rfl
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ => exact False.elim h

theorem ValConcretizes.ne_nil {addrof : Loan → PL.Addr} {v : LLBC.Val} {vs : PL.PLVal}
    (h : ValConcretizes addrof v vs) :
    vs ≠ [] := by
  intro hnil
  have hlen := h.length_eq
  rw [hnil, List.length_nil] at hlen
  have hpos := v.sizeof_pos
  omega

theorem valCells_split_concretizes {addrof : Loan → PL.Addr} {a : PL.Addr} {v : LLBC.Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    valCells addrof a v ⊢@{IProp GF}
      (∃ vs, ⌜ValConcretizes addrof v vs⌝ ∗ (a ↦slice vs)) ∗ valCellsNoAddr addrof v := by
  induction v generalizing a with
  | lit l =>
    dsimp only [valCells, valCellsNoAddr]
    iintro Hc
    isplitl [Hc]
    · iexists [.lit (PL.compileLit l)]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).to_eq]
      iframe Hc
      ipureintro; rfl
    · itrivial
  | bot τ =>
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨%vs, %hlen, Hsl⟩
    isplitl [Hsl]
    · iexists vs; iframe Hsl; ipureintro; exact hlen
    · itrivial
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hloan
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨H₀, H₁⟩
    icases ih₀ hloan.1 $$ H₀ with ⟨⟨%vs₀, %hc₀, Hsl₀⟩, Hno₀⟩
    icases ih₁ hloan.2 $$ H₁ with ⟨⟨%vs₁, %hc₁, Hsl₁⟩, Hno₁⟩
    iframe Hno₀ Hno₁
    iexists (vs₀ ++ vs₁)
    rw [(PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).to_eq, hc₀.length_eq]
    iframe Hsl₀ Hsl₁
    ipureintro
    exact ⟨vs₀, vs₁, rfl, hc₀, hc₁⟩
  | left v τ₁ ih =>
    simp only [Val.hasOuterLoan] at hloan
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hloan $$ Hv with ⟨⟨%vs₀, %hc₀, Hsl₀⟩, Hno⟩
    iframe Hno
    iexists (.false :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hc₀.length_eq, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    ipureintro
    exact ⟨vs₀, pad, rfl, hc₀, hpad⟩
  | right v τ₀ ih =>
    simp only [Val.hasOuterLoan] at hloan
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hloan $$ Hv with ⟨⟨%vs₀, %hc₀, Hsl₀⟩, Hno⟩
    iframe Hno
    iexists (.true :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hc₀.length_eq, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    ipureintro
    exact ⟨vs₀, pad, rfl, hc₀, hpad⟩
  | borrowMut ℓ v =>
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨Hptr, Hv⟩
    iframe Hv
    iexists [.ptr (addrof ℓ)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
    iframe Hptr
    ipureintro; rfl
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [valCells, valCellsNoAddr]
    iintro Hptr
    isplitl [Hptr]
    · iexists [.ptr (addrof ℓ)]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
      iframe Hptr
      ipureintro; rfl
    · itrivial
  | loanMut _ _ | loanShr _ _ => simp [Val.hasOuterLoan] at hloan
  | loc _ _ | ptr _ =>
    dsimp only [valCells]
    iintro Hfalse; iexfalso; iexact Hfalse

theorem valCells_join_concretizes {addrof : Loan → PL.Addr} {a : PL.Addr} {v : LLBC.Val} {vs : PL.PLVal}
    (hc : ValConcretizes addrof v vs) :
    (a ↦slice vs) ∗ valCellsNoAddr addrof v ⊢@{IProp GF} valCells addrof a v := by
  induction v generalizing a vs with
  | lit l =>
    subst hc
    dsimp only [valCells, valCellsNoAddr]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).to_eq]
    iintro ⟨Hc, _⟩; iexact Hc
  | bot τ =>
    dsimp only [valCells, valCellsNoAddr]
    iintro ⟨Hsl, _⟩
    iexists vs; iframe Hsl; ipureintro; exact hc
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases hc with ⟨vs₀, vs₁, rfl, hc₀, hc₁⟩
    dsimp only [valCells, valCellsNoAddr]
    rw [(PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).to_eq, hc₀.length_eq]
    iintro ⟨⟨Hsl₀, Hsl₁⟩, ⟨Hno₀, Hno₁⟩⟩
    isplitl [Hsl₀ Hno₀]
    · iapply ih₀ hc₀; iframe Hsl₀ Hno₀
    · iapply ih₁ hc₁; iframe Hsl₁ Hno₁
  | left v τ₁ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    dsimp only [valCells, valCellsNoAddr]
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hc₀.length_eq, PL.Addr.shift_shift]
    iintro ⟨⟨Htag, Hsl₀, Hpad⟩, Hno⟩
    iframe Htag
    isplitl [Hsl₀ Hno]
    · iapply ih hc₀; iframe Hsl₀ Hno
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | right v τ₀ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    dsimp only [valCells, valCellsNoAddr]
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hc₀.length_eq, PL.Addr.shift_shift]
    iintro ⟨⟨Htag, Hsl₀, Hpad⟩, Hno⟩
    iframe Htag
    isplitl [Hsl₀ Hno]
    · iapply ih hc₀; iframe Hsl₀ Hno
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | borrowMut ℓ v =>
    subst hc
    dsimp only [valCells, valCellsNoAddr]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
  | borrowShr ℓ | borrowRes ℓ =>
    subst hc
    dsimp only [valCells, valCellsNoAddr]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
    iintro ⟨Hptr, _⟩; iexact Hptr
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ => exact False.elim hc

theorem valCells_iff_concretizes {addrof : Loan → PL.Addr} {a : PL.Addr} {v : LLBC.Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    valCells addrof a v ⊣⊢@{IProp GF}
      (∃ vs, ⌜ValConcretizes addrof v vs⌝ ∗ (a ↦slice vs)) ∗ valCellsNoAddr addrof v := by
  refine ⟨valCells_split_concretizes hloan, ?_⟩
  iintro ⟨⟨%vs, %hc, Hsl⟩, Hno⟩
  iapply valCells_join_concretizes hc
  iframe Hsl Hno

theorem valCellsNoAddr_of_copyVal {addrof : Loan → PL.Addr} {v v' : LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hcopy : CopyVal v v') :
    ⊢@{IProp GF} valCellsNoAddr addrof v' := by
  induction hcopy with
  | scalar _ | sharedBorrow _ => dsimp [valCellsNoAddr]; itrivial
  | ptr _ => simp [Val.isLLBC] at hv
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih =>
    simp only [Val.isLLBC] at hv
    exact ih hv
  | loc _ _ => simp [Val.isLLBC] at hv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isLLBC, Bool.and_eq_true] at hv
    dsimp [valCellsNoAddr]
    exact BI.emp_sep.2.trans (BI.sep_mono (ih₀ hv.1) (ih₁ hv.2))

/-- Whether `v` contains no `.loanShr` wrapper anywhere. -/
def _root_.LeanDev.LLBC.Val.hasNoLoanShr : LLBC.Val → Bool
  | .loanShr _ _ => Bool.false
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.hasNoLoanShr
  | .pair v₀ v₁ => v₀.hasNoLoanShr && v₁.hasNoLoanShr

/-- Recursively strip all `.loanShr` wrappers from `v : LLBC.Val`. -/
def _root_.LeanDev.LLBC.Val.stripShrLoans : LLBC.Val → LLBC.Val
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .pair v₀ v₁ => .pair v₀.stripShrLoans v₁.stripShrLoans
  | .left v τ₁ => .left v.stripShrLoans τ₁
  | .right v τ₀ => .right v.stripShrLoans τ₀
  | .loanMut ℓ τ => .loanMut ℓ τ
  | .loanShr _ v => v.stripShrLoans
  | .borrowMut ℓ v => .borrowMut ℓ v.stripShrLoans
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .loc ℓ v => .loc ℓ v.stripShrLoans
  | .ptr ℓ => .ptr ℓ

@[simp]
theorem _root_.LeanDev.LLBC.Val.sizeof_stripShrLoans (v : LLBC.Val) :
    v.stripShrLoans.sizeof = v.sizeof := by
  induction v <;> simp_all [Val.stripShrLoans, Val.sizeof]

@[simp]
theorem _root_.LeanDev.LLBC.Val.hasNoLoanShr_stripShrLoans (v : LLBC.Val) :
    v.stripShrLoans.hasNoLoanShr = Bool.true := by
  induction v <;> simp_all [Val.stripShrLoans, Val.hasNoLoanShr]

theorem _root_.LeanDev.LLBC.Val.stripShrLoans_eq_self {v : LLBC.Val}
    (h : v.hasNoLoanShr = Bool.true) : v.stripShrLoans = v := by
  induction v <;> simp_all [Val.stripShrLoans, Val.hasNoLoanShr]

theorem valCells_copy_acc {addrof : Loan → PL.Addr} {a : PL.Addr} {v v' : LLBC.Val}
    (hcopy : CopyVal v v')
    (hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    valCells addrof a v ⊢@{IProp GF}
      ∃ vs, ⌜ValConcretizes addrof v' vs ∧ vs.length = v.sizeof⌝ ∗
        (a ↦slice vs) ∗ ((a ↦slice vs) -∗ valCells addrof a v) := by
  induction hcopy generalizing a with
  | scalar l =>
    dsimp only [valCells]
    iintro Hc
    iexists [.lit (PL.compileLit l)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).to_eq]
    iframe Hc
    isplit
    · ipureintro; exact ⟨rfl, rfl⟩
    · iintro Hc; iexact Hc
  | sharedBorrow ℓ =>
    dsimp only [valCells]
    iintro Hptr
    iexists [.ptr (addrof ℓ)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr (addrof ℓ))).to_eq]
    iframe Hptr
    isplit
    · ipureintro; exact ⟨rfl, rfl⟩
    · iintro Hptr; iexact Hptr
  | ptr ℓ =>
    dsimp only [valCells]
    iintro Hfalse; iexfalso; iexact Hfalse
  | sharedLoan _ _ =>
    simp [Val.hasNoLoanShr] at hnoShr
  | loc _ _ =>
    dsimp only [valCells]
    iintro Hfalse; iexfalso; iexact Hfalse
  | @sumLeft v₀ v₀' τ₁ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [valCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, ⟨%hc₀, %hlen₀⟩, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.false :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit
    · ipureintro
      refine ⟨⟨vs₀, pad, rfl, hc₀, by rw [hsz₀, hpad]⟩, ?_⟩
      simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
      omega
    · iintro ⟨Htag, Hsl₀, Hpad⟩
      iframe Htag
      isplitl [Hclose Hsl₀]
      · iapply Hclose $$ Hsl₀
      · iexists pad; iframe Hpad; ipureintro; exact hpad
  | @sumRight v₀ v₀' τ₀ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [valCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, ⟨%hc₀, %hlen₀⟩, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.true :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit
    · ipureintro
      refine ⟨⟨vs₀, pad, rfl, hc₀, by rw [hsz₀, hpad]⟩, ?_⟩
      simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
      omega
    · iintro ⟨Htag, Hsl₀, Hpad⟩
      iframe Htag
      isplitl [Hclose Hsl₀]
      · iapply Hclose $$ Hsl₀
      · iexists pad; iframe Hpad; ipureintro; exact hpad
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoanShr, Bool.and_eq_true] at hnoShr
    dsimp only [valCells, Val.sizeof]
    iintro ⟨Hv₀, Hv₁⟩
    icases ih₀ hnoShr.1 $$ Hv₀ with ⟨%vs₀, ⟨%hc₀, %hlen₀⟩, Hsl₀, Hclose₀⟩
    icases ih₁ hnoShr.2 $$ Hv₁ with ⟨%vs₁, ⟨%hc₁, %hlen₁⟩, Hsl₁, Hclose₁⟩
    iexists (vs₀ ++ vs₁)
    rw [(PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).to_eq, hlen₀]
    iframe Hsl₀ Hsl₁
    isplit
    · ipureintro
      exact ⟨⟨vs₀, vs₁, rfl, hc₀, hc₁⟩, by simp [hlen₀, hlen₁]⟩
    · iintro ⟨Hsl₀, Hsl₁⟩
      isplitl [Hclose₀ Hsl₀]
      · iapply Hclose₀ $$ Hsl₀
      · iapply Hclose₁ $$ Hsl₁

theorem valCells_congr_addrof {addrof₁ addrof₂ : Loan → PL.Addr} {a : PL.Addr} {v : LLBC.Val}
    (h : ∀ ℓ, v.containsLoan ℓ = Bool.true → addrof₁ ℓ = addrof₂ ℓ) :
    valCells (GF := GF) addrof₁ a v = valCells addrof₂ a v := by
  induction v generalizing a with
  | lit _ | bot _ | loc _ _ | ptr _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at h
    dsimp only [valCells]
    rw [ih₀ (fun ℓ h₀ => h ℓ (Or.inl h₀)), ih₁ (fun ℓ h₁ => h ℓ (Or.inr h₁))]
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan] at h
    dsimp only [valCells]
    rw [ih h]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    have hℓ : addrof₁ ℓ = addrof₂ ℓ := h ℓ (by simp [Val.containsLoan])
    dsimp only [valCells]; rw [hℓ]
  | loanShr ℓ _ _ =>
    have hℓ : addrof₁ ℓ = addrof₂ ℓ := h ℓ (by simp [Val.containsLoan])
    dsimp only [valCells]; rw [hℓ]
  | borrowMut ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at h
    have hℓ : addrof₁ ℓ = addrof₂ ℓ := h ℓ (Or.inl (by simp))
    dsimp only [valCells]
    rw [hℓ, ih (fun ℓ' hv => h ℓ' (Or.inr hv))]

theorem valCellsNoAddr_congr_addrof {addrof₁ addrof₂ : Loan → PL.Addr} {v : LLBC.Val}
    (h : ∀ ℓ, v.containsLoan ℓ = Bool.true → addrof₁ ℓ = addrof₂ ℓ) :
    valCellsNoAddr (GF := GF) addrof₁ v = valCellsNoAddr addrof₂ v := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at h
    dsimp only [valCellsNoAddr]
    rw [ih₀ (fun ℓ h₀ => h ℓ (Or.inl h₀)), ih₁ (fun ℓ h₁ => h ℓ (Or.inr h₁))]
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan] at h
    exact ih h
  | borrowMut ℓ v _ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at h
    have hℓ : addrof₁ ℓ = addrof₂ ℓ := h ℓ (Or.inl (by simp))
    dsimp only [valCellsNoAddr]
    rw [hℓ, valCells_congr_addrof (fun ℓ' hv => h ℓ' (Or.inr hv))]

theorem valCellsOpt_congr_addrof {addrof₁ addrof₂ : Loan → PL.Addr} {a_opt : Option PL.Addr} {v : LLBC.Val}
    (h : ∀ ℓ, v.containsLoan ℓ = Bool.true → addrof₁ ℓ = addrof₂ ℓ) :
    valCellsOpt (GF := GF) addrof₁ a_opt v = valCellsOpt addrof₂ a_opt v := by
  cases a_opt with
  | some a => exact valCells_congr_addrof h
  | none => exact valCellsNoAddr_congr_addrof h

/-! ## Section 6: The Big Invariant (`ownStateCells`, `LLBCInvBody`, `llbcN`, `LLBCInv`) -/

instance instTimelessOwnBlocks :
    (bvs : List (PL.BlockId × PL.PLVal)) → BI.Timeless (PROP := IProp GF) (PL.Iris.ownBlocks bvs)
  | [] => by unfold PL.Iris.ownBlocks; infer_instance
  | (bi, vs) :: rest => by
    simp only [PL.Iris.ownBlocks_cons]
    haveI := instTimelessOwnBlocks rest
    infer_instance

/-- Block-size ownership for `loc : RtLoc` (`bi ↦sz sz` for `.block bi`, `True` for `.anon u`). -/
def locSizeTok (loc : RtLoc) (sz : Nat) : IProp GF :=
  match loc with
  | .block bi => iprop(bi ↦sz sz)
  | .anon _ => iprop(True)

instance instTimelessLocSizeTok (loc : RtLoc) (sz : Nat) :
    BI.Timeless (PROP := IProp GF) (locSizeTok loc sz) := by
  cases loc <;> unfold locSizeTok <;> infer_instance

/-- Per-location spatial resource owned inside `LLBCInvBody`:
    `locSizeTok loc v.sizeof` and `valCellsOpt addrof loc.toAddr? v`. -/
def locCells (addrof : Loan → PL.Addr) (loc : RtLoc) (v : LLBC.Val) : IProp GF :=
  iprop(locSizeTok loc v.sizeof ∗ valCellsOpt addrof loc.toAddr? v)

instance instTimelessLocCells (addrof : Loan → PL.Addr) (loc : RtLoc) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (locCells addrof loc v) := by
  unfold locCells; infer_instance

theorem locCells_congr_addrof {addrof₁ addrof₂ : Loan → PL.Addr} {loc : RtLoc} {v : LLBC.Val}
    (h : ∀ ℓ, v.containsLoan ℓ = Bool.true → addrof₁ ℓ = addrof₂ ℓ) :
    locCells (GF := GF) addrof₁ loc v = locCells addrof₂ loc v := by
  dsimp only [locCells]
  rw [valCellsOpt_congr_addrof h]

/-- Separating conjunction of `locCells addrof loc v` over all `(loc, v) ∈ Ω`. -/
def ownStateCells (addrof : Loan → PL.Addr) (Ω : RtStateLLBC) : IProp GF :=
  [∗map] loc ↦ v ∈ Ω, locCells addrof loc v

instance instTimelessOwnStateCells (addrof : Loan → PL.Addr) (Ω : RtStateLLBC) :
    BI.Timeless (PROP := IProp GF) (ownStateCells addrof Ω) := by
  unfold ownStateCells; infer_instance

@[simp]
theorem ownStateCells_empty (addrof : Loan → PL.Addr) :
    (ownStateCells addrof RtStateLLBC.empty : IProp GF) ⊣⊢ emp := by
  unfold ownStateCells RtStateLLBC.empty
  exact BigSepM.bigSepM_empty (PROP := IProp GF) (M := RtStateF)

theorem ownStateCells_insert {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hnone : Ω loc = none) :
    ownStateCells addrof (Ω.set loc v) ⊣⊢@{IProp GF}
      locCells addrof loc v ∗ ownStateCells addrof Ω :=
  BigSepM.bigSepM_insert (M := RtStateF) hnone

theorem ownStateCells_delete {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells addrof Ω ⊣⊢@{IProp GF}
      locCells addrof loc v ∗ ownStateCells addrof (Ω.erase loc) :=
  BigSepM.bigSepM_delete (M := RtStateF) hsome

theorem ownStateCells_lookup_acc {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells addrof Ω ⊢@{IProp GF}
      locCells addrof loc v ∗ (locCells addrof loc v -∗ ownStateCells addrof Ω) :=
  (BigSepM.bigSepM_lookup_acc (M := RtStateF) hsome).1

theorem ownStateCells_insert_acc {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells addrof Ω ⊢@{IProp GF}
      locCells addrof loc v ∗ (∀ v', locCells addrof loc v' -∗ ownStateCells addrof (Ω.set loc v')) :=
  BigSepM.bigSepM_insert_acc (M := RtStateF) hsome

theorem ownStateCells_insert_acc₂ {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc₁ loc₂ : RtLoc} {v₁ v₂ : LLBC.Val}
    (hne : loc₁ ≠ loc₂) (h₁ : Ω loc₁ = some v₁) (h₂ : Ω loc₂ = some v₂) :
    ownStateCells addrof Ω ⊢@{IProp GF}
      locCells addrof loc₁ v₁ ∗ locCells addrof loc₂ v₂ ∗
      (∀ v₁' v₂', locCells addrof loc₁ v₁' -∗ locCells addrof loc₂ v₂' -∗
        ownStateCells addrof ((Ω.set loc₁ v₁').set loc₂ v₂')) := by
  iintro HΩ
  icases (ownStateCells_delete h₂).mp $$ HΩ with ⟨H₂, Hdel₂⟩
  have h₁_del : (Ω.erase loc₂) loc₁ = some v₁ := by
    rw [RtStateLLBC.erase_ne Ω hne, h₁]
  icases ownStateCells_insert_acc h₁_del $$ Hdel₂ with ⟨H₁, Hclose₁⟩
  iframe H₁ H₂
  iintro %v₁' %v₂' H₁' H₂'
  have hmap_eq : (Ω.erase loc₂).set loc₁ v₁' = (Ω.set loc₁ v₁').erase loc₂ := by
    ext loc
    simp only [RtStateLLBC.set_apply, RtStateLLBC.erase_apply]
    by_cases hA : loc = loc₁ <;> by_cases hB : loc = loc₂ <;> simp_all
  have h_ins_del :
      locCells addrof loc₂ v₂' ∗ ownStateCells addrof ((Ω.erase loc₂).set loc₁ v₁') ⊢@{IProp GF}
        ownStateCells addrof ((Ω.set loc₁ v₁').set loc₂ v₂') := by
    rw [hmap_eq]
    exact (BigSepM.bigSepM_insert_delete (M := RtStateF)
      (Φ := locCells (GF := GF) addrof) (m := Ω.set loc₁ v₁') (i := loc₂) (x := v₂')).mpr
  iapply h_ins_del
  iframe H₂'
  iapply Hclose₁ $$ %v₁' H₁'

theorem ownStateCells_congr_addrof {addrof₁ addrof₂ : Loan → PL.Addr} {Ω : RtStateLLBC}
    (h : ∀ loc v ℓ, Ω loc = some v → v.containsLoan ℓ = Bool.true → addrof₁ ℓ = addrof₂ ℓ) :
    ownStateCells (GF := GF) addrof₁ Ω ⊢ ownStateCells addrof₂ Ω := by
  unfold ownStateCells
  iintro H
  iapply BigSepM.bigSepM_impl $$ H
  iintro !> %loc %v %hlook Hloc
  have heq : locCells (GF := GF) addrof₁ loc v = locCells addrof₂ loc v :=
    locCells_congr_addrof (fun ℓ hℓ => h loc v ℓ hlook hℓ)
  rw [heq]; iexact Hloc

/-- Pure invariant component of `LLBCInvBody`:
    - every bound value in `Ω` is a pure `LLBC` value (`v.isLLBC = Bool.true`),
    - every loan `ℓ` recorded in `m_addr` at `a` satisfies `addrof ℓ = a`. -/
structure LLBCInvWF
    (Ω : RtStateLLBC)
    (m_addr : LoanMapF PL.Addr)
    (addrof : LLBC.Loan → PL.Addr) : Prop where
  loc_isLLBC (loc : RtLoc) (v : LLBC.Val) :
    Ω loc = some v → v.isLLBC = Bool.true
  addr_sound (ℓ : LLBC.Loan) (a : PL.Addr) :
    Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a

namespace LLBCInvWF

theorem empty (addrof : LLBC.Loan → PL.Addr := fun _ => ⟨0, 0⟩) :
    LLBCInvWF RtStateLLBC.empty (∅ : LoanMapF PL.Addr) addrof where
  loc_isLLBC _ _ h := by simp at h
  addr_sound ℓ a h := by
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := LoanMapF)] at h; cases h

end LLBCInvWF

/-- Authoritative loan-address map paired with persistent `ℓ ↦addr a` tokens for all entries. -/
def ownAddrMap (m_addr : LoanMapF PL.Addr) : IProp GF :=
  iprop(((LLBCGS.addrName GF) ↪●MAP m_addr) ∗ ([∗map] ℓ ↦ a ∈ m_addr, (ℓ ↦addr a)))

instance instTimelessOwnAddrMap (m_addr : LoanMapF PL.Addr) :
    BI.Timeless (PROP := IProp GF) (ownAddrMap m_addr) := by
  unfold ownAddrMap; infer_instance

/-- Pin loan `ℓ` in `ownAddrMap m_addr` to `addrof ℓ`, producing the persistent token `ℓ ↦addr (addrof ℓ)`. -/
theorem ownAddrMap_pin {m_addr : LoanMapF PL.Addr} {addrof : LLBC.Loan → PL.Addr}
    (haddr : ∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ' = some a' → addrof ℓ' = a')
    (ℓ : LLBC.Loan) :
    ⊢@{IProp GF} ownAddrMap m_addr ==∗
      ∃ m_addr',
        ⌜(∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr' ℓ' = some a' → addrof ℓ' = a') ∧
          Iris.Std.PartialMap.get? (M := LoanMapF) m_addr' ℓ = some (addrof ℓ)⌝ ∗
        ownAddrMap m_addr' ∗
        (ℓ ↦addr addrof ℓ) := by
  unfold ownAddrMap
  iintro ⟨Hauth, #Htoks⟩
  cases hget : Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ with
  | some a =>
    have ha : addrof ℓ = a := haddr ℓ a hget
    subst ha
    imodintro
    iexists m_addr
    iframe Hauth Htoks
    isplit
    · ipureintro; exact ⟨haddr, hget⟩
    · iapply (BigSepM.bigSepM_lookup (M := LoanMapF) hget) $$ Htoks
  | none =>
    imod ghost_map_insert_persist ℓ (addrof ℓ) hget $$ Hauth with ⟨Hauth', #Htok⟩
    imodintro
    iexists (Iris.Std.PartialMap.insert (M := LoanMapF) m_addr ℓ (addrof ℓ))
    unfold loanAddrTok
    iframe Hauth' Htok
    isplit
    · ipureintro
      refine ⟨fun ℓ' a' hget' => ?_,
        Iris.Std.LawfulPartialMap.get?_insert_eq (M := LoanMapF) rfl⟩
      by_cases h : ℓ = ℓ'
      · subst h
        rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := LoanMapF) rfl] at hget'
        exact Option.some.inj hget'
      · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LoanMapF) h] at hget'
        exact haddr ℓ' a' hget'
    · iapply (BigSepM.bigSepM_insert (M := LoanMapF) hget).mpr
      iframe Htok Htoks

/-- Body of the `LLBC` global invariant:
    owns the authoritative location map `Ω`, the authoritative loan-address map `ownAddrMap m_addr`,
    and the separating-conjunction physical cell ownership `ownStateCells addrof Ω`. -/
def LLBCInvBody : IProp GF := iprop%
  ∃ (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) (addrof : LLBC.Loan → PL.Addr),
    ⌜LLBCInvWF Ω m_addr addrof⌝ ∗
    ((LLBCGS.locName GF) ↪●MAP Ω) ∗
    ownAddrMap m_addr ∗
    ownStateCells addrof Ω

instance instTimelessLLBCInvBody : BI.Timeless (PROP := IProp GF) LLBCInvBody := by
  unfold LLBCInvBody; infer_instance

/-- Namespace for the `LLBC` global invariant. -/
def llbcN : Namespace := nroot .@ "llbc"

/-- Persistent Iris invariant `inv llbcN LLBCInvBody` for `LLBC.Iris`. -/
def LLBCInv : IProp GF :=
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  inv llbcN LLBCInvBody

instance instPersistentLLBCInv : BI.Persistent (PROP := IProp GF) LLBCInv := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv; infer_instance

/-! ### Read-Only Lookup Lemmas Against `LLBCInvBody` (for any `dq : DFrac`) -/

/-- Look up `loc ↦llbc{dq} v` against `((LLBCGS.locName GF) ↪●MAP Ω)`. -/
theorem pointsToLoc_lookup {Ω : RtStateLLBC} {loc : RtLoc} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} ((LLBCGS.locName GF) ↪●MAP Ω) -∗ (loc ↦llbc{dq} v) -∗ ⌜Ω loc = some v⌝ := by
  unfold pointsToLoc RtStateLLBC.get?
  iapply ghost_map_lookup

/-- Look up `loc ↦llbc{dq} v` in `LLBCInvBody` (for any fraction `dq : DFrac`). -/
theorem llbcInv_loc_lookup {loc : RtLoc} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc ↦llbc{dq} v) -∗
      ⌜∃ (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) (addrof : LLBC.Loan → PL.Addr),
        LLBCInvWF Ω m_addr addrof ∧ Ω loc = some v ∧ v.isLLBC = Bool.true⌝ := by
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, _, _⟩ Hpt
  icases pointsToLoc_lookup $$ Hloc Hpt with %hget
  ipureintro
  exact ⟨Ω, m_addr, addrof, hwf, hget, hwf.loc_isLLBC loc v hget⟩

/-- Look up `bi ↦var{dq} v` in `LLBCInvBody` (for any fraction `dq : DFrac`). -/
theorem llbcInv_var_lookup {bi : PL.BlockId} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBCInvBody -∗ (bi ↦var{dq} v) -∗
      ⌜∃ (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) (addrof : LLBC.Loan → PL.Addr),
        LLBCInvWF Ω m_addr addrof ∧ Ω (.block bi) = some v ∧ v.isLLBC = Bool.true⌝ :=
  llbcInv_loc_lookup

/-- Look up `u ↦anon{dq} v` in `LLBCInvBody` (for any fraction `dq : DFrac`). -/
theorem llbcInv_anon_lookup {u : LLBC.Unnamed} {dq : DFrac} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBCInvBody -∗ (u ↦anon{dq} v) -∗
      ⌜∃ (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) (addrof : LLBC.Loan → PL.Addr),
        LLBCInvWF Ω m_addr addrof ∧ Ω (.anon u) = some v ∧ v.isLLBC = Bool.true⌝ :=
  llbcInv_loc_lookup

/-! ### Detached Fractional Shared Value Cells (`shrValCells`) and `shrLoanTok` (`ℓ ↦shr{q} v`) -/

/-- Equal-length slices at the same address agree on their cell contents. -/
theorem pointsToSlice_agree_of_length_eq {a : PL.Addr} {dq₁ dq₂ : DFrac} {vs₁ vs₂ : PL.PLVal}
    (hlen : vs₁.length = vs₂.length) :
    (a ↦slice{dq₁} vs₁) ∗ (a ↦slice{dq₂} vs₂) ⊢@{IProp GF} ⌜vs₁ = vs₂⌝ := by
  induction vs₁ generalizing a vs₂ with
  | nil =>
    cases vs₂ with
    | nil => iintro _; ipureintro; rfl
    | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    cases vs₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      simp only [PL.Iris.pointsToSlice_cons]
      iintro ⟨⟨Hc₁, Hcs₁⟩, ⟨Hc₂, Hcs₂⟩⟩
      icases PL.Iris.pointsToCell_agree $$ [Hc₁ Hc₂] with %hc
      · iframe Hc₁ Hc₂
      icases ih (Nat.succ.inj hlen) (a := a.shift 1) $$ [Hcs₁ Hcs₂] with %hcs
      · iframe Hcs₁ Hcs₂
      ipureintro; rw [hc, hcs]

instance instFractionalPointsToSlice (a : PL.Addr) (vs : PL.PLVal) :
    Fractional (PROP := IProp GF) (fun q => a ↦slice{.own q} vs) := by
  induction vs generalizing a with
  | nil =>
    simp only [PL.Iris.pointsToSlice_nil]
    infer_instance
  | cons c vs ih =>
    simp only [PL.Iris.pointsToSlice_cons]
    haveI := ih (a.shift 1)
    infer_instance

theorem fractional_sized_slice (a : PL.Addr) (k : Nat) :
    Fractional (PROP := IProp GF) (fun q => iprop(∃ vs : PL.PLVal, ⌜vs.length = k⌝ ∗ (a ↦slice{.own q} vs))) where
  fractional p q := by
    refine ⟨?_, ?_⟩
    · iintro ⟨%vs, %hlen, Hsl⟩
      icases (Fractional.fractional (Φ := fun q => a ↦slice{.own q} vs) p q).mp $$ Hsl with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists vs; iframe; ipureintro; exact hlen)
    · iintro ⟨⟨%vs₁, %hlen₁, H₁⟩, ⟨%vs₂, %hlen₂, H₂⟩⟩
      icases pointsToSlice_agree_of_length_eq (hlen₁.trans hlen₂.symm) $$ [H₁ H₂] with %heq
      · iframe H₁ H₂
      subst heq
      iexists vs₁
      isplit; · ipureintro; exact hlen₁
      iapply (Fractional.fractional (Φ := fun q => a ↦slice{.own q} vs₁) p q).mpr
      iframe H₁ H₂

/-- Fractional read-only physical cell ownership of an `LLBC.Val` at `a : PL.Addr`
    (independent of `addrof`, using persistent `ℓ ↦addr a'` tokens). -/
def shrValCells (q : Qp) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l         => iprop(a ↦cell{.own q} .lit (PL.compileLit l))
  | .bot τ         => iprop(∃ vs, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own q} vs))
  | .pair v₀ v₁    => iprop(shrValCells q a v₀ ∗ shrValCells q (a.shift v₀.sizeof) v₁)
  | .left v τ₁     =>
      iprop((a ↦cell{.own q} .false) ∗ shrValCells q (a.shift 1) v ∗
        (∃ pad, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice{.own q} pad)))
  | .right v τ₀    =>
      iprop((a ↦cell{.own q} .true) ∗ shrValCells q (a.shift 1) v ∗
        (∃ pad, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice{.own q} pad)))
  | .loanMut ℓ _   => iprop(ℓ ↦addr a)
  | .loanShr ℓ _   => iprop(ℓ ↦addr a)
  | .borrowMut ℓ v => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a') ∗ shrValCells q a' v)
  | .borrowShr ℓ   => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a'))
  | .borrowRes ℓ   => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a'))
  | .loc _ _ | .ptr _ => iprop(False)

/-- **Detached fractional shared loan token** `ℓ ↦shr{q} v`:
    owns fraction `q : Qp` of the physical cells of `v : LLBC.Val` at the permanent address of `ℓ`. -/
def shrLoanTok (ℓ : LLBC.Loan) (q : Qp) (v : LLBC.Val) : IProp GF :=
  iprop(∃ a, (ℓ ↦addr a) ∗ shrValCells q a v)

notation:50 ℓ:50 " ↦shr{" q "} " v:50 => shrLoanTok ℓ q v
notation:50 ℓ:50 " ↦shr " v:50 => shrLoanTok ℓ (1 : Qp) v

instance instTimelessShrValCells (q : Qp) :
    (v : LLBC.Val) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (shrValCells q a v)
  | .lit _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowShr _, _ | .borrowRes _, _
  | .loc _ _, _ | .ptr _, _ => by unfold shrValCells; infer_instance
  | .pair v₀ v₁, a => by
    dsimp only [shrValCells]
    haveI := instTimelessShrValCells q v₀ a
    haveI := instTimelessShrValCells q v₁ (a.shift v₀.sizeof)
    infer_instance
  | .left v _, a => by
    dsimp only [shrValCells]
    haveI := instTimelessShrValCells q v (a.shift 1)
    infer_instance
  | .right v _, a => by
    dsimp only [shrValCells]
    haveI := instTimelessShrValCells q v (a.shift 1)
    infer_instance
  | .borrowMut ℓ v, a => by
    dsimp only [shrValCells]
    haveI := fun a' => instTimelessShrValCells q v a'
    infer_instance

instance instTimelessShrLoanTok (ℓ : LLBC.Loan) (q : Qp) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (ℓ ↦shr{q} v) := by
  unfold shrLoanTok; infer_instance

theorem loanAddrTok_agree_wand {ℓ : LLBC.Loan} {a₁ a₂ : PL.Addr} :
    ⊢@{IProp GF} (ℓ ↦addr a₁) -∗ (ℓ ↦addr a₂) -∗ ⌜a₁ = a₂⌝ := by
  iintro H₁ H₂; iapply loanAddrTok_agree; iframe H₁ H₂

instance instFractionalShrValCells :
    (v : LLBC.Val) → (a : PL.Addr) → Fractional (PROP := IProp GF) (fun q => shrValCells q a v)
  | .lit l, a =>
    inferInstanceAs (Fractional (fun q => a ↦cell{.own q} .lit (PL.compileLit l)))
  | .bot τ, a =>
    fractional_sized_slice a τ.sizeof
  | .pair v₀ v₁, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells v₀ a
    haveI := instFractionalShrValCells v₁ (a.shift v₀.sizeof)
    infer_instance
  | .left v τ₁, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells v (a.shift 1)
    haveI := fractional_sized_slice (GF := GF) (a.shift (1 + v.sizeof)) (τ₁.sizeof - v.sizeof)
    infer_instance
  | .right v τ₀, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells v (a.shift 1)
    haveI := fractional_sized_slice (GF := GF) (a.shift (1 + v.sizeof)) (τ₀.sizeof - v.sizeof)
    infer_instance
  | .loanMut ℓ _, a | .loanShr ℓ _, a => by
    dsimp only [shrValCells]; infer_instance
  | .loc _ _, _ | .ptr _, _ =>
    ⟨fun _ _ => ⟨by dsimp [shrValCells]; iintro H; iexfalso; iexact H,
                 by dsimp [shrValCells]; iintro ⟨H, _⟩; iexact H⟩⟩
  | .borrowShr ℓ, a | .borrowRes ℓ, a =>
    ⟨fun p q => ⟨by
      dsimp only [shrValCells]
      iintro ⟨%a', #Htok, Hc⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a') p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists a'; iframe Htok; iframe),
     by
      dsimp only [shrValCells]
      iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
      icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
      subst heq
      iexists a₁; iframe Htok₁
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a₁) p q).mpr
      iframe H₁ H₂⟩⟩
  | .borrowMut ℓ v, a =>
    haveI := fun a' => instFractionalShrValCells v a'
    ⟨fun p q => ⟨by
      dsimp only [shrValCells]
      iintro ⟨%a', #Htok, Hc, Hv⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a') p q).mp $$ Hc
        with ⟨Hc₁, Hc₂⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells q a' v) p q).mp $$ Hv
        with ⟨Hv₁, Hv₂⟩
      isplitl [Hc₁ Hv₁] <;> (iexists a'; iframe Htok; iframe),
     by
      dsimp only [shrValCells]
      iintro ⟨⟨%a₁, #Htok₁, Hc₁, Hv₁⟩, ⟨%a₂, #Htok₂, Hc₂, Hv₂⟩⟩
      icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
      subst heq
      iexists a₁; iframe Htok₁
      isplitl [Hc₁ Hc₂]
      · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a₁) p q).mpr
        iframe Hc₁ Hc₂
      · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells q a₁ v) p q).mpr
        iframe Hv₁ Hv₂⟩⟩

instance instAsFractionalShrValCells (a : PL.Addr) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (shrValCells q a v) ioΦ (fun q => shrValCells q a v) ioq q :=
  fractional_as_fractional (Φ := fun q => shrValCells q a v) q

instance (priority := high) instFrameShrValCells (p : Bool) (a : PL.Addr) (v : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (shrValCells q₁ a v) (shrValCells q₂ a v) (shrValCells r a v) :=
  frame_fractional (fun q => shrValCells q a v) q₁ q₂ r

instance instFractionalShrLoanTok (ℓ : LLBC.Loan) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => ℓ ↦shr{q} v) where
  fractional p q := ⟨by
    unfold shrLoanTok
    iintro ⟨%a, #Htok, Hv⟩
    icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells q a v) p q).mp $$ Hv
      with ⟨H₁, H₂⟩
    isplitl [H₁] <;> (iexists a; iframe Htok; iframe),
   by
    unfold shrLoanTok
    iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq
    iexists a₁; iframe Htok₁
    iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells q a₁ v) p q).mpr
    iframe H₁ H₂⟩

instance instAsFractionalShrLoanTok (ℓ : LLBC.Loan) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (ℓ ↦shr{q} v) ioΦ (fun q => ℓ ↦shr{q} v) ioq q :=
  fractional_as_fractional (Φ := fun q => ℓ ↦shr{q} v) q

instance (priority := high) instFrameShrLoanTok (p : Bool) (ℓ : LLBC.Loan) (v : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (ℓ ↦shr{q₁} v) (ℓ ↦shr{q₂} v) (ℓ ↦shr{r} v) :=
  frame_fractional (fun q => ℓ ↦shr{q} v) q₁ q₂ r

theorem shrLoanTok_split {ℓ : LLBC.Loan} {q₁ q₂ : Qp} {v : LLBC.Val} :
    (ℓ ↦shr{q₁ + q₂} v) ⊣⊢@{IProp GF} (ℓ ↦shr{q₁} v) ∗ (ℓ ↦shr{q₂} v) :=
  Fractional.fractional (Φ := fun q => ℓ ↦shr{q} v) q₁ q₂

theorem shrLoanTok_half {ℓ : LLBC.Loan} {q : Qp} {v : LLBC.Val} :
    (ℓ ↦shr{q} v) ⊣⊢@{IProp GF} (ℓ ↦shr{q.half} v) ∗ (ℓ ↦shr{q.half} v) := by
  have h := shrLoanTok_split (GF := GF) (ℓ := ℓ) (q₁ := q.half) (q₂ := q.half) (v := v)
  rwa [Qp.half_add_half q] at h

theorem shrLoanTok_addr_equiv {ℓ : LLBC.Loan} {q : Qp} {a : PL.Addr} {v : LLBC.Val} :
    (ℓ ↦addr a) ∗ (ℓ ↦shr{q} v) ⊣⊢@{IProp GF} (ℓ ↦addr a) ∗ shrValCells q a v := by
  unfold shrLoanTok
  refine ⟨?_, ?_⟩
  · iintro ⟨#Htok, %a', #Htok', Hv⟩
    icases loanAddrTok_agree_wand $$ Htok Htok' with %heq
    subst heq
    iframe Htok Hv
  · iintro ⟨#Htok, Hv⟩
    isplit; · iexact Htok
    iexists a; iframe Htok Hv

/-! ### Hole Focusing on `shrValCells` (`HasShrHoleAddr` and `shrValCells_lookup_acc`) -/

/-- Persistent, `addrof`-free witness that `vh : ValHole` inside `v_root` at `a_root`
    resolves to physical address `a`. -/
def HasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) : ValHole → PL.Addr → IProp GF
  | .here, a => iprop(⌜a = a_root⌝)
  | .step vh .fst, a => HasShrHoleAddr a_root v_root vh a
  | .step vh .snd, a =>
    match v_root.lookup vh with
    | some (.pair v₀ _) => iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift v₀.sizeof⌝)
    | _ => iprop(False)
  | .step vh .left, a =>
    iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .right, a =>
    iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .borrowMut, a =>
    match v_root.lookup vh with
    | some (.borrowMut ℓ _) => iprop(ℓ ↦addr a)
    | _ => iprop(False)
  | .step vh .loanShr, a => HasShrHoleAddr a_root v_root vh a
  | .step vh .loc, a => HasShrHoleAddr a_root v_root vh a

instance instTimelessHasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (HasShrHoleAddr a_root v_root vh a)
  | .here, _ => by unfold HasShrHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instTimelessHasShrHoleAddr a_root v_root vh a
  | .step vh .snd, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instTimelessHasShrHoleAddr a_root v_root vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instTimelessHasShrHoleAddr a_root v_root vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasShrHoleAddr]; split <;> infer_instance

instance instPersistentHasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Persistent (PROP := IProp GF) (HasShrHoleAddr a_root v_root vh a)
  | .here, _ => by unfold HasShrHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instPersistentHasShrHoleAddr a_root v_root vh a
  | .step vh .snd, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instPersistentHasShrHoleAddr a_root v_root vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instPersistentHasShrHoleAddr a_root v_root vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasShrHoleAddr]; split <;> infer_instance

theorem hasShrHoleAddr_agree {a_root : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} {a₁ a₂ : PL.Addr} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a₁ -∗ HasShrHoleAddr a_root v_root vh a₂ -∗ ⌜a₁ = a₂⌝ := by
  induction vh generalizing a₁ a₂ with
  | here =>
    dsimp only [HasShrHoleAddr]
    iintro %h₁ %h₂; ipureintro; exact h₁.trans h₂.symm
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
          icases ih $$ Hb₁ Hb₂ with %hb
          ipureintro; rw [ha₁, ha₂, hb]
        | _ => iintro H _; iexfalso; iexact H
    | left | right =>
      dsimp only [HasShrHoleAddr]
      iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
      icases ih $$ Hb₁ Hb₂ with %hb
      ipureintro; rw [ha₁, ha₂, hb]
    | borrowMut =>
      dsimp only [HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | borrowMut ℓ v => exact loanAddrTok_agree_wand
        | _ => iintro H _; iexfalso; iexact H

theorem hasShrHoleAddr_valHoleAddr? {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {a_root : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} ((LLBCGS.addrName GF) ↪●MAP m_addr) -∗
      HasShrHoleAddr a_root v_root vh a -∗
      ⌜valHoleAddr? addrof v_root (some a_root) vh = some a⌝ := by
  induction vh generalizing a with
  | here =>
    dsimp only [HasShrHoleAddr, valHoleAddr?]
    iintro _ %ha; ipureintro; rw [ha]
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc =>
      dsimp only [HasShrHoleAddr, valHoleAddr?]; exact ih
    | snd =>
      dsimp only [HasShrHoleAddr, valHoleAddr?]
      cases v_root.lookup vh with
      | none => iintro _ H; iexfalso; iexact H
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          iintro Hauth ⟨%a₀, H₀, %ha⟩
          icases ih $$ Hauth H₀ with %h₀
          ipureintro; simp [h₀, ha]
        | _ => iintro _ H; iexfalso; iexact H
    | left | right =>
      dsimp only [HasShrHoleAddr, valHoleAddr?]
      iintro Hauth ⟨%a₀, H₀, %ha⟩
      icases ih $$ Hauth H₀ with %h₀
      ipureintro; simp [h₀, ha]
    | borrowMut =>
      dsimp only [HasShrHoleAddr, valHoleAddr?]
      cases v_root.lookup vh with
      | none => iintro _ H; iexfalso; iexact H
      | some u =>
        cases u with
        | borrowMut ℓ v =>
          iintro Hauth Htok
          icases loanAddrTok_lookup $$ Hauth Htok with %hget
          ipureintro; simp [haddr ℓ a hget]
        | _ => iintro _ H; iexfalso; iexact H

theorem HasShrHoleAddr.here {a_root : PL.Addr} {v_root : LLBC.Val} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root .here a_root := by
  dsimp only [HasShrHoleAddr]; ipureintro; rfl

theorem HasShrHoleAddr.step_fst {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗ HasShrHoleAddr a_root v_root (.step vh .fst) a := by
  dsimp only [HasShrHoleAddr]; iintro $

theorem HasShrHoleAddr.step_snd {a_root a : PL.Addr} {v_root v₀ v₁ : LLBC.Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.pair v₀ v₁)) :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .snd) (a.shift v₀.sizeof) := by
  dsimp only [HasShrHoleAddr]; rw [hlook]
  iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_left {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .left) (a.shift 1) := by
  dsimp only [HasShrHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_right {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .right) (a.shift 1) := by
  dsimp only [HasShrHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_borrowMut {a_root a : PL.Addr} {v_root v : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v)) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasShrHoleAddr a_root v_root (.step vh .borrowMut) a := by
  dsimp only [HasShrHoleAddr]; rw [hlook]; iintro $

theorem HasShrHoleAddr.step_loanShr {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗ HasShrHoleAddr a_root v_root (.step vh .loanShr) a := by
  dsimp only [HasShrHoleAddr]; iintro $

/-- **Hole focusing on `shrValCells` (`shrValCells_lookup_acc`)**:
    from `shrValCells q a_root v_root` and `v_root.lookup vh = some u` (for `vh.insideSharedValue = false`),
    extracts `∃ a, HasShrHoleAddr a_root v_root vh a ∗ shrValCells q a u` and a closing wand
    for any size-preserving update `v_root.update vh w = some v_root'`. -/
theorem shrValCells_lookup_acc {q : Qp} {a_root : PL.Addr} {v_root u : LLBC.Val} (vh : ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    shrValCells q a_root v_root ⊢@{IProp GF}
      ∃ a, HasShrHoleAddr a_root v_root vh a ∗
        shrValCells q a u ∗
        (∀ w v_root', ⌜w.sizeof = u.sizeof ∧ v_root.update vh w = some v_root'⌝ -∗
          shrValCells q a w -∗ shrValCells q a_root v_root') := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    iintro Hroot
    iexists a_root
    iframe Hroot
    isplit; · iapply HasShrHoleAddr.here
    iintro %w %v_root' ⟨%_, %hupd⟩ Hw
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    iexact Hw
  | step vh δ ih =>
    cases δ with
    | fst =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hu, Hv₁⟩, Hclose⟩
      iexists a₀
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_fst $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.pair w v₁) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Hw Hv₁
    | snd =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hv₀, Hu⟩, Hclose⟩
      iexists (a₀.shift v₀.sizeof)
      iframe Hu
      isplit; · iapply (HasShrHoleAddr.step_snd hmatch) $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.pair v₀ w) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; iframe Hv₀ Hw
    | left =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_left $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.left w τ₁) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Htag Hw Hpad
    | right =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_right $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.right w τ₀) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Htag Hw Hpad
    | borrowMut =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #_, ⟨%a', #Htok, Hptr, Hu⟩, Hclose⟩
      iexists a'
      iframe Hu
      isplit; · iapply (HasShrHoleAddr.step_borrowMut hmatch) $$ Htok
      iintro %w %v_root' ⟨%_, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [shrValCells]; iexists a'; iframe Htok Hptr Hw
    | loanShr =>
      simp [ValHole.insideSharedValue, ValStep.isShared] at hnotShr
    | loc =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%_, #_, Hfalse, _⟩
      iexfalso; iexact Hfalse

/-- Read-only hole focusing on `shrValCells`. -/
theorem shrValCells_lookup_self_acc {q : Qp} {a_root : PL.Addr} {v_root u : LLBC.Val} (vh : ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    shrValCells q a_root v_root ⊢@{IProp GF}
      ∃ a, HasShrHoleAddr a_root v_root vh a ∗
        shrValCells q a u ∗
        (shrValCells q a u -∗ shrValCells q a_root v_root) := by
  iintro Hroot
  icases shrValCells_lookup_acc vh hlook hnotShr $$ Hroot with ⟨%a, #Hha, Hu, Hclose⟩
  iexists a
  iframe Hha Hu
  iintro Hu
  iapply Hclose $$ %u %v_root [] Hu
  ipureintro; exact ⟨rfl, Val.update_self_of_lookup hlook⟩

/-- Read-only hole focusing on `shrValCells` at a known `HasShrHoleAddr a_root v_root vh a`. -/
theorem shrValCells_lookup_self_acc_at {q : Qp} {a_root a : PL.Addr} {v_root u : LLBC.Val}
    (vh : ValHole) (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      shrValCells q a_root v_root -∗
      shrValCells q a u ∗ (shrValCells q a u -∗ shrValCells q a_root v_root) := by
  iintro #Hha Hroot
  icases shrValCells_lookup_self_acc vh hlook hnotShr $$ Hroot with ⟨%a', #Hha', Hu, Hclose⟩
  icases hasShrHoleAddr_agree $$ Hha Hha' with %heq
  subst heq
  iframe Hu Hclose

private theorem valHole_depth_append (vh₁ vh₂ : ValHole) :
    (vh₁.append vh₂).depth = vh₁.depth + vh₂.depth := by
  induction vh₂ with
  | here => rfl
  | step _ _ ih => simp [ValHole.append, ValHole.depth, ih]; omega

private theorem valHole_depth_le_of_isPrefixOf {vh₁ vh₂ : ValHole} (hp : vh₁.IsPrefixOf vh₂) :
    vh₁.depth ≤ vh₂.depth := by
  obtain ⟨vh_rem, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [valHole_depth_append]; omega

theorem hasShrHoleAddr_of_update_depth_le {a_root : PL.Addr}
    {v v' u₁ w₁ : LLBC.Val} {vh₁ vh₂ : ValHole}
    (hle : vh₂.depth ≤ vh₁.depth)
    (hlook : v.lookup vh₁ = some u₁)
    (hupd : v.update vh₁ w₁ = some v')
    (hsz : w₁.sizeof = u₁.sizeof) (a : PL.Addr) :
    HasShrHoleAddr (GF := GF) a_root v' vh₂ a = HasShrHoleAddr a_root v vh₂ a := by
  induction vh₂ generalizing a with
  | here => rfl
  | step vh₀ δ ih =>
    simp only [ValHole.depth] at hle
    have hnot₀ : ¬ vh₁.IsPrefixOf vh₀ := fun hp => by
      have := valHole_depth_le_of_isPrefixOf hp; omega
    obtain ⟨hfst, hbor⟩ := lookup_fstSizeOpt_borrowMutLoanOpt_of_not_isPrefixOf hnot₀ hlook hupd hsz
    have ih₀ := ih (by omega)
    cases δ with
    | fst | loanShr | loc => exact ih₀ a
    | left | right => simp only [HasShrHoleAddr]; congr 1; funext a₀; rw [ih₀ a₀]
    | snd =>
      have h_snd : ∀ w : LLBC.Val,
          HasShrHoleAddr (GF := GF) a_root w (.step vh₀ .snd) a =
          match (w.lookup vh₀).bind Val.fstSizeOpt with
          | some sz => iprop(∃ a₀, HasShrHoleAddr a_root w vh₀ a₀ ∗ ⌜a = a₀.shift sz⌝)
          | none => iprop(False) := by
        intro w; dsimp only [HasShrHoleAddr]
        cases w.lookup vh₀ with | none => rfl | some u => cases u <;> rfl
      rw [h_snd v', h_snd v, hfst]
      cases (v.lookup vh₀).bind Val.fstSizeOpt with
      | none => rfl
      | some sz => dsimp only []; congr 1; funext a₀; rw [ih₀ a₀]
    | borrowMut =>
      have h_bor : ∀ w : LLBC.Val,
          HasShrHoleAddr (GF := GF) a_root w (.step vh₀ .borrowMut) a =
          match (w.lookup vh₀).bind Val.borrowMutLoanOpt with
          | some ℓ => iprop(ℓ ↦addr a)
          | none => iprop(False) := by
        intro w; dsimp only [HasShrHoleAddr]
        cases w.lookup vh₀ with | none => rfl | some u => cases u <;> rfl
      rw [h_bor v', h_bor v, hbor]

/-- Pure fractional inlining/outlining of a nested shared loan `.loanShr ℓ₀ w₀` inside `shrValCells`. -/
theorem shrValCells_inline_loanShr {q : Qp} {a_root : PL.Addr}
    {v_root v_inlined w₀ w : LLBC.Val} {vh : ValHole} {ℓ₀ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ₀ w₀))
    (hupd : v_root.update vh w = some v_inlined)
    (hsz : w.sizeof = w₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    shrValCells q a_root v_root ∗ (ℓ₀ ↦shr{q} w) ⊣⊢@{IProp GF}
      ∃ a_sub, (ℓ₀ ↦addr a_sub) ∗ HasShrHoleAddr a_root v_root vh a_sub ∗
        shrValCells q a_root v_inlined := by
  refine ⟨?_, ?_⟩
  · have hacc := shrValCells_lookup_acc (GF := GF) (q := q) (a_root := a_root) vh hlook hnotShr
    dsimp only [shrValCells] at hacc
    iintro ⟨Hroot, Hshr⟩
    icases hacc $$ Hroot with ⟨%a_sub, #Hha, #Htok, Hclose⟩
    icases (shrLoanTok_addr_equiv (a := a_sub)).mp $$ [Hshr] with ⟨_, Hw⟩
    · iframe Htok Hshr
    iexists a_sub
    iframe Htok Hha
    iapply Hclose $$ %w %v_inlined [] Hw
    ipureintro; exact ⟨by simpa [Val.sizeof] using hsz, hupd⟩
  · have hlook_in : v_inlined.lookup vh = some w := Val.lookup_of_update hupd
    have hupd_back : v_inlined.update vh (.loanShr ℓ₀ w₀) = some v_root := by
      rw [Val.update_idem hupd, Val.update_self_of_lookup hlook]
    have hha_eq := hasShrHoleAddr_of_update_depth_le (GF := GF) (a_root := a_root)
      (Nat.le_refl vh.depth) hlook hupd (by simpa [Val.sizeof] using hsz)
    iintro ⟨%a_sub, #Htok, #Hha, Hin⟩
    icases shrValCells_lookup_acc vh hlook_in hnotShr $$ Hin with ⟨%a_sub', #Hha', Hw, Hclose⟩
    ihave #Hha_in := (BIBase.BiEntails.of_eq (hha_eq a_sub).symm) $$ Hha
    icases hasShrHoleAddr_agree $$ Hha_in Hha' with %heq
    subst heq
    isplitr [Hw]
    · iapply Hclose $$ %(.loanShr ℓ₀ w₀) %v_root []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd_back⟩
      · dsimp only [shrValCells]; iexact Htok
    · unfold shrLoanTok; iexists a_sub; iframe Htok Hw

/-- Token-level fractional inlining/outlining of a nested `.loanShr ℓ₀ w₀` inside `ℓ ↦shr{q} v_root`. -/
theorem shrLoanTok_inline_loanShr {q : Qp}
    {v_root v_inlined w₀ w : LLBC.Val} {vh : ValHole} {ℓ ℓ₀ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ₀ w₀))
    (hupd : v_root.update vh w = some v_inlined)
    (hsz : w.sizeof = w₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦shr{q} v_root) ∗ (ℓ₀ ↦shr{q} w) ⊣⊢@{IProp GF}
      ∃ a_root a_sub, (ℓ ↦addr a_root) ∗ (ℓ₀ ↦addr a_sub) ∗
        HasShrHoleAddr a_root v_root vh a_sub ∗ (ℓ ↦shr{q} v_inlined) := by
  refine ⟨?_, ?_⟩
  · rw [show (ℓ ↦shr{q} v_root) = iprop(∃ a_root, (ℓ ↦addr a_root) ∗ shrValCells q a_root v_root) from rfl]
    iintro ⟨⟨%a_root, #Hroot, Hv⟩, Hshr₀⟩
    icases (shrValCells_inline_loanShr hlook hupd hsz hnotShr).mp $$ [Hv Hshr₀]
      with ⟨%a_sub, #Hsub, #Hha, Hin⟩
    · iframe Hv Hshr₀
    iexists a_root, a_sub; iframe Hroot Hsub Hha
    unfold shrLoanTok; iexists a_root; iframe Hroot Hin
  · iintro ⟨%a_root, %a_sub, #Hroot, #Hsub, #Hha, Hshr_in⟩
    icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr_in] with ⟨_, Hin⟩
    · iframe Hroot Hshr_in
    icases (shrValCells_inline_loanShr hlook hupd hsz hnotShr).mpr $$ [Hin] with ⟨Hv, Hshr₀⟩
    · iexists a_sub; iframe Hsub Hha Hin
    iframe Hshr₀
    unfold shrLoanTok; iexists a_root; iframe Hroot Hv

/-! ### Bridge Between `valCells addrof a v` and `shrValCells 1 a v` -/

theorem ownAddrMap_lookup {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {ℓ : Loan} {a : PL.Addr} :
    ⊢@{IProp GF} ownAddrMap m_addr -∗ (ℓ ↦addr a) -∗ ⌜addrof ℓ = a⌝ ∗ ownAddrMap m_addr := by
  unfold ownAddrMap
  iintro ⟨Hauth, #Htoks⟩ #Htok
  icases loanAddrTok_lookup $$ Hauth Htok with %hget
  iframe Hauth Htoks
  ipureintro; exact haddr ℓ a hget

/-- Pin loan addresses in `valCells addrof a v` against `ownAddrMap m_addr` to obtain `shrValCells 1 a v`. -/
theorem valCells_to_shrValCells {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {a : PL.Addr} {v : LLBC.Val} :
    ⊢@{IProp GF} ownAddrMap m_addr -∗ valCells addrof a v ==∗
      ∃ m_addr',
        ⌜∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr' ℓ' = some a' → addrof ℓ' = a'⌝ ∗
        ownAddrMap m_addr' ∗
        shrValCells 1 a v := by
  induction v generalizing a m_addr with
  | lit l | bot τ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr Hv; imodintro; iexists m_addr; iframe Haddr Hv; ipureintro; exact haddr
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨H₀, H₁⟩
    imod ih₀ haddr $$ Haddr H₀ with ⟨%m_addr₁, %haddr₁, Haddr₁, Hs₀⟩
    imod ih₁ haddr₁ $$ Haddr₁ H₁ with ⟨%m_addr₂, %haddr₂, Haddr₂, Hs₁⟩
    imodintro; iexists m_addr₂; iframe Haddr₂ Hs₀ Hs₁; ipureintro; exact haddr₂
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨Htag, Hv, Hpad⟩
    imod ih haddr $$ Haddr Hv with ⟨%m_addr₁, %haddr₁, Haddr₁, Hs⟩
    imodintro; iexists m_addr₁; iframe Haddr₁ Htag Hs Hpad; ipureintro; exact haddr₁
  | loanMut ℓ _ | loanShr ℓ _ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr %ha
    imod ownAddrMap_pin haddr ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
    imodintro; subst ha; iexists m_addr'; iframe Haddr' Htok; ipureintro; exact hpin.1
  | borrowMut ℓ v ih =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨Hptr, Hv⟩
    imod ownAddrMap_pin haddr ℓ $$ Haddr with ⟨%m_addr₁, %hpin, Haddr₁, #Htok⟩
    imod ih hpin.1 $$ Haddr₁ Hv with ⟨%m_addr₂, %haddr₂, Haddr₂, Hs⟩
    imodintro; iexists m_addr₂; iframe Haddr₂
    isplit; · ipureintro; exact haddr₂
    iexists (addrof ℓ); iframe Htok Hptr Hs
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr Hptr
    imod ownAddrMap_pin haddr ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
    imodintro; iexists m_addr'; iframe Haddr'
    isplit; · ipureintro; exact hpin.1
    iexists (addrof ℓ); iframe Htok Hptr
  | loc _ _ | ptr _ =>
    dsimp only [valCells]; iintro _ Hfalse; iexfalso; iexact Hfalse

/-- Convert full `shrValCells 1 a v` back to `valCells addrof a v` against `ownAddrMap m_addr`. -/
theorem shrValCells_to_valCells {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {a : PL.Addr} {v : LLBC.Val} :
    ⊢@{IProp GF} ownAddrMap m_addr -∗ shrValCells 1 a v -∗
      ownAddrMap m_addr ∗ valCells addrof a v := by
  induction v generalizing a with
  | lit l | bot τ =>
    dsimp only [valCells, shrValCells]; iintro Haddr Hs; iframe Haddr Hs
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨Hs₀, Hs₁⟩
    icases ih₀ $$ Haddr Hs₀ with ⟨Haddr, Hv₀⟩
    icases ih₁ $$ Haddr Hs₁ with ⟨Haddr, Hv₁⟩
    iframe Haddr Hv₀ Hv₁
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨Htag, Hs, Hpad⟩
    icases ih $$ Haddr Hs with ⟨Haddr, Hv⟩
    iframe Haddr Htag Hv Hpad
  | loanMut ℓ _ | loanShr ℓ _ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr #Htok
    icases ownAddrMap_lookup haddr $$ Haddr Htok with ⟨%ha, Haddr⟩
    iframe Haddr; ipureintro; exact ha
  | borrowMut ℓ v ih =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨%a', #Htok, Hptr, Hs⟩
    icases ownAddrMap_lookup haddr $$ Haddr Htok with ⟨%ha, Haddr⟩
    subst ha
    icases ih $$ Haddr Hs with ⟨Haddr, Hv⟩
    iframe Haddr Hptr Hv
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [valCells, shrValCells]
    iintro Haddr ⟨%a', #Htok, Hptr⟩
    icases ownAddrMap_lookup haddr $$ Haddr Htok with ⟨%ha, Haddr⟩
    subst ha; iframe Haddr Hptr
  | loc _ _ | ptr _ =>
    dsimp only [shrValCells]; iintro _ Hfalse; iexfalso; iexact Hfalse

/-! ### Fresh Loan Allocation & Sub-Loan Minting (`freshLoan`, `llbcInv_mint_sub_shrLoan`) -/

/-- Strict upper bound on all loan identifiers appearing in `v : Val`. -/
def _root_.LeanDev.LLBC.Val.maxLoanBound : LLBC.Val → Loan
  | .lit _ | .bot _ => 0
  | .pair v₀ v₁ => max v₀.maxLoanBound v₁.maxLoanBound
  | .left v _ | .right v _ => v.maxLoanBound
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ | .ptr ℓ => ℓ + 1
  | .loanShr ℓ v | .borrowMut ℓ v | .loc ℓ v => max (ℓ + 1) v.maxLoanBound

theorem _root_.LeanDev.LLBC.Val.containsLoan_false_of_maxLoanBound_le {v : LLBC.Val} {ℓ : Loan}
    (hle : v.maxLoanBound ≤ ℓ) : v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxLoanBound, Nat.max_le] at hle
    simp [Val.containsLoan, ih₀ hle.1, ih₁ hle.2]
  | left v _ ih | right v _ ih => exact ih hle
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' | ptr ℓ' =>
    simp only [Val.maxLoanBound] at hle
    simp [Val.containsLoan, beq_false_of_ne (Nat.ne_of_lt hle).symm]
  | loanShr ℓ' v ih | borrowMut ℓ' v ih | loc ℓ' v ih =>
    simp only [Val.maxLoanBound, Nat.max_le] at hle
    simp [Val.containsLoan, beq_false_of_ne (Nat.ne_of_lt hle.1).symm, ih hle.2]

private def listMaxValLoan : List (RtLoc × LLBC.Val) → Loan
  | [] => 0
  | (_, v) :: xs => max v.maxLoanBound (listMaxValLoan xs)

private theorem val_maxLoanBound_le_listMaxValLoan {xs : List (RtLoc × LLBC.Val)} {loc : RtLoc} {v : LLBC.Val}
    (hmem : (loc, v) ∈ xs) : v.maxLoanBound ≤ listMaxValLoan xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private def listMaxKeyLoan {V : Type} : List (Loan × V) → Loan
  | [] => 0
  | (ℓ, _) :: xs => max (ℓ + 1) (listMaxKeyLoan xs)

private theorem loan_lt_listMaxKeyLoan {V : Type} {xs : List (Loan × V)} {ℓ : Loan} {v : V}
    (hmem : (ℓ, v) ∈ xs) : ℓ < listMaxKeyLoan xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self ℓ) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)

/-- Deterministic fresh loan identifier for `(Ω, m_addr)`. -/
def freshLoan (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) : Loan :=
  max (listMaxValLoan (Iris.Std.FiniteMap.toList (M := RtStateF) Ω))
      (listMaxKeyLoan (Iris.Std.FiniteMap.toList (M := LoanMapF) m_addr))

theorem freshLoan_containsLoan_false (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr)
    {loc : RtLoc} {v : LLBC.Val} (hget : Ω loc = some v) :
    v.containsLoan (freshLoan Ω m_addr) = Bool.false := by
  have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := RtStateF) (m := Ω) (k := loc) (v := v)).mpr hget
  exact Val.containsLoan_false_of_maxLoanBound_le
    (Nat.le_trans (val_maxLoanBound_le_listMaxValLoan hmem) (Nat.le_max_left _ _))

theorem freshLoan_addr_none (Ω : RtStateLLBC) (m_addr : LoanMapF PL.Addr) :
    Iris.Std.PartialMap.get? (M := LoanMapF) m_addr (freshLoan Ω m_addr) = none := by
  cases h : Iris.Std.PartialMap.get? (M := LoanMapF) m_addr (freshLoan Ω m_addr) with
  | none => rfl
  | some a =>
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := LoanMapF) (m := m_addr)).mpr h
    have hlt := loan_lt_listMaxKeyLoan hmem
    have hle : listMaxKeyLoan (Iris.Std.FiniteMap.toList (M := LoanMapF) m_addr) ≤ freshLoan Ω m_addr :=
      Nat.le_max_right _ _
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle))

/-- Basic update (`==∗`) on `LLBCInvBody` minting a fresh loan `ℓ_fresh` pinned at `a : PL.Addr`. -/
theorem llbcInvBody_mint_loanAddr (a : PL.Addr) :
    ⊢@{IProp GF} LLBCInvBody ==∗ LLBCInvBody ∗ ∃ ℓ_fresh, (ℓ_fresh ↦addr a) := by
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  let ℓ := freshLoan Ω m_addr
  let addrof' : Loan → PL.Addr := fun ℓ' => if ℓ' = ℓ then a else addrof ℓ'
  have hwf_a' : ∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ' = some a' → addrof' ℓ' = a' := by
    intro ℓ' a' hget_a'
    have hne_ℓ : ℓ' ≠ ℓ := by
      rintro rfl; rw [freshLoan_addr_none Ω m_addr] at hget_a'; cases hget_a'
    simp only [addrof', hne_ℓ, ↓reduceIte]
    exact hwf.addr_sound ℓ' a' hget_a'
  have hcongr : ∀ loc₀ v₀ ℓ', Ω loc₀ = some v₀ → v₀.containsLoan ℓ' = Bool.true → addrof ℓ' = addrof' ℓ' := by
    intro loc₀ v₀ ℓ' hget₀ hcon
    have hne_ℓ : ℓ' ≠ ℓ := by
      rintro rfl; rw [freshLoan_containsLoan_false Ω m_addr hget₀] at hcon; cases hcon
    simp [addrof', hne_ℓ]
  ihave Hcells' := ownStateCells_congr_addrof hcongr $$ Hcells
  have ha_eq : addrof' ℓ = a := by simp [addrof']
  have hpin_lem := ownAddrMap_pin (GF := GF) hwf_a' ℓ
  rw [ha_eq] at hpin_lem
  imod hpin_lem $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  imodintro
  isplitl [Hloc Haddr' Hcells']
  · iexists Ω, m_addr', addrof'
    iframe Hloc Haddr' Hcells'
    ipureintro; exact ⟨hwf.loc_isLLBC, hpin.1⟩
  · iexists ℓ; iexact Htok

/-- Ghost update (`={E}=∗`) under `LLBCInv` minting a fresh loan `ℓ_fresh` pinned at `a : PL.Addr`. -/
theorem llbcInv_mint_loanAddr {E : CoPset} (hsub : ↑llbcN ⊆ E) (a : PL.Addr) :
    ⊢@{IProp GF} LLBCInv ={E}=∗ ∃ ℓ_fresh, (ℓ_fresh ↦addr a) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imod (llbcInvBody_mint_loanAddr a) $$ Hbody with ⟨Hbody', Hres⟩
  imod Hclose $$ Hbody' with -
  imodintro; iexact Hres

/-- **Sub-loan minting (`llbcInv_mint_sub_shrLoan`)**:
    mints a fresh shared loan `ℓ_fresh` at `a` wrapping `shrValCells q a u` into
    `(ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr{q} u)`. -/
theorem llbcInv_mint_sub_shrLoan {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {q : Qp} {a : PL.Addr} {u : LLBC.Val} :
    ⊢@{IProp GF} LLBCInv -∗ shrValCells q a u ={E}=∗
      ∃ ℓ_fresh, (ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr{q} u) := by
  iintro #Hinv Hu
  imod (llbcInv_mint_loanAddr hsub a) $$ Hinv with ⟨%ℓ_fresh, #Htok⟩
  imodintro
  iexists ℓ_fresh
  iframe Htok
  unfold shrLoanTok
  iexists a; iframe Htok Hu

/-- Updating `.loanShr ℓ v` to `.loanShr ℓ v'` (`v'.sizeof = v.sizeof`) at a hole outside shared loans
    preserves `valCellsOpt` because `.loanShr` detaches its cells. -/
theorem valCellsOpt_update_loanShr_not_shr {addrof : Loan → PL.Addr} {a_opt : Option PL.Addr}
    {v_root v_root' v v' : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ v))
    (hupd : v_root.update vh (.loanShr ℓ v') = some v_root')
    (hsize : v'.sizeof = v.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    valCellsOpt addrof a_opt v_root ⊢@{IProp GF} valCellsOpt addrof a_opt v_root' := by
  iintro Hroot
  icases valCellsOpt_lookup_acc vh hlook hnotShr $$ Hroot with ⟨Hloan, Hclose⟩
  have heq : valCellsOpt (GF := GF) addrof (valHoleAddr? addrof v_root a_opt vh) (.loanShr ℓ v) =
      valCellsOpt addrof (valHoleAddr? addrof v_root a_opt vh) (.loanShr ℓ v') := by
    cases valHoleAddr? addrof v_root a_opt vh <;> rfl
  ihave Hloan' := (BIBase.BiEntails.of_eq heq) $$ Hloan
  iapply Hclose $$ %(.loanShr ℓ v') %v_root' [] Hloan'
  ipureintro; exact ⟨hsize, hupd⟩

/-- Any size-preserving update strictly inside a shared loan (`vh.insideSharedValue = true`)
    preserves `valCellsOpt` because the enclosing `.loanShr` detaches all inner cells. -/
theorem valCellsOpt_update_insideSharedValue {addrof : Loan → PL.Addr} {a_opt : Option PL.Addr}
    {v_root v_root' u w : LLBC.Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some u)
    (hupd : v_root.update vh w = some v_root')
    (hsize : w.sizeof = u.sizeof)
    (hinShr : vh.insideSharedValue = Bool.true) :
    valCellsOpt addrof a_opt v_root ⊢@{IProp GF} valCellsOpt addrof a_opt v_root' := by
  induction vh generalizing u w v_root' with
  | here => simp [ValHole.insideSharedValue] at hinShr
  | step vh₁ δ ih =>
    cases h₁ : vh₁.insideSharedValue with
    | true =>
      cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
        split at hlook <;> try contradiction
      all_goals
        rename_i hmatch
        cases hlook; rw [hmatch] at hupd
        exact ih hmatch hupd (by simp [Val.sizeof, hsize]) h₁
    | false =>
      simp only [ValHole.insideSharedValue, h₁, Bool.or_false] at hinShr
      cases δ <;> simp [ValStep.isShared] at hinShr
      simp only [Val.lookup] at hlook; simp only [Val.update] at hupd
      split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hmatch
      cases hlook; rw [hmatch] at hupd
      exact valCellsOpt_update_loanShr_not_shr hmatch hupd hsize h₁

/-- Updating `.loanShr ℓ v` to `.loanShr ℓ v'` (`v'.sizeof = v.sizeof`) at ANY hole `vh`
    preserves `valCellsOpt`. -/
theorem valCellsOpt_update_loanShr {addrof : Loan → PL.Addr} {a_opt : Option PL.Addr}
    {v_root v_root' v v' : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ v))
    (hupd : v_root.update vh (.loanShr ℓ v') = some v_root')
    (hsize : v'.sizeof = v.sizeof) :
    valCellsOpt addrof a_opt v_root ⊢@{IProp GF} valCellsOpt addrof a_opt v_root' := by
  cases h : vh.insideSharedValue with
  | false => exact valCellsOpt_update_loanShr_not_shr hlook hupd hsize h
  | true => exact valCellsOpt_update_insideSharedValue hlook hupd hsize h

end Resources

/-! ## Section 7: Ghost State Initialization for `LLBC.Iris` -/

section Initialization

variable {hlc : HasLC} {GF : BundledGFunctors}

/-- Allocate empty `LLBC` ghost maps (`γloc`, `γaddr`) and form `LLBCInvBody` on an empty state. -/
theorem llbcGhost_init_empty_names [LLBCGpreS hlc GF] [instPL : PL.Iris.PLGS hlc GF] :
    ⊢@{IProp GF} |==> ∃ (γloc γaddr : GName),
      letI : LLBCGS hlc GF :=
        { toLLBCGpreS := inferInstance
          invGS := instPL.invGS
          fnName := instPL.fnName
          sizeName := instPL.sizeName
          cellName := instPL.cellName
          locName := γloc
          addrName := γaddr }
      LLBCInvBody := by
  imod ghost_map_alloc_empty (K := RtLoc) (V := LLBC.Val) (H := RtStateF) with ⟨%γloc, Hloc_auth⟩
  imod ghost_map_alloc_empty (K := LLBC.Loan) (V := PL.Addr) (H := LoanMapF) with ⟨%γaddr, Haddr_auth⟩
  imodintro
  iexists γloc, γaddr
  letI instLLBC : LLBCGS hlc GF :=
    { toLLBCGpreS := inferInstance
      invGS := instPL.invGS
      fnName := instPL.fnName
      sizeName := instPL.sizeName
      cellName := instPL.cellName
      locName := γloc
      addrName := γaddr }
  unfold LLBCInvBody ownAddrMap
  iexists RtStateLLBC.empty, (∅ : LoanMapF PL.Addr), (fun _ => ⟨0, 0⟩)
  rw [(ownStateCells_empty _).to_eq, (BigSepM.bigSepM_empty (PROP := IProp GF) (M := LoanMapF)).to_eq]
  dsimp only [RtStateLLBC.empty]
  iframe Hloc_auth Haddr_auth
  ipureintro; exact LLBCInvWF.empty

/-- Allocate `LLBCGS` and the persistent invariant `LLBCInv` on an empty heap. -/
theorem llbcInv_alloc_empty [LLBCGpreS hlc GF] [instPL : PL.Iris.PLGS hlc GF] (E : CoPset) :
    ⊢@{IProp GF} |={E}=> ∃ (_ : LLBCGS hlc GF), LLBCInv := by
  letI := instPL.invGS
  imod llbcGhost_init_empty_names (GF := GF) with ⟨%γloc, %γaddr, Hbody⟩
  letI instLLBC : LLBCGS hlc GF :=
    { toLLBCGpreS := inferInstance
      invGS := instPL.invGS
      fnName := instPL.fnName
      sizeName := instPL.sizeName
      cellName := instPL.cellName
      locName := γloc
      addrName := γaddr }
  imod (inv_alloc llbcN E LLBCInvBody) $$ [Hbody] with #Hinv
  · inext; iexact Hbody
  imodintro
  iexists instLLBC
  unfold LLBCInv
  iexact Hinv

end Initialization

end LeanDev.LLBC.Iris
