/-
  Weakest Precondition (`WP` and `TWP`) Proof Rules and Adequacy for `LLBC.Iris`
  (`LeanDev/LLBC/Iris/WeakestPre.lean`).

  Proves compositional `WP` and `TWP` rules for `LLBC` places, operands, rvalues,
  and statements compiled to `PL.Iris.Expr`, and establishes end-to-end adequacy
  (`llbc_adequacy`, `llbc_adequacy_steps`, `llbc_twp_adequacy`).
-/
import LeanDev.LLBC.Iris.Reorg
import LeanDev.PL.Iris.WeakestPre

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic
open _root_.Iris.ProgramLogic.Language.Notation
open _root_.Iris.ProgramLogic.EctxLanguage.Notation

namespace LeanDev.LLBC.Iris

/-! ## Section 1: `Language.Atomic` Instances and Invariant-Opening Combinators -/

section AtomicInstances

open PL.Iris

theorem subredexes_are_values_load (v : RtVal) (sz : Nat) :
    EctxLanguage.SubredexesAreValues (Expr.load (.val v) sz) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  rcases heq with ⟨rfl, _⟩; rfl

theorem baseAtomic_load (v : RtVal) (sz : Nat) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.load (.val v) sz) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicLoad (a : Language.Atomicity) (v : RtVal) (sz : Nat) :
    Language.Atomic a (Expr.load (.val v) sz) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_load v sz)
      (subredexes_are_values_load v sz))

theorem subredexes_are_values_store (v₁ v₂ : RtVal) :
    EctxLanguage.SubredexesAreValues (Expr.store (.val v₁) (.val v₂)) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  · rcases heq with ⟨_, rfl⟩; rfl
  · rcases heq with ⟨rfl, _⟩; rfl

theorem baseAtomic_store (v₁ v₂ : RtVal) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.store (.val v₁) (.val v₂)) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicStore (a : Language.Atomicity) (v₁ v₂ : RtVal) :
    Language.Atomic a (Expr.store (.val v₁) (.val v₂)) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_store v₁ v₂)
      (subredexes_are_values_store v₁ v₂))

theorem subredexes_are_values_output (v : RtVal) :
    EctxLanguage.SubredexesAreValues (Expr.output (.val v)) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  subst heq; rfl

theorem baseAtomic_output (v : RtVal) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.output (.val v)) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicOutput (a : Language.Atomicity) (v : RtVal) :
    Language.Atomic a (Expr.output (.val v)) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_output v)
      (subredexes_are_values_output v))

theorem subredexes_are_values_callWrap (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    EctxLanguage.SubredexesAreValues (Expr.callWrap lbs rb rsz (.val v)) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  rcases heq with ⟨_, _, _, rfl⟩; rfl

theorem baseAtomic_callWrap (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.callWrap lbs rb rsz (.val v)) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicCallWrap (a : Language.Atomicity) (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    Language.Atomic a (Expr.callWrap lbs rb rsz (.val v)) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_callWrap lbs rb rsz v)
      (subredexes_are_values_callWrap lbs rb rsz v))

end AtomicInstances

section OpenInvCombinators

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

/-- Open `LLBCInv` around an atomic `PL.Iris.Expr` in `WP`. -/
theorem wp_open_llbcInv {e : PL.Iris.Expr} [Language.Atomic ↑s e] (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (LLBCInvBody -∗ WP e @ s; (E \ ↑llbcN) {{ v, |==> (LLBCInvBody ∗ |={E}=> Φ v) }}) -∗
    WP e @ s; E {{ Φ }} := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv Hwp
  iapply wp_fupd
  iapply (wp_atomic (E1 := E) (E2 := E \ ↑llbcN))
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imodintro
  iapply wp_wand $$ [Hbody Hwp] [Hclose]
  · iapply Hwp $$ Hbody
  · iintro %v Hpost
    imod Hpost with ⟨Hbody', HΦ⟩
    imod Hclose $$ Hbody' with -
    imodintro
    iexact HΦ

/-- Open `LLBCInv` around an atomic `PL.Iris.Expr` in `TWP`. -/
theorem twp_open_llbcInv {e : PL.Iris.Expr} [Language.Atomic ↑s e] (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (LLBCInvBody -∗ WP e @ s; (E \ ↑llbcN) [{ v, |==> (LLBCInvBody ∗ |={E}=> Φ v) }]) -∗
    WP e @ s; E [{ Φ }] := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv Hwp
  iapply twp.twp_fupd
  iapply (twp.atomic (E₁ := E) (E₂ := E \ ↑llbcN))
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imodintro
  iapply twp.wand $$ [Hbody Hwp] [Hclose]
  · iapply Hwp $$ Hbody
  · iintro %v Hpost
    imod Hpost with ⟨Hbody', HΦ⟩
    imod Hclose $$ Hbody' with -
    imodintro
    iexact HΦ

end OpenInvCombinators

/-! ## Section 2: Read-Only Hole Accessor & Place Proof Rules (`toRuntimePlace`) -/

section PlaceRules

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

@[simp] theorem valCells_lit (addrof : Loan → PL.Addr) (a : PL.Addr) (l : Lit) :
    valCells (GF := GF) addrof a (.lit l) = (a ↦cell .lit (PL.compileLit l)) := rfl

@[simp] theorem valCells_bot (addrof : Loan → PL.Addr) (a : PL.Addr) (τ : Ty) :
    valCells (GF := GF) addrof a (.bot τ) =
      iprop(∃ vs : PL.PLVal, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs)) := rfl

@[simp] theorem valCells_pair (addrof : Loan → PL.Addr) (a : PL.Addr) (v₀ v₁ : Val) :
    valCells (GF := GF) addrof a (.pair v₀ v₁) =
      iprop(valCells addrof a v₀ ∗ valCells addrof (a.shift v₀.sizeof) v₁) := rfl

@[simp] theorem valCells_left (addrof : Loan → PL.Addr) (a : PL.Addr) (v : Val) (τ₁ : Ty) :
    valCells (GF := GF) addrof a (.left v τ₁) =
      iprop((a ↦cell .false) ∗ valCells addrof (a.shift 1) v ∗
        (∃ pad : PL.PLVal, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad))) := rfl

@[simp] theorem valCells_right (addrof : Loan → PL.Addr) (a : PL.Addr) (v : Val) (τ₀ : Ty) :
    valCells (GF := GF) addrof a (.right v τ₀) =
      iprop((a ↦cell .true) ∗ valCells addrof (a.shift 1) v ∗
        (∃ pad : PL.PLVal, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad))) := rfl

@[simp] theorem valCells_loanMut (addrof : Loan → PL.Addr) (a : PL.Addr) (ℓ : Loan) (τ : Ty) :
    valCells (GF := GF) addrof a (.loanMut ℓ τ) = iprop(⌜addrof ℓ = a⌝) := rfl

@[simp] theorem valCells_loanShr (addrof : Loan → PL.Addr) (a : PL.Addr) (ℓ : Loan) (v : Val) :
    valCells (GF := GF) addrof a (.loanShr ℓ v) = iprop(⌜addrof ℓ = a⌝) := rfl

@[simp] theorem valCells_borrowMut (addrof : Loan → PL.Addr) (a : PL.Addr) (ℓ : Loan) (v : Val) :
    valCells (GF := GF) addrof a (.borrowMut ℓ v) =
      iprop((a ↦cell .ptr (addrof ℓ)) ∗ valCells addrof (addrof ℓ) v) := rfl

@[simp] theorem valCells_borrowShr (addrof : Loan → PL.Addr) (a : PL.Addr) (ℓ : Loan) :
    valCells (GF := GF) addrof a (.borrowShr ℓ) = (a ↦cell .ptr (addrof ℓ)) := rfl

@[simp] theorem valCells_borrowRes (addrof : Loan → PL.Addr) (a : PL.Addr) (ℓ : Loan) :
    valCells (GF := GF) addrof a (.borrowRes ℓ) = (a ↦cell .ptr (addrof ℓ)) := rfl

@[simp] theorem valCells_rawPtr (addrof : Loan → PL.Addr) (a : PL.Addr) (bi off : Nat) :
    valCells (GF := GF) addrof a (.rawPtr bi off) = (a ↦cell .ptr ⟨bi, off⟩) := rfl

/-- Read-only hole focusing on `valCellsOpt` when `valHoleAddr? addrof v a_root vh = some a`. -/
theorem valCellsOpt_lookup_self_acc {addrof : Loan → PL.Addr} {a_root : Option PL.Addr}
    {v u : Val} {a : PL.Addr} (vh : ValHole) (hlook : v.lookup vh = some u)
    (hvh : valHoleAddr? addrof v a_root vh = some a)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} valCellsOpt addrof a_root v -∗
      valCells addrof a u ∗
      (valCells addrof a u -∗ valCellsOpt addrof a_root v) := by
  have h := valCellsOpt_lookup_acc (GF := GF) (addrof := addrof) (a_root := a_root) vh hlook hnotShr
  simp only [hvh, valCellsOpt_some] at h
  iintro Hv
  icases h $$ Hv with ⟨Hu, Hclose⟩
  iframe Hu
  iintro Hu
  iapply Hclose $$ %u %v [] Hu
  ipureintro; exact ⟨rfl, Val.update_self_of_lookup hlook⟩

/-- Mutable hole focusing on `valCellsOpt` when `valHoleAddr? addrof v a_root vh = some a`. -/
theorem valCellsOpt_lookup_addr_acc {addrof : Loan → PL.Addr} {a_root : Option PL.Addr}
    {v u : Val} {a : PL.Addr} (vh : ValHole) (hlook : v.lookup vh = some u)
    (hvh : valHoleAddr? addrof v a_root vh = some a)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} valCellsOpt addrof a_root v -∗
      valCells addrof a u ∗
      (∀ w v', ⌜w.sizeof = u.sizeof ∧ v.update vh w = some v'⌝ -∗
        valCells addrof a w -∗ valCellsOpt addrof a_root v') := by
  have h := valCellsOpt_lookup_acc (GF := GF) (addrof := addrof) (a_root := a_root) vh hlook hnotShr
  simp only [hvh, valCellsOpt_some] at h
  iintro Hv
  iapply h $$ Hv

theorem HasHoleAddr.block_here {bi : PL.BlockId} {v_loc : Val} :
    ⊢@{IProp GF} HasHoleAddr (.block bi) v_loc .here ⟨bi, 0⟩ := by
  dsimp only [HasHoleAddr, RtLoc.toAddr?]
  ipureintro; rfl

theorem HasHoleAddr.step_fst {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ HasHoleAddr loc v_loc (.step vh .fst) a := by
  dsimp only [HasHoleAddr]; iintro $

theorem HasHoleAddr.step_snd {loc : RtLoc} {v_loc v₀ v₁ : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.pair v₀ v₁)) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .snd) (a.shift v₀.sizeof) := by
  dsimp only [HasHoleAddr]
  rw [hlook]
  iintro Hha
  iexists a
  iframe Hha
  ipureintro; rfl

theorem HasHoleAddr.step_left {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .left) (a.shift 1) := by
  dsimp only [HasHoleAddr]
  iintro Hha
  iexists a
  iframe Hha
  ipureintro; rfl

theorem HasHoleAddr.step_right {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .right) (a.shift 1) := by
  dsimp only [HasHoleAddr]
  iintro Hha
  iexists a
  iframe Hha
  ipureintro; rfl

theorem HasHoleAddr.step_borrowMut {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v)) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasHoleAddr loc v_loc (.step vh .borrowMut) a := by
  dsimp only [HasHoleAddr]
  rw [hlook]
  iintro $

theorem HasHoleAddr.step_loanShr {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ HasHoleAddr loc v_loc (.step vh .loanShr) a := by
  dsimp only [HasHoleAddr]; iintro $

/-- Read-only focusing on `valCellsOpt addrof loc.toAddr? v_loc` inside `ownStateCells addrof Ω`. -/
theorem ownStateCells_valCellsOpt_lookup_acc {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {loc : RtLoc} {v_loc : Val} (hget : Ω loc = some v_loc) :
    ⊢@{IProp GF} ownStateCells addrof Ω -∗
      locSizeTok loc v_loc.sizeof ∗
      valCellsOpt addrof loc.toAddr? v_loc ∗
      (locSizeTok loc v_loc.sizeof -∗ valCellsOpt addrof loc.toAddr? v_loc -∗ ownStateCells addrof Ω) := by
  have h := ownStateCells_lookup_acc (GF := GF) (addrof := addrof) hget
  unfold locCells at h
  iintro Hcells
  icases h $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose⟩
  iframe Hsz Hv
  iintro Hsz Hv
  iapply Hclose
  iframe Hsz Hv

/-- Basic update (`==∗`) on `LLBCInvBody` to extract `ℓ ↦addr a` from a shared loan `.loanShr ℓ v`. -/
theorem llbcInvBody_loanShr_addr
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗
      (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc{dq} v_loc)) ==∗
      LLBCInvBody ∗ ((loc ↦llbc{dq} v_loc) ∗ (ℓ ↦addr a)) := by
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ ⟨#Hha, Hloc_pt⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  have hacc := valCellsOpt_lookup_self_acc (GF := GF) vh hlook hvh hnotShr
  simp only [valCells_loanShr] at hacc
  icases hacc $$ Hv with ⟨%haddr_eq, Hclose_v⟩
  imod ownAddrMap_pin hwf.addr_sound ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  imodintro
  subst haddr_eq
  iframe Hloc_pt Htok
  iexists Ω, m_addr', addrof
  iframe Hloc Haddr'
  isplit
  · ipureintro; exact ⟨hwf.loc_isLLBC, hpin.1⟩
  · iapply Hclose_s $$ Hsz
    iapply Hclose_v
    ipureintro; rfl

/-- Extract `ℓ ↦addr a` from a shared loan `.loanShr ℓ v` at hole `vh` with `HasHoleAddr loc v_loc vh a`. -/
theorem llbcInv_loanShr_addr (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc{dq} v_loc)) ={E}=∗
      (loc ↦llbc{dq} v_loc) ∗ (ℓ ↦addr a) :=
  llbcInv_open hsub (llbcInvBody_loanShr_addr hlook hnotShr)

/-- Local variable place evaluation (`TWP`): when `env x = some bi`,
    `toRuntimePlace env (.var x τ)` evaluates to `.val [.ptr ⟨bi, 0⟩]`. -/
theorem twp_place_var {env : PL.Iris.VarEnv} {x : Var} {τ : Ty} {bi : PL.BlockId}
    (henv : env x = some bi) :
    Φ (.val [.ptr ⟨bi, 0⟩]) ⊢
      WP (toRuntimePlace env (.var x τ)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_var, henv]
  exact PL.Iris.twp_val

/-- Local variable place evaluation (`WP`): when `env x = some bi`,
    `toRuntimePlace env (.var x τ)` evaluates to `.val [.ptr ⟨bi, 0⟩]`. -/
theorem wp_place_var {env : PL.Iris.VarEnv} {x : Var} {τ : Ty} {bi : PL.BlockId}
    (henv : env x = some bi) :
    Φ (.val [.ptr ⟨bi, 0⟩]) ⊢
      WP (toRuntimePlace env (.var x τ)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_var, henv]
  exact PL.Iris.wp_val

/-- Place field projection (`TWP`): `.proj p f` shifts the address of `p` by `PL.compileFieldOffset p.ty f`. -/
theorem twp_place_proj {env : PL.Iris.VarEnv} {p : Place} {f : Field} {a : PL.Addr} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗ Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }] ⊢
      WP (toRuntimePlace env (.proj p f)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_proj]
  change _ ⊢ WP ((PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem (toRuntimePlace env p)) @ s; E [{ Φ }]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj $$ HΦ

/-- Place field projection (`WP`): `.proj p f` shifts the address of `p` by `PL.compileFieldOffset p.ty f`. -/
theorem wp_place_proj {env : PL.Iris.VarEnv} {p : Place} {f : Field} {a : PL.Addr} :
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗ ▷ Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }} ⊢
      WP (toRuntimePlace env (.proj p f)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_proj]
  change _ ⊢ WP ((PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem (toRuntimePlace env p)) @ s; E {{ Φ }}
  iintro Hp
  iapply (PL.Iris.wp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_proj $$ HΦ

/-- Mutable-borrow dereference load step (`TWP`). -/
theorem twp_deref_mut_load {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    (∀ a',
      (loc ↦llbc{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  have hacc := valCellsOpt_lookup_self_acc (GF := GF) vh hlook hvh hnotShr
  simp only [valCells_borrowMut] at hacc
  icases hacc $$ Hv with ⟨⟨Hptr, Hv_inner⟩, Hclose_v⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  imod ownAddrMap_pin hwf.addr_sound ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  ihave #Hha' := HasHoleAddr.step_borrowMut hlook $$ Htok
  imodintro
  isplitr [Hloc_pt HΦ]
  · iexists Ω, m_addr', addrof
    iframe Hloc Haddr'
    isplit
    · ipureintro; exact ⟨hwf.loc_isLLBC, hpin.1⟩
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iframe Hptr Hv_inner
  · imodintro
    iapply HΦ $$ Hloc_pt Htok Hha'

/-- Mutable-borrow dereference load step (`WP`). -/
theorem wp_deref_mut_load {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ▷ (∀ a',
      (loc ↦llbc{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_deref_mut_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro %a' Hloc_pt #Htok #Hha' HΦ !>
  iapply HΦ $$ Hloc_pt Htok Hha'

/-- Place dereference of a mutable borrow `.borrowMut ℓ v` (`TWP`). -/
theorem twp_place_deref_mut {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ a',
        (loc ↦llbc{dq} v_loc) -∗
        (ℓ ↦addr a') -∗
        HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
        Φ (.val [.ptr a'])) }] -∗
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_deref_mut_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Place dereference of a mutable borrow `.borrowMut ℓ v` (`WP`). -/
theorem wp_place_deref_mut {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ a',
        (loc ↦llbc{dq} v_loc) -∗
        (ℓ ↦addr a') -∗
        HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
        Φ (.val [.ptr a'])) }} -∗
    WP (toRuntimePlace env (.deref p)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_deref_mut_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Shared-borrow dereference load step (`TWP`). -/
theorem twp_deref_shr_load {loc : RtLoc} {dq : DFrac} {v_loc : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    (∀ a',
      (loc ↦llbc{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  have hacc := valCellsOpt_lookup_self_acc (GF := GF) vh hlook hvh hnotShr
  simp only [valCells_borrowShr] at hacc
  icases hacc $$ Hv with ⟨Hu, Hclose_v⟩
  iapply PL.Iris.twp_load_cell $$ Hu
  iintro Hptr
  imod ownAddrMap_pin hwf.addr_sound ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  imodintro
  isplitr [Hloc_pt HΦ]
  · iexists Ω, m_addr', addrof
    iframe Hloc Haddr'
    isplit
    · ipureintro; exact ⟨hwf.loc_isLLBC, hpin.1⟩
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iexact Hptr
  · imodintro
    iapply HΦ $$ Hloc_pt Htok

/-- Shared-borrow dereference load step (`WP`). -/
theorem wp_deref_shr_load {loc : RtLoc} {dq : DFrac} {v_loc : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ▷ (∀ a',
      (loc ↦llbc{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_deref_shr_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro %a' Hloc_pt #Htok HΦ !>
  iapply HΦ $$ Hloc_pt Htok

/-- Place dereference of a shared borrow `.borrowShr ℓ` (`TWP`). -/
theorem twp_place_deref_shr {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ a',
        (loc ↦llbc{dq} v_loc) -∗
        (ℓ ↦addr a') -∗
        Φ (.val [.ptr a'])) }] -∗
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_deref_shr_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Place dereference of a shared borrow `.borrowShr ℓ` (`WP`). -/
theorem wp_place_deref_shr {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ a',
        (loc ↦llbc{dq} v_loc) -∗
        (ℓ ↦addr a') -∗
        Φ (.val [.ptr a'])) }} -∗
    WP (toRuntimePlace env (.deref p)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_deref_shr_load hsub hlook hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Mutable-borrow dereference load step inside a detached shared loan `ℓ_root ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_deref_mut_load {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr{q} v_root) -∗
      (ℓ ↦addr a') -∗
      HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hroot #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Hroot Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨%a', #Htok, Hptr, Hv⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  ihave #Hha' := HasShrHoleAddr.step_borrowMut hlook $$ Htok
  ihave Hcells' := Hclose $$ [Hptr Hv]
  · iexists a'; iframe Htok Hptr Hv
  iapply HΦ $$ [Hcells'] Htok Hha'
  unfold shrLoanTok; iexists a_root; iframe Hroot Hcells'

/-- Mutable-borrow dereference load step inside `ℓ_root ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_deref_mut_load {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    ▷ (∀ a',
      (ℓ_root ↦shr{q} v_root) -∗
      (ℓ ↦addr a') -∗
      HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hroot #Hha Hshr HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr
  iintro %a' Hshr #Htok #Hha' HΦ !>
  iapply HΦ $$ Hshr Htok Hha'

/-- Place dereference of `.borrowMut ℓ v` inside `ℓ_root ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_place_deref_mut {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ a',
        (ℓ_root ↦shr{q} v_root) -∗
        (ℓ ↦addr a') -∗
        HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
        Φ (.val [.ptr a'])) }] -∗
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hroot #Hha Hshr Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Place dereference of `.borrowMut ℓ v` inside `ℓ_root ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_place_deref_mut {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ a',
        (ℓ_root ↦shr{q} v_root) -∗
        (ℓ ↦addr a') -∗
        HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
        Φ (.val [.ptr a'])) }} -∗
    WP (toRuntimePlace env (.deref p)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hroot #Hha Hshr Hp
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Shared-borrow dereference load step inside a detached shared loan `ℓ_root ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_deref_shr_load {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr{q} v_root) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hroot #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Hroot Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨%a', #Htok, Hptr⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  ihave Hcells' := Hclose $$ [Hptr]
  · iexists a'; iframe Htok Hptr
  iapply HΦ $$ [Hcells'] Htok
  unfold shrLoanTok; iexists a_root; iframe Hroot Hcells'

/-- Shared-borrow dereference load step inside `ℓ_root ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_deref_shr_load {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    ▷ (∀ a',
      (ℓ_root ↦shr{q} v_root) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hroot #Hha Hshr HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr
  iintro %a' Hshr #Htok HΦ !>
  iapply HΦ $$ Hshr Htok

/-- Place dereference of `.borrowShr ℓ` inside `ℓ_root ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_place_deref_shr {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr} {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ a',
        (ℓ_root ↦shr{q} v_root) -∗
        (ℓ ↦addr a') -∗
        Φ (.val [.ptr a'])) }] -∗
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hroot #Hha Hshr Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Place dereference of `.borrowShr ℓ` inside `ℓ_root ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_place_deref_shr {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr} {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ a',
        (ℓ_root ↦shr{q} v_root) -∗
        (ℓ ↦addr a') -∗
        Φ (.val [.ptr a'])) }} -∗
    WP (toRuntimePlace env (.deref p)) @ s; E {{ Φ }} := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro #Hroot #Hha Hshr Hp
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

end PlaceRules

/-! ## Section 3: Persistent Value Concretization (`HasValConcretizes`) & Operand Rules (`toRuntimeOperand`) -/

section OperandRules

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

/-- Persistent, `addrof`-independent witness that `v : LLBC.Val` concretizes to `vs : PL.PLVal`. -/
def HasValConcretizes : Val → PL.PLVal → IProp GF
  | .lit l, vs => iprop(⌜vs = [.lit (PL.compileLit l)]⌝)
  | .bot τ, vs => iprop(⌜vs.length = τ.sizeof⌝)
  | .pair v₀ v₁, vs =>
    iprop(∃ vs₀ vs₁, ⌜vs = vs₀ ++ vs₁⌝ ∗ HasValConcretizes v₀ vs₀ ∗ HasValConcretizes v₁ vs₁)
  | .left v τ₁, vs =>
    iprop(∃ vs₀ pad, ⌜vs = .false :: (vs₀ ++ pad) ∧ pad.length = τ₁.sizeof - v.sizeof⌝ ∗
      HasValConcretizes v vs₀)
  | .right v τ₀, vs =>
    iprop(∃ vs₀ pad, ⌜vs = .true :: (vs₀ ++ pad) ∧ pad.length = τ₀.sizeof - v.sizeof⌝ ∗
      HasValConcretizes v vs₀)
  | .borrowMut ℓ _, vs => iprop(∃ a, ⌜vs = [.ptr a]⌝ ∗ (ℓ ↦addr a))
  | .borrowShr ℓ, vs => iprop(∃ a, ⌜vs = [.ptr a]⌝ ∗ (ℓ ↦addr a))
  | .borrowRes ℓ, vs => iprop(∃ a, ⌜vs = [.ptr a]⌝ ∗ (ℓ ↦addr a))
  | .rawPtr bi off, vs => iprop(⌜vs = [.ptr ⟨bi, off⟩]⌝)
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _ => iprop(False)

instance instTimelessHasValConcretizes :
    (v : Val) → (vs : PL.PLVal) → BI.Timeless (PROP := IProp GF) (HasValConcretizes v vs)
  | .lit _, _ | .bot _, _ | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _ | .rawPtr _ _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _ => by
    unfold HasValConcretizes; infer_instance
  | .pair v₀ v₁, _ => by
    dsimp only [HasValConcretizes]
    haveI := instTimelessHasValConcretizes v₀
    haveI := instTimelessHasValConcretizes v₁
    infer_instance
  | .left v _, _ | .right v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := instTimelessHasValConcretizes v
    infer_instance

instance instPersistentHasValConcretizes :
    (v : Val) → (vs : PL.PLVal) → BI.Persistent (PROP := IProp GF) (HasValConcretizes v vs)
  | .lit _, _ | .bot _, _ | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _ | .rawPtr _ _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _ => by
    unfold HasValConcretizes; infer_instance
  | .pair v₀ v₁, _ => by
    dsimp only [HasValConcretizes]
    haveI := instPersistentHasValConcretizes v₀
    haveI := instPersistentHasValConcretizes v₁
    infer_instance
  | .left v _, _ | .right v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := instPersistentHasValConcretizes v
    infer_instance

/-- Convert `HasValConcretizes v vs` into pure `ValConcretizes addrof v vs` against `ownAddrMap m_addr`. -/
theorem hasValConcretizes_to_valConcretizes {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} ownAddrMap m_addr -∗ HasValConcretizes v vs -∗
      ⌜ValConcretizes addrof v vs⌝ := by
  induction v generalizing vs with
  | lit l | bot τ | rawPtr _ _ =>
    dsimp only [HasValConcretizes, ValConcretizes]
    iintro _ %h; ipureintro; exact h
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [HasValConcretizes, ValConcretizes]
    iintro Haddr ⟨%vs₀, %vs₁, %hvs, H₀, H₁⟩
    icases ih₀ $$ Haddr H₀ with %hc₀
    icases ih₁ $$ Haddr H₁ with %hc₁
    ipureintro; exact ⟨vs₀, vs₁, hvs, hc₀, hc₁⟩
  | left v τ₁ ih | right v τ₀ ih =>
    dsimp only [HasValConcretizes, ValConcretizes]
    iintro Haddr ⟨%vs₀, %pad, ⟨%hvs, %hpad⟩, H₀⟩
    icases ih $$ Haddr H₀ with %hc₀
    ipureintro; exact ⟨vs₀, pad, hvs, hc₀, hpad⟩
  | borrowMut ℓ v₀ | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [HasValConcretizes, ValConcretizes]
    unfold ownAddrMap
    iintro ⟨Hauth, _⟩ ⟨%a, %hvs, Htok⟩
    icases loanAddrTok_lookup $$ Hauth Htok with %hget
    ipureintro
    rw [hvs, haddr ℓ a hget]
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ =>
    dsimp only [HasValConcretizes]
    iintro _ Hfalse; iexfalso; iexact Hfalse

/-- Pin all loan addresses in `ValConcretizes addrof v vs` inside `ownAddrMap m_addr` to obtain `HasValConcretizes v vs`. -/
theorem ownAddrMap_pin_valConcretizes {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {v : Val} {vs : PL.PLVal} (hc : ValConcretizes addrof v vs) :
    ⊢@{IProp GF} ownAddrMap m_addr ==∗
      ∃ m_addr',
        ⌜∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr' ℓ' = some a' → addrof ℓ' = a'⌝ ∗
        ownAddrMap m_addr' ∗
        HasValConcretizes v vs := by
  induction v generalizing vs m_addr with
  | lit l | bot τ | rawPtr _ _ =>
    dsimp only [HasValConcretizes, ValConcretizes] at hc ⊢
    iintro Haddr; imodintro
    iexists m_addr; iframe Haddr
    ipureintro; exact ⟨haddr, hc⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases hc with ⟨vs₀, vs₁, rfl, hc₀, hc₁⟩
    dsimp only [HasValConcretizes]
    iintro Haddr
    imod ih₀ haddr hc₀ $$ Haddr with ⟨%m_addr₁, %haddr₁, Haddr₁, #Hvc₀⟩
    imod ih₁ haddr₁ hc₁ $$ Haddr₁ with ⟨%m_addr₂, %haddr₂, Haddr₂, #Hvc₁⟩
    imodintro
    iexists m_addr₂; iframe Haddr₂
    isplit; · ipureintro; exact haddr₂
    iexists vs₀, vs₁; iframe Hvc₀ Hvc₁
    ipureintro; rfl
  | left v τ₁ ih | right v τ₀ ih =>
    rcases hc with ⟨vs₀, pad, rfl, hc₀, hpad⟩
    dsimp only [HasValConcretizes]
    iintro Haddr
    imod ih haddr hc₀ $$ Haddr with ⟨%m_addr₁, %haddr₁, Haddr₁, #Hvc₀⟩
    imodintro
    iexists m_addr₁; iframe Haddr₁
    isplit; · ipureintro; exact haddr₁
    iexists vs₀, pad; iframe Hvc₀
    ipureintro; exact ⟨rfl, hpad⟩
  | borrowMut ℓ v₀ | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [HasValConcretizes, ValConcretizes] at hc ⊢
    iintro Haddr
    imod ownAddrMap_pin haddr ℓ $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
    imodintro
    iexists m_addr'; iframe Haddr'
    isplit; · ipureintro; exact hpin.1
    iexists (addrof ℓ); iframe Htok
    ipureintro; exact hc
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ =>
    exact False.elim hc

/-- Literal operand evaluation (`TWP`): `.lit l` evaluates to `.val [.lit (PL.compileLit l)]`. -/
theorem twp_operand_lit {env : PL.Iris.VarEnv} {l : Lit} :
    (HasValConcretizes (.lit l) [.lit (PL.compileLit l)] -∗
      Φ (.val [.lit (PL.compileLit l)])) ⊢
      WP (toRuntimeOperand env (.lit l)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_lit]
  iintro HΦ
  iapply PL.Iris.twp_val
  iapply HΦ
  dsimp only [HasValConcretizes]; ipureintro; rfl

/-- Literal operand evaluation (`WP`): `.lit l` evaluates to `.val [.lit (PL.compileLit l)]`. -/
theorem wp_operand_lit {env : PL.Iris.VarEnv} {l : Lit} :
    (HasValConcretizes (.lit l) [.lit (PL.compileLit l)] -∗
      Φ (.val [.lit (PL.compileLit l)])) ⊢
      WP (toRuntimeOperand env (.lit l)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_lit]
  iintro HΦ
  iapply PL.Iris.wp_val
  iapply HΦ
  dsimp only [HasValConcretizes]; ipureintro; rfl

/-- Copy-operand load step (`TWP`) on `loc ↦llbc{dq} v_loc` (when `u` contains no `.loanShr`). -/
theorem twp_operand_copy_load {loc : RtLoc} {dq : DFrac} {v_loc u v_copy : Val}
    {vh : ValHole} {a : PL.Addr} {sz : Nat}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (loc ↦llbc{dq} v_loc) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases valCellsOpt_lookup_self_acc vh hlook hvh hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  icases valCells_copy_acc hcopy hnoShr $$ Hu with ⟨%vs, ⟨%hc, %hlen⟩, Hsl, Hclose_u⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  iapply (PL.Iris.twp_load hlen_sz hc.ne_nil) $$ Hsl
  iintro Hsl
  imod ownAddrMap_pin_valConcretizes hwf.addr_sound hc $$ Haddr with ⟨%m_addr', %haddr', Haddr', #Hvc⟩
  imodintro
  isplitr [Hloc_pt HΦ]
  · iexists Ω, m_addr', addrof
    iframe Hloc Haddr'
    isplit
    · ipureintro; exact ⟨hwf.loc_isLLBC, haddr'⟩
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iapply Hclose_u $$ Hsl
  · imodintro
    iapply HΦ $$ [//] Hloc_pt Hvc

/-- Copy-operand load step (`WP`) on `loc ↦llbc{dq} v_loc` (when `u` contains no `.loanShr`). -/
theorem wp_operand_copy_load {loc : RtLoc} {dq : DFrac} {v_loc u v_copy : Val}
    {vh : ValHole} {a : PL.Addr} {sz : Nat}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ▷ (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (loc ↦llbc{dq} v_loc) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_operand_copy_load hsub hlook hcopy hsz hnoShr hnotShr) $$ Hinv Hha Hloc_pt
  iintro %vs %hlen Hloc_pt #Hvc HΦ !>
  iapply HΦ $$ [//] Hloc_pt Hvc

/-- Copy operand evaluation (`TWP`): `.copy p` loads the slice at `p` without modifying `loc ↦llbc{dq} v_loc`. -/
theorem twp_operand_copy {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u v_copy : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ vs,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (loc ↦llbc{dq} v_loc) -∗
        HasValConcretizes v_copy vs -∗
        Φ (.val vs)) }] -∗
    WP (toRuntimeOperand env (.copy p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_operand_copy_load hsub hlook hcopy hsz hnoShr hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Copy operand evaluation (`WP`): `.copy p` loads the slice at `p` without modifying `loc ↦llbc{dq} v_loc`. -/
theorem wp_operand_copy {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u v_copy : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ vs,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (loc ↦llbc{dq} v_loc) -∗
        HasValConcretizes v_copy vs -∗
        Φ (.val vs)) }} -∗
    WP (toRuntimeOperand env (.copy p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.load p.ty.sizeof))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_operand_copy_load hsub hlook hcopy hsz hnoShr hnotShr) $$ Hinv Hha Hloc_pt HΦ

theorem _root_.LeanDev.LLBC.Val.isLLBC_stripShrLoans {v : Val} (h : v.isLLBC = Bool.true) :
    v.stripShrLoans.isLLBC = Bool.true := by
  induction v <;> simp_all [Val.stripShrLoans, Val.isLLBC]

theorem _root_.LeanDev.LLBC.CopyVal.to_stripShrLoans {v v' : Val} (h : CopyVal v v') :
    CopyVal v.stripShrLoans v' := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | ptr ℓ => exact .ptr ℓ
  | rawPtr bi off => exact .rawPtr bi off
  | sharedLoan _ ih => exact ih
  | loc _ ih => exact .loc ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

/-- Fractional slice accessor on `shrValCells q a v` for any copyable `.loanShr`-free value `v`. -/
theorem shrValCells_copy_acc {q : Qp} {a : PL.Addr} {v v' : Val}
    (hcopy : CopyVal v v')
    (hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    shrValCells q a v ⊢@{IProp GF}
      ∃ vs, ⌜vs.length = v.sizeof⌝ ∗
        HasValConcretizes v' vs ∗
        (a ↦slice{.own q} vs) ∗
        ((a ↦slice{.own q} vs) -∗ shrValCells q a v) := by
  induction hcopy generalizing a with
  | scalar l =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro Hc
    iexists [.lit (PL.compileLit l)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.lit (PL.compileLit l))).to_eq]
    iframe Hc
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iintro Hc; iexact Hc
  | rawPtr bi off =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro Hc
    iexists [.ptr ⟨bi, off⟩]
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.ptr ⟨bi, off⟩)).to_eq]
    iframe Hc
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iintro Hc; iexact Hc
  | sharedBorrow ℓ =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨%a', #Htok, Hptr⟩
    iexists [.ptr a']
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.ptr a')).to_eq]
    iframe Hptr
    isplit; · ipureintro; rfl
    isplit; · iexists a'; iframe Htok; ipureintro; rfl
    iintro Hptr; iexists a'; iframe Htok Hptr
  | ptr ℓ | loc _ _ =>
    dsimp only [shrValCells]
    iintro Hfalse; iexfalso; iexact Hfalse
  | sharedLoan _ _ =>
    simp [Val.hasNoLoanShr] at hnoShr
  | @sumLeft v₀ v₀' τ₁ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.false :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own q) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit; · ipureintro; simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]; omega
    isplit; · iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
    iintro ⟨Htag, Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hclose Hsl₀]
    · iapply Hclose $$ Hsl₀
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | @sumRight v₀ v₀' τ₀ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.true :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own q) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit; · ipureintro; simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]; omega
    isplit; · iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
    iintro ⟨Htag, Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hclose Hsl₀]
    · iapply Hclose $$ Hsl₀
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoanShr, Bool.and_eq_true] at hnoShr
    dsimp only [shrValCells, Val.sizeof, HasValConcretizes]
    iintro ⟨Hv₀, Hv₁⟩
    icases ih₀ hnoShr.1 $$ Hv₀ with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose₀⟩
    icases ih₁ hnoShr.2 $$ Hv₁ with ⟨%vs₁, %hlen₁, #Hvc₁, Hsl₁, Hclose₁⟩
    iexists (vs₀ ++ vs₁)
    rw [(PL.Iris.pointsToSlice_append a (.own q) vs₀ vs₁).to_eq, hlen₀]
    iframe Hsl₀ Hsl₁
    isplit; · ipureintro; simp [hlen₀, hlen₁]
    isplit; · iexists vs₀, vs₁; iframe Hvc₀ Hvc₁; ipureintro; rfl
    iintro ⟨Hsl₀, Hsl₁⟩
    isplitl [Hclose₀ Hsl₀]
    · iapply Hclose₀ $$ Hsl₀
    · iapply Hclose₁ $$ Hsl₁

/-- Fractional copy-load step directly on `shrValCells q a_root v_root` (`TWP`). -/
theorem twp_shrValCells_copy_load {q : Qp} {a_root a : PL.Addr} {v_root u v_copy : Val}
    {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasShrHoleAddr a_root v_root vh a -∗
    shrValCells q a_root v_root -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      shrValCells q a_root v_root -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Hha Hcells HΦ
  icases shrValCells_lookup_self_acc_at vh hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  icases shrValCells_copy_acc hcopy hnoShr $$ Hu with ⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  have hne : vs ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; have := u.sizeof_pos; omega
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  iapply HΦ $$ [//] [Hclose_v Hclose_u Hsl] Hvc
  iapply Hclose_v; iapply Hclose_u $$ Hsl

/-- Fractional copy-load step on a detached shared loan `ℓ ↦shr{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_copy_load {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root u v_copy : Val}
    {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (ℓ ↦shr{q} v_root) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  iapply (twp_shrValCells_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Hha Hcells
  iintro %vs %hlen Hcells #Hvc
  iapply HΦ $$ [//] [Hcells] Hvc
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells

/-- Fractional copy-load step on a detached shared loan `ℓ ↦shr{q} v_root` (`WP`, arbitrary mask `E`). -/
theorem wp_shr_copy_load {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root u v_copy : Val}
    {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    ▷ (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (ℓ ↦shr{q} v_root) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E {{ Φ }} := by
  iintro #Htok #Hha Hshr HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr
  iintro %vs %hlen Hshr #Hvc HΦ !>
  iapply HΦ $$ [//] Hshr Hvc

/-- Copy operand evaluation (`TWP`) through a detached fractional shared loan `ℓ ↦shr{q} v_root`. -/
theorem twp_shr_operand_copy {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root u v_copy : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ vs,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (ℓ ↦shr{q} v_root) -∗
        HasValConcretizes v_copy vs -∗
        Φ (.val vs)) }] -∗
    WP (toRuntimeOperand env (.copy p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr HΦ

/-- Copy operand evaluation (`WP`) through a detached fractional shared loan `ℓ ↦shr{q} v_root`. -/
theorem wp_shr_operand_copy {env : PL.Iris.VarEnv} {p : Place}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root u v_copy : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ vs,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (ℓ ↦shr{q} v_root) -∗
        HasValConcretizes v_copy vs -∗
        Φ (.val vs)) }} -∗
    WP (toRuntimeOperand env (.copy p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.wp_bind_fillItem (.load p.ty.sizeof))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr HΦ

private def listMaxAnon : List (RtLoc × Val) → Unnamed
  | [] => 0
  | (.anon u, _) :: xs => max (u + 1) (listMaxAnon xs)
  | (.block _, _) :: xs => listMaxAnon xs

private theorem anon_lt_listMaxAnon {xs : List (RtLoc × Val)} {u : Unnamed} {v : Val}
    (hmem : (RtLoc.anon u, v) ∈ xs) :
    u < listMaxAnon xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨loc, w⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · injection heq with hloc _
      cases hloc
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
    · cases loc with
      | anon u' => exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)
      | block _ => exact ih htl

/-- Deterministic fresh anonymous location identifier for `Ω : RtStateLLBC`. -/
def _root_.LeanDev.LLBC.Iris.RtStateLLBC.freshAnon (Ω : RtStateLLBC) : Unnamed :=
  listMaxAnon (Iris.Std.FiniteMap.toList (M := RtStateF) Ω)

theorem _root_.LeanDev.LLBC.Iris.RtStateLLBC.get?_freshAnon (Ω : RtStateLLBC) :
    Ω (.anon Ω.freshAnon) = none := by
  cases h : Ω (.anon Ω.freshAnon) with
  | none => rfl
  | some v =>
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := RtStateF) (m := Ω)
      (k := .anon Ω.freshAnon) (v := v)).mpr h
    exact False.elim (Nat.lt_irrefl _ (anon_lt_listMaxAnon hmem))

/-- Pure `LLBCInvWF` preservation when moving `u` from `vh` at `loc` (leaving `.bot τ`)
    to a fresh anonymous location `.anon u_anon`. -/
theorem LLBCInvWF.move_to_anon {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v_loc' u : Val} {vh : ValHole} {τ : Ty} {u_anon : Unnamed}
    (hget : Ω loc = some v_loc)
    (hlook : v_loc.lookup vh = some u)
    (hupd : v_loc.update vh (.bot τ) = some v_loc') :
    LLBCInvWF ((Ω.set loc v_loc').set (.anon u_anon) u) m_addr addrof :=
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget
  hwf.update_loc₂ (Val.update_isLLBC hisLLBC_loc rfl hupd) (Val.lookup_isLLBC hisLLBC_loc hlook)

theorem pointsToLoc_update {Ω : RtStateLLBC} {loc : RtLoc} {v : Val} (w : Val) :
    ⊢@{IProp GF} ((LLBCGS.locName GF) ↪●MAP Ω) -∗ (loc ↦llbc v) ==∗
      ((LLBCGS.locName GF) ↪●MAP (Ω.set loc w)) ∗ (loc ↦llbc w) := by
  unfold pointsToLoc RtStateLLBC.set
  iapply ghost_map_update w

theorem pointsToAnon_alloc {Ω : RtStateLLBC} {u : Unnamed} (v : Val)
    (hnone : Ω (.anon u) = none) :
    ⊢@{IProp GF} ((LLBCGS.locName GF) ↪●MAP Ω) ==∗
      ((LLBCGS.locName GF) ↪●MAP (Ω.set (.anon u) v)) ∗ (u ↦anon v) := by
  unfold pointsToAnon pointsToLoc RtStateLLBC.set
  iapply ghost_map_insert (.anon u) v hnone

/-- Move-operand load step (`TWP`): replaces `u` at `vh` with `.bot τ` and moves `u`
    to a fresh anonymous location `u_anon ↦anon u`. -/
theorem twp_operand_move_load {loc : RtLoc} {v_loc v_loc' u : Val}
    {vh : ValHole} {a : PL.Addr} {τ : Ty}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ) = some v_loc')
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    (∀ vs u_anon,
      ⌜vs.length = τ.sizeof⌝ -∗
      (loc ↦llbc v_loc') -∗
      (u_anon ↦anon u) -∗
      HasValConcretizes u vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) τ.sizeof) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    Val.update_sizeof_eq hlook hupd (by simp [Val.sizeof, hsz])
  have hcells_acc := ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
  unfold locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases valCellsOpt_lookup_addr_acc vh hlook hvh hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  icases valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, %hc, Hsl⟩, Hno⟩
  have hlen_sz : vs.length = τ.sizeof := hc.length_eq.trans hsz
  iapply (PL.Iris.twp_load hlen_sz hc.ne_nil) $$ Hsl
  iintro Hsl
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (RtLoc.anon u_anon) ≠ loc := by
    rintro heq; rw [← heq, hfresh] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [RtStateLLBC.set_ne _ _ hne, hfresh]
  imod (pointsToLoc_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (pointsToAnon_alloc u hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imod ownAddrMap_pin_valConcretizes hwf.addr_sound hc $$ Haddr with ⟨%m_addr', %haddr', Haddr', #Hvc⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt HΦ]
  · iexists ((Ω.set loc v_loc').set (.anon u_anon) u), m_addr', addrof
    have hwf' : LLBCInvWF ((Ω.set loc v_loc').set (.anon u_anon) u) m_addr' addrof :=
      ⟨(hwf.move_to_anon hget hlook hupd).loc_isLLBC, haddr'⟩
    iframe Hloc₂ Haddr'
    isplit
    · ipureintro; exact hwf'
    · iapply (ownStateCells_insert hfresh').mpr
      isplitl [Hno]
      · unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
        iframe Hno
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz
        iapply Hclose_v $$ %(.bot τ) %v_loc' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; iexists vs; iframe Hsl; ipureintro; exact hlen_sz
  · imodintro
    iapply HΦ $$ [//] Hloc_pt' Hanon_pt Hvc

/-- Move-operand load step (`WP`). -/
theorem wp_operand_move_load {loc : RtLoc} {v_loc v_loc' u : Val}
    {vh : ValHole} {a : PL.Addr} {τ : Ty}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ) = some v_loc')
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    ▷ (∀ vs u_anon,
      ⌜vs.length = τ.sizeof⌝ -∗
      (loc ↦llbc v_loc') -∗
      (u_anon ↦anon u) -∗
      HasValConcretizes u vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) τ.sizeof) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_operand_move_load hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hloc_pt
  iintro %vs %u_anon %hlen Hloc_pt' Hanon_pt #Hvc HΦ !>
  iapply HΦ $$ [//] Hloc_pt' Hanon_pt Hvc

/-- Move operand evaluation (`TWP`): `.move p` replaces `u` at `p` with `.bot p.ty`
    and moves `u` into a fresh anonymous location `u_anon ↦anon u`. -/
theorem twp_operand_move {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc v_loc' u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot p.ty) = some v_loc')
    (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ vs u_anon,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (loc ↦llbc v_loc') -∗
        (u_anon ↦anon u) -∗
        HasValConcretizes u vs -∗
        Φ (.val vs)) }] -∗
    WP (toRuntimeOperand env (.move p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_move]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_operand_move_load hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Move operand evaluation (`WP`): `.move p` replaces `u` at `p` with `.bot p.ty`
    and moves `u` into a fresh anonymous location `u_anon ↦anon u`. -/
theorem wp_operand_move {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc v_loc' u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot p.ty) = some v_loc')
    (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ vs u_anon,
        ⌜vs.length = p.ty.sizeof⌝ -∗
        (loc ↦llbc v_loc') -∗
        (u_anon ↦anon u) -∗
        HasValConcretizes u vs -∗
        Φ (.val vs)) }} -∗
    WP (toRuntimeOperand env (.move p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_move]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.load p.ty.sizeof))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_operand_move_load hsub hlook hloan hupd hsz hnotShr) $$ Hinv Hha Hloc_pt HΦ

/-- Left sum constructor operand (`TWP`): `.left op τ₁` evaluates `op` to `vs₀` and pads with `.bot`. -/
theorem twp_operand_left {env : PL.Iris.VarEnv} {op : Operand} {τ₁ : Ty}
    {v : Val} {vs₀ : PL.PLVal} (hsz : v.sizeof = (PL.compileOperand op).sizeof) :
    WP (toRuntimeOperand env op) @ s; E [{ w,
      ⌜w = .val vs₀⌝ ∗
      HasValConcretizes v vs₀ ∗
      (HasValConcretizes (.left v τ₁) (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
        Φ (.val (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_left]
  let pad := (PL.compileOperand op).sumPad τ₁.sizeof
  have hpad : pad.length = τ₁.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.false])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.false]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val pad))))
  iapply twp.wand $$ Hop
  iintro %w ⟨%hw, #Hvc, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Left sum constructor operand (`WP`): `.left op τ₁` evaluates `op` to `vs₀` and pads with `.bot`. -/
theorem wp_operand_left {env : PL.Iris.VarEnv} {op : Operand} {τ₁ : Ty}
    {v : Val} {vs₀ : PL.PLVal} (hsz : v.sizeof = (PL.compileOperand op).sizeof) :
    WP (toRuntimeOperand env op) @ s; E {{ w,
      ⌜w = .val vs₀⌝ ∗
      HasValConcretizes v vs₀ ∗
      ▷ ▷ (HasValConcretizes (.left v τ₁) (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
        Φ (.val (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }} ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_left]
  let pad := (PL.compileOperand op).sumPad τ₁.sizeof
  have hpad : pad.length = τ₁.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.false])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.wp_bind_fillItem (.splatR [.false]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.splatL (.val (.val pad))))
  iapply wp_wand $$ Hop
  iintro %w ⟨%hw, #Hvc, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_splat
  iintro !>
  iapply PL.Iris.wp_splat
  iintro !>
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Right sum constructor operand (`TWP`): `.right op τ₀` evaluates `op` to `vs₀` and pads with `.bot`. -/
theorem twp_operand_right {env : PL.Iris.VarEnv} {op : Operand} {τ₀ : Ty}
    {v : Val} {vs₀ : PL.PLVal} (hsz : v.sizeof = (PL.compileOperand op).sizeof) :
    WP (toRuntimeOperand env op) @ s; E [{ w,
      ⌜w = .val vs₀⌝ ∗
      HasValConcretizes v vs₀ ∗
      (HasValConcretizes (.right v τ₀) (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
        Φ (.val (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_right]
  let pad := (PL.compileOperand op).sumPad τ₀.sizeof
  have hpad : pad.length = τ₀.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.true])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.true]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val pad))))
  iapply twp.wand $$ Hop
  iintro %w ⟨%hw, #Hvc, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Right sum constructor operand (`WP`): `.right op τ₀` evaluates `op` to `vs₀` and pads with `.bot`. -/
theorem wp_operand_right {env : PL.Iris.VarEnv} {op : Operand} {τ₀ : Ty}
    {v : Val} {vs₀ : PL.PLVal} (hsz : v.sizeof = (PL.compileOperand op).sizeof) :
    WP (toRuntimeOperand env op) @ s; E {{ w,
      ⌜w = .val vs₀⌝ ∗
      HasValConcretizes v vs₀ ∗
      ▷ ▷ (HasValConcretizes (.right v τ₀) (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
        Φ (.val (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }} ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_right]
  let pad := (PL.compileOperand op).sumPad τ₀.sizeof
  have hpad : pad.length = τ₀.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.true])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.wp_bind_fillItem (.splatR [.true]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.splatL (.val (.val pad))))
  iapply wp_wand $$ Hop
  iintro %w ⟨%hw, #Hvc, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_splat
  iintro !>
  iapply PL.Iris.wp_splat
  iintro !>
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Pair constructor operand (`TWP`): `.pair op₀ op₁` evaluates `op₀` and `op₁` left-to-right and concatenates. -/
theorem twp_operand_pair {env : PL.Iris.VarEnv} {op₀ op₁ : Operand}
    {v₀ v₁ : Val} {vs₀ vs₁ : PL.PLVal} :
    WP (toRuntimeOperand env op₀) @ s; E [{ w₀,
      ⌜w₀ = .val vs₀⌝ ∗
      HasValConcretizes v₀ vs₀ ∗
      WP (toRuntimeOperand env op₁) @ s; E [{ w₁,
        ⌜w₁ = .val vs₁⌝ ∗
        HasValConcretizes v₁ vs₁ ∗
        (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗
          Φ (.val (vs₀ ++ vs₁))) }] }] ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_pair]
  rw [← show (PL.Iris.EctxItem.splatL (toRuntimeOperand env op₁)).fillItem (toRuntimeOperand env op₀) =
      .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁) from rfl]
  iintro Hop₀
  iapply (PL.Iris.twp_bind_fillItem (.splatL (toRuntimeOperand env op₁)))
  iapply twp.wand $$ Hop₀
  iintro %w₀ ⟨%hw₀, #Hvc₀, Hop₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.splatR vs₀).fillItem (toRuntimeOperand env op₁) =
      .splat (.val (.val vs₀)) (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR vs₀))
  iapply twp.wand $$ Hop₁
  iintro %w₁ ⟨%hw₁, #Hvc₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, vs₁
  iframe Hvc₀ Hvc₁
  ipureintro; rfl

/-- Pair constructor operand (`WP`): `.pair op₀ op₁` evaluates `op₀` and `op₁` left-to-right and concatenates. -/
theorem wp_operand_pair {env : PL.Iris.VarEnv} {op₀ op₁ : Operand}
    {v₀ v₁ : Val} {vs₀ vs₁ : PL.PLVal} :
    WP (toRuntimeOperand env op₀) @ s; E {{ w₀,
      ⌜w₀ = .val vs₀⌝ ∗
      HasValConcretizes v₀ vs₀ ∗
      WP (toRuntimeOperand env op₁) @ s; E {{ w₁,
        ⌜w₁ = .val vs₁⌝ ∗
        HasValConcretizes v₁ vs₁ ∗
        ▷ (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗
          Φ (.val (vs₀ ++ vs₁))) }} }} ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeOperand_pair]
  rw [← show (PL.Iris.EctxItem.splatL (toRuntimeOperand env op₁)).fillItem (toRuntimeOperand env op₀) =
      .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁) from rfl]
  iintro Hop₀
  iapply (PL.Iris.wp_bind_fillItem (.splatL (toRuntimeOperand env op₁)))
  iapply wp_wand $$ Hop₀
  iintro %w₀ ⟨%hw₀, #Hvc₀, Hop₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.splatR vs₀).fillItem (toRuntimeOperand env op₁) =
      .splat (.val (.val vs₀)) (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.splatR vs₀))
  iapply wp_wand $$ Hop₁
  iintro %w₁ ⟨%hw₁, #Hvc₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_splat
  iintro !>
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, vs₁
  iframe Hvc₀ Hvc₁
  ipureintro; rfl

end OperandRules

/-! ## Section 4: Rvalue Proof Rules (`toRuntimeRval`) -/

section RvalRules

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

/-- Operand coercion rvalue (`TWP`): `toRuntimeRval env (.op o) = toRuntimeOperand env o`. -/
theorem twp_rval_op {env : PL.Iris.VarEnv} {o : Operand} :
    WP (toRuntimeOperand env o) @ s; E [{ Φ }] ⊢
      WP (toRuntimeRval env (.op o)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_op]; iintro $

/-- Operand coercion rvalue (`WP`): `toRuntimeRval env (.op o) = toRuntimeOperand env o`. -/
theorem wp_rval_op {env : PL.Iris.VarEnv} {o : Operand} :
    WP (toRuntimeOperand env o) @ s; E {{ Φ }} ⊢
      WP (toRuntimeRval env (.op o)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_op]; iintro $

/-- Unary operator rvalue (`TWP`): `.unop uop o` evaluates `o` to `.int n` and steps to `evalUnOp (compileUnOp uop) n`. -/
theorem twp_rval_unop {env : PL.Iris.VarEnv} {uop : UnOp} {o : Operand} {n : Int} :
    WP (toRuntimeOperand env o) @ s; E [{ w,
      ⌜w = .val (.int n)⌝ ∗
      Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }] ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_unop]
  rw [← show (PL.Iris.EctxItem.unop (PL.compileUnOp uop)).fillItem (toRuntimeOperand env o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) from rfl]
  iintro Ho
  iapply (PL.Iris.twp_bind_fillItem (.unop (PL.compileUnOp uop)))
  iapply twp.wand $$ Ho
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_unop $$ HΦ

/-- Unary operator rvalue (`WP`): `.unop uop o` evaluates `o` to `.int n` and steps to `evalUnOp (compileUnOp uop) n`. -/
theorem wp_rval_unop {env : PL.Iris.VarEnv} {uop : UnOp} {o : Operand} {n : Int} :
    WP (toRuntimeOperand env o) @ s; E {{ w,
      ⌜w = .val (.int n)⌝ ∗
      ▷ Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }} ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_unop]
  rw [← show (PL.Iris.EctxItem.unop (PL.compileUnOp uop)).fillItem (toRuntimeOperand env o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) from rfl]
  iintro Ho
  iapply (PL.Iris.wp_bind_fillItem (.unop (PL.compileUnOp uop)))
  iapply wp_wand $$ Ho
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_unop $$ HΦ

/-- Binary operator rvalue (`TWP`): `.binop bop o₀ o₁` evaluates `o₀` and `o₁` to `.int n₀` and `.int n₁`,
    then steps to `evalBinOp (compileBinOp bop) n₀ n₁`. -/
theorem twp_rval_binop {env : PL.Iris.VarEnv} {bop : BinOp} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    WP (toRuntimeOperand env o₀) @ s; E [{ w₀,
      ⌜w₀ = .val (.int n₀)⌝ ∗
      WP (toRuntimeOperand env o₁) @ s; E [{ w₁,
        ⌜w₁ = .val (.int n₁)⌝ ∗
        Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }] }] ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_binop]
  rw [← show (PL.Iris.EctxItem.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)).fillItem
        (toRuntimeOperand env o₀) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) from rfl]
  iintro Ho₀
  iapply (PL.Iris.twp_bind_fillItem (.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)))
  iapply twp.wand $$ Ho₀
  iintro %w₀ ⟨%hw₀, Ho₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR (PL.compileBinOp bop) (.int n₀)).fillItem
        (toRuntimeOperand env o₁) =
      .binop (PL.compileBinOp bop) (.val (.val (.int n₀))) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR (PL.compileBinOp bop) (.int n₀)))
  iapply twp.wand $$ Ho₁
  iintro %w₁ ⟨%hw₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop $$ HΦ

/-- Binary operator rvalue (`WP`): `.binop bop o₀ o₁` evaluates `o₀` and `o₁` to `.int n₀` and `.int n₁`,
    then steps to `evalBinOp (compileBinOp bop) n₀ n₁`. -/
theorem wp_rval_binop {env : PL.Iris.VarEnv} {bop : BinOp} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    WP (toRuntimeOperand env o₀) @ s; E {{ w₀,
      ⌜w₀ = .val (.int n₀)⌝ ∗
      WP (toRuntimeOperand env o₁) @ s; E {{ w₁,
        ⌜w₁ = .val (.int n₁)⌝ ∗
        ▷ Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }} }} ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_binop]
  rw [← show (PL.Iris.EctxItem.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)).fillItem
        (toRuntimeOperand env o₀) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) from rfl]
  iintro Ho₀
  iapply (PL.Iris.wp_bind_fillItem (.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)))
  iapply wp_wand $$ Ho₀
  iintro %w₀ ⟨%hw₀, Ho₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR (PL.compileBinOp bop) (.int n₀)).fillItem
        (toRuntimeOperand env o₁) =
      .binop (PL.compileBinOp bop) (.val (.val (.int n₀))) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.binopR (PL.compileBinOp bop) (.int n₀)))
  iapply wp_wand $$ Ho₁
  iintro %w₁ ⟨%hw₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_binop $$ HΦ

/-- Helper for `.proj (toRuntimePlace env p) 0` (used by `mutBorrow`, `sharedBorrow`, `reservedBorrow`, `rawPtr`) in `TWP`. -/
theorem twp_place_proj_zero {env : PL.Iris.VarEnv} {p : Place} {a : PL.Addr} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗ |={E}=> Φ (.val [.ptr a]) }] ⊢
      WP (PL.Iris.Expr.proj (toRuntimePlace env p) 0) @ s; E [{ Φ }] := by
  rw [← show (PL.Iris.EctxItem.proj 0).fillItem (toRuntimePlace env p) =
      .proj (toRuntimePlace env p) 0 from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.proj 0))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply twp.twp_fupd
  iapply PL.Iris.twp_proj
  rw [PL.Addr.shift_zero a]
  iexact HΦ

/-- Helper for `.proj (toRuntimePlace env p) 0` (used by `mutBorrow`, `sharedBorrow`, `reservedBorrow`, `rawPtr`) in `WP`. -/
theorem wp_place_proj_zero {env : PL.Iris.VarEnv} {p : Place} {a : PL.Addr} :
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗ ▷ |={E}=> Φ (.val [.ptr a]) }} ⊢
      WP (PL.Iris.Expr.proj (toRuntimePlace env p) 0) @ s; E {{ Φ }} := by
  rw [← show (PL.Iris.EctxItem.proj 0).fillItem (toRuntimePlace env p) =
      .proj (toRuntimePlace env p) 0 from rfl]
  iintro Hp
  iapply (PL.Iris.wp_bind_fillItem (.proj 0))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply wp_fupd
  iapply PL.Iris.wp_proj
  iintro !>
  rw [PL.Addr.shift_zero a]
  iexact HΦ

/-! ### Borrow Creation Rvalue Rules -/

/-- Pure `LLBCInvWF` preservation when creating a fresh mutable borrow `.borrowMut ℓ u` at `.anon u_anon`
    and replacing `u` at `vh` in `loc` with `.loanMut ℓ τ`. -/
theorem LLBCInvWF.mutBorrow_fresh {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v_loc' u : Val} {vh : ValHole} {τ : Ty} {u_anon : Unnamed} {a : PL.Addr}
    (hget : Ω loc = some v_loc)
    (hlook : v_loc.lookup vh = some u)
    (hupd : v_loc.update vh (.loanMut (freshLoan Ω m_addr) τ) = some v_loc') :
    let ℓ := freshLoan Ω m_addr
    let addrof' : Loan → PL.Addr := fun ℓ' => if ℓ' = ℓ then a else addrof ℓ'
    LLBCInvWF ((Ω.set loc v_loc').set (.anon u_anon) (.borrowMut ℓ u)) m_addr addrof' := by
  intro ℓ addrof'
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget
  have hisLLBC_u := Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' := Val.update_isLLBC hisLLBC_loc rfl hupd
  refine ⟨?_, fun ℓ' a' hget_a' => ?_⟩
  · exact (hwf.update_loc₂ (v₂' := .borrowMut ℓ u) hisLLBC_loc' hisLLBC_u).loc_isLLBC
  · have hne_ℓ : ℓ' ≠ ℓ := by
      rintro rfl; rw [freshLoan_addr_none Ω m_addr] at hget_a'; cases hget_a'
    simp only [addrof', hne_ℓ, ↓reduceIte]
    exact hwf.addr_sound ℓ' a' hget_a'

/-- Helper for constructing `locCells` of `.borrowMut ℓ u` at an anonymous location. -/
theorem locCells_anon_borrowMut {addrof : Loan → PL.Addr} {u_anon : Unnamed}
    {ℓ : Loan} {u : Val} {a : PL.Addr} (ha : addrof ℓ = a) :
    valCells addrof a u ⊢@{IProp GF} locCells addrof (.anon u_anon) (.borrowMut ℓ u) := by
  dsimp only [locCells, locSizeTok, RtLoc.toAddr?, valCellsOpt, valCellsNoAddr]
  rw [ha]
  iintro Hu
  iframe Hu

/-- Basic update (`==∗`) on `LLBCInvBody` to create a fresh mutable borrow `.borrowMut ℓ u`. -/
theorem llbcInvBody_mutBorrow
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {τ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc v_loc)) ==∗
      LLBCInvBody ∗
      (∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (u_anon ↦anon (.borrowMut ℓ u)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a]) := by
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ ⟨#Hha, Hloc_pt⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  let ℓ := freshLoan Ω m_addr
  let u_anon := Ω.freshAnon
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
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf_a' $$ Haddr Hha with %hvh
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook (.loanMut ℓ τ)
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    Val.update_sizeof_eq hlook hupd (by simp [Val.sizeof, hsz])
  have hcells_acc := ownStateCells_insert_acc (GF := GF) (addrof := addrof') hget
  unfold locCells at hcells_acc
  icases hcells_acc $$ Hcells' with ⟨⟨Hsz, Hv⟩, Hclose_s⟩
  icases valCellsOpt_lookup_addr_acc vh hlook hvh hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  have hfresh_anon : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (RtLoc.anon u_anon) ≠ loc := by
    rintro heq; rw [← heq, hfresh_anon] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [RtStateLLBC.set_ne _ _ hne, hfresh_anon]
  imod (pointsToLoc_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (pointsToAnon_alloc (.borrowMut ℓ u) hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  have ha_eq : addrof' ℓ = a := by simp [addrof']
  have hpin_lem := ownAddrMap_pin (GF := GF) hwf_a' ℓ
  rw [ha_eq] at hpin_lem
  imod hpin_lem $$ Haddr with ⟨%m_addr', %hpin, Haddr', #Htok⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt]
  · iexists ((Ω.set loc v_loc').set (.anon u_anon) (.borrowMut ℓ u)), m_addr', addrof'
    have hwf_base := hwf.mutBorrow_fresh (u_anon := u_anon) (a := a) hget hlook hupd
    iframe Hloc₂ Haddr'
    isplit
    · ipureintro; exact ⟨hwf_base.loc_isLLBC, hpin.1⟩
    · iapply (ownStateCells_insert hfresh').mpr
      isplitl [Hu]
      · iapply (locCells_anon_borrowMut ha_eq) $$ Hu
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz
        iapply Hclose_v $$ %(.loanMut ℓ τ) %v_loc' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [valCells]; ipureintro; exact ha_eq
  · iexists ℓ, u_anon, v_loc'
    iframe Hloc_pt' Hanon_pt Htok
    isplit; · ipureintro; exact hupd
    dsimp only [HasValConcretizes]
    iexists a; iframe Htok; ipureintro; rfl

/-- Ghost update (`={E}=∗`) under `LLBCInv` to create a fresh mutable borrow `.borrowMut ℓ u`. -/
theorem llbcInv_mutBorrow (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {τ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc v_loc)) ={E}=∗
      ∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (u_anon ↦anon (.borrowMut ℓ u)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a] :=
  llbcInv_open hsub (llbcInvBody_mutBorrow hlook hsz hnotShr)

/-- Mutable borrow rvalue (`TWP`): `.mutBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh mutable borrow `.borrowMut ℓ u` at `.anon u_anon` and `.loanMut ℓ p.ty` at `vh`,
    and steps to `.val [.ptr a]`. -/
theorem twp_rval_mutBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ p.ty) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (u_anon ↦anon (.borrowMut ℓ u)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.mutBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_mutBorrow]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod (llbcInv_mutBorrow hsub hlook hsz hnotShr) $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hanon_pt Htok Hvc

/-- Mutable borrow rvalue (`WP`): `.mutBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh mutable borrow `.borrowMut ℓ u` at `.anon u_anon` and `.loanMut ℓ p.ty` at `vh`,
    and steps to `.val [.ptr a]`. -/
theorem wp_rval_mutBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = p.ty.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ p.ty) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (u_anon ↦anon (.borrowMut ℓ u)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.mutBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_mutBorrow]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod (llbcInv_mutBorrow hsub hlook hsz hnotShr) $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hanon_pt Htok Hvc

/-- Helper for choosing between `.borrowShr ℓ` (`isRes = false`) and `.borrowRes ℓ` (`isRes = true`). -/
def borrowShrResVal : Bool → Loan → Val
  | false, ℓ => .borrowShr ℓ
  | true,  ℓ => .borrowRes ℓ

theorem locCells_anon_borrowShrRes {addrof : Loan → PL.Addr} (isRes : Bool)
    (u_anon : Unnamed) (ℓ : Loan) :
    ⊢@{IProp GF} locCells addrof (.anon u_anon) (borrowShrResVal isRes ℓ) := by
  cases isRes <;>
    (dsimp only [borrowShrResVal, locCells, locSizeTok, RtLoc.toAddr?, valCellsOpt, valCellsNoAddr];
     ipureintro; exact ⟨trivial, trivial⟩)

theorem hasValConcretizes_borrowShrRes (isRes : Bool) (ℓ : Loan) (a : PL.Addr) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  cases isRes <;>
    (dsimp only [borrowShrResVal, HasValConcretizes];
     iintro Htok; iexists a; iframe Htok; ipureintro; rfl)

/-- Allocate a fresh anonymous shared/reserved borrow `u_anon ↦anon (borrowShrResVal isRes ℓ)`
    from a persistent `ℓ ↦addr a` token (0 physical cell transfers). -/
theorem llbcInv_alloc_borrowShrRes (isRes : Bool) (hsub : ↑llbcN ⊆ E) {ℓ : Loan} {a : PL.Addr} :
    ⊢@{IProp GF} LLBCInv -∗ (ℓ ↦addr a) ={E}=∗
      ∃ u_anon,
        (u_anon ↦anon (borrowShrResVal isRes ℓ)) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  refine llbcInv_open hsub ?_
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Htok
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hisLLBC_bor : (borrowShrResVal isRes ℓ).isLLBC = Bool.true := by cases isRes <;> rfl
  imod (pointsToAnon_alloc (borrowShrResVal isRes ℓ) hfresh) $$ Hloc with ⟨Hloc', Hanon_pt⟩
  imodintro
  isplitr [Hanon_pt]
  · iexists (Ω.set (.anon u_anon) (borrowShrResVal isRes ℓ)), m_addr, addrof
    iframe Hloc' Haddr
    isplit; · ipureintro; exact hwf.update_loc hisLLBC_bor
    iapply (ownStateCells_insert hfresh).mpr
    iframe Hcells
    iapply locCells_anon_borrowShrRes
  · iexists u_anon
    iframe Hanon_pt
    iapply (hasValConcretizes_borrowShrRes isRes ℓ a) $$ Htok

/-- Ghost update (`={E}=∗`) under `LLBCInv` to create a fresh shared or reserved borrow,
    detaching full value ownership `ℓ ↦shr u` outside `LLBCInv`. -/
theorem llbcInv_sharedReservedBorrow (isRes : Bool) (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc v_loc)) ={E}=∗
      ∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (ℓ ↦shr u) ∗
        (u_anon ↦anon (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  iintro #Hinv ⟨#Hha, Hloc_pt⟩
  imod (llbcInv_create_shr_loan hsub hlook hnotShr) $$ Hinv Hha Hloc_pt with
    ⟨%ℓ, %v_loc', %hupd, Hloc_pt', #Htok, Hshr⟩
  imod (llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iexists ℓ, u_anon, v_loc'
  iframe Hloc_pt' Hshr Hanon_pt Htok Hvc
  ipureintro; exact hupd

/-- Ghost update (`={E}=∗`) under `LLBCInv` reusing an existing shared loan `.loanShr ℓ u₀`
    at `(loc, vh)` (0 cell transfers, works for any `dq : DFrac`). -/
theorem llbcInv_sharedReservedBorrow_reuse (isRes : Bool) (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc{dq} v_loc)) ={E}=∗
      ∃ u_anon,
        (loc ↦llbc{dq} v_loc) ∗
        (u_anon ↦anon (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  iintro #Hinv Hpre
  imod (llbcInv_loanShr_addr hsub hlook hnotShr) $$ Hinv Hpre with ⟨Hloc_pt, #Htok⟩
  imod (llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iexists u_anon
  iframe Hloc_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue (`TWP`, fresh loan case): `.sharedBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh shared loan `.loanShr ℓ u` at `vh` with detached `ℓ ↦shr u` and `.borrowShr ℓ` at `.anon u_anon`,
    and steps to `.val [.ptr a]`. -/
theorem twp_rval_sharedBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (ℓ ↦shr u) -∗
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_sharedReservedBorrow (GF := GF) false hsub (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue (`WP`, fresh loan case): `.sharedBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh shared loan `.loanShr ℓ u` at `vh` with detached `ℓ ↦shr u` and `.borrowShr ℓ` at `.anon u_anon`,
    and steps to `.val [.ptr a]`. -/
theorem wp_rval_sharedBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (ℓ ↦shr u) -∗
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_sharedReservedBorrow (GF := GF) false hsub (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue (`TWP`, fresh loan case): `.reservedBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh shared loan `.loanShr ℓ u` at `vh` with detached `ℓ ↦shr u` and `.borrowRes ℓ` at `.anon u_anon`,
    and steps to `.val [.ptr a]`. -/
theorem twp_rval_reservedBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (ℓ ↦shr u) -∗
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_sharedReservedBorrow (GF := GF) true hsub (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue (`WP`, fresh loan case): `.reservedBorrow p` evaluates `p` to `.val [.ptr a]`,
    creates a fresh shared loan `.loanShr ℓ u` at `vh` with detached `ℓ ↦shr u` and `.borrowRes ℓ` at `.anon u_anon`,
    and steps to `.val [.ptr a]`. -/
theorem wp_rval_reservedBorrow {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
        (loc ↦llbc v_loc') -∗
        (ℓ ↦shr u) -∗
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_sharedReservedBorrow (GF := GF) true hsub (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv [Hloc_pt] with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue reusing an existing `.loanShr ℓ u₀` (`TWP`, 0 cell transfers). -/
theorem twp_rval_sharedBorrow_reuse {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ u_anon,
        (loc ↦llbc{dq} v_loc) -∗
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_sharedReservedBorrow_reuse (GF := GF) false hsub (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv [Hloc_pt] with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue reusing an existing `.loanShr ℓ u₀` (`WP`, 0 cell transfers). -/
theorem wp_rval_sharedBorrow_reuse {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ u_anon,
        (loc ↦llbc{dq} v_loc) -∗
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_sharedReservedBorrow_reuse (GF := GF) false hsub (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv [Hloc_pt] with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue reusing an existing `.loanShr ℓ u₀` (`TWP`, 0 cell transfers). -/
theorem twp_rval_reservedBorrow_reuse {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ u_anon,
        (loc ↦llbc{dq} v_loc) -∗
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_sharedReservedBorrow_reuse (GF := GF) true hsub (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv [Hloc_pt] with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue reusing an existing `.loanShr ℓ u₀` (`WP`, 0 cell transfers). -/
theorem wp_rval_reservedBorrow_reuse {env : PL.Iris.VarEnv} {p : Place}
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ u_anon,
        (loc ↦llbc{dq} v_loc) -∗
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        (ℓ ↦addr a) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_sharedReservedBorrow_reuse (GF := GF) true hsub (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Hha Hloc_pt Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv [Hloc_pt] with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  · iframe Hha Hloc_pt
  imodintro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Modular shared reborrow rvalue directly from `ℓ ↦addr a` (`TWP`, no `loc ↦llbc` needed). -/
theorem twp_rval_sharedBorrow_addr {env : PL.Iris.VarEnv} {p : Place}
    {ℓ : Loan} {a : PL.Addr} (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (ℓ ↦addr a) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ u_anon,
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_alloc_borrowShrRes (GF := GF) false hsub (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Htok Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

/-- Modular shared reborrow rvalue directly from `ℓ ↦addr a` (`WP`, no `loc ↦llbc` needed). -/
theorem wp_rval_sharedBorrow_addr {env : PL.Iris.VarEnv} {p : Place}
    {ℓ : Loan} {a : PL.Addr} (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (ℓ ↦addr a) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ u_anon,
        (u_anon ↦anon (.borrowShr ℓ)) -∗
        HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.sharedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_sharedBorrow]
  have hlem := llbcInv_alloc_borrowShrRes (GF := GF) false hsub (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Htok Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

/-- Modular reserved reborrow rvalue directly from `ℓ ↦addr a` (`TWP`, no `loc ↦llbc` needed). -/
theorem twp_rval_reservedBorrow_addr {env : PL.Iris.VarEnv} {p : Place}
    {ℓ : Loan} {a : PL.Addr} (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (ℓ ↦addr a) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      (∀ u_anon,
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }] -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_alloc_borrowShrRes (GF := GF) true hsub (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Htok Hp
  iapply twp_place_proj_zero
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  imod hlem $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

/-- Modular reserved reborrow rvalue directly from `ℓ ↦addr a` (`WP`, no `loc ↦llbc` needed). -/
theorem wp_rval_reservedBorrow_addr {env : PL.Iris.VarEnv} {p : Place}
    {ℓ : Loan} {a : PL.Addr} (hsub : ↑llbcN ⊆ E) :
    LLBCInv -∗
    (ℓ ↦addr a) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ (∀ u_anon,
        (u_anon ↦anon (.borrowRes ℓ)) -∗
        HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
        Φ (.val [.ptr a])) }} -∗
    WP (toRuntimeRval env (.reservedBorrow p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeRval_reservedBorrow]
  have hlem := llbcInv_alloc_borrowShrRes (GF := GF) true hsub (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iintro #Hinv #Htok Hp
  iapply wp_place_proj_zero
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  isplit; · ipureintro; exact hw
  iintro !>
  imod hlem $$ Hinv Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

end RvalRules

/-! ## Section 5: Statement Proof Rules (`toRuntimeStmt`) -/

section StmtRules

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

/-- `Stmt.skip` (`TWP`): evaluates immediately to `.unit`. -/
theorem twp_skip {env : PL.Iris.VarEnv} :
    Φ .unit ⊢ WP (toRuntimeStmt env .skip) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_skip]; exact PL.Iris.twp_val

/-- `Stmt.skip` (`WP`): evaluates immediately to `.unit`. -/
theorem wp_skip {env : PL.Iris.VarEnv} :
    Φ .unit ⊢ WP (toRuntimeStmt env .skip) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_skip]; exact PL.Iris.wp_val

/-- `Stmt.ret` (`TWP`): evaluates immediately to `.eff .ret`. -/
theorem twp_ret {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ WP (toRuntimeStmt env .ret) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_ret]; exact PL.Iris.twp_val

/-- `Stmt.ret` (`WP`): evaluates immediately to `.eff .ret`. -/
theorem wp_ret {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ WP (toRuntimeStmt env .ret) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_ret]; exact PL.Iris.wp_val

/-- `Stmt.panic` (`TWP`): evaluates immediately to `.eff .panic`. -/
theorem twp_panic {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ WP (toRuntimeStmt env .panic) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_panic]; exact PL.Iris.twp_val

/-- `Stmt.panic` (`WP`): evaluates immediately to `.eff .panic`. -/
theorem wp_panic {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ WP (toRuntimeStmt env .panic) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_panic]; exact PL.Iris.wp_val

/-- `Stmt.brk i` (`TWP`): evaluates immediately to `.eff (.brk i)`. -/
theorem twp_brk {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ WP (toRuntimeStmt env (.brk i)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_brk]; exact PL.Iris.twp_val

/-- `Stmt.brk i` (`WP`): evaluates immediately to `.eff (.brk i)`. -/
theorem wp_brk {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ WP (toRuntimeStmt env (.brk i)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_brk]; exact PL.Iris.wp_val

/-- `Stmt.cont i` (`TWP`): evaluates immediately to `.eff (.cont i)`. -/
theorem twp_cont {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ WP (toRuntimeStmt env (.cont i)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_cont]; exact PL.Iris.twp_val

/-- `Stmt.cont i` (`WP`): evaluates immediately to `.eff (.cont i)`. -/
theorem wp_cont {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ WP (toRuntimeStmt env (.cont i)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_cont]; exact PL.Iris.wp_val

/-- `Stmt.seq s₀ s₁` (`TWP`): sequential composition with upward effect bubbling. -/
theorem twp_seq {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    WP (toRuntimeStmt env s₀) @ s; E [{ w,
      match w with
      | .val _ => WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]
      | .eff eff => Φ (.eff eff) }] ⊢
      WP (toRuntimeStmt env (.seq s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_seq]; exact PL.Iris.twp_seq

/-- `Stmt.seq s₀ s₁` (`WP`): sequential composition with upward effect bubbling. -/
theorem wp_seq {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    WP (toRuntimeStmt env s₀) @ s; E {{ w,
      match w with
      | .val _ => ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}
      | .eff eff => ▷ Φ (.eff eff) }} ⊢
      WP (toRuntimeStmt env (.seq s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_seq]; exact PL.Iris.wp_seq

/-- `Stmt.ite cond s₀ s₁` true branch (`TWP`): `cond` evaluates to `.val (.int n)` with `n ≠ 0`. -/
theorem twp_ite_true {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} {n : Int}
    (hne : n ≠ 0) :
    WP (toRuntimeOperand env cond) @ s; E [{ w,
      ⌜w = .val (.int n)⌝ ∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }] }] ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply twp.wand $$ Hc
  iintro %w ⟨%hw, Hs₀⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.twp_ite_true hne) $$ Hs₀

/-- `Stmt.ite cond s₀ s₁` true branch (`WP`): `cond` evaluates to `.val (.int n)` with `n ≠ 0`. -/
theorem wp_ite_true {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} {n : Int}
    (hne : n ≠ 0) :
    WP (toRuntimeOperand env cond) @ s; E {{ w,
      ⌜w = .val (.int n)⌝ ∗ ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }} }} ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply wp_wand $$ Hc
  iintro %w ⟨%hw, Hs₀⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_ite_true hne) $$ Hs₀

/-- `Stmt.ite cond s₀ s₁` false branch (`TWP`): `cond` evaluates to `.val (.int 0)`. -/
theorem twp_ite_false {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    WP (toRuntimeOperand env cond) @ s; E [{ w,
      ⌜w = .val (.int 0)⌝ ∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }] }] ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply twp.wand $$ Hc
  iintro %w ⟨%hw, Hs₁⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_ite_false $$ Hs₁

/-- `Stmt.ite cond s₀ s₁` false branch (`WP`): `cond` evaluates to `.val (.int 0)`. -/
theorem wp_ite_false {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    WP (toRuntimeOperand env cond) @ s; E {{ w,
      ⌜w = .val (.int 0)⌝ ∗ ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} }} ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply wp_wand $$ Hc
  iintro %w ⟨%hw, Hs₁⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.wp_ite_false $$ Hs₁

/-- Sum-left tag load step (`TWP`). -/
theorem twp_sum_tag_left {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₁ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ((loc ↦llbc{dq} v_loc) -∗ Φ (.val [.false])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  have hacc := valCellsOpt_lookup_self_acc (GF := GF) vh hlook hvh hnotShr
  simp only [valCells_left] at hacc
  icases hacc $$ Hv with ⟨⟨Htag, Hv_rest⟩, Hclose_v⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  imodintro
  isplitr [Hloc_pt HΦ]
  · iexists Ω, m_addr, addrof
    iframe Hloc Haddr
    isplit
    · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iframe Htag Hv_rest
  · imodintro
    iapply HΦ $$ Hloc_pt

/-- Sum-left tag load step (`WP`). -/
theorem wp_sum_tag_left {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₁ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ▷ ((loc ↦llbc{dq} v_loc) -∗ Φ (.val [.false])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_sum_tag_left hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro Hloc_pt HΦ !>
  iapply HΦ $$ Hloc_pt

/-- `Stmt.matchSum p s₀ s₁` left branch (`TWP`): when `v_loc.lookup vh = some (.left v τ₁)`,
    reads the `.false` (`0`) tag at `p` and steps to `s₀`. -/
theorem twp_matchSum_left {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {τ₁ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ((loc ↦llbc{dq} v_loc) -∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]) }] -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, Hs₀⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_sum_tag_left hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro Hloc_pt
  iapply PL.Iris.twp_ite_false
  iapply Hs₀ $$ Hloc_pt

/-- `Stmt.matchSum p s₀ s₁` left branch (`WP`): when `v_loc.lookup vh = some (.left v τ₁)`,
    reads the `.false` (`0`) tag at `p` and steps to `s₀`. -/
theorem wp_matchSum_left {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {τ₁ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ ((loc ↦llbc{dq} v_loc) -∗ ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}) }} -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, Hs₀⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_sum_tag_left hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro !> Hloc_pt
  iapply PL.Iris.wp_ite_false
  iapply Hs₀ $$ Hloc_pt

/-- Sum-right tag load step (`TWP`). -/
theorem twp_sum_tag_right {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₀ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ((loc ↦llbc{dq} v_loc) -∗ Φ (.val [.true])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  have hacc := valCellsOpt_lookup_self_acc (GF := GF) vh hlook hvh hnotShr
  simp only [valCells_right] at hacc
  icases hacc $$ Hv with ⟨⟨Htag, Hv_rest⟩, Hclose_v⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  imodintro
  isplitr [Hloc_pt HΦ]
  · iexists Ω, m_addr, addrof
    iframe Hloc Haddr
    isplit
    · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iframe Htag Hv_rest
  · imodintro
    iapply HΦ $$ Hloc_pt

/-- Sum-right tag load step (`WP`). -/
theorem wp_sum_tag_right {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₀ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    ▷ ((loc ↦llbc{dq} v_loc) -∗ Φ (.val [.true])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_sum_tag_right hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro Hloc_pt HΦ !>
  iapply HΦ $$ Hloc_pt

/-- `Stmt.matchSum p s₀ s₁` right branch (`TWP`): when `v_loc.lookup vh = some (.right v τ₀)`,
    reads the `.true` (`1`) tag at `p` and steps to `s₁`. -/
theorem twp_matchSum_right {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {τ₀ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ((loc ↦llbc{dq} v_loc) -∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) }] -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, Hs₁⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_sum_tag_right hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro Hloc_pt
  iapply (PL.Iris.twp_ite_true (by decide))
  iapply Hs₁ $$ Hloc_pt

/-- `Stmt.matchSum p s₀ s₁` right branch (`WP`): when `v_loc.lookup vh = some (.right v τ₀)`,
    reads the `.true` (`1`) tag at `p` and steps to `s₁`. -/
theorem wp_matchSum_right {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {τ₀ : Ty} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc{dq} v_loc) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ ((loc ↦llbc{dq} v_loc) -∗ ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) }} -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Hinv #Hha Hloc_pt Hp
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, Hs₁⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_sum_tag_right hsub hlook hnotShr) $$ Hinv Hha Hloc_pt
  iintro !> Hloc_pt
  iapply (PL.Iris.wp_ite_true (by decide))
  iapply Hs₁ $$ Hloc_pt

/-- Sum-left tag load step inside `ℓ ↦shr{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_sum_tag_left {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₁ : Ty}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    ((ℓ ↦shr{q} v_root) -∗ Φ (.val [.false])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨Htag, Hv_rest⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  ihave Hcells' := Hclose $$ [Htag Hv_rest]
  · iframe Htag Hv_rest
  iapply HΦ
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells'

/-- `Stmt.matchSum p s₀ s₁` left branch through `ℓ ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_matchSum_left {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole} {τ₁ : Ty}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ((ℓ ↦shr{q} v_root) -∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]) }] -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, Hs₀⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr; iapply PL.Iris.twp_ite_false; iapply Hs₀ $$ Hshr

/-- `Stmt.matchSum p s₀ s₁` left branch through `ℓ ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_matchSum_left {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole} {τ₁ : Ty}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ ((ℓ ↦shr{q} v_root) -∗ ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}) }} -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, Hs₀⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp.wp_step _ rfl) $$ Hs₀
  iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr Hs₀ !>
  iapply PL.Iris.wp_ite_false; iapply Hs₀ $$ Hshr

/-- Sum-right tag load step inside `ℓ ↦shr{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_sum_tag_right {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₀ : Ty}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    ((ℓ ↦shr{q} v_root) -∗ Φ (.val [.true])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨Htag, Hv_rest⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  ihave Hcells' := Hclose $$ [Htag Hv_rest]
  · iframe Htag Hv_rest
  iapply HΦ
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells'

/-- `Stmt.matchSum p s₀ s₁` right branch through `ℓ ↦shr{q} v_root` (`TWP`). -/
theorem twp_shr_matchSum_right {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole} {τ₀ : Ty}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ((ℓ ↦shr{q} v_root) -∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) }] -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, Hs₁⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr; iapply (PL.Iris.twp_ite_true (by decide)); iapply Hs₁ $$ Hshr

/-- `Stmt.matchSum p s₀ s₁` right branch through `ℓ ↦shr{q} v_root` (`WP`). -/
theorem wp_shr_matchSum_right {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt}
    {q : Qp} {ℓ : Loan} {a_root a : PL.Addr} {v_root v : Val} {vh : ValHole} {τ₀ : Ty}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr{q} v_root) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ ((ℓ ↦shr{q} v_root) -∗ ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) }} -∗
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro #Htok #Hha Hshr Hp
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, Hs₁⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp.wp_step _ rfl) $$ Hs₁
  iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr Hs₁ !>
  iapply (PL.Iris.wp_ite_true (by decide)); iapply Hs₁ $$ Hshr

/-- Output pointer step (`TWP`): given `(a.blockId) ↦var{dq} v_blk` with `a.offset ≤ v_blk.sizeof`,
    `.output (.val (.val [.ptr a]))` steps to `.unit`. -/
theorem twp_output_ptr {a : PL.Addr} {dq : DFrac} {v_blk : Val}
    (hsub : ↑llbcN ⊆ E)
    (hbound : a.offset ≤ v_blk.sizeof) :
    LLBCInv -∗
    (a.blockId ↦var{dq} v_blk) -∗
    ((a.blockId ↦var{dq} v_blk) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.output (.val (.val [.ptr a]))) @ s; E [{ Φ }] := by
  iintro #Hinv Hblk_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody pointsToVar
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hblk_pt with %hget
  have hacc := ownStateCells_valCellsOpt_lookup_acc (GF := GF) (addrof := addrof) hget
  dsimp only [locSizeTok] at hacc
  icases hacc $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  iapply (PL.Iris.twp_output hbound) $$ Hsz
  iintro Hsz
  imodintro
  isplitr [Hblk_pt HΦ]
  · iexists Ω, m_addr, addrof
    iframe Hloc Haddr
    isplit
    · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz Hv
  · imodintro
    iapply HΦ $$ Hblk_pt

/-- Output pointer step (`WP`). -/
theorem wp_output_ptr {a : PL.Addr} {dq : DFrac} {v_blk : Val}
    (hsub : ↑llbcN ⊆ E)
    (hbound : a.offset ≤ v_blk.sizeof) :
    LLBCInv -∗
    (a.blockId ↦var{dq} v_blk) -∗
    ▷ ((a.blockId ↦var{dq} v_blk) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.output (.val (.val [.ptr a]))) @ s; E {{ Φ }} := by
  iintro #Hinv Hblk_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_output_ptr hsub hbound) $$ Hinv Hblk_pt
  iintro Hblk_pt HΦ !>
  iapply HΦ $$ Hblk_pt

/-- `Stmt.output p` (`TWP`): evaluates `p` to `.val [.ptr a]` and steps to `.unit`. -/
theorem twp_output {env : PL.Iris.VarEnv} {p : Place}
    {a : PL.Addr} {dq : DFrac} {v_blk : Val}
    (hsub : ↑llbcN ⊆ E)
    (hbound : a.offset ≤ v_blk.sizeof) :
    LLBCInv -∗
    (a.blockId ↦var{dq} v_blk) -∗
    WP (toRuntimePlace env p) @ s; E [{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ((a.blockId ↦var{dq} v_blk) -∗ Φ .unit) }] -∗
    WP (toRuntimeStmt env (.output p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_output]
  rw [← show PL.Iris.EctxItem.output.fillItem (toRuntimePlace env p) =
      .output (toRuntimePlace env p) from rfl]
  iintro #Hinv Hblk_pt Hp
  iapply (PL.Iris.twp_bind_fillItem .output)
  iapply twp.wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_output_ptr hsub hbound) $$ Hinv Hblk_pt HΦ

/-- `Stmt.output p` (`WP`): evaluates `p` to `.val [.ptr a]` and steps to `.unit`. -/
theorem wp_output {env : PL.Iris.VarEnv} {p : Place}
    {a : PL.Addr} {dq : DFrac} {v_blk : Val}
    (hsub : ↑llbcN ⊆ E)
    (hbound : a.offset ≤ v_blk.sizeof) :
    LLBCInv -∗
    (a.blockId ↦var{dq} v_blk) -∗
    WP (toRuntimePlace env p) @ s; E {{ w,
      ⌜w = .val [.ptr a]⌝ ∗
      ▷ ((a.blockId ↦var{dq} v_blk) -∗ Φ .unit) }} -∗
    WP (toRuntimeStmt env (.output p)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_output]
  rw [← show PL.Iris.EctxItem.output.fillItem (toRuntimePlace env p) =
      .output (toRuntimePlace env p) from rfl]
  iintro #Hinv Hblk_pt Hp
  iapply (PL.Iris.wp_bind_fillItem .output)
  iapply wp_wand $$ Hp
  iintro %w ⟨%hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_output_ptr hsub hbound) $$ Hinv Hblk_pt HΦ

/-- `Stmt.loop body` unfolding rule (`TWP`): executes `body` once and dispatches on its effect outcome. -/
theorem twp_loop {env : PL.Iris.VarEnv} {body : Stmt} :
    WP (toRuntimeStmt env body) @ s; E [{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) @ s; E [{ Φ }]
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => WP (toRuntimeStmt env (.loop body)) @ s; E [{ Φ }]
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .ret => Φ (.eff .ret) }] ⊢
      WP (toRuntimeStmt env (.loop body)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_loop]
  rw [← show (PL.Iris.EctxItem.loop (toRuntimeStmt env body)).fillItem (toRuntimeStmt env body) =
      .loop (toRuntimeStmt env body) (toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.twp_bind_fillItem (.loop (toRuntimeStmt env body)))
  iapply twp.wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.twp_loop_panic $$ Hw
    | ret => iapply PL.Iris.twp_loop_ret $$ Hw

/-- `Stmt.loop body` unfolding rule (`WP`): executes `body` once and dispatches on its effect outcome. -/
theorem wp_loop {env : PL.Iris.VarEnv} {body : Stmt} :
    WP (toRuntimeStmt env body) @ s; E {{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) @ s; E {{ Φ }}
      | .eff (.brk 0) => ▷ Φ .unit
      | .eff (.brk (i + 1)) => ▷ Φ (.eff (.brk i))
      | .eff (.cont 0) => ▷ WP (toRuntimeStmt env (.loop body)) @ s; E {{ Φ }}
      | .eff (.cont (i + 1)) => ▷ Φ (.eff (.cont i))
      | .eff .panic => ▷ Φ (.eff .panic)
      | .eff .ret => ▷ Φ (.eff .ret) }} ⊢
      WP (toRuntimeStmt env (.loop body)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_loop]
  rw [← show (PL.Iris.EctxItem.loop (toRuntimeStmt env body)).fillItem (toRuntimeStmt env body) =
      .loop (toRuntimeStmt env body) (toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.wp_bind_fillItem (.loop (toRuntimeStmt env body)))
  iapply wp_wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.wp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.wp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.wp_loop_panic $$ Hw
    | ret => iapply PL.Iris.wp_loop_ret $$ Hw

/-- Pure `LLBCInvWF` preservation when assigning `v_new` (from `.anon u_src`) into `vh` at `loc`
    and moving the overwritten `v_old` into `.anon u_src`. -/
theorem LLBCInvWF.assign_from_anon {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {u_src : Unnamed} {v_loc v_loc' v_old v_new : Val} {vh : ValHole}
    (hget_loc : Ω loc = some v_loc)
    (hget_anon : Ω (.anon u_src) = some v_new)
    (hlook : v_loc.lookup vh = some v_old)
    (hupd : v_loc.update vh v_new = some v_loc') :
    LLBCInvWF ((Ω.set (.anon u_src) v_old).set loc v_loc') m_addr addrof :=
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget_loc
  have hisLLBC_new := hwf.loc_isLLBC (.anon u_src) v_new hget_anon
  hwf.update_loc₂ (Val.lookup_isLLBC hisLLBC_loc hlook) (Val.update_isLLBC hisLLBC_loc hisLLBC_new hupd)

/-- Assign store step (`TWP`) when `v_new` is held in an anonymous location `u_src ↦anon v_new`:
    writes `vs` at `a`, updates `loc ↦llbc v_loc` to `loc ↦llbc v_loc'`, and moves the overwritten
    value `v_old` into `u_src ↦anon v_old`. -/
theorem twp_assign_from_anon_store {loc : RtLoc} {u_src : Unnamed}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc v_loc) -∗
    (u_src ↦anon v_new) -∗
    ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha #Hvc Hloc_pt Hanon_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_ne $$ Hloc_pt Hanon_pt with %hne
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget_loc
  icases pointsToLoc_lookup $$ Hloc Hanon_pt with %hget_anon
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases hasValConcretizes_to_valConcretizes hwf.addr_sound $$ Haddr Hvc with %hc_new
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsz
  have hacc₂ := ownStateCells_insert_acc₂ (GF := GF) (addrof := addrof) hne.symm hget_anon hget_loc
  unfold locCells at hacc₂
  have h_anon_opt : valCellsOpt (GF := GF) addrof (RtLoc.anon u_src).toAddr? v_new =
      valCellsNoAddr addrof v_new := rfl
  rw [h_anon_opt] at hacc₂
  icases hacc₂ $$ Hcells with ⟨⟨_, Hno_new⟩, ⟨Hsz_loc, Hv_loc⟩, Hclose₂⟩
  icases valCellsOpt_lookup_addr_acc vh hlook hvh hnotShr $$ Hv_loc with ⟨Hv_old, Hclose_v⟩
  icases valCells_split_concretizes hloan_old $$ Hv_old with ⟨⟨%old_vs, %hc_old, Hsl⟩, Hno_old⟩
  have hlen_eq : vs.length = old_vs.length := by
    rw [hc_new.length_eq, hc_old.length_eq, hsz]
  iapply (PL.Iris.twp_store hc_old.ne_nil hlen_eq) $$ Hsl
  iintro Hsl'
  imod (pointsToLoc_update v_old) $$ Hloc Hanon_pt with ⟨Hloc₁, Hanon_pt'⟩
  imod (pointsToLoc_update v_loc') $$ Hloc₁ Hloc_pt with ⟨Hloc₂, Hloc_pt'⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt' HΦ]
  · iexists ((Ω.set (.anon u_src) v_old).set loc v_loc'), m_addr, addrof
    iframe Hloc₂ Haddr
    isplit
    · ipureintro; exact hwf.assign_from_anon hget_loc hget_anon hlook hupd
    · iapply Hclose₂ $$ %v_old %v_loc' [Hno_old]
      · dsimp only [locSizeTok, RtLoc.toAddr?, valCellsOpt]
        iframe Hno_old
      · rw [hsz_loc']
        iframe Hsz_loc
        iapply Hclose_v $$ %v_new %v_loc' []
        · ipureintro; exact ⟨hsz, hupd⟩
        · iapply (valCells_join_concretizes hc_new)
          iframe Hsl' Hno_new
  · imodintro
    iapply HΦ $$ Hloc_pt' Hanon_pt'

/-- Assign store step (`WP`) when `v_new` is held in `u_src ↦anon v_new`. -/
theorem wp_assign_from_anon_store {loc : RtLoc} {u_src : Unnamed}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc v_loc) -∗
    (u_src ↦anon v_new) -∗
    ▷ ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha #Hvc Hloc_pt Hanon_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_assign_from_anon_store hsub hlook hloan_old hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc_pt Hanon_pt
  iintro Hloc_pt' Hanon_pt' HΦ !>
  iapply HΦ $$ Hloc_pt' Hanon_pt'

/-- `Stmt.assign p rv` (`TWP`) when `rv` produces `v_new` in an anonymous location `u_src ↦anon v_new`:
    evaluates `rv` first, then `p` to `.val [.ptr a]`, stores `v_new` at `vh` in `loc`, and moves
    the overwritten `v_old` to `u_src ↦anon v_old`. -/
theorem twp_assign_from_anon {env : PL.Iris.VarEnv} {p : Place} {rv : Rval}
    {loc : RtLoc} {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (toRuntimeRval env rv) @ s; E [{ w_rv,
      ∃ vs u_src,
        ⌜w_rv = .val vs⌝ ∗
        HasValConcretizes v_new vs ∗
        (u_src ↦anon v_new) ∗
        WP (toRuntimePlace env p) @ s; E [{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }] }] -∗
    WP (toRuntimeStmt env (.assign p rv)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro #Hinv Hrv
  iapply (PL.Iris.twp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply twp.wand $$ Hrv
  iintro %w_rv ⟨%vs, %u_src, %hw_rv, #Hvc, Hanon_pt, Hp⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL vs))
  iapply twp.wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
    subst hw_p
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (twp_assign_from_anon_store hsub hlook hloan_old hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc_pt Hanon_pt HΦ

/-- `Stmt.assign p rv` (`WP`) when `rv` produces `v_new` in an anonymous location `u_src ↦anon v_new`. -/
theorem wp_assign_from_anon {env : PL.Iris.VarEnv} {p : Place} {rv : Rval}
    {loc : RtLoc} {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (toRuntimeRval env rv) @ s; E {{ w_rv,
      ∃ vs u_src,
        ⌜w_rv = .val vs⌝ ∗
        HasValConcretizes v_new vs ∗
        (u_src ↦anon v_new) ∗
        WP (toRuntimePlace env p) @ s; E {{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          ▷ ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }} }} -∗
    WP (toRuntimeStmt env (.assign p rv)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro #Hinv Hrv
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply wp_wand $$ Hrv
  iintro %w_rv ⟨%vs, %u_src, %hw_rv, #Hvc, Hanon_pt, Hp⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
    subst hw_p
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (wp_assign_from_anon_store hsub hlook hloan_old hupd hsz hnotShr) $$ Hinv Hha Hvc Hloc_pt Hanon_pt HΦ

/-- Pure `LLBCInvWF` preservation when assigning a copyable value `v_new` into `vh` at `loc`
    and moving the overwritten `v_old` to a fresh anonymous location `.anon u_anon`. -/
theorem LLBCInvWF.assign_val {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {u_anon : Unnamed}
    (hget : Ω loc = some v_loc)
    (hlook : v_loc.lookup vh = some v_old)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hisLLBC_new : v_new.isLLBC = Bool.true) :
    LLBCInvWF ((Ω.set loc v_loc').set (.anon u_anon) v_old) m_addr addrof :=
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget
  hwf.update_loc₂ (Val.update_isLLBC hisLLBC_loc hisLLBC_new hupd) (Val.lookup_isLLBC hisLLBC_loc hlook)

/-- Assign store step (`TWP`) for any copyable value `v_new`:
    writes `vs` at `a`, updates `loc ↦llbc v_loc` to `loc ↦llbc v_loc'`, and moves the overwritten
    value `v_old` to a fresh anonymous location `u_anon ↦anon v_old`. -/
theorem twp_assign_store {loc : RtLoc}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hcopy_new : CopyVal v_new v_new)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc v_loc) -∗
    (∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha #Hvc Hloc_pt HΦ
  iapply (twp_open_llbcInv hsub) $$ Hinv
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases hasValConcretizes_to_valConcretizes hwf.addr_sound $$ Haddr Hvc with %hc_new
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsz
  have hcells_acc := ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
  unfold locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz_loc, Hv_loc⟩, Hclose_s⟩
  icases valCellsOpt_lookup_addr_acc vh hlook hvh hnotShr $$ Hv_loc with ⟨Hv_old, Hclose_v⟩
  icases valCells_split_concretizes hloan_old $$ Hv_old with ⟨⟨%old_vs, %hc_old, Hsl⟩, Hno_old⟩
  have hlen_eq : vs.length = old_vs.length := by
    rw [hc_new.length_eq, hc_old.length_eq, hsz]
  iapply (PL.Iris.twp_store hc_old.ne_nil hlen_eq) $$ Hsl
  iintro Hsl'
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne : (RtLoc.anon u_anon) ≠ loc := by
    rintro heq; rw [← heq, hfresh] at hget; cases hget
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [RtStateLLBC.set_ne _ _ hne, hfresh]
  imod (pointsToLoc_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (pointsToAnon_alloc v_old hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt HΦ]
  · iexists ((Ω.set loc v_loc').set (.anon u_anon) v_old), m_addr, addrof
    iframe Hloc₂ Haddr
    isplit
    · ipureintro; exact hwf.assign_val hget hlook hupd hisLLBC_new
    · iapply (ownStateCells_insert hfresh').mpr
      isplitl [Hno_old]
      · unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
        iframe Hno_old
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz_loc
        iapply Hclose_v $$ %v_new %v_loc' []
        · ipureintro; exact ⟨hsz, hupd⟩
        · iapply (valCells_join_concretizes hc_new)
          iframe Hsl'
          iapply (valCellsNoAddr_of_copyVal hisLLBC_new hcopy_new)
  · imodintro
    iapply HΦ $$ %u_anon Hloc_pt' Hanon_pt

/-- Assign store step (`WP`) for any copyable value `v_new`. -/
theorem wp_assign_store {loc : RtLoc}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hcopy_new : CopyVal v_new v_new)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc v_loc) -∗
    ▷ (∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hha #Hvc Hloc_pt HΦ
  iapply (twp.wp_step _ rfl) $$ HΦ
  iapply (twp_assign_store hsub hlook hloan_old hupd hsz hisLLBC_new hcopy_new hnotShr) $$
    Hinv Hha Hvc Hloc_pt
  iintro %u_anon Hloc_pt' Hanon_pt HΦ !>
  iapply HΦ $$ %u_anon Hloc_pt' Hanon_pt

/-- `Stmt.assign p rv` (`TWP`) for any copyable value `v_new`:
    evaluates `rv` first, then `p` to `.val [.ptr a]`, stores `v_new` at `vh` in `loc`, and moves
    the overwritten `v_old` to a fresh anonymous location `u_anon ↦anon v_old`. -/
theorem twp_assign {env : PL.Iris.VarEnv} {p : Place} {rv : Rval}
    {loc : RtLoc} {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hcopy_new : CopyVal v_new v_new)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (toRuntimeRval env rv) @ s; E [{ w_rv,
      ∃ vs,
        ⌜w_rv = .val vs⌝ ∗
        HasValConcretizes v_new vs ∗
        WP (toRuntimePlace env p) @ s; E [{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          (∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) }] }] -∗
    WP (toRuntimeStmt env (.assign p rv)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro #Hinv Hrv
  iapply (PL.Iris.twp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply twp.wand $$ Hrv
  iintro %w_rv ⟨%vs, %hw_rv, #Hvc, Hp⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL vs))
  iapply twp.wand $$ Hp
  iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
  subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_assign_store hsub hlook hloan_old hupd hsz hisLLBC_new hcopy_new hnotShr) $$
    Hinv Hha Hvc Hloc_pt HΦ

/-- `Stmt.assign p rv` (`WP`) for any copyable value `v_new`. -/
theorem wp_assign {env : PL.Iris.VarEnv} {p : Place} {rv : Rval}
    {loc : RtLoc} {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hcopy_new : CopyVal v_new v_new)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (toRuntimeRval env rv) @ s; E {{ w_rv,
      ∃ vs,
        ⌜w_rv = .val vs⌝ ∗
        HasValConcretizes v_new vs ∗
        WP (toRuntimePlace env p) @ s; E {{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          ▷ (∀ u_anon, (loc ↦llbc v_loc') -∗ (u_anon ↦anon v_old) -∗ Φ .unit) }} }} -∗
    WP (toRuntimeStmt env (.assign p rv)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro #Hinv Hrv
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply wp_wand $$ Hrv
  iintro %w_rv ⟨%vs, %hw_rv, #Hvc, Hp⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ Hp
  iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
  subst hw_p
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (wp_assign_store hsub hlook hloan_old hupd hsz hisLLBC_new hcopy_new hnotShr) $$
    Hinv Hha Hvc Hloc_pt HΦ

/-! ### Call-Frame Block Registration and Unregistration in `LLBCInv` -/

/-- Type of a runtime `LLBC.Val` (preserving `sizeof`). -/
def _root_.LeanDev.LLBC.Val.ty : Val → Ty
  | .lit (.bool _) => .bool
  | .lit (.int _) => .int
  | .lit .unit => .unit
  | .bot τ | .loanMut _ τ => τ
  | .pair v₀ v₁ => .pair v₀.ty v₁.ty
  | .left v τ₁ => .sum v.ty τ₁
  | .right v τ₀ => .sum τ₀ v.ty
  | .borrowMut ℓ v => .refMut ℓ v.ty
  | .borrowShr ℓ | .borrowRes ℓ | .ptr ℓ => .ref ℓ .int
  | .rawPtr _ _ => .rawPtr .int
  | .loanShr _ v | .loc _ v => v.ty

@[simp]
theorem _root_.LeanDev.LLBC.Val.ty_sizeof (v : Val) : v.ty.sizeof = v.sizeof := by
  induction v with
  | lit l => cases l <;> rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ | borrowRes _ | ptr _ | rawPtr _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.ty, Ty.sizeof, Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih | loc _ _ ih =>
    simp [Val.ty, Ty.sizeof, Val.sizeof, ih]

/-- If `Ω (.block bi) = some v_ex`, then `ownStateCells addrof Ω` already owns `bi ↦sz v_ex.sizeof`,
    contradicting any external full block-size token `bi ↦sz sz`. -/
theorem ownStateCells_blockSize_false {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {bi : PL.BlockId} {v_ex : Val} {sz : Nat} (hget : Ω (.block bi) = some v_ex) :
    ⊢@{IProp GF} ownStateCells addrof Ω -∗ (bi ↦sz sz) -∗ False := by
  have hacc := ownStateCells_lookup_acc (GF := GF) (addrof := addrof) hget
  unfold locCells locSizeTok at hacc
  iintro Hcells Hsz
  icases hacc $$ Hcells with ⟨⟨Hsz_ex, _⟩, _⟩
  icases PL.Iris.blockSize_ne $$ Hsz Hsz_ex with %hne
  exact False.elim (hne rfl)

/-- Owning `bi ↦sz sz` alongside `ownStateCells addrof Ω` entails `Ω (.block bi) = none`. -/
theorem ownStateCells_block_none {addrof : Loan → PL.Addr} {Ω : RtStateLLBC}
    {bi : PL.BlockId} {sz : Nat} :
    ⊢@{IProp GF} ownStateCells addrof Ω -∗ (bi ↦sz sz) -∗
      ⌜Ω (.block bi) = none⌝ ∗ ownStateCells addrof Ω ∗ (bi ↦sz sz) := by
  iintro Hcells Hsz
  cases hget : Ω (.block bi) with
  | none =>
    iframe Hcells Hsz
    ipureintro; rfl
  | some v_ex =>
    icases ownStateCells_blockSize_false hget $$ Hcells Hsz with %hfalse
    exact False.elim hfalse

theorem pointsToVar_alloc {Ω : RtStateLLBC} {bi : PL.BlockId} (v : Val)
    (hnone : Ω (.block bi) = none) :
    ⊢@{IProp GF} ((LLBCGS.locName GF) ↪●MAP Ω) ==∗
      ((LLBCGS.locName GF) ↪●MAP (Ω.set (.block bi) v)) ∗ (bi ↦var v) := by
  unfold pointsToVar pointsToLoc RtStateLLBC.set
  iapply ghost_map_insert (.block bi) v hnone

theorem pointsToLoc_delete {Ω : RtStateLLBC} {loc : RtLoc} {v : Val} :
    ⊢@{IProp GF} ((LLBCGS.locName GF) ↪●MAP Ω) -∗ (loc ↦llbc v) ==∗
      ((LLBCGS.locName GF) ↪●MAP (Ω.erase loc)) := by
  unfold pointsToLoc RtStateLLBC.erase
  iapply ghost_map_delete loc v

/-- Pure `LLBCInvWF` preservation when registering a fresh block `bi` holding a value `v`. -/
theorem LLBCInvWF.register_block_val {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {bi : PL.BlockId} {v : Val}
    (hisLLBC : v.isLLBC = Bool.true) :
    LLBCInvWF (Ω.set (.block bi) v) m_addr addrof :=
  hwf.update_loc hisLLBC

/-- Register a freshly allocated `.bot`-initialized block `bi` into `LLBCInv` as `bi ↦var (.bot τ)`. -/
theorem llbcInv_register_block_bot {bi : PL.BlockId} {τ : Ty} (hsub : ↑llbcN ⊆ E) :
    ⊢@{IProp GF} LLBCInv -∗
    (bi ↦sz τ.sizeof) -∗
    (⟨bi, 0⟩ ↦slice (List.replicate τ.sizeof .bot)) ={E}=∗
    (bi ↦var (.bot τ)) := by
  iintro #Hinv Hsz Hsl
  iapply (llbcInv_open₂ hsub ?_) $$ Hinv Hsz Hsl
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hsz Hsl
  icases ownStateCells_block_none $$ Hcells Hsz with ⟨%hnone, Hcells, Hsz⟩
  imod (pointsToVar_alloc (.bot τ) hnone) $$ Hloc with ⟨Hloc', Hvar⟩
  imodintro
  iframe Hvar
  iexists (Ω.set (.block bi) (.bot τ)), m_addr, addrof
  iframe Hloc' Haddr
  isplit
  · ipureintro
    exact hwf.register_block_val rfl
  · iapply (ownStateCells_insert hnone).mpr
    iframe Hcells
    unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
    dsimp only [Val.sizeof, valCells]
    iframe Hsz
    iexists (List.replicate τ.sizeof .bot)
    iframe Hsl
    ipureintro; exact List.length_replicate

/-- Pure `LLBCInvWF` preservation when moving `v` from `.anon u_src` into a fresh block `.block bi`
    (leaving `.bot v.ty` at `.anon u_src`). -/
theorem LLBCInvWF.register_block_from_anon {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {bi : PL.BlockId} {u_src : Unnamed} {v : Val}
    (hget_anon : Ω (.anon u_src) = some v) :
    LLBCInvWF ((Ω.set (.anon u_src) (.bot v.ty)).set (.block bi) v) m_addr addrof :=
  hwf.update_loc₂ rfl (hwf.loc_isLLBC (.anon u_src) v hget_anon)

theorem llbcInvBody_register_block_from_anon {bi : PL.BlockId} {u_src : Unnamed}
    {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} LLBCInvBody -∗
      (HasValConcretizes v vs ∗ (bi ↦sz vs.length)) -∗
      (⟨bi, 0⟩ ↦slice vs) -∗
      (u_src ↦anon v) ==∗
      LLBCInvBody ∗ ((bi ↦var v) ∗ (u_src ↦anon (.bot v.ty))) := by
  unfold LLBCInvBody pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ ⟨#Hvc, Hsz⟩ Hsl Hanon
  icases pointsToLoc_lookup $$ Hloc Hanon with %hget_anon
  icases ownStateCells_block_none $$ Hcells Hsz with ⟨%hnone, Hcells, Hsz⟩
  icases hasValConcretizes_to_valConcretizes hwf.addr_sound $$ Haddr Hvc with %hc
  have hlen : vs.length = v.sizeof := hc.length_eq
  have hnone' : (Ω.set (.anon u_src) (.bot v.ty)) (.block bi) = none := by
    rw [RtStateLLBC.set_ne _ _ (by nofun), hnone]
  have hacc := ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget_anon
  unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt at hacc
  icases hacc $$ Hcells with ⟨⟨_, Hno_v⟩, Hclose_anon⟩
  imod (pointsToLoc_update (.bot v.ty)) $$ Hloc Hanon with ⟨Hloc₁, Hanon'⟩
  imod (pointsToVar_alloc v hnone') $$ Hloc₁ with ⟨Hloc₂, Hvar⟩
  imodintro
  iframe Hvar Hanon'
  iexists ((Ω.set (.anon u_src) (.bot v.ty)).set (.block bi) v), m_addr, addrof
  iframe Hloc₂ Haddr
  isplit
  · ipureintro; exact hwf.register_block_from_anon hget_anon
  · iapply (ownStateCells_insert hnone').mpr
    isplitl [Hsz Hsl Hno_v]
    · unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
      rw [← hlen]
      iframe Hsz
      iapply (valCells_join_concretizes hc)
      iframe Hsl Hno_v
    · iapply Hclose_anon $$ %(.bot v.ty)
      dsimp only [valCellsNoAddr]
      ipureintro; exact ⟨trivial, trivial⟩

/-- Register a freshly allocated parameter block `bi` into `LLBCInv` by moving `v` from `u_src ↦anon v`
    into `bi ↦var v` and leaving `u_src ↦anon (.bot v.ty)`. -/
theorem llbcInv_register_block_from_anon {bi : PL.BlockId} {u_src : Unnamed}
    {v : Val} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} LLBCInv -∗
    HasValConcretizes v vs -∗
    (bi ↦sz vs.length) -∗
    (⟨bi, 0⟩ ↦slice vs) -∗
    (u_src ↦anon v) ={E}=∗
    (bi ↦var v) ∗ (u_src ↦anon (.bot v.ty)) := by
  have _ := hloan
  iintro #Hinv #Hvc Hsz Hsl Hanon
  iapply (llbcInv_open₃ hsub llbcInvBody_register_block_from_anon) $$ Hinv [Hsz] Hsl Hanon
  iframe Hvc Hsz

/-- Register a freshly allocated parameter block `bi` into `LLBCInv` for any copyable value `v`
    (including shared borrows `&T`!). -/
theorem llbcInv_register_block_copy {bi : PL.BlockId} {v : Val} {vs : PL.PLVal}
    (hsub : ↑llbcN ⊆ E)
    (hisLLBC : v.isLLBC = Bool.true)
    (hcopy : CopyVal v v) :
    ⊢@{IProp GF} LLBCInv -∗
    HasValConcretizes v vs -∗
    (bi ↦sz vs.length) -∗
    (⟨bi, 0⟩ ↦slice vs) ={E}=∗
    (bi ↦var v) := by
  iintro #Hinv #Hvc Hsz Hsl
  iapply (llbcInv_open₃ hsub ?_) $$ Hinv Hvc Hsz Hsl
  unfold LLBCInvBody
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Hvc Hsz Hsl
  icases ownStateCells_block_none $$ Hcells Hsz with ⟨%hnone, Hcells, Hsz⟩
  icases hasValConcretizes_to_valConcretizes hwf.addr_sound $$ Haddr Hvc with %hc
  have hlen : vs.length = v.sizeof := hc.length_eq
  imod (pointsToVar_alloc v hnone) $$ Hloc with ⟨Hloc', Hvar⟩
  imodintro
  iframe Hvar
  iexists (Ω.set (.block bi) v), m_addr, addrof
  iframe Hloc' Haddr
  isplit
  · ipureintro; exact hwf.register_block_val hisLLBC
  · iapply (ownStateCells_insert hnone).mpr
    iframe Hcells
    unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
    rw [← hlen]
    iframe Hsz
    iapply (valCells_join_concretizes hc)
    iframe Hsl
    iapply (valCellsNoAddr_of_copyVal hisLLBC hcopy)

/-- Pure `LLBCInvWF` preservation when unregistering `.block bi` (holding `v`) and moving `v`
    to a fresh anonymous location `.anon u_drop` in `Ω.erase (.block bi)`. -/
theorem LLBCInvWF.unregister_block {Ω : RtStateLLBC}
    {m_addr m_addr' : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {bi : PL.BlockId} {v : Val} {u_drop : Unnamed}
    (hget : Ω (.block bi) = some v)
    (haddr' : ∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr' ℓ' = some a' → addrof ℓ' = a') :
    LLBCInvWF ((Ω.erase (.block bi)).set (.anon u_drop) v) m_addr' addrof where
  loc_isLLBC loc' w hget' := by
    have hisLLBC_v := hwf.loc_isLLBC (.block bi) v hget
    simp only [RtStateLLBC.set_apply, RtStateLLBC.erase_apply] at hget'
    split at hget'
    · injection hget' with hw; exact hw ▸ hisLLBC_v
    · split at hget'
      · cases hget'
      · exact hwf.loc_isLLBC loc' w hget'
  addr_sound := haddr'

/-- Unregister a call-frame block `bi ↦var v` (`v.hasOuterLoan = Bool.false`) from `LLBCInv`
    before `callWrap` deallocation, moving `v` to a fresh anonymous location `u_drop ↦anon v`
    and returning the low-level block resources `(bi ↦sz v.sizeof) ∗ (⟨bi, 0⟩ ↦slice vs)`
    along with `HasValConcretizes v vs`. -/
theorem llbcInv_unregister_block {bi : PL.BlockId} {v : Val}
    (hsub : ↑llbcN ⊆ E)
    (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} LLBCInv -∗
    (bi ↦var v) ={E}=∗
    ∃ vs u_drop,
      ⌜vs.length = v.sizeof⌝ ∗
      HasValConcretizes v vs ∗
      (bi ↦sz v.sizeof) ∗
      (⟨bi, 0⟩ ↦slice vs) ∗
      (u_drop ↦anon v) := by
  iintro #Hinv Hvar
  iapply (llbcInv_open hsub ?_) $$ Hinv Hvar
  unfold LLBCInvBody pointsToVar
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hvar
  icases pointsToLoc_lookup $$ Hloc Hvar with %hget
  have hdel := (ownStateCells_delete (GF := GF) (addrof := addrof) hget).mp
  unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt at hdel
  icases hdel $$ Hcells with ⟨⟨Hsz, Hv⟩, Hcells_er⟩
  icases valCells_split_concretizes hloan $$ Hv with ⟨⟨%vs, %hc, Hsl⟩, Hno_v⟩
  have hlen : vs.length = v.sizeof := hc.length_eq
  imod ownAddrMap_pin_valConcretizes hwf.addr_sound hc $$ Haddr
    with ⟨%m_addr', %haddr', Haddr', #Hvc⟩
  let Ω_er := Ω.erase (.block bi)
  let u_drop := Ω_er.freshAnon
  have hfresh : Ω_er (.anon u_drop) = none := Ω_er.get?_freshAnon
  imod pointsToLoc_delete $$ Hloc Hvar with Hloc_er
  imod (pointsToAnon_alloc v hfresh) $$ Hloc_er with ⟨Hloc', Hanon⟩
  imodintro
  isplitr [Hsz Hsl Hanon]
  · iexists (Ω_er.set (.anon u_drop) v), m_addr', addrof
    iframe Hloc' Haddr'
    isplit
    · ipureintro; exact hwf.unregister_block hget haddr'
    · iapply (ownStateCells_insert hfresh).mpr
      iframe Hcells_er
      unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
      iframe Hno_v
  · iexists vs, u_drop
    iframe Hvc Hsz Hsl Hanon
    ipureintro; exact hlen

/-! ### Call-Frame Environment Characterization, `call_invoke`, and `callWrap` Rules -/

/-- Alias for `PL.Iris.lookupVarBlock` in the `LeanDev.PL` namespace. -/
abbrev _root_.LeanDev.PL.lookupVarBlock := PL.Iris.lookupVarBlock

/-- `PL.Iris.allocParams` extends `vmap` with `params.zip paramBlocks` in `PL.lookupVarBlock`. -/
theorem allocParams_lookupVarBlock {vmap vmap' : PL.Iris.VarMap} {heap heap' : PL.Mem}
    {params : List Var} {argVals : List PL.PLVal} {paramBlocks : List PL.BlockId}
    (bs : List (Var × PL.BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x = PL.lookupVarBlock bs x)
    (halloc : PL.Iris.allocParams vmap heap params argVals = some (vmap', heap', paramBlocks)) :
    paramBlocks.length = argVals.length ∧
    (∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap' x =
      PL.lookupVarBlock (bs ++ params.zip paramBlocks) x) := by
  induction params generalizing vmap heap bs argVals paramBlocks with
  | nil =>
    cases argVals with
    | nil =>
      simp only [PL.Iris.allocParams, Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, by simpa using hmap⟩
    | cons _ _ => simp [PL.Iris.allocParams] at halloc
  | cons x xs ih =>
    cases argVals with
    | nil => simp [PL.Iris.allocParams] at halloc
    | cons v vs =>
      simp only [PL.Iris.allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc
        simp only [] at halloc
        cases halloc' : PL.Iris.allocParams
            (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x
              (PL.Iris.Mem.allocBlock heap v).1)
            (PL.Iris.Mem.allocBlock heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨vmap₂, heap₂, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          have hx_none : PL.Iris.lookupVarBlock bs x = none := (hmap x).symm.trans hget
          let bi := (PL.Iris.Mem.allocBlock heap v).1
          have hmap₁ : ∀ y, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
              (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x bi) y =
              PL.lookupVarBlock (bs ++ [(x, bi)]) y := by
            intro y
            dsimp only [PL.lookupVarBlock]
            rw [PL.Iris.get?_varMap_insert, PL.Iris.lookupVarBlock_append_singleton hx_none, hmap y]
          obtain ⟨hlen', hmap₂⟩ := ih (bs ++ [(x, bi)]) hmap₁ halloc'
          refine ⟨by simp [hlen'], fun y => ?_⟩
          simpa [List.append_assoc] using hmap₂ y

/-- `PL.Iris.allocLocals` extends `vmap` with `(vars.map Prod.fst).zip localBlocks` in `PL.lookupVarBlock`. -/
theorem allocLocals_lookupVarBlock {vmap vmap' : PL.Iris.VarMap} {heap heap' : PL.Mem}
    {vars : List (Var × Nat)} {localBlocks : List PL.BlockId}
    (bs : List (Var × PL.BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x = PL.lookupVarBlock bs x)
    (halloc : PL.Iris.allocLocals vmap heap vars = some (vmap', heap', localBlocks)) :
    localBlocks.length = vars.length ∧
    (∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap' x =
      PL.lookupVarBlock (bs ++ (vars.map Prod.fst).zip localBlocks) x) := by
  induction vars generalizing vmap heap bs localBlocks with
  | nil =>
    simp only [PL.Iris.allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, by simpa using hmap⟩
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [PL.Iris.allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc
      simp only [] at halloc
      cases halloc' : PL.Iris.allocLocals
          (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x
            (PL.Iris.Mem.allocBlock heap (List.replicate sz .bot)).1)
          (PL.Iris.Mem.allocBlock heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨vmap₂, heap₂, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        have hx_none : PL.Iris.lookupVarBlock bs x = none := (hmap x).symm.trans hget
        let bi := (PL.Iris.Mem.allocBlock heap (List.replicate sz .bot)).1
        have hmap₁ : ∀ y, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
            (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x bi) y =
            PL.lookupVarBlock (bs ++ [(x, bi)]) y := by
          intro y
          dsimp only [PL.lookupVarBlock]
          rw [PL.Iris.get?_varMap_insert, PL.Iris.lookupVarBlock_append_singleton hx_none, hmap y]
        obtain ⟨hlen', hmap₂⟩ := ih (bs ++ [(x, bi)]) hmap₁ halloc'
        refine ⟨by simp [hlen'], fun y => ?_⟩
        simpa [List.append_assoc] using hmap₂ y

/-- Complete characterization of `calleeEnv`, `paramBlocks`, and `localBlocks'` in `PL.Iris.initCallFrame`. -/
theorem initCallFrame_spec {heap heap' : PL.Mem} {fd : PL.FunDecl} {argVals : List PL.PLVal}
    {calleeEnv : PL.Iris.VarEnv} {localBlocks : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : PL.Iris.initCallFrame heap fd argVals =
      some (calleeEnv, heap', localBlocks, retBlock)) :
    ∃ paramBlocks localBlocks',
      localBlocks = paramBlocks ++ localBlocks' ∧
      (paramBlocks.length = argVals.length ∧ localBlocks'.length = fd.locals.length) ∧
      (∀ x, calleeEnv x =
        PL.lookupVarBlock
          (fd.params.zip paramBlocks ++
            (fd.retVar, retBlock) :: (fd.locals.map Prod.fst).zip localBlocks') x) := by
  simp only [PL.Iris.initCallFrame] at hinit
  cases hparams : PL.Iris.allocParams (Iris.Std.PartialMap.empty (M := PL.Iris.VarMapF))
      heap fd.params argVals with
  | none => rw [hparams] at hinit; simp at hinit
  | some res₁ =>
    rcases res₁ with ⟨vmap₁, heap₁, paramBlocks⟩
    rw [hparams] at hinit
    dsimp only [bind, Option.bind] at hinit
    cases hlocals : PL.Iris.allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals) with
    | none => rw [hlocals] at hinit; simp at hinit
    | some res₂ =>
      rcases res₂ with ⟨vmap₂, heap₂, retAndLocals⟩
      rw [hlocals] at hinit
      dsimp only [bind, Option.bind] at hinit
      cases retAndLocals with
      | nil => simp at hinit
      | cons rb localBlocks' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
        have hmap₀ : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
            (Iris.Std.PartialMap.empty (M := PL.Iris.VarMapF)) x = PL.lookupVarBlock [] x :=
          fun x => Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.VarMapF) x
        obtain ⟨hlen_p, hmap₁⟩ := allocParams_lookupVarBlock [] hmap₀ hparams
        simp only [List.nil_append] at hmap₁
        obtain ⟨hlen_rl, hmap₂⟩ := allocLocals_lookupVarBlock (fd.params.zip paramBlocks) hmap₁ hlocals
        exact ⟨paramBlocks, localBlocks', rfl, ⟨hlen_p, Nat.succ.inj hlen_rl⟩, hmap₂⟩

theorem initCallFrame_calleeEnv {heap heap' : PL.Mem} {fd : PL.FunDecl} {argVals : List PL.PLVal}
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : PL.Iris.initCallFrame heap fd argVals =
      some (calleeEnv, heap', paramBlocks ++ localBlocks', retBlock))
    (hlen_p : paramBlocks.length = argVals.length) :
    ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (fd.params.zip paramBlocks ++
          (fd.retVar, retBlock) :: (fd.locals.map Prod.fst).zip localBlocks') x := by
  obtain ⟨pbs, lbs, h_app, ⟨hlen_pbs, _⟩, henv⟩ := initCallFrame_spec hinit
  obtain ⟨rfl, rfl⟩ := List.append_inj h_app.symm (hlen_pbs.trans hlen_p.symm)
  exact henv

/-- Function call invocation (`TWP`): given `fnName ↦llbc_fn fd`, allocates the call frame,
    steps `.call fnName (valExprs argVals)` to `.callWrap`, and provides the `calleeEnv`
    characterization via `PL.lookupVarBlock`. -/
theorem twp_call_invoke {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) @ s; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E [{ Φ }] := by
  unfold pointsToLLBCFn toRuntimeStmt
  iintro Hfn Hcont
  iapply twp.lift_base_step rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap (PL.compileFunDecl fd) argVals hlen hnodup
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨.callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz
      (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iintro %κ %e₂ %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := initCallFrame_calleeEnv hinit hlen_p
  imodintro
  isplit; · itrivial
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  dsimp only [PL.compileFunDecl]
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

abbrev twp_call_invoke_env := @twp_call_invoke

/-- Function call invocation (`WP`): given `fnName ↦llbc_fn fd`, allocates the call frame,
    steps `.call fnName (valExprs argVals)` to `.callWrap`, and provides the `calleeEnv`
    characterization via `PL.lookupVarBlock`. -/
theorem wp_call_invoke {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Φ }}) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  unfold pointsToLLBCFn toRuntimeStmt
  iintro Hfn Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap (PL.compileFunDecl fd) argVals hlen hnodup
  have Hred : BaseStep.Reducible (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz
      (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := initCallFrame_calleeEnv hinit hlen_p
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  dsimp only [PL.compileFunDecl]
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

abbrev wp_call_invoke_env := @wp_call_invoke

/-- `Stmt.call dest fnName args` (`TWP`): evaluates `.call fnName ...` first, then `dest` to `.val [.ptr a]`,
    and stores the returned value into `dest`. -/
theorem twp_call {env : PL.Iris.VarEnv} {dest : Place} {fnName : FunName} {args : List Operand}
    {loc : RtLoc} {v_loc v_loc' v_old v_ret : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_ret = some v_loc')
    (hsz : v_ret.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) @ s; E [{ w_call,
      ∃ vs u_src,
        ⌜w_call = .val vs⌝ ∗
        HasValConcretizes v_ret vs ∗
        (u_src ↦anon v_ret) ∗
        WP (toRuntimePlace env dest) @ s; E [{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }] }] -∗
    WP (toRuntimeStmt env (.call dest fnName args)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_call]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro #Hinv Hcall
  iapply (PL.Iris.twp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply twp.wand $$ Hcall
  iintro %w_call ⟨%vs, %u_src, %hw_call, #Hvc, Hanon_pt, Hp⟩
  subst hw_call
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeL vs))
  iapply twp.wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
    subst hw_p
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (twp_assign_from_anon_store hsub hlook hloan_old hupd hsz hnotShr) $$
      Hinv Hha Hvc Hloc_pt Hanon_pt HΦ

/-- `Stmt.call dest fnName args` (`WP`): evaluates `.call fnName ...` first, then `dest` to `.val [.ptr a]`,
    and stores the returned value into `dest`. -/
theorem wp_call {env : PL.Iris.VarEnv} {dest : Place} {fnName : FunName} {args : List Operand}
    {loc : RtLoc} {v_loc v_loc' v_old v_ret : Val} {vh : ValHole} {a : PL.Addr}
    (hsub : ↑llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_ret = some v_loc')
    (hsz : v_ret.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBCInv -∗
    WP (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) @ s; E {{ w_call,
      ∃ vs u_src,
        ⌜w_call = .val vs⌝ ∗
        HasValConcretizes v_ret vs ∗
        (u_src ↦anon v_ret) ∗
        WP (toRuntimePlace env dest) @ s; E {{ w_p,
          ⌜w_p = .val [.ptr a]⌝ ∗
          HasHoleAddr loc v_loc vh a ∗
          (loc ↦llbc v_loc) ∗
          ▷ ((loc ↦llbc v_loc') -∗ (u_src ↦anon v_old) -∗ Φ .unit) }} }} -∗
    WP (toRuntimeStmt env (.call dest fnName args)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_call]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro #Hinv Hcall
  iapply (PL.Iris.wp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply wp_wand $$ Hcall
  iintro %w_call ⟨%vs, %u_src, %hw_call, #Hvc, Hanon_pt, Hp⟩
  subst hw_call
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL vs))
  iapply wp_wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%hw_p, #Hha, Hloc_pt, HΦ⟩
    subst hw_p
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (wp_assign_from_anon_store hsub hlook hloan_old hupd hsz hnotShr) $$
      Hinv Hha Hvc Hloc_pt Hanon_pt HΦ

/-- `callWrap` bubbles `panic` (`TWP`). -/
theorem twp_callWrap_panic {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    Φ (.eff .panic) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E [{ Φ }] :=
  PL.Iris.twp_callWrap_panic

/-- `callWrap` bubbles `panic` (`WP`). -/
theorem wp_callWrap_panic {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .panic) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E {{ Φ }} :=
  PL.Iris.wp_callWrap_panic

/-- High-level `LLBC` `callWrap` return rule (`TWP`):
    unregisters `retBlock ↦var v_ret` (`v_ret.hasOuterLoan = Bool.false`, `v_ret.sizeof = retSz`)
    from `LLBCInv`, deallocates all frame blocks via `PL.Iris.twp_callWrap_ret`, and returns `.val vs_ret`
    providing `HasValConcretizes v_ret vs_ret ∗ (u_ret ↦anon v_ret)`. -/
theorem twp_callWrap_llbc_ret (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hsub : ↑llbcN ⊆ E)
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    LLBCInv -∗
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var v_ret) -∗
    (∀ vs_ret u_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      HasValConcretizes v_ret vs_ret -∗
      (u_ret ↦anon v_ret) -∗
      Φ (.val vs_ret)) -∗
    WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) @ s; E [{ Φ }] := by
  iintro #Hinv Hbvs Hret HΦ
  iapply twp.fupd_twp
  imod (llbcInv_unregister_block hsub hloan) $$ Hinv Hret with
    ⟨%vs_ret, %u_ret, %hlen_vs, #Hvc, Hret_sz, Hret_sl, Hanon⟩
  imodintro
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  iapply (PL.Iris.twp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iapply HΦ $$ [//] Hvc Hanon

/-- High-level `LLBC` `callWrap` return rule (`WP`):
    unregisters `retBlock ↦var v_ret` (`v_ret.hasOuterLoan = Bool.false`, `v_ret.sizeof = retSz`)
    from `LLBCInv`, deallocates all frame blocks via `PL.Iris.wp_callWrap_ret`, and returns `.val vs_ret`
    providing `HasValConcretizes v_ret vs_ret ∗ (u_ret ↦anon v_ret)`. -/
theorem wp_callWrap_llbc_ret (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hsub : ↑llbcN ⊆ E)
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    LLBCInv -∗
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var v_ret) -∗
    ▷ (∀ vs_ret u_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      HasValConcretizes v_ret vs_ret -∗
      (u_ret ↦anon v_ret) -∗
      Φ (.val vs_ret)) -∗
    WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) @ s; E {{ Φ }} := by
  iintro #Hinv Hbvs Hret HΦ
  iapply fupd_wp
  imod (llbcInv_unregister_block hsub hloan) $$ Hinv Hret with
    ⟨%vs_ret, %u_ret, %hlen_vs, #Hvc, Hret_sz, Hret_sl, Hanon⟩
  imodintro
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  iapply (PL.Iris.wp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iintro !>
  iapply HΦ $$ [//] Hvc Hanon

/-! ### Mutual Function Verification (`AllFnSpecs` and `wp_prog_specs`) -/

/-- Family of function call specifications indexed by `i : ι`:
    for every `i`, given precondition `Pre i`, calling `fnOf i` on `valExprs (argsOf i)`
    satisfies postcondition `Post i`. -/
def AllFnSpecs (s : Stuckness) (E : CoPset) {ι : Type}
    (fnOf : ι → FunName) (argsOf : ι → List PL.PLVal)
    (Pre : ι → IProp GF) (Post : ι → PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(∀ i : ι, Pre i -∗
    WP (PL.Iris.Expr.call (fnOf i) (PL.Iris.EctxItem.valExprs (argsOf i))) @ s; E {{ Post i }})

/-- **Mutual Function Verification (`wp_prog_specs`)**:
    verifies an arbitrary family of (possibly mutually recursive) function specifications `i : ι`
    in `prog : LLBC.Prog` simultaneously via Löb induction.
    Because `Expr.call` takes a physical step (`HeadStep.callS`), `wp_call_invoke` introduces a `▷`
    before the `callWrap` body continuation, which strips the `▷` from the Löb induction hypothesis.
    Consequently, each function body is verified with full knowledge of `□ AllFnSpecs s E fnOf argsOf Pre Post`
    **without** any `▷` modality! -/
theorem wp_prog_specs {prog : LLBC.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι, ∃ fd : FunDecl,
      prog.findFun? (fnOf i) = some fd ∧
      (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
      ((PL.compileFunDecl fd).params ++
        (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
      (⊢@{IProp GF}
        LLBCInv -∗
        ownLLBCProg prog -∗
        □ AllFnSpecs s E fnOf argsOf Pre Post -∗
        Pre i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf i).length ∧
            localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd).retVar, retBlock) ::
                    ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
            localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
          WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
              (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Post i }})) :
    ⊢@{IProp GF} LLBCInv -∗ ownLLBCProg prog -∗ □ AllFnSpecs s E fnOf argsOf Pre Post := by
  iintro #Hinv #Hprog
  iloeb as IH
  iintro !>
  unfold AllFnSpecs
  iintro %i Hpre
  obtain ⟨fd, hfind, hlen, hnodup, hbody⟩ := Hspecs i
  unfold AllFnSpecs at hbody
  ihave #Hfn := ownLLBCProg_lookup hfind $$ Hprog
  iapply (wp_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply hbody $$ Hinv Hprog IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    [//] Hret_sz Hret_sl Hbvs

end StmtRules

/-! ## Section 6: Adequacy (`llbc_adequacy`, `llbc_adequacy_steps`, `llbc_twp_adequacy`) -/

section Adequacy

/-- **Iris Adequacy for `LLBC.Iris`** starting from an empty heap `(fns, ∅)`:
    allocates `LLBCInv` via `llbcInv_alloc_empty` and reduces to `PL.Iris.pl_adequacy_empty`. -/
theorem llbc_adequacy_empty {GF : BundledGFunctors} [LLBCGpreS .hasLC GF]
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBCInv -∗ ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ WP e {{ v, ⌜φ v⌝ }}) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Mem) } (fun v _ => φ v) := by
  refine wp_adequacy (GF := GF) .NotStuck e { fns := fns, heap := (∅ : PL.Mem) } φ ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  letI instPLGS : PL.Iris.PLGS .hasLC GF :=
    { toPLGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  imod llbcGhost_init_empty_names (GF := GF) with ⟨%γloc, %γaddr, Hbody⟩
  letI instLLBC : LLBCGS .hasLC GF :=
    { toLLBCGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell
      locName := γloc
      addrName := γaddr }
  imod (inv_alloc llbcN ⊤ LLBCInvBody) $$ [Hbody] with #Hinv
  · inext; iexact Hbody
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []
  have hwp_inst := @Hwp instLLBC
  unfold LLBCInv at hwp_inst
  ihave Hwp' := hwp_inst $$ Hinv Hfns
  iframe Hσ Hwp'

/-- Concrete instantiation of `llbc_adequacy_empty` using the canonical `LLBCS` functor bundle. -/
theorem llbc_adequacy (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ WP e {{ v, ⌜φ v⌝ }}) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Mem) } (fun v _ => φ v) :=
  llbc_adequacy_empty (GF := LLBCS) fns e φ Hwp

/-- **Single-thread `Steps` adequacy for `LLBC.Iris`**:
    if `LLBCInv -∗ ... -∗ WP e {{ v, ⌜φ v⌝ }}` holds under `LLBCGS .hasLC LLBCS`, then for every
    state `(e', σ')` reachable in `k` small-steps from `(e, { fns := fns, heap := ∅ })`:
    1. If `e' = .val v`, then `φ v` holds.
    2. Either `e'` is a value or `(e', σ')` can take another `Step`. -/
theorem llbc_adequacy_steps (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ WP e {{ v, ⌜φ v⌝ }})
    {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState}
    (hsteps : PL.Iris.Steps k e { fns := fns, heap := (∅ : PL.Mem) } e' σ') :
    (∀ v, e' = .val v → φ v) ∧
    ((∃ v, e' = .val v) ∨ ∃ e'' σ'', PL.Iris.Step e' σ' e'' σ'') := by
  have had := llbc_adequacy fns e φ Hwp
  have htp := hsteps.to_tp_steps
  refine ⟨fun v hv => ?_, ?_⟩
  · subst hv
    exact had.adequate_result [] σ' v htp
  · have hns := had.adequate_not_stuck [e'] σ' e' rfl htp (List.mem_singleton.mpr rfl)
    rcases hns with hval | ⟨obs, e'', σ'', efs, hprim⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hval
      exact .inl ⟨v, (ToVal.coe_of_toVal_eq_some hv).symm⟩
    · obtain ⟨rfl, rfl, _⟩ := PL.Iris.primStep_obs_efs_fns hprim
      exact .inr ⟨e'', σ'', hprim⟩

/-- **Total Adequacy (Strong Normalization) for `LLBC.Iris`** starting from an empty heap `(fns, ∅)`. -/
theorem llbc_twp_adequacy_empty {GF : BundledGFunctors} [LLBCGpreS .hasLC GF]
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Htwp : ∀ [LLBCGS .hasLC GF],
      ⊢@{IProp GF} LLBCInv -∗ ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ WP e [{ v, ⌜φ v⌝ }]) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Mem) } (fun v _ => φ v) ∧
    _root_.Relation.StronglyNormalizing Language.ErasedStep
      ([e], ({ fns := fns, heap := (∅ : PL.Mem) } : PL.Iris.RtState)) := by
  refine ⟨llbc_adequacy_empty (GF := GF) fns e φ (fun [LLBCGS .hasLC GF] => by
    iintro #Hinv Hfns
    iapply twp.to_wp
    iapply Htwp $$ Hinv Hfns), ?_⟩
  refine twp_total (hlc := .hasLC) (GF := GF) .NotStuck e
    { fns := fns, heap := (∅ : PL.Mem) } (fun v => iprop(⌜φ v⌝)) 0 0 ?_
  intro inst
  imod PL.Iris.plGhost_init_empty_names (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  letI instPLGS : PL.Iris.PLGS .hasLC GF :=
    { toPLGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  imod llbcGhost_init_empty_names (GF := GF) with ⟨%γloc, %γaddr, Hbody⟩
  letI instLLBC : LLBCGS .hasLC GF :=
    { toLLBCGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell
      locName := γloc
      addrName := γaddr }
  imod (inv_alloc llbcN ⊤ LLBCInvBody) $$ [Hbody] with #Hinv
  · inext; iexact Hbody
  imodintro
  iexists (fun σ _ _ _ => PL.Iris.PLStateInterp σ), (fun _ => 0), (fun _ => iprop(True)),
    (fun _ _ _ _ => fupd_intro)
  simp only []
  iframe Hσ
  iintro _
  have htwp_inst := @Htwp instLLBC
  unfold LLBCInv at htwp_inst
  iapply htwp_inst $$ Hinv Hfns

/-- Concrete instantiation of `llbc_twp_adequacy_empty` using the canonical `LLBCS` functor bundle. -/
theorem llbc_twp_adequacy (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Htwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ WP e [{ v, ⌜φ v⌝ }]) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Mem) } (fun v _ => φ v) ∧
    _root_.Relation.StronglyNormalizing Language.ErasedStep
      ([e], ({ fns := fns, heap := (∅ : PL.Mem) } : PL.Iris.RtState)) :=
  llbc_twp_adequacy_empty (GF := LLBCS) fns e φ Htwp

/-! ### `LLBC.Prog` Adequacy (`llbc_adequacy_prog`, `llbc_adequacy_prog_steps`, `llbc_adequacy_prog_with_specs`, `llbc_twp_adequacy_prog`) -/

/-- **Partial Adequacy for an `LLBC.Prog`** (`WP`):
    given `LLBCInv -∗ ownLLBCProg prog -∗ WP e {{ v, ⌜φ v⌝ }}`, concludes `.NotStuck` adequacy
    of `e` in `{ fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := ∅ }`. -/
theorem llbc_adequacy_prog (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ownLLBCProg prog -∗ WP e {{ v, ⌜φ v⌝ }}) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
      (fun v _ => φ v) :=
  llbc_adequacy (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e φ Hwp

/-- **Single-thread `Steps` adequacy for an `LLBC.Prog`** (`WP`). -/
theorem llbc_adequacy_prog_steps (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ownLLBCProg prog -∗ WP e {{ v, ⌜φ v⌝ }})
    {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState}
    (hsteps : PL.Iris.Steps k e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) } e' σ') :
    (∀ v, e' = .val v → φ v) ∧
    ((∃ v, e' = .val v) ∨ ∃ e'' σ'', PL.Iris.Step e' σ' e'' σ'') :=
  llbc_adequacy_steps (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e φ Hwp hsteps

/-- **Modular `LLBC.Prog` Adequacy with Mutual Function Verification (`llbc_adequacy_prog_with_specs`)**:
    combines `wp_prog_specs` with `llbc_adequacy_prog` so all functions in `prog` can be verified
    mutually (each assuming `□ AllFnSpecs` without `▷`) and then used to verify the main expression `e`. -/
theorem llbc_adequacy_prog_with_specs (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    {ι : Type} (fnOf : ι → FunName) (argsOf : ι → List PL.PLVal)
    (Pre : ∀ [LLBCGS .hasLC LLBCS], ι → IProp LLBCS)
    (Post : ∀ [LLBCGS .hasLC LLBCS], ι → PL.Iris.RtVal → IProp LLBCS)
    (Hspecs : ∀ [LLBCGS .hasLC LLBCS] (i : ι), ∃ fd : FunDecl,
      prog.findFun? (fnOf i) = some fd ∧
      (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
      ((PL.compileFunDecl fd).params ++
        (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
      (⊢@{IProp LLBCS}
        LLBCInv -∗
        ownLLBCProg prog -∗
        □ AllFnSpecs .NotStuck ⊤ fnOf argsOf Pre Post -∗
        Pre i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf i).length ∧
            localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd).retVar, retBlock) ::
                    ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
            localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
          WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
              (toRuntimeStmt calleeEnv fd.body)) {{ Post i }}))
    (Hmain : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS}
        LLBCInv -∗
        ownLLBCProg prog -∗
        □ AllFnSpecs .NotStuck ⊤ fnOf argsOf Pre Post -∗
        WP e {{ v, ⌜φ v⌝ }}) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
      (fun v _ => φ v) := by
  refine llbc_adequacy_prog prog e φ (fun [LLBCGS .hasLC LLBCS] => ?_)
  iintro #Hinv #Hprog
  ihave #Hall := wp_prog_specs Hspecs $$ Hinv Hprog
  iapply Hmain $$ Hinv Hprog Hall

/-- **Total Adequacy (Strong Normalization) for an `LLBC.Prog`** (`TWP`). -/
theorem llbc_twp_adequacy_prog (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Htwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ownLLBCProg prog -∗ WP e [{ v, ⌜φ v⌝ }]) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
      (fun v _ => φ v) ∧
    _root_.Relation.StronglyNormalizing Language.ErasedStep
      ([e], ({ fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) } : PL.Iris.RtState)) :=
  llbc_twp_adequacy (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e φ Htwp

end Adequacy

/-! ## Section 7: `PL`-Level Program Ownership, Mutual Verification, and Adequacy -/

section PLProgSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

/-- **Persistent `PL` program function-table ownership** `ownPLProg plProg`:
    owns persistent `fd.name ↦fn fd` points-tos for every function declaration `fd` in `plProg`. -/
def ownPLProg (plProg : PL.Prog) : IProp GF :=
  [∗list] fd ∈ plProg, (fd.name ↦fn fd)

instance instTimelessOwnPLProg (plProg : PL.Prog) :
    BI.Timeless (PROP := IProp GF) (ownPLProg plProg) := by
  unfold ownPLProg; infer_instance

instance instPersistentOwnPLProg (plProg : PL.Prog) :
    BI.Persistent (PROP := IProp GF) (ownPLProg plProg) := by
  unfold ownPLProg; infer_instance

theorem ownPLProg_nil :
    (ownPLProg ([] : PL.Prog) : IProp GF) ⊣⊢ emp := by
  unfold ownPLProg
  exact BI.BigSepL.bigSepL_nil (Φ := fun _ (fd : PL.FunDecl) => (fd.name ↦fn fd))

theorem ownPLProg_cons (fd : PL.FunDecl) (rest : PL.Prog) :
    (ownPLProg (fd :: rest) : IProp GF) ⊣⊢ (fd.name ↦fn fd) ∗ ownPLProg rest := by
  unfold ownPLProg
  exact BI.BigSepL.bigSepL_cons (Φ := fun _ (fd : PL.FunDecl) => (fd.name ↦fn fd))

theorem ownPLProg_append (p₁ p₂ : PL.Prog) :
    (ownPLProg (p₁ ++ p₂) : IProp GF) ⊣⊢ ownPLProg p₁ ∗ ownPLProg p₂ := by
  unfold ownPLProg
  exact BI.BigSepL.bigSepL_append (Φ := fun _ (fd : PL.FunDecl) => (fd.name ↦fn fd))

/-- Look up any function `plProg.findFun? fn = some plFd` inside `ownPLProg plProg`
    to obtain `fn ↦fn plFd`. -/
theorem ownPLProg_lookup {plProg : PL.Prog} {fn : FunName} {plFd : PL.FunDecl}
    (hfind : plProg.findFun? fn = some plFd) :
    ownPLProg plProg ⊢@{IProp GF} (fn ↦fn plFd) := by
  induction plProg with
  | nil => simp [PL.Prog.findFun?] at hfind
  | cons d ds ih =>
    simp only [PL.Prog.findFun?, List.find?_cons] at hfind
    cases hd : d.name == fn with
    | true =>
      rw [hd] at hfind
      injection hfind with hdeq
      subst hdeq
      have hname : d.name = fn := beq_iff_eq.mp hd
      rw [← hname]
      iintro H
      icases (ownPLProg_cons d ds).1 $$ H with ⟨Hfn, _⟩
      iexact Hfn
    | false =>
      rw [hd] at hfind
      iintro H
      icases (ownPLProg_cons d ds).1 $$ H with ⟨_, Hrest⟩
      iapply ih hfind $$ Hrest

/-- Unconditional entailment from `ownPLProg (PL.compileProg prog)` to `ownLLBCProg prog`. -/
theorem ownPLProg_compileProg_to_llbc (prog : LLBC.Prog) :
    ownPLProg (PL.compileProg prog) ⊢@{IProp GF} ownLLBCProg prog := by
  unfold ownLLBCProg
  iintro #Hprog
  iapply BigSepM.bigSepM_forall.2
  iintro %f %plFd %hget
  rw [PL.Iris.Prog.get?_toFnEnv] at hget
  iapply (ownPLProg_lookup hget) $$ Hprog

private theorem plProg_findFun?_of_mem_of_nodup {plProg : PL.Prog}
    (hnodup : (plProg.map PL.FunDecl.name).Nodup) {plFd : PL.FunDecl} (hmem : plFd ∈ plProg) :
    plProg.findFun? plFd.name = some plFd := by
  induction plProg with
  | nil => simp at hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_ds⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_ds
    · simp [PL.Prog.findFun?]
    · have hne : d.name ≠ plFd.name := fun heq => hnotmem (heq ▸ List.mem_map_of_mem hmem_ds)
      simp only [PL.Prog.findFun?, List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup_ds hmem_ds

private theorem ownPLProg_of_fnEnvMap_aux {fns : PL.Iris.FnEnv} {plProg : PL.Prog}
    (hsub : ∀ plFd ∈ plProg,
      Iris.Std.PartialMap.get? (M := PL.Iris.FnEnvF) fns plFd.name = some plFd) :
    ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ⊢@{IProp GF} ownPLProg plProg := by
  induction plProg with
  | nil =>
    iintro _
    iapply ownPLProg_nil.2
    itrivial
  | cons plFd rest ih =>
    iintro #Hmap
    have hget := hsub plFd (List.mem_cons_self ..)
    ihave #Hfd := BigSepM.bigSepM_lookup (M := PL.Iris.FnEnvF) hget $$ Hmap
    ihave #Hrest := ih (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) $$ Hmap
    iapply (ownPLProg_cons plFd rest).2
    iframe Hfd Hrest

private theorem ownPLProg_of_fnEnvMap {plProg : PL.Prog}
    (hnodup : (plProg.map PL.FunDecl.name).Nodup) :
    ([∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv plProg, (f ↦fn fd)) ⊢@{IProp GF} ownPLProg plProg := by
  refine ownPLProg_of_fnEnvMap_aux fun plFd hmem => ?_
  rw [PL.Iris.Prog.get?_toFnEnv]
  exact plProg_findFun?_of_mem_of_nodup hnodup hmem

/-- Equivalence between `ownPLProg (PL.compileProg prog)` and `ownLLBCProg prog`
    when `prog`'s function names are duplicate-free. -/
theorem ownPLProg_compileProg {prog : LLBC.Prog}
    (hnodup : (prog.map FunDecl.name).Nodup) :
    ownPLProg (PL.compileProg prog) ⊣⊢@{IProp GF} ownLLBCProg prog := by
  refine ⟨ownPLProg_compileProg_to_llbc prog, ?_⟩
  have hnodup_pl : ((PL.compileProg prog).map PL.FunDecl.name).Nodup := by
    simpa [PL.compileProg, List.map_map, Function.comp_def, PL.compileFunDecl] using hnodup
  exact ownPLProg_of_fnEnvMap hnodup_pl

/-- General `PL`-level function call invocation (`WP`): given `fnName ↦fn plFd`, allocates the call frame,
    steps `.call fnName (valExprs argVals)` to `.callWrap`, and provides the `calleeEnv`
    characterization via `PL.lookupVarBlock`. -/
theorem wp_pl_call_invoke {fnName : FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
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
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap plFd argVals hlen hnodup
  have Hred : BaseStep.Reducible (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock plFd.retSz
      (PL.Iris.toRuntimeStmt calleeEnv plFd.body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := initCallFrame_calleeEnv hinit hlen_p
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

/-- **`PL`-Level Mutual Function Verification (`wp_pl_prog_specs`)**:
    verifies an arbitrary family of (possibly mutually recursive) function specifications `i : ι`
    in an arbitrary `plProg : PL.Prog` simultaneously via Löb induction. -/
theorem wp_pl_prog_specs {plProg : PL.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι, ∃ plFd : PL.FunDecl,
      plProg.findFun? (fnOf i) = some plFd ∧
      plFd.params.length = (argsOf i).length ∧
      (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup ∧
      (⊢@{IProp GF}
        LLBCInv -∗
        ownPLProg plProg -∗
        □ AllFnSpecs s E fnOf argsOf Pre Post -∗
        Pre i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf i).length ∧
            localBlocks'.length = plFd.locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                (plFd.params.zip paramBlocks ++
                  (plFd.retVar, retBlock) ::
                    (plFd.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz plFd.retSz) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
            localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
          WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
              (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) @ s; E {{ Post i }})) :
    ⊢@{IProp GF} LLBCInv -∗ ownPLProg plProg -∗ □ AllFnSpecs s E fnOf argsOf Pre Post := by
  iintro #Hinv #Hprog
  iloeb as IH
  iintro !>
  unfold AllFnSpecs
  iintro %i Hpre
  obtain ⟨plFd, hfind, hlen, hnodup, hbody⟩ := Hspecs i
  unfold AllFnSpecs at hbody
  ihave #Hfn := ownPLProg_lookup hfind $$ Hprog
  iapply (wp_pl_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply hbody $$ Hinv Hprog IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    [//] Hret_sz Hret_sl Hbvs

end PLProgSpecs

section PLProgAdequacy

/-- **Partial Adequacy for an arbitrary `PL.Prog`** (`WP`):
    given `(plProg.map PL.FunDecl.name).Nodup` and `LLBCInv -∗ ownPLProg plProg -∗ WP e {{ v, ⌜φ v⌝ }}`,
    concludes `.NotStuck` adequacy of `e` in `{ fns := PL.Iris.Prog.toFnEnv plProg, heap := ∅ }`. -/
theorem llbc_adequacy_plProg (plProg : PL.Prog)
    (hnodup : (plProg.map PL.FunDecl.name).Nodup)
    (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ownPLProg plProg -∗ WP e {{ v, ⌜φ v⌝ }}) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Mem) }
      (fun v _ => φ v) := by
  refine llbc_adequacy (PL.Iris.Prog.toFnEnv plProg) e φ (fun [LLBCGS .hasLC LLBCS] => ?_)
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap hnodup $$ Hfns
  iapply Hwp $$ Hinv Hprog

/-- **Single-thread `Steps` adequacy for an arbitrary `PL.Prog`** (`WP`). -/
theorem llbc_adequacy_plProg_steps (plProg : PL.Prog)
    (hnodup : (plProg.map PL.FunDecl.name).Nodup)
    (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS],
      ⊢@{IProp LLBCS} LLBCInv -∗ ownPLProg plProg -∗ WP e {{ v, ⌜φ v⌝ }})
    {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState}
    (hsteps : PL.Iris.Steps k e
      { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Mem) } e' σ') :
    (∀ v, e' = .val v → φ v) ∧
    ((∃ v, e' = .val v) ∨ ∃ e'' σ'', PL.Iris.Step e' σ' e'' σ'') := by
  refine llbc_adequacy_steps (PL.Iris.Prog.toFnEnv plProg) e φ (fun [LLBCGS .hasLC LLBCS] => ?_) hsteps
  iintro #Hinv #Hfns
  ihave #Hprog := ownPLProg_of_fnEnvMap hnodup $$ Hfns
  iapply Hwp $$ Hinv Hprog

end PLProgAdequacy

end LeanDev.LLBC.Iris
