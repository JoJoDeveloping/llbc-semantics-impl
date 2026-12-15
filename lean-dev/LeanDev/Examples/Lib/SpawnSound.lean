import LeanDev.Examples.Lib.SpawnSpecs

/-!
# Reusable `spawn`, `JoinHandle<T>`, and `thread::scope` Extern Soundness (`SpawnSound`)

Domain-parametric soundness proofs for Rust-style concurrency (`ExternFnBodySound`):
- `spawnDetachedExtern` / `spawnDetached_sound` (`HasSpawnMagicSpecs`)
- `spawnJoinableExtern` / `spawnJoinable_sound` (`HasSpawnMagicSpecs`, `joinHandleSpec`)
- `joinExtern` / `join_sound` (`HasJoinMagicSpecs`, `joinHandleSpec`)
- `scope2Extern` / `scope2_sound` (`HasScopeMagicSpecs`)

Shared by `UnsafeSpawnAndScope`, `UnsafeArc`, and `UnsafeMutexGuard`.
-/

namespace LeanDev.LLBC.SpawnLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

section SharedHelpersAndChan

private theorem llbcLoansAt_eq_nil_of_hasBorrows (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (hnb : τ.hasBorrows = Bool.false) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v <;> rfl

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (hnb : τ.hasMutBorrows = Bool.false) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasMutBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v <;> rfl

private theorem llbcShrLeaves_eq_nil_aux (τ : LLBCSharp.Ty) (v_llbc : LLBC.Val) (hv : LLBC.DataVal)
    (hnb : τ.hasBorrows = Bool.false) : LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ =>
    cases v_llbc <;> cases hv <;> rfl

private theorem llbcShrLeaves_eq_nil_of_hasBorrows
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (_htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.llbcShrLeaves τ v hv = [] :=
  llbcShrLeaves_eq_nil_aux τ v hv hnb

private theorem llbcShrLeaves_isSync_of_isSync_local :
    ∀ {τ : LLBCSharp.Ty}, τ.isSync = Bool.true →
      ∀ {v_llbc : LLBC.Val} {hv : LLBC.DataVal}
        {l : LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal},
        l ∈ LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv → l.2.2.1.isSync = Bool.true := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync, Bool.and_eq_true] at hs
    cases v <;> cases hv
    all_goals first
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; cases hl)
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves, List.mem_append] at hl
         exact hl.elim (ih₀ hs.1) (ih₁ hs.2))
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync, Bool.and_eq_true] at hs
    cases v <;> cases hv
    all_goals first
      | (simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; cases hl)
      | (dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; exact ih₀ hs.1 hl)
      | (dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl; exact ih₁ hs.2 hl)
  | ref ρ τ' =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync] at hs
    cases v with
    | borrowShr _ =>
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, List.mem_singleton] at hl
      subst hl; exact hs
    | _ => simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl
  | refMut _ τ_in ih =>
    intro hs v hv l hl
    simp only [LLBCSharp.Ty.isSync] at hs
    cases v with
    | borrowMut _ v_in =>
      dsimp only [LLBCSharp.IrisWP.llbcShrLeaves] at hl
      split at hl
      · exact ih hs hl
      · cases hl
    | _ => simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ =>
    intro _ v hv _ hl
    cases v <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves] at hl

private theorem shrTokAt_append_local {ρ : LLBC.RegionVar}
    (xs ys : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.shrTokAt ρ (xs ++ ys) =
      LLBCSharp.IrisWP.shrTokAt ρ xs ++ LLBCSharp.IrisWP.shrTokAt ρ ys := by
  simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_append, List.map_append]

private theorem shrTokAt_send {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {leaves : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)}
    {ρ : LLBC.RegionVar} {γt γt' : LLBC.ThreadId}
    (hsync : ∀ l ∈ leaves, l.2.2.1.isSync = Bool.true)
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs leaves) :
    LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ xs) ⊢
      LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ xs) := by
  suffices hgen : ∀ (n : Nat)
      (xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val))
      (leaves : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)),
      xs.length ≤ n →
      (∀ l ∈ leaves, l.2.2.1.isSync = Bool.true) →
      LLBCSharp.IrisWP.ShrTokMatch xs leaves →
      LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ xs) ⊢
        LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ xs) from
    hgen xs.length xs leaves (Nat.le_refl _) hsync hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro xs leaves hlen hsync hsm
  cases leaves with
  | nil =>
    rw [LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at hsm; subst hsm
    dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter, List.map, LLBCSharp.IrisWP.rawShrTokBag]
    iintro $
  | cons hd tl =>
    rcases hd with ⟨r_l, ℓ_leaf, τ', hv'⟩
    cases xs with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
      rw [LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨_, _, hmatch, _, htail⟩
      have hsync_hd : τ'.isSync = Bool.true := hsync _ (.head _)
      have hsync_tl : ∀ l ∈ tl, l.2.2.1.isSync = Bool.true := fun l hl => hsync l (.tail _ hl)
      have hhd_ent : LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl q.toShrFrac u_pl ⊢
          LLBCSharp.IrisWP.rawShrTok γt' ℓ_pl q.toShrFrac u_pl := by
        by_cases hb : τ'.hasBorrows = Bool.true
        · simp only [hb, ↓reduceIte] at hmatch
          exact LLBCSharp.IrisWP.sym_rawShrTok_sync hsync_hd hmatch.2 hmatch.1
        · have hbf : τ'.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hmatch
          exact LLBCSharp.IrisWP.rawShrTok_sync hsync_hd hmatch
      have hrest_ent :
          LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (LLBCSharp.IrisWP.shrTokAt ρ rest) ⊢
            LLBCSharp.IrisWP.rawShrTokBag γt' (LLBCSharp.IrisWP.shrTokAt ρ rest) := by
        cases hhr : τ'.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at htail
          exact ih_n rest.length (by simp at hlen; omega) rest tl (Nat.le_refl _) hsync_tl htail
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : LLBCSharp.IrisWP.splitCallShrFor τ' u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨hsub, hafter⟩
            have happ := LLBCSharp.IrisWP.splitShrListFor_eq_some_append _ hsp
            have hsub_len : xs_sub.length < n := by
              have : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
              simp at hlen; omega
            have hafter_len : xs_after.length < n := by
              have := happ.2; simp at hlen; omega
            have hsync_sub : ∀ l ∈ LLBCSharp.IrisWP.llbcShrLeaves τ' u_pl hv',
                l.2.2.1.isSync = Bool.true :=
              fun l hl => llbcShrLeaves_isSync_of_isSync_local hsync_hd hl
            have hsub_ent := ih_n xs_sub.length hsub_len xs_sub
              (LLBCSharp.IrisWP.llbcShrLeaves τ' u_pl hv') (Nat.le_refl _) hsync_sub hsub
            have hafter_ent := ih_n xs_after.length hafter_len xs_after tl
              (Nat.le_refl _) hsync_tl hafter
            rw [← happ.1, shrTokAt_append_local]
            iintro Hrest
            icases (LLBCSharp.IrisWP.rawShrTokBag_append (γt := γt) _ _).mp $$ Hrest with ⟨Hsub, Hafter⟩
            iapply (LLBCSharp.IrisWP.rawShrTokBag_append (γt := γt') _ _).mpr
            isplitl [Hsub]
            · iapply hsub_ent $$ Hsub
            · iapply hafter_ent $$ Hafter
      by_cases hrx : (r_x == ρ) = true
      · have hflt : LLBCSharp.IrisWP.shrTokAt ρ ((r_x, ℓ_pl, q, u_pl) :: rest) =
            (ℓ_pl, q.toShrFrac, u_pl) :: LLBCSharp.IrisWP.shrTokAt ρ rest := by
          simp [LLBCSharp.IrisWP.shrTokAt, hrx]
        rw [hflt]
        dsimp only [LLBCSharp.IrisWP.rawShrTokBag]
        iintro ⟨Hhd, Hrest⟩
        isplitl [Hhd]
        · iapply hhd_ent $$ Hhd
        · iapply hrest_ent $$ Hrest
      · have hrxf : (r_x == ρ) = false := Bool.eq_false_iff.mpr hrx
        have hflt : LLBCSharp.IrisWP.shrTokAt ρ ((r_x, ℓ_pl, q, u_pl) :: rest) =
            LLBCSharp.IrisWP.shrTokAt ρ rest := by
          simp [LLBCSharp.IrisWP.shrTokAt, hrxf]
        rw [hflt]
        exact hrest_ent

private theorem isSend_of_mem_llbcLoansAt {ρ : LLBC.RegionVar} {τ : LLBCSharp.Ty} {v : LLBC.Val}
    (hs : τ.isSend = Bool.true) :
    ∀ p ∈ LLBCSharp.IrisWP.llbcLoansAt ρ τ v, p.2.isSend = Bool.true := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.isSend, Bool.and_eq_true] at hs
    cases v with
    | pair v₀ v₁ =>
      intro p hp
      simp only [LLBCSharp.IrisWP.llbcLoansAt, List.mem_append] at hp
      exact hp.elim (ih₀ hs.1 p) (ih₁ hs.2 p)
    | _ => intro p hp; simp [LLBCSharp.IrisWP.llbcLoansAt] at hp
  | refMut ρ' τ' =>
    simp only [LLBCSharp.Ty.isSend] at hs
    cases v with
    | borrowMut ℓ_pl _ =>
      intro p hp
      dsimp only [LLBCSharp.IrisWP.llbcLoansAt] at hp
      by_cases heq : ρ' == ρ
      · simp only [heq, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact hs
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp
    | _ => intro p hp; simp [LLBCSharp.IrisWP.llbcLoansAt] at hp
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    intro p hp; cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt] at hp

private theorem concreteAbsInterpG_shr_in_trivial {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE)
    {γt : LLBC.ThreadId} (shrIns : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)) :
    let _ : HasMagicSpecs GF SpecE := { mspecs := MSpec }
    LLBCSharp.IrisWP.rawShrTokBag γt shrIns ⊢@{IProp GF}
      LLBCSharp.IrisWP.ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] shrIns
        (LLBCSharp.IrisWP.unitBackITree (Eff := SpecE)) true := by
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpec }
  iintro Hshr_back
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro; iexact Hshr_back
  · iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [LLBCSharp.IrisWP.unitBackITree, wpMWithFail, wpWithFail]
    rw [wpWithAbort_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplit; · ipureintro; rfl
    iframe Hwp_b
    isplitr [Hshr_back]
    · unfold LLBCSharp.IrisWP.absMutBorrowOutputs; ipureintro; trivial
    · iexact Hshr_back

private theorem absMutBorrowOutputs_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {s₁ s₂ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₁ hvs₂ : List LLBC.DataVal},
      hvs₁.length = s₁.length →
      (LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s₁ hvs₁ ∗
        LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s₂ hvs₂) ⊢
        LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L (s₁ ++ s₂) (hvs₁ ++ hvs₂)
  | [], _, [], _, _ => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨_, H₂⟩; iexact H₂
  | (ℓ, τ) :: s₁', _, hv :: hvs₁', hvs₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.cons_append, LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨⟨Hhd, Htl⟩, H₂⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply absMutBorrowOutputs_append hlen; iframe Htl H₂
  | _ :: _, _, [], _, hlen | [], _, _ :: _, _, hlen => by simp at hlen

private theorem rawShrTokBag_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (xs ys : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)),
      (LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt xs ∗
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt ys) ⊢
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (xs ++ ys)
  | [], ys => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨_, H⟩; iexact H
  | x :: xs, ys => by
    dsimp only [List.cons_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨⟨Hhd, Htl⟩, Hy⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply rawShrTokBag_append; iframe Htl Hy

private theorem qp_half_add_quarter : (1 : Qp).half + Qp.quarter = Qp.threeQuarters :=
  Subtype.ext (by grind)

private theorem qp_threeQuarters_add_quarter : Qp.threeQuarters + Qp.quarter = 1 :=
  Subtype.ext (by grind)

private theorem chan_n0_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem syncN_sub_top : (↑LLBC.Iris.syncN : CoPset) ⊆ ⊤ :=
  CoPset.subseteq_top

private theorem chan_n1_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem wp_callWrap_bind {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E {{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }} ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} :=
  PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz) e

private theorem wp_callWrap_twp_local {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E [{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }] ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_callWrap_bind
  iapply _root_.Iris.twp.to_wp
  iexact H

/-- Shared `PL` spin-poll loop statement reading channel tag cell until `tag ≠ 0`. -/
def chanPollLoopStmt (chVar tagVar condVar : PL.Var) : PL.Stmt :=
  .loop
    (.seq (.atomicLoad (.var tagVar) (.copy (.var chVar) 1))
      (.seq (.assign (.var condVar) (.binop .eq (.copy (.var tagVar) 1) (.lit (.int 0))))
        (.ite (.copy (.var condVar) 1) (.cont 0) (.brk 0))))

theorem wp_chan_poll_loop {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch : GName}
    (env : PL.Iris.VarEnv) (chVar tagVar condVar : PL.Var)
    {b_ch b_tag b_cond : PL.BlockId} {c_tag c_cond : PL.Cell}
    (hch : env chVar = some b_ch) (htag : env tagVar = some b_tag) (hcond : env condVar = some b_cond) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.threeQuarters -∗
    (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) -∗
    (⟨b_tag, 0⟩ ↦cell c_tag) -∗
    (⟨b_cond, 0⟩ ↦cell c_cond) -∗
    WP (PL.Iris.toRuntimeStmt env (chanPollLoopStmt chVar tagVar condVar)) @ st; E {{ w,
      ∃ (tag : Int) (vs_pad : PL.PLVal) (c_cond' : PL.Cell),
        ⌜w = PL.Iris.RtVal.val [.lit .unit] ∧ (tag = 1 ∨ tag = (-1)) ∧ vs_pad.length = τ_R.sizeof⌝ ∗
        (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) ∗
        (⟨b_tag, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨b_cond, 0⟩ ↦cell c_cond') ∗
        (⟨bi_chan, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨bi_chan, 1⟩ ↦slice{.own 1} vs_pad) ∗
        chanTok (GF := GF) γ_ch ∗
        (if tag = 1 then
          ∃ (v_ret : LLBC.Val) (r_hv : LLBC.DataVal) (retHVs : List LLBC.DataVal)
            (γt_src : LLBC.ThreadId),
            ⌜LLBC.OwnPlainValTyLLBC τ_R v_ret r_hv⌝ ∗
            LLBC.Iris.ownVal γt_src v_ret vs_pad ∗
            chanShot γ_ch (some (r_hv, retHVs))
         else chanShot γ_ch none) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E := chan_n0_sub hsub
  dsimp only [chanPollLoopStmt, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hch, htag, hcond]
  dsimp only
  iintro #Hcinv Ho_phys Hch Htag Hcond
  ihave Htag_ex : (iprop(∃ ct : PL.Cell, ⟨b_tag, 0⟩ ↦cell ct) : IProp GF) $$ [Htag]
  · iexists c_tag; iexact Htag
  ihave Hcond_ex : (iprop(∃ cc : PL.Cell, ⟨b_cond, 0⟩ ↦cell cc) : IProp GF) $$ [Hcond]
  · iexists c_cond; iexact Hcond
  iloeb as IH
  icases Htag_ex with ⟨%c_tag, Htag⟩
  icases Hcond_ex with ⟨%c_cond, Hcond⟩
  pl_steps
  iapply _root_.Iris.wp_atomic
  imod (CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))
      γ_chan Qp.threeQuarters (chanPhysInv τ_R bi_chan γ_chan γ_ch) hsub0) $$ Hcinv Ho_phys
    with ⟨Hphys, Ho_phys, Hclose⟩
  icases Hphys with >Hphys
  iunfold chanPhysInv at Hphys
  icases Hphys with (H0 | H1 | Hm1)
  · icases H0 with Hcell0
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 0))) $$ Hcell0
    iintro !> Hcell0'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Hcell0'] with -
    · ileft; inext; iunfold chanPhysInv; ileft; iexact Hcell0'
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if True then (1 : Int) else 0) = 1 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_step; pl_step; pl_step; pl_step; pl_step
    iapply PL.Iris.wp_val
    iapply PL.Iris.wp_loop_cont_zero
    iapply IH $$ Ho_phys Hch [Htag] [Hcond]
    · iexists (.lit (.int 0)); iexact Htag
    · iexists PL.Cell.true; iexact Hcond
  · icases H1 with ⟨%vs_ret, %v_ret, %r_hv, %retHVs, %γt_src,
      %⟨hplain_ret, hlen_ret⟩, Hcell1, Hsl_ret, Hown_ret, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : CancelableInvariant.own γ_chan (1 : Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) Qp.threeQuarters Qp.quarter
      rw [qp_threeQuarters_add_quarter] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 1))) $$ Hcell1
    iintro !> Hcell1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iexists 1, vs_ret, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inl rfl, hlen_ret⟩
    iframe Hch Htag Hcond Hcell1' Hsl_ret Htok
    simp only [↓reduceIte]
    iexists v_ret, r_hv, retHVs, γt_src
    isplit; · ipureintro; exact hplain_ret
    iframe Hown_ret Hshot
  · icases Hm1 with ⟨%vs_pad, %hlen_pad, Hcellm1, Hsl_pad, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : CancelableInvariant.own γ_chan (1 : Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) Qp.threeQuarters Qp.quarter
      rw [qp_threeQuarters_add_quarter] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int (-1)))) $$ Hcellm1
    iintro !> Hcellm1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (-1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iexists (-1), vs_pad, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inr rfl, hlen_pad⟩
    iframe Hch Htag Hcond Hcellm1' Hsl_pad Htok
    simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    iexact Hshot

theorem chan_cancel_res {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {cid : Nat} {γ_ch γ_res : GName}
    {Φ_child : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {opt_r : Option (LLBC.DataVal × List LLBC.DataVal)} :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Φ_child) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanTok γ_ch -∗
    chanShot γ_ch opt_r ={E}=∗
    ▷ Φ_child opt_r := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E := chan_n1_sub hsub
  iintro #Hcinv Ho_res Htok #Hshot
  imod (CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat))
      γ_res (1 : Qp).half (chanResInv γ_ch γ_res Φ_child) hsub1) $$ Hcinv Ho_res
    with ⟨Hres, Ho_res, Hclose⟩
  iunfold chanResInv at Hres
  icases Hres with (Hbad | Hdone)
  · icases Hbad with >Htok_bad
    iexfalso
    iapply chanTok_excl $$ Htok Htok_bad
  · icases Hdone with ⟨%opt_r', >Hshot', >Ho_res', HΦ⟩
    icases chanShot_agree $$ Hshot Hshot' with %heq_opt
    subst heq_opt
    icombine_half Ho_res Ho_res' as Ho_full
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [subset_union_diff hsub1]
    imodintro
    iexact HΦ

theorem wp_chan_finish_val {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF]
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {vs_ret : PL.PLVal} {v_ret : LLBC.Val} {r_hv : LLBC.DataVal} {retHVs : List LLBC.DataVal}
    {γt_src : LLBC.ThreadId}
    (hplain : LLBC.OwnPlainValTyLLBC τ_R v_ret r_hv) (hlen : vs_ret.length = τ_R.sizeof) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦slice vs_ret) -∗
    LLBC.Iris.ownVal γt_src v_ret vs_ret -∗
    Ψ_res (some (r_hv, retHVs)) -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int 1)])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := chan_n0_sub syncN_sub_top
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := chan_n1_sub syncN_sub_top
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hsl_ret Hown_ret HΨ_res
  iapply _root_.Iris.fupd_wp
  imod (CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold chanResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (chan_shoot (some (r_hv, retHVs))) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΨ_res] with -
    · inext; iunfold chanResInv; iright
      iexists (some (r_hv, retHVs))
      iframe Hshot Ho_res HΨ_res
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold chanPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int 1))) $$ Hcell0
      iintro !> Hcell1
      imod Hclose0 $$ [Hcell1 Hsl_ret Hown_ret Ho_chan Htok] with -
      · inext; iunfold chanPhysInv; iright; ileft
        iexists vs_ret, v_ret, r_hv, retHVs, γt_src
        isplit; · ipureintro; exact ⟨hplain, hlen⟩
        iframe Hcell1 Hsl_ret Hown_ret Ho_chan Htok Hshot
      imodintro; itrivial
    · icases H1 with ⟨%_, %_, %_, %_, %_, _, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%opt_bad, Hbad''⟩
    icases Hbad'' with ⟨>Hshot_bad, _⟩
    iexfalso; iapply chanPending_shot_excl $$ Hpend Hshot_bad

theorem wp_chan_finish_panic {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF]
    {τ_R : LLBC.Ty} {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    {vs_pad : PL.PLVal} (hlen : vs_pad.length = τ_R.sizeof) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦slice vs_pad) -∗
    Ψ_res none -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int (-1))])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := chan_n0_sub syncN_sub_top
  have hsub1 : (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := chan_n1_sub syncN_sub_top
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hsl_pad HΨ_res
  iapply _root_.Iris.fupd_wp
  imod (CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold chanResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (chan_shoot none) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΨ_res] with -
    · inext; iunfold chanResInv; iright
      iexists none
      iframe Hshot Ho_res HΨ_res
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold chanPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int (-1)))) $$ Hcell0
      iintro !> Hcellm1
      imod Hclose0 $$ [Hcellm1 Hsl_pad Ho_chan Htok] with -
      · inext; iunfold chanPhysInv; iright; iright
        iexists vs_pad
        isplit; · ipureintro; exact hlen
        iframe Hcellm1 Hsl_pad Ho_chan Htok Hshot
      imodintro; itrivial
    · icases H1 with ⟨%_, %_, %_, %_, %_, _, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, _, Htok_bad, _⟩
      iexfalso; iapply chanTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%opt_bad, Hbad''⟩
    icases Hbad'' with ⟨>Hshot_bad, _⟩
    iexfalso; iapply chanPending_shot_excl $$ Hpend Hshot_bad

theorem wp_threadRoot_chan_child_with {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {regions : List LLBC.RegionVar}
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, params := [("env", τ_Env)], retTy := τ_R, regions := regions, emitBack := false })
    (hreg_cases : regions = [] ∨ ∃ r_env, regions = [r_env])
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hm_false_of_nil : regions = [] → (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false)
    (henv_noproj : (LLBCSharp.toSymbolicTy τ_Env).hasProjTy = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
        LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false])
    {γt_parent γt_child : LLBC.ThreadId}
    {v_env : LLBC.Val} {hv_env : LLBC.DataVal} {vs_env : PL.PLVal}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hll_env : v_env.isLLBC = Bool.true)
    (htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env)
    (hsm_env : LLBCSharp.IrisWP.ShrTokMatch shrArgs
      (LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env))
    {cid : Nat} {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : GName}
    {Φ_child Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF}
    (hm : Bool := (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows)
    (hm_eq : hm = (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows := by rfl)
    (Hpack_none : Φ_child none ⊢ Ψ_res none)
    (Hpack_some : ∀ r_hv retHVs,
      (if regions.isEmpty then iprop(True)
       else ∀ r_env, ⌜regions = [r_env]⌝ -∗
         LLBCSharp.IrisWP.absMutBorrowOutputs γt_parent id
           (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env) retHVs ∗
         LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)) -∗
      Φ_child (some (r_hv, retHVs)) -∗ Ψ_res (some (r_hv, retHVs)))
    (hr_ns : ∀ r ∈ regions, r ≠ LLBCSharp.staticRegion := by decide) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ SpecE
          { mspecs := MSpecs γt' } lp.toSymbolicProg lp.fnEnv) -∗
    LLBC.Iris.LLBCThread γt_child -∗
    LLBC.Iris.ownVal γt_parent v_env vs_env -∗
    LLBCSharp.IrisWP.rawShrTokBag γt_parent
      (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
    (⟨bi_chan, 1⟩ ↦slice List.replicate τ_R.sizeof .bot) -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) γ_chan
      (chanPhysInv τ_R bi_chan γ_chan γ_ch) -∗
    CancelableInvariant.own γ_chan Qp.quarter -∗
    CancelableInvariant.cinv ((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) γ_res
      (chanResInv γ_ch γ_res Ψ_res) -∗
    CancelableInvariant.own γ_res (1 : Qp).half -∗
    chanPending γ_ch -∗
    ▷ LeanDev.ITree.Iris.wpMWith ⊤ (Φ_child none)
        (if regions.isEmpty then
          ITree.bind (cb_sem [hv_env]) fun
            | .inl (r, _) => .ret (r, [])
            | .inr _      => ITree.unwind
         else
          scopeBranchITree hm cb_sem hv_env)
        (fun res => Φ_child (some res)) -∗
    WP (PL.Iris.Expr.threadRoot ⟨bi_chan, 0⟩
        (PL.Iris.Expr.call cbName (PL.Iris.EctxItem.valExprs [vs_env]))) @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
  iintro #HAll Hth Hown_env Hshr_env Hsl_pad #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hwp_cb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env $$ Hown_env
  ihave Hshr_env_c : LLBCSharp.IrisWP.rawShrTokBag γt_child
      (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) $$ [Hshr_env]
  · have hsync := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
    iapply LLBCSharp.IrisWP.shrTokMatch_send hsync hsm_env $$ Hshr_env
  have hlen_pls_cb : ([vs_env] : List PL.PLVal).length = cb_sig.toSymbolicStub.params.length := by
    rw [hsig_eq]; rfl
  let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
      hfd := hcb_fd
      arg_pls := [vs_env]
      arg_llbcs := [v_env]
      arg_hvs := [hv_env]
      shrArgs := shrArgs
      hlen_pls := hlen_pls_cb
      Φ_fail := FailPost.unwindOnly (Φ_child none)
      Ψ_itree := fun out =>
        wpWith (MSpecs γt_child) ⊤ (Φ_child none)
          (match out with
           | .inl (r, backs) =>
             if regions.isEmpty then .ret (r, [])
             else if hm then
               match backs with
               | [back] => ITree.bind (back []) fun retHVs => .ret (r, retHVs)
               | _ => ITree.ub
             else .ret (r, [])
           | .inr _ => ITree.unwind)
          (fun res => Φ_child (some res)) }
  iapply PL.Iris.wp_threadRoot_bind
  ihave HProg := HAll $$ %γt_child %⊤ []
  · ipureintro; exact syncN_sub_top
  iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
  iunfold LLBC.Iris.LAllFnSpecs at HProg
  iunfold LLBC.Iris.LWP at HProg
  ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Hshr_env_c Hwp_cb] Hth
  · unfold LLBCSharp.IrisWP.funSpecPre
    iexists cb_sem
    have htm_cb : List.Forall₂
        (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
      dsimp only [idx_cb]; rw [hsig_eq]
      exact .cons htm_env .nil
    have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
        ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
          fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      dsimp only [idx_cb]; rw [hsig_eq]
      simp only [LLBC.FunSig.toSymbolicStub, List.map, List.zip_cons_cons, List.zip_nil_left,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hsm_env
    have hlen_ll_cb : idx_cb.arg_llbcs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    have hlen_hv_cb : idx_cb.arg_hvs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    isplit; · ipureintro; exact ⟨hcb_sem, hlen_ll_cb, hlen_hv_cb, htm_cb, hshr_cb⟩
    isplitl [Hown_env_c]
    · dsimp only [idx_cb, List.zip, List.zipWith]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hown_env_c]
      · isplit; · ipureintro; exact hll_env
        · iexact Hown_env_c
      · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
    isplitl [Hshr_env_c]
    · dsimp only [idx_cb]; iexact Hshr_env_c
    · iintro !>
      irevert Hwp_cb
      dsimp only [idx_cb, wpMWithFail, wpWithFail, FailPost.unwindOnly]
      cases hre : regions.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [scopeBranchITree, wpMWith, wpWith]
        erw [LeanDev.ITree.Iris.wpWithAbort_bind_eq]
        iintro H; iexact H
      · simp only [↓reduceIte]
        dsimp only [wpMWith, wpWith]
        erw [LeanDev.ITree.Iris.wpWithAbort_bind_eq]
        iintro H; iexact H
  irevert Hcb_call
  dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
  iintro Hcb_call
  iapply _root_.Iris.wp_wand $$ Hcb_call
  iintro %w_cb ⟨_, Hpost⟩
  cases w_cb with
  | eff eff =>
    cases eff with
    | panic =>
      irevert Hpost
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      iintro ⟨%_, %_, Hpanic_fupd, -⟩
      iapply PL.Iris.wp_threadRoot_panic
      iintro !>
      iapply _root_.Iris.fupd_wp
      imod Hpanic_fupd with Hpanic
      irevert Hpanic
      rw [LeanDev.ITree.Iris.wpWith_unwind]
      iintro Hpanic
      imod Hpanic
      imodintro
      ihave HΨ := Hpack_none $$ Hpanic
      iapply (wp_chan_finish_panic List.length_replicate) $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_pad HΨ
    | abort =>
      iapply PL.Iris.wp_threadRoot_abort
      iintro !>
      itrivial
    | ret | brk _ | cont _ =>
      irevert Hpost; dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro Hbad; iexfalso; iexact Hbad
  | val vs_ret =>
    irevert Hpost
    dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
    iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
      ⟨%hlen_ret, %hll_ret, %hol_ret, %hsz_ret, %htm_ret, %hlen_b, %hsm_ret⟩,
      Hown_ret, Hraw_ret, Hfupd_k, Hconc_list⟩
    have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
      (hasBorrows_toSymbolicTy τ_R).trans hret_nb
    have hret_sz_sym : (LLBCSharp.toSymbolicTy τ_R).sizeof = τ_R.sizeof := sizeof_toSymbolicTy τ_R
    have hlen_ret' : vs_ret.length = τ_R.sizeof := by
      rw [hsig_eq] at hlen_ret; exact hlen_ret.trans hret_sz_sym
    have hplain_ret : LLBC.OwnPlainValTyLLBC τ_R v_ret_llbc hv_ret := by
      rw [hsig_eq] at htm_ret
      exact tyMatchesLLBC_to_ownPlainValTyLLBC hret_nb htm_ret
    have hshrRets_nil : shrRets = [] := by
      rw [hsig_eq] at htm_ret hsm_ret
      dsimp only [LLBC.FunSig.toSymbolicStub] at htm_ret hsm_ret
      have hleaves := llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
      rw [hleaves] at hsm_ret; exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm_ret
    subst hshrRets_nil
    have hpos : 1 ≤ τ_R.sizeof := LLBC.Ty.sizeof_pos τ_R
    have hne_empty : vs_ret.isEmpty = false := by
      cases hvs : vs_ret with
      | nil => simp [hvs] at hlen_ret'; omega
      | cons _ _ => rfl
    have hne_pad : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hlen_store : vs_ret.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simp [hlen_ret']
    iapply PL.Iris.wp_threadRoot_val
    iintro !>
    rw [hne_empty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply PL.Iris.wp_seq
    rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
    iapply (PL.Iris.wp_store hne_pad hlen_store) $$ Hsl_pad
    iintro !> Hsl_vs
    iintro !>
    have hret_loans : ∀ ρ, LLBCSharp.IrisWP.llbcLoansAt ρ (LLBCSharp.toSymbolicTy τ_R) v_ret_llbc = [] :=
      fun ρ => llbcLoansAt_eq_nil_of_hasBorrows ρ hret_nb_sym
    rcases hreg_cases with rfl | ⟨r_env, rfl⟩
    · have hcb_mut : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).hasNonStaticMutSignature = Bool.false := by
        dsimp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq]
        dsimp only [List.map, List.any]
        rw [hasNonStaticMutBorrows_false_of_hasMutBorrows_false (hm_false_of_nil rfl),
          hasNonStaticMutBorrows_false_of_hasMutBorrows_false
            (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hret_nb_sym)]
        decide
      have hcb_regs : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).regions = [] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      irevert Hfupd_k
      rw [hcb_mut]
      simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      iintro Hfupd_k
      iapply _root_.Iris.fupd_wp
      imod Hfupd_k
      irevert Hfupd_k
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro Hfupd_ret
      imod Hfupd_ret
      imodintro
      ihave HΨ : Ψ_res (some (hv_ret, [])) $$ [Hfupd_ret]
      · iapply (Hpack_some hv_ret [])
        · simp only [List.isEmpty_nil, ↓reduceIte]; ipureintro; trivial
        · iexact Hfupd_ret
      iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ
    · have hcb_mut : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).hasNonStaticMutSignature = hm := by
        dsimp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq, hm_eq]
        dsimp only [List.map, List.any]
        rw [hasNonStaticMutBorrows_false_of_hasMutBorrows_false
          (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hret_nb_sym),
          Bool.or_false, Bool.or_false]
      have hcb_emit : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).emitBack = false := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hcb_regs : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).regions = [r_env] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hparams_cb : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).params = [("env", LLBCSharp.toSymbolicTy τ_Env)] := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]; rfl
      have hret_cb : ({ cb_sig.toSymbolicStub with
          locals := cb_locals, retVar := cb_retVar, body := cb_body } :
          LLBCSharp.FunDecl).retTy = LLBCSharp.toSymbolicTy τ_R := by
        dsimp only [LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]
      have hcb_noproj : ({ cb_sig.toSymbolicStub with
            locals := cb_locals, retVar := cb_retVar, body := cb_body } :
            LLBCSharp.FunDecl).hasProjSig = Bool.false := by
        dsimp only [LLBCSharp.FunDecl.hasProjSig, LLBC.FunSig.toSymbolicStub]
        rw [hsig_eq]
        dsimp only [List.map, List.any, List.isEmpty]
        rw [henv_noproj, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret_nb_sym]
        rfl
      irevert Hfupd_k Hconc_list
      rw [hcb_mut]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases hm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hfupd_k Hconc_list
        irevert Hconc_list
        rw [show cb_sig.toSymbolicStub.regions.zip
              (List.map (fun _ => LLBCSharp.IrisWP.unitBackITree (Eff := SpecE))
                cb_sig.toSymbolicStub.regions) =
              [(r_env, LLBCSharp.IrisWP.unitBackITree)] from by rw [hcb_regs]; rfl]
        rw [show ({ cb_sig.toSymbolicStub with
              locals := cb_locals, retVar := cb_retVar, body := cb_body } :
              LLBCSharp.FunDecl).hasProjSig = Bool.false from hcb_noproj]
        rw [show Bool.not cb_sig.toSymbolicStub.emitBack = Bool.true from by rw [hcb_emit]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hconc_list
        icases BI.BigSepL.bigSepL_singleton.mp $$ Hconc_list with Hconc
        iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc
        icases Hconc with ⟨Hshr_back, -⟩
        iapply _root_.Iris.fupd_wp
        imod Hfupd_k
        irevert Hfupd_k
        rw [LeanDev.ITree.Iris.wpWith_ret]
        iintro HΦ_k
        imod HΦ_k
        have hshr_nil : LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] := rfl
        irevert Hshr_back
        dsimp only
        rw [hshr_nil]
        iintro Hshr_back
        imod Hshr_back $$ [] [] with Hshr_c
        · ipureintro; rfl
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        ihave Hshr_p : LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)
            $$ [Hshr_c]
        · have hsync_all := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
          iapply (shrTokAt_send hsync_all hsm_env)
          iexact Hshr_c
        have hmut_f : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false := hm_eq.symm
        have hloans_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env = [] :=
          LLBCSharp.IrisWP.llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false
            (hr_ns r_env List.mem_cons_self) v_env hmut_f
        imodintro
        ihave HΨ : Ψ_res (some (hv_ret, [])) $$ [Hshr_p HΦ_k]
        · iapply (Hpack_some hv_ret []) $$ [Hshr_p] [HΦ_k]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            iintro %r' %hr'
            injection hr' with hr_eq
            subst hr_eq
            isplitr [Hshr_p]
            · rw [hloans_nil]; unfold LLBCSharp.IrisWP.absMutBorrowOutputs; ipureintro; trivial
            · iexact Hshr_p
          · iexact HΦ_k
        iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
          Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ
      | true =>
        simp only [↓reduceIte]
        rw [hcb_mut, hcb_regs] at hlen_b
        dsimp only [List.length] at hlen_b
        rcases backHVs with _ | ⟨back_0, _ | _⟩ <;> try (simp at hlen_b)
        iintro Hfupd_k Hconc_list
        irevert Hconc_list
        rw [show cb_sig.toSymbolicStub.regions.zip [back_0] = [(r_env, back_0)] from by
          rw [hcb_regs]; rfl]
        rw [show ({ cb_sig.toSymbolicStub with
              locals := cb_locals, retVar := cb_retVar, body := cb_body } :
              LLBCSharp.FunDecl).hasProjSig = Bool.false from hcb_noproj]
        rw [show Bool.not cb_sig.toSymbolicStub.emitBack = Bool.true from by rw [hcb_emit]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hconc_list
        icases BI.BigSepL.bigSepL_singleton.mp $$ Hconc_list with Hconc
        iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc
        icases Hconc with ⟨-, Hconc_b⟩
        have hshr_nil : LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] := rfl
        irevert Hconc_b
        rw [hparams_cb, hret_cb]
        dsimp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [hret_loans r_env, hshr_nil]
        iintro Hconc_b
        iapply _root_.Iris.fupd_wp
        imod Hfupd_k
        irevert Hfupd_k
        erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        iintro Hwp_b
        ihave Hconc_b' := Hconc_b $$ %(@List.nil LLBC.DataVal) %(FailPost.unwindOnly (Φ_child none))
          %(fun retHVs => wpWith (MSpecs γt_child) ⊤ (Φ_child none)
            (.ret (hv_ret, retHVs)) (fun res => Φ_child (some res)))
          %rfl
        irevert Hconc_b' Hwp_b
        dsimp only [wpMWithFail, wpWithFail, FailPost.unwindOnly, wpWith]
        iintro Hconc_b' Hwp_b
        imod Hconc_b' $$ Hwp_b [] []
          with ⟨%retHVs, %_, Hwp_ret, Hborr_c, Hshr_c⟩
        · unfold LLBCSharp.IrisWP.absMutLoanInputs; ipureintro; trivial
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        have hfm_borr :
            (List.flatMap
              (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
                LLBCSharp.IrisWP.llbcLoansAt r_env q.fst.snd q.snd)
              [(("env", LLBCSharp.toSymbolicTy τ_Env), v_env)]) =
            LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        irevert Hwp_ret Hborr_c
        rw [hfm_borr, LeanDev.ITree.Iris.wpWithAbort_ret]
        iintro HΦ_k Hborr_c
        imod HΦ_k
        ihave Hborr_p : LLBCSharp.IrisWP.absMutBorrowOutputs γt_parent id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env) v_env) retHVs
            $$ [Hborr_c]
        · iapply (LLBCSharp.IrisWP.absMutBorrowOutputs_send (γt := γt_child) (γt' := γt_parent)
            (isSend_of_mem_llbcLoansAt henv_send_sym))
          iexact Hborr_c
        ihave Hshr_p : LLBCSharp.IrisWP.rawShrTokBag γt_parent (LLBCSharp.IrisWP.shrTokAt r_env shrArgs)
            $$ [Hshr_c]
        · have hsync_all := LLBCSharp.IrisWP.tyMatchesLLBC_shrLeaves_isSync henv_send_sym htm_env
          iapply (shrTokAt_send hsync_all hsm_env)
          iexact Hshr_c
        imodintro
        ihave HΨ : Ψ_res (some (hv_ret, retHVs)) $$ [Hborr_p Hshr_p HΦ_k]
        · iapply (Hpack_some hv_ret retHVs) $$ [Hborr_p Hshr_p] [HΦ_k]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            iintro %r' %hr'
            injection hr' with hr_eq
            subst hr_eq
            iframe Hborr_p Hshr_p
          · iexact HΦ_k
        iapply (wp_chan_finish_val hplain_ret hlen_ret') $$
          Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hsl_vs Hown_ret HΨ


end SharedHelpersAndChan

/-! ## Section 5: Part A — Detached `spawn` (`PL.Stmt.fork fn args none`) -/

section DetachedSpawn

/-- `LLBC` signature for `spawn_detached_<cb>(env : τ_Env) -> ()`. -/
@[reducible] def spawnDetachedSig (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("env", τ_Env)]
    retTy := .unit
    emitBack := Bool.false }

/-- `PL` body for `spawn_detached_<cb>`: forks `cbName` with `PL.Stmt.fork ... none` and returns `()`. -/
def spawnDetachedPLDecl (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : PL.FunDecl :=
  { name := name
    params := ["env"]
    locals := []
    retVar := "ret"
    retSz := LLBC.Ty.unit.sizeof
    body :=
      .seq
        (.fork cbName [.copy (.var "env") τ_Env.sizeof] none)
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

/-- Monadic ITree semantics for `spawn_detached_<cb>`. -/
def spawnDetachedSem (cbName : LLBC.FunName) : LLBCSharp.FnSem SpecE
  | [hv_env] =>
    ITree.bind
      (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
      (fun _ => .ret (.inl (.unit, [])))
  | _ => ITree.ub

/-- Packaged `ExternFun` for detached thread spawning (`spawn_detached`). -/
@[reducible] def spawnDetachedExtern (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) : ExternFun SpecE :=
  { sig := spawnDetachedSig cbName τ_Env name
    plDecl := spawnDetachedPLDecl cbName τ_Env name
    fSem := spawnDetachedSem cbName }

theorem spawnDetachedExtern_wf (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_detached_" ++ cbName) :
    (spawnDetachedExtern cbName τ_Env name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [spawnDetachedExtern, spawnDetachedPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- Soundness of `spawn_detached_<cb>`: allocates fresh `γt_child` via `llbcThread_alloc_empty`,
    transfers `env` via `tyMatchesLLBC_send` (`henv_send`), forks via `PL.Iris.wp_fork_detached`,
    and verifies the child thread at `(γt_child, ⊤)` using `HAll`. -/
theorem spawnDetached_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    {lp : LinkedProg SpecE}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnDetachedExtern cbName τ_Env name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := .unit, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hspawn :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
      HasSpawnMagicSpecs lp.fnEnv MSpecs) :
    ExternFnBodySound st (GF := GF) MSpecs lp (spawnDetachedExtern cbName τ_Env name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnDetachedExtern cbName τ_Env name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  have hll_env : v_env.isLLBC = true ∧ v_env.hasOuterLoan = false :=
    ⟨hplain_env.to_ownPlainValLLBC.isLLBC, hplain_env.to_ownPlainValLLBC.hasOuterLoan_false⟩
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnDetachedExtern, spawnDetachedSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iintro Hwp
  ihave Hspec := (hspawn γt
    (SpecCall.mk "spawn" "detached" [.adt cbName .unit, hv_env] none (.data .unit))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb_sem]
  dsimp only [spawnDetachedContSpec]
  iintro Hspec
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env]) (retBlock := retBlock) (retSz := LLBC.Ty.unit.sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  rw [show [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] =
      PL.Iris.EctxItem.valExprs [] ++ [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] from rfl]
  iapply PL.Iris.wp_fork_detached_eval
  dsimp only [PL.Iris.ForkDetachedArgsWP]
  iapply (PL.Iris.wp_load hlen_env hne_env) $$ Hbenv_sl
  iintro !> Hbenv_sl
  dsimp only [PL.Iris.ForkDetachedArgsWP, List.nil_append]
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨Hchild_it, Hwp_ret⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply (LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env)
    iexact Hown_env
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  iintro HΨ
  imod HΨ
  imodintro
  iapply (PL.Iris.wp_fork_detached)
    $$ [HΨ Hret_sz Hret_sl Hbenv_sz Hbenv_sl] [Hth_c Hown_env_c Hchild_it]
  · iintro !> !>
    pl_steps
    have hplain_u : LLBC.OwnPlainValTyLLBC .unit (.lit .unit) .unit := .unit
    have htm_u : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy .unit) (.lit .unit) .unit :=
      .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_u)
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := MSpecs γt }
      γt E lp.toSymbolicProg i [.lit .unit] (.lit .unit) .unit
      (by rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, henv_mut_sym])
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_u)
      (by rw [hi_fd]; rfl))
      $$ [] [HΨ] []
    · rw [show [PL.Cell.lit PL.Lit.unit] = [PL.Cell.lit (PL.compileLit .unit)] from rfl]
      iapply (ownVal_lit_intro γt .unit)
    · imodintro; iexact HΨ
    · rw [hi_fd]
      dsimp only [spawnDetachedExtern, spawnDetachedSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]
      itrivial
  · iintro !>
    ihave Hchild_it_c :
        LeanDev.ITree.Iris.wpWith (MSpecs γt_child) ⊤ iprop(True)
          (cb_sem [hv_env]) (fun _ => iprop(True)) $$ [Hchild_it]
    · iapply Hchild_it
    let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
      { fnName := cbName
        fd := { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := []
        hlen_pls := by rw [hsig_eq]; rfl
        Φ_fail := FailPost.unwindOnly iprop(True)
        Ψ_itree := fun _ => iprop(True) }
    ihave HProg := HAll $$ %γt_child %⊤ []
    · ipureintro; exact syncN_sub_top
    iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
    iunfold LLBC.Iris.LAllFnSpecs at HProg
    iunfold LLBC.Iris.LWP at HProg
    ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Hchild_it_c] Hth_c
    · unfold LLBCSharp.IrisWP.funSpecPre
      iexists cb_sem
      have htm_cb : List.Forall₂
          (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
          idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
        dsimp only [idx_cb]
        rw [hsig_eq]
        exact .cons htm_env .nil
      have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
          ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
            fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
        dsimp only [idx_cb]
        rw [hsig_eq]
        dsimp only [LLBC.FunSig.toSymbolicStub, List.map, List.zip_cons_cons, List.zip_nil_left]
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_env]
        exact .nil
      isplit
      · ipureintro
        exact ⟨hcb_sem, by dsimp only [idx_cb]; rw [hsig_eq]; rfl,
          by dsimp only [idx_cb]; rw [hsig_eq]; rfl, htm_cb, hshr_cb⟩
      isplitl [Hown_env_c]
      · dsimp only [idx_cb, List.zip, List.zipWith]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hown_env_c]
        · isplit; · ipureintro; exact hll_env.1
          · iexact Hown_env_c
        · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
      isplitl []
      · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [idx_cb, List.map]; itrivial
      · iintro !>
        irevert Hchild_it_c
        dsimp only [idx_cb, wpMWithFail, wpWithFail, FailPost.unwindOnly, wpWith]
        iintro Hchild_it_c
        iexact Hchild_it_c
    irevert Hcb_call
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
    iintro Hcb_call
    iapply (_root_.Iris.wp_wand) $$ Hcb_call
    iintro %w _; itrivial

end DetachedSpawn

/-! ## Section 6: Part B — `JoinHandle<T>` (`spawn_joinable` + `join`) -/

section JoinHandleSpawnAndJoin

private theorem qp_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by grind)

private theorem qp_half_add_half : (1 : Qp).half + (1 : Qp).half = 1 :=
  Qp.half_add_half 1

/-- `LLBC` signature for `spawn_joinable_<cb>(env : τ_Env) -> JoinHandle<τ_R>`. -/
@[reducible] def spawnJoinableSig (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("env", τ_Env)]
    retTy := .adt (joinHandleSpec τ_R)
    emitBack := Bool.false }

/-- `PL` body for `spawn_joinable_<cb>`: allocates a `1 + τ_R.sizeof` channel block, initializes
    `tag := 0`, forks `cbName` via `PL.Stmt.fork ... (some ch)`, and returns `ch`. -/
def spawnJoinablePLDecl (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : PL.FunDecl :=
  { name := name
    params := ["env"]
    locals := [("ch", 1)]
    retVar := "ret"
    retSz := (joinHandleSpec τ_R).sizeof
    body :=
      .seq (.alloc (.var "ch") (1 + τ_R.sizeof))
        (.seq (.assign (.deref (.var "ch")) (.op (.lit (.int 0))))
          (.seq (.fork cbName [.copy (.var "env") τ_Env.sizeof] (some (.copy (.var "ch") 1)))
            (.seq (.assign (.var "ret") (.op (.copy (.var "ch") 1))) .ret))) }

/-- Monadic ITree semantics for `spawn_joinable_<cb>`. -/
def spawnJoinableSem (cbName : LLBC.FunName) (τ_R : LLBC.Ty) : LLBCSharp.FnSem SpecE
  | [hv_env] =>
    ITree.bind
      (SpecE.call "spawn" "joinable"
        [.adt cbName .unit, hv_env, encodeTy τ_R] (.data (.adt "JoinHandle" .nat)))
      (fun jid => .ret (.inl (.adt "JoinHandle" (.nat jid), [])))
  | _ => ITree.ub

/-- Packaged `ExternFun` for `spawn_joinable_<cb>`. -/
@[reducible] def spawnJoinableExtern (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) : ExternFun SpecE :=
  { sig := spawnJoinableSig cbName τ_Env τ_R name
    plDecl := spawnJoinablePLDecl cbName τ_Env τ_R name
    fSem := spawnJoinableSem cbName τ_R }

theorem spawnJoinableExtern_wf (cbName : LLBC.FunName) (τ_Env τ_R : LLBC.Ty)
    (name : String := "spawn_joinable_" ++ cbName) :
    (spawnJoinableExtern cbName τ_Env τ_R name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- `LLBC` signature for `join(h : JoinHandle<τ_R>) -> τ_R`. -/
@[reducible] def joinSig (τ_R : LLBC.Ty) (name : String := "join") : LLBC.FunSig :=
  { name := name
    regions := []
    params := [("h", .adt (joinHandleSpec τ_R))]
    retTy := τ_R
    emitBack := Bool.false }

/-- `PL` body for `join(h : JoinHandle<τ_R>) -> τ_R`: spin-polls `tag` via `chanPollLoopStmt`,
    reads payload `vs_ret` on `tag = 1` (or frees + aborts on `tag = -1`), and frees `bi_chan`. -/
def joinPLDecl (τ_R : LLBC.Ty) (name : String := "join") : PL.FunDecl :=
  { name := name
    params := ["h"]
    locals := [("tag", 1), ("cond", 1), ("ok", 1)]
    retVar := "ret"
    retSz := τ_R.sizeof
    body :=
      .seq (chanPollLoopStmt "h" "tag" "cond")
        (.seq (.assign (.var "ok") (.binop .eq (.copy (.var "tag") 1) (.lit (.int 1))))
          (.ite (.copy (.var "ok") 1)
            (.seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "h")) 1) τ_R.sizeof)))
              (.seq (.free (.copy (.var "h") 1)) .ret))
            (.seq (.free (.copy (.var "h") 1)) .abort))) }

/-- Monadic ITree semantics for `join(h : JoinHandle<τ_R>) -> τ_R`. -/
def joinSem (τ_R : LLBC.Ty) : LLBCSharp.FnSem SpecE
  | [LLBC.DataVal.adt "JoinHandle" (.nat jid)] =>
    let τ_D := LLBC.eraseTyDataLLBC τ_R
    ITree.bind
      (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R] (.optData τ_D))
      (fun
        | some r => .ret (.inl (LLBC.toDataValD τ_D r, []))
        | none => ITree.abort)
  | _ => ITree.ub

/-- Packaged `ExternFun` for `join`. -/
@[reducible] def joinExtern (τ_R : LLBC.Ty) (name : String := "join") : ExternFun SpecE :=
  { sig := joinSig τ_R name
    plDecl := joinPLDecl τ_R name
    fSem := joinSem τ_R }

theorem joinExtern_wf (τ_R : LLBC.Ty) (name : String := "join") :
    (joinExtern τ_R name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [joinExtern, joinPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

/-- Soundness of `spawn_joinable_<cb>`: allocates the heap channel `bi_chan`, initializes `tag := 0`,
    allocates `chanTok`/`chanPending` + `CancelableInvariant`s `γ_res`/`γ_chan` + `jregTok jid`,
    forks via `PL.Iris.wp_fork_chan` + `wp_threadRoot_chan_child`, and returns `JoinHandle<τ_R>`. -/
theorem spawnJoinable_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    {lp : LinkedProg SpecE}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnJoinableExtern cbName τ_Env τ_R name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := τ_R, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hret_send : τ_R.isSend = Bool.true)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R)
    (hspawn :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
      HasSpawnMagicSpecs lp.fnEnv MSpecs) :
    ExternFnBodySound st (GF := GF) MSpecs lp (spawnJoinableExtern cbName τ_Env τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnJoinableExtern cbName τ_Env τ_R name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.length] at hlb_len
  obtain ⟨b_ch, rfl⟩ := list_exists_1_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  irevert Hloc
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.zip, List.zipWith, List.map,
    List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbch_sz, Hbch_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnJoinableExtern, spawnJoinableSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iintro Hwp
  ihave Hspec := (hspawn γt
    (SpecCall.mk "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy τ_R]
      none (.data (.adt "JoinHandle" .nat)))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb_sem]
  dsimp only [spawnJoinableContSpec]
  iintro Hspec
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ch, 0⟩ (.own 1) .bot).mp $$ Hbch_sl with Hbch_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env, b_ch]) (retBlock := retBlock)
    (retSz := (joinHandleSpec τ_R).sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ch, h_ret]
  dsimp only
  pl_steps
  iintro %bi_chan Hbi_sz Hbi_sl
  have hrep_split : List.replicate (1 + τ_R.sizeof) PL.Cell.bot =
      PL.Cell.bot :: List.replicate τ_R.sizeof PL.Cell.bot := by
    rw [Nat.add_comm 1 τ_R.sizeof, List.replicate_succ]
  irevert Hbi_sl
  rw [hrep_split, PL.Iris.pointsToSlice_cons]
  iintro ⟨Hcell0, Hsl_pad⟩
  irevert Hsl_pad
  rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
  iintro Hsl_pad
  pl_steps
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, Hchild_it, Hk⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  imod chan_alloc with ⟨%γ_ch, Htok, Hpend⟩
  let Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF :=
    fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r)
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)))
    with ⟨%γ_res, _, Ho_res_full, Halloc_res⟩
  imod Halloc_res $$ %(chanResInv γ_ch γ_res Ψ_res) [Htok] with #Hcinv1
  · inext; iunfold chanResInv; ileft; iexact Htok
  isplit_half Ho_res_full with Ho_res_p Ho_res_c
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
    with ⟨%γ_chan, _, Ho_chan_full, Halloc_chan⟩
  imod Halloc_chan $$ %(chanPhysInv τ_R bi_chan γ_chan γ_ch) [Hcell0] with #Hcinv0
  · inext; iunfold chanPhysInv; ileft; iexact Hcell0
  isplit_half Ho_chan_full with Ho_chan_jh Ho_chan_h2
  icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q)
      Qp.quarter Qp.quarter).mp $$ [Ho_chan_h2] with ⟨Ho_chan_p, Ho_chan_c⟩
  · rw [qp_quarter_add_quarter]; iexact Ho_chan_h2
  imod (jregTok_alloc bi_chan γ_chan) with ⟨%jid, #Hreg⟩
  ihave Htok_join : joinToken jid τ_R Φ_child $$ [Ho_chan_p Ho_res_p]
  · iunfold joinToken
    iexists bi_chan, γ_chan, γ_ch, γ_res
    isplit; · ipureintro; exact hret_send
    iframe Hreg Hcinv0 Ho_chan_p Hcinv1 Ho_res_p
  imod Hk $$ %jid Htok_join with Hwp_ret
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  iintro HΨ
  imod HΨ
  imodintro
  rw [show [PL.Iris.Expr.val (.val vs_env)] = PL.Iris.EctxItem.valExprs [vs_env] from rfl]
  iapply PL.Iris.wp_fork_chan
    $$ [HΨ Hbi_sz Ho_chan_jh Hbch_sz Hbch_cell Hbenv_sz Hbenv_sl Hret_sz Hret_sl]
       [Hth_c Hown_env Hsl_pad Ho_chan_c Ho_res_c Hpend Hchild_it]
  · iintro !> !>
    pl_steps
    let v_ret_llbc : LLBC.Val :=
      .adt (joinHandleSpec τ_R) (.nat jid) (.prod (.nat bi_chan) (.nat γ_chan)) [.ptr ⟨bi_chan, 0⟩]
    have hplain_ret : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_ret_llbc
        (.adt "JoinHandle" (.nat jid)) :=
      .adt (.nat jid) (by simp [LLBC.AdtSpec.sizeof])
    have hjh_nb_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hret_nb
    have hjh_mut_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasMutBorrows = Bool.false :=
      LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hjh_nb_sym
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))) v_ret_llbc
        (.adt "JoinHandle" (.nat jid)) :=
      .plain hjh_nb_sym
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr
          (by simpa [toLLBCTy_toSymbolicTy] using hplain_ret))
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := MSpecs γt }
      γt E lp.toSymbolicProg i [.ptr ⟨bi_chan, 0⟩] v_ret_llbc (.adt "JoinHandle" (.nat jid))
      (by rw [hi_fd]
          dsimp only [spawnJoinableExtern, spawnJoinableSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, List.map, List.any]
          rw [henv_mut_sym, hjh_mut_sym]
          rfl)
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_ret) (by rw [hi_fd]; rfl))
      $$ [Hbi_sz Ho_chan_jh] [HΨ] []
    · iunfold LLBC.Iris.ownVal
      iunfold LLBC.Iris.HasValConcretizes
      isplit; · ipureintro; exact ⟨rfl, by simp [LLBC.AdtSpec.sizeof]⟩
      iunfold LLBC.Iris.ownValCellsNoAddr
      isplit; · ipureintro; simp [LLBC.AdtSpec.sizeof]
      erw [hadt_jh]
      dsimp only [joinHandleSemAdtEntry, joinHandleAdtOwn]
      isplit; · ipureintro; rfl
      iframe Hreg Hbi_sz Ho_chan_jh
    · imodintro; iexact HΨ
    · rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub]
      ipureintro; trivial
  · iintro !>
    ihave Hchild_it_c :
        LeanDev.ITree.Iris.wpWith (MSpecs γt_child) ⊤ (Φ_child none)
          (cb_sem [hv_env])
          (fun | .inl (r_hv, _) => Φ_child (some r_hv) | .inr _ => Φ_child none) $$ [Hchild_it]
    · iapply Hchild_it
    iapply (wp_threadRoot_chan_child_with MSpecs (lp := lp) (cbName := cbName) (cb_sig := cb_sig)
        (cb_sem := cb_sem) (τ_Env := τ_Env) (τ_R := τ_R) (regions := [])
        hcb_fd hcb_sem hsig_eq (Or.inl rfl) hret_nb henv_send (fun _ => henv_mut_sym)
        (henv_noproj := LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false henv_nb_sym)
        hplain_env.to_ownPlainValLLBC.isLLBC htm_env (by rw [hleaves_env]; exact .nil) (cid := γ_ch)
        (bi_chan := bi_chan) (γ_chan := γ_chan) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (Ψ_res := Ψ_res)
        (Hpack_none := BI.entails_refl)
        (Hpack_some := fun r_hv retHVs => by iintro _ H; iexact H))
      $$ HAll Hth_c Hown_env [] Hsl_pad Hcinv0 Ho_chan_c Hcinv1 Ho_res_c Hpend [Hchild_it_c]
    · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
    · iintro !>
      simp only [List.isEmpty_nil, ↓reduceIte]
      dsimp only [wpMWith, Ψ_res]
      rw [LeanDev.ITree.Iris.wpWith_bind_eq]
      iapply (LeanDev.ITree.Iris.wpWith_wand_fupd (MSpecs := MSpecs γt_child) (M := ⊤))
        $$ [] [] Hchild_it_c
      · iintro Hpn; imodintro; iexact Hpn
      · iintro %out Hr
        rcases out with ⟨r, backs⟩ | _
        · rw [LeanDev.ITree.Iris.wpWith_ret]
          imodintro; iexact Hr
        · rw [LeanDev.ITree.Iris.wpWith_unwind]
          imodintro; iexact Hr

/-- Soundness of `join(h : JoinHandle<τ_R>) -> τ_R`: spin-polls `tag` via `wp_chan_poll_loop`,
    cancels `γ_res` via `chan_cancel_res`, transfers `ownVal γt_src v_ret vs_pad` to `γt` via
    `LLBC.Iris.ownVal_send` (on `tag = 1`), frees `bi_chan`, and returns `τ_R` (or panics on `-1`). -/
theorem join_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    {lp : LinkedProg SpecE}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {τ_R : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (joinExtern τ_R name).fSem)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R)
    (hjoin :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
      HasJoinMagicSpecs MSpecs) :
    ExternFnBodySound st (GF := GF) MSpecs lp (joinExtern τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R).trans hret_nb
  have hret_mut_sym : (LLBCSharp.toSymbolicTy τ_R).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hret_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := joinExtern τ_R name) hfind_sem rfl
    (by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, hret_nb])
    rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_h vs_h v_h hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_h localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hplain_h : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_h hv_h := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy (.adt (joinHandleSpec τ_R))] at h
  cases hplain_h with
  | adt hmv hlen_jh =>
  rename_i ownAux_h vs_jh
  obtain ⟨jid, rfl⟩ := ModelValHasTy.inv_nat hmv
  dsimp only [joinExtern, joinPLDecl, List.length] at hlb_len
  obtain ⟨b_tag, b_cond, b_ok, rfl⟩ := list_exists_3_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_h Hwp Hret_sz Hret_sl Hbh_sz Hbh_sl Hloc
  irevert Hloc
  dsimp only [joinExtern, joinPLDecl, List.zip, List.zipWith, List.map, List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Htag_sz, Htag_sl, Hcond_sz, Hcond_sl, Hok_sz, Hok_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_h
  iunfold LLBC.Iris.HasValConcretizes at Hown_h
  iunfold LLBC.Iris.ownValCellsNoAddr at Hown_h
  icases Hown_h with ⟨%hconc_jh, _, Hown_h⟩
  obtain ⟨hvs_jh_eq, _⟩ := hconc_jh
  subst hvs_jh_eq
  irevert Hown_h
  erw [hadt_jh]
  iintro Hown_h
  decode_model_val ownAux_h using [joinHandleSemAdtEntry, joinHandleAdtOwn]
  rename_i bi_reg γ_chan_reg
  dsimp only [joinHandleSemAdtEntry, joinHandleAdtOwn]
  icases Hown_h with ⟨%hvs_h_eq, #Hreg_h, Hbi_sz, Ho_chan_jh⟩
  irevert Hwp
  dsimp only [joinExtern, joinSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iintro Hwp
  ihave Hspec := (hjoin γt
    (SpecCall.mk "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R]
      none (.optData (LLBC.eraseTyDataLLBC τ_R)))
    E _ rfl) $$ Hwp
  irevert Hspec
  erw [show joinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy τ_R], none,
        .optData (LLBC.eraseTyDataLLBC τ_R)⟩ E _ =
      (condContSpec (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy τ_R)) fun τ =>
          joinContSpec jid τ (LLBC.eraseTyDataLLBC τ_R) "join"
            [.adt "JoinHandle" (.nat jid), encodeTy τ_R] none)).run E _ from rfl]
  rw [condContSpec_run]
  simp only [and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [joinContSpec, hoareToContSpec, joinHoare]
  iintro Hspec
  injection hvs_h_eq with h_elem
  subst h_elem
  icases (PL.Iris.pointsToSlice_singleton ⟨b_h, 0⟩ (.own 1) (.ptr ⟨bi_reg, 0⟩)).mp
    $$ Hbh_sl with Hbh_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_tag, 0⟩ (.own 1) .bot).mp
    $$ Htag_sl with Htag_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp
    $$ Hcond_sl with Hcond_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ok, 0⟩ (.own 1) .bot).mp
    $$ Hok_sl with Hok_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_h, b_tag, b_cond, b_ok]) (retBlock := retBlock)
    (retSz := τ_R.sizeof))
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, ⟨-, Htok_join⟩, Hk⟩
  iunfold joinToken at Htok_join
  icases Htok_join with ⟨%bi_chan, %γ_chan, %γ_ch, %γ_res, %hsend_τ, #Hreg_j, #Hcinv0, Ho_chan_q, #Hcinv1, Ho_res_h⟩
  icases jregTok_agree $$ Hreg_h Hreg_j with ⟨%hbi_eq, %hgc_eq⟩
  subst bi_reg; subst γ_chan_reg
  ihave Ho_chan_3q : CancelableInvariant.own γ_chan Qp.threeQuarters $$ [Ho_chan_jh Ho_chan_q]
  · have hcomb := Fractional.fractional
      (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) (1 : Qp).half Qp.quarter
    rw [qp_half_add_quarter] at hcomb
    iapply hcomb.mpr; iframe Ho_chan_jh Ho_chan_q
  imodintro
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_h, h_tag, h_ok, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  iapply (_root_.Iris.wp_wand) $$ [Ho_chan_3q Hbh_cell Htag_cell Hcond_cell]
  · iapply (wp_chan_poll_loop hsub calleeEnv "h" "tag" "cond" h_h h_tag h_cond)
      $$ Hcinv0 Ho_chan_3q Hbh_cell Htag_cell Hcond_cell
  iintro %w ⟨%tag, %vs_pad, %c_cond', %⟨rfl, htag_cases, hlen_pad⟩,
    Hbh_cell, Htag_cell, Hcond_cell, Hbi_cell0, Hbi_sl1, Htok_ch, Hres_branch⟩
  dsimp only
  iintro !>
  pl_steps
  rcases htag_cases with rfl | rfl
  · simp only [↓reduceIte]
    icases Hres_branch with ⟨%v_ret, %r_hv, %retHVs, %γt_src, %hplain_ret, Hown_ret, #Hshot⟩
    have hpos_r : 1 ≤ τ_R.sizeof := LLBC.Ty.sizeof_pos τ_R
    have hne_pad : vs_pad ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_pad; omega
    have hne_rep_r : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
      intro h; have h1 := congrArg List.length h; simp at h1; omega
    have hlen_ret_eq : vs_pad.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simpa [List.length_replicate] using hlen_pad
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := some (r_hv, retHVs))) $$ Hcinv1 Ho_res_h Htok_ch Hshot with HΦ_child
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int 1) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    obtain ⟨r_raw, hr_raw_eq⟩ := LLBC.exists_of_dataValHasTy hplain_ret.valHasType
    iapply _root_.Iris.fupd_wp
    irevert Hk HΦ_child
    dsimp only [Option.map]
    rw [← hr_raw_eq]
    iintro Hk HΦ_child
    imod Hk $$ %(some r_raw) HΦ_child with Hwp_ret
    irevert Hwp_ret
    dsimp only
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    iintro HΨ
    imod HΨ
    imodintro
    pl_steps
    have hown_send : LLBC.Iris.ownVal (GF := GF) γt_src v_ret vs_pad ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_ret vs_pad :=
      LLBC.Iris.ownVal_send hsend_τ hplain_ret
    ihave Hown_ret_p : LLBC.Iris.ownVal γt v_ret vs_pad $$ [Hown_ret]
    · iapply hown_send; iexact Hown_ret
    have hsz_sym : (LLBCSharp.toSymbolicTy τ_R).sizeof = τ_R.sizeof := sizeof_toSymbolicTy τ_R
    have hplain_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
      (LLBCSharp.toSymbolicTy τ_R) v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)).mpr
      (by rw [toLLBCTy_toSymbolicTy τ_R, hr_raw_eq]; exact hplain_ret)
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) :=
      .plain hret_nb_sym hplain_sym
    have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
    have hjh_nb_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hret_nb
    have hjh_mut_sym :
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))).hasMutBorrows = Bool.false :=
      LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hjh_nb_sym
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := MSpecs γt }
      γt E lp.toSymbolicProg i vs_pad v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)
      (by rw [hi_fd]
          dsimp only [joinExtern, joinSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, List.map, List.any]
          rw [hjh_mut_sym, hret_mut_sym]
          rfl)
      (by rw [hi_fd]; exact hlen_pad.trans hsz_sym.symm)
      hplain_ret.to_ownPlainValLLBC.isLLBC hplain_ret.to_ownPlainValLLBC.hasOuterLoan_false
      (by rw [hi_fd]; exact hplain_ret.sizeof_eq.trans hsz_sym.symm)
      (by rw [hi_fd]; exact htm_ret)
      (by rw [hi_fd]; exact hleaves_ret))
      $$ Hown_ret_p [HΨ] []
    · imodintro; iexact HΨ
    · rw [hi_fd]; dsimp only [joinExtern, joinSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := none)) $$ Hcinv1 Ho_res_h Htok_ch Hres_branch with HΦ_none
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int (-1)) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    iapply _root_.Iris.fupd_wp
    irevert Hk HΦ_none
    dsimp only [Option.map]
    iintro Hk HΦ_none
    imod Hk $$ %none HΦ_none with Hwp_ab
    irevert Hwp_ab
    dsimp only
    rw [LeanDev.ITree.Iris.wpWithFail_abort]
    iintro Hab
    imod Hab
    imodintro
    iapply PL.Iris.wp_val
    iapply PL.Iris.wp_callWrap_abort
    iintro !>
    iapply extern_post_abort
    imodintro
    iexact Hab

end JoinHandleSpawnAndJoin

/-! ## Section 7: Part C — Scoped Threads `thread::scope` (`scope2`) -/

section ScopedThreads2

private theorem absMutBorrowOutputs_length {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {s : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List LLBC.DataVal},
      LLBCSharp.IrisWP.absMutBorrowOutputs (GF := GF) γt L s hvs ⊢ ⌜hvs.length = s.length⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]; iintro H; iexfalso; iexact H
  | _ :: _, [] => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]; iintro H; iexfalso; iexact H
  | _ :: s', _ :: hvs' => by
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
    iintro ⟨_, Htl⟩
    icases absMutBorrowOutputs_length $$ Htl with %hlen
    ipureintro; simp [hlen]

private theorem shrTokAt_append (ρ : LLBC.RegionVar)
    (xs₁ xs₂ : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.shrTokAt ρ (xs₁ ++ xs₂) =
      LLBCSharp.IrisWP.shrTokAt ρ xs₁ ++ LLBCSharp.IrisWP.shrTokAt ρ xs₂ := by
  simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_append, List.map_append]

private theorem rawShrTokBag_split_append {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (xs ys : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)),
      LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt (xs ++ ys) ⊢
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt xs ∗
        LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt ys
  | [], ys => by
    dsimp only [List.nil_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro H; isplitr [H]; · ipureintro; trivial
    · iexact H
  | x :: xs, ys => by
    dsimp only [List.cons_append, LLBCSharp.IrisWP.rawShrTokBag]
    iintro ⟨Hhd, Htl⟩
    icases rawShrTokBag_split_append xs ys $$ Htl with ⟨Hx, Hy⟩
    iframe Hhd Hx Hy

local macro "pl_s" : tactic => `(tactic| ((repeat iapply _root_.Iris.BI.later_intro); pl_step))

private theorem wp_free_two_channels_abort {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {E : CoPset}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    {b_ch2 bi_chan2 : PL.BlockId}
    {sz2 : Nat} {tag2 : Int} {vs2 : PL.PLVal}
    (hlen2 : vs2.length = sz2)
    (P : IProp GF) :
    (⟨b_ch2, 0⟩ ↦cell .ptr ⟨bi_chan2, 0⟩) -∗
    (bi_chan2 ↦sz{.own 1} (1 + sz2)) -∗
    (⟨bi_chan2, 0⟩ ↦cell .lit (.int tag2)) -∗
    (⟨bi_chan2, 1⟩ ↦slice{.own 1} vs2) -∗
    P -∗
    (P -∗ |={E}=> Φ (.eff .abort)) -∗
    WP (PL.Iris.Expr.seq (PL.Iris.Expr.free ((PL.Iris.Expr.val (.val [.ptr ⟨b_ch2, 0⟩])).load 1))
          (.val (.eff .abort)))
      @ st; E {{ w, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ st; E {{ Φ }} }} := by
  iintro Hch2 Hbi2_sz Hbi2_c0 Hbi2_sl1 HP Hdone
  ihave Hbi2_sl : (⟨bi_chan2, 0⟩ ↦slice{.own 1} (.lit (.int tag2) :: vs2)) $$ [Hbi2_c0 Hbi2_sl1]
  · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
    iframe Hbi2_c0 Hbi2_sl1
  have hlen_f2 : (PL.Cell.lit (.int tag2) :: vs2).length = 1 + sz2 := by
    simp only [List.length_cons, hlen2, Nat.add_comm]
  iapply _root_.Iris.fupd_wp
  ihave HΦf := Hdone $$ HP
  imod HΦf with HΦ
  imodintro
  repeat (first | iintro !> | pl_step | dsimp only)
  try iapply PL.Iris.wp_val
  try (iapply PL.Iris.wp_callWrap_abort; iintro !>)
  iexact HΦ

/-- `LLBC` signature for `scope2_<cb1>_<cb2><'r_env>(env1 : τ_Env1, env2 : τ_Env2) -> (τ_R1, τ_R2)`. -/
@[reducible] def scope2Sig (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : LLBC.FunSig :=
  { name := name
    regions := [r_env]
    params := [("env1", τ_Env1), ("env2", τ_Env2)]
    retTy := .pair τ_R1 τ_R2
    emitBack := Bool.false }

/-- `PL` body for `scope2`: allocates two channel blocks (`ch1`, `ch2`), initializes both tags
    to `0`, forks `cb1Name` and `cb2Name` concurrently, spin-polls both channels via
    `chanPollLoopStmt`, checks both tags `= 1`, splats `(r1, r2)` into `ret` (or propagates panic),
    and frees both channel blocks before returning or panicking. -/
def scope2PLDecl (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : PL.FunDecl :=
  { name := name
    params := ["env1", "env2"]
    locals :=
      [ ("ch1", 1), ("ch2", 1), ("tag1", 1), ("cond1", 1), ("ok1", 1),
        ("tag2", 1), ("cond2", 1), ("ok2", 1) ]
    retVar := "ret"
    retSz := (LLBC.Ty.pair τ_R1 τ_R2).sizeof
    body :=
      .seq (.alloc (.var "ch1") (1 + τ_R1.sizeof))
        (.seq (.assign (.deref (.var "ch1")) (.op (.lit (.int 0))))
          (.seq (.alloc (.var "ch2") (1 + τ_R2.sizeof))
            (.seq (.assign (.deref (.var "ch2")) (.op (.lit (.int 0))))
              (.seq (.fork cb1Name [.copy (.var "env1") τ_Env1.sizeof] (some (.copy (.var "ch1") 1)))
                (.seq (.fork cb2Name [.copy (.var "env2") τ_Env2.sizeof] (some (.copy (.var "ch2") 1)))
                  (.seq (chanPollLoopStmt "ch1" "tag1" "cond1")
                    (.seq (chanPollLoopStmt "ch2" "tag2" "cond2")
                      (.seq (.assign (.var "ok1") (.binop .eq (.copy (.var "tag1") 1) (.lit (.int 1))))
                        (.seq (.assign (.var "ok2") (.binop .eq (.copy (.var "tag2") 1) (.lit (.int 1))))
                          (.ite (.copy (.var "ok1") 1)
                            (.ite (.copy (.var "ok2") 1)
                              (.seq
                                (.assign (.var "ret")
                                  (.op (.pair
                                    (.copy (.proj (.deref (.var "ch1")) 1) τ_R1.sizeof)
                                    (.copy (.proj (.deref (.var "ch2")) 1) τ_R2.sizeof))))
                                (.seq (.free (.copy (.var "ch1") 1))
                                  (.seq (.free (.copy (.var "ch2") 1)) .ret)))
                              (.seq (.free (.copy (.var "ch1") 1))
                                (.seq (.free (.copy (.var "ch2") 1)) .abort)))
                            (.seq (.free (.copy (.var "ch1") 1))
                              (.seq (.free (.copy (.var "ch2") 1)) .abort)))))))))))) }

/-- Monadic ITree semantics for `scope2_<cb1>_<cb2>`. -/
def scope2Sem (cb1Name cb2Name : LLBC.FunName) (hm1 hm2 : Bool) : LLBCSharp.FnSem SpecE
  | [hv1, hv2] =>
    ITree.bind
      (SpecE.call "scope" "scope2"
        [.adt cb1Name (.bool hm1), hv1, .adt cb2Name (.bool hm2), hv2] .scopeJoin)
      fun
      | none => ITree.abort
      | some [(r1, retHVs1), (r2, retHVs2)] =>
        .ret (.inl (.pair r1 r2, if hm1 || hm2 then [fun _ => .ret (retHVs1 ++ retHVs2)] else []))
      | _ => ITree.ub
  | _ => ITree.ub

/-- Packaged `ExternFun` for 2-branch `thread::scope` (`scope2`). -/
@[reducible] def scope2Extern (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) : ExternFun SpecE :=
  { sig := scope2Sig r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name
    plDecl := scope2PLDecl cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name
    fSem := scope2Sem cb1Name cb2Name
      (LLBCSharp.toSymbolicTy τ_Env1).hasNonStaticMutBorrows
      (LLBCSharp.toSymbolicTy τ_Env2).hasNonStaticMutBorrows }

theorem scope2Extern_wf (r_env : LLBC.RegionVar)
    (cb1Name cb2Name : LLBC.FunName) (τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty)
    (name : String := "scope2_" ++ cb1Name ++ "_" ++ cb2Name) :
    (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [scope2Extern, scope2PLDecl, List.map]
    decide⟩, by simp⟩

/-- Soundness of `scope2`: allocates two heap channels (`ch1`, `ch2`) with two pairs of
    `CancelableInvariant`s (`(chanN .@ γ_ch_k) .@ 0/1`), forks both children onto fresh
    `LLBCThread`s via `wp_fork_chan` + `wp_threadRoot_chan_child` (eagerly returning `'r_env`
    `absMutBorrowOutputs` and `rawShrTokBag` back to `γt`), spin-polls both channels via
    `wp_chan_poll_loop`, cancels both result invariants via `chan_cancel_res`, frees both
    channel blocks, and constructs `ConcreteAbsInterpG γt E` with pure backward closures
    when both threads return (or propagates panic cleanly otherwise). -/
theorem scope2_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnGpreS GF]
    {lp : LinkedProg SpecE}
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE)
    {r_env : LLBC.RegionVar}
    {cb1Name cb2Name : LLBC.FunName} {τ_Env1 τ_Env2 τ_R1 τ_R2 : LLBC.Ty} {name : String}
    {cb1_sig cb2_sig : LLBC.FunSig} {cb1_sem cb2_sem : LLBCSharp.FnSem SpecE}
    {cb1_locals cb2_locals : List (LLBCSharp.Var × LLBCSharp.Ty)}
    {cb1_retVar cb2_retVar : LLBCSharp.Var} {cb1_body cb2_body : LLBCSharp.Stmt}
    (hfind_sem : lp.fnEnv name =
      some (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).fSem)
    (hcb1_fd : (lp.toSymbolicProg.findFun? cb1Name) =
      some { cb1_sig.toSymbolicStub with locals := cb1_locals, retVar := cb1_retVar, body := cb1_body })
    (hcb2_fd : (lp.toSymbolicProg.findFun? cb2Name) =
      some { cb2_sig.toSymbolicStub with locals := cb2_locals, retVar := cb2_retVar, body := cb2_body })
    (hcb1_sem : lp.fnEnv cb1Name = some cb1_sem)
    (hcb2_sem : lp.fnEnv cb2Name = some cb2_sem)
    (hsig1_eq : cb1_sig =
      { name := cb1Name, regions := [r_env], params := [("env", τ_Env1)],
        retTy := τ_R1, emitBack := Bool.false })
    (hsig2_eq : cb2_sig =
      { name := cb2Name, regions := [r_env], params := [("env", τ_Env2)],
        retTy := τ_R2, emitBack := Bool.false })
    (hret1_nb : τ_R1.hasBorrows = Bool.false)
    (hret2_nb : τ_R2.hasBorrows = Bool.false)
    (henv1_send : τ_Env1.isSend = Bool.true)
    (henv2_send : τ_Env2.isSend = Bool.true)
    (hret1_send : τ_R1.isSend = Bool.true)
    (hret2_send : τ_R2.isSend = Bool.true)
    (hscope :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
      HasScopeMagicSpecs lp.fnEnv MSpecs)
    (henv1_noproj : (LLBCSharp.toSymbolicTy τ_Env1).hasProjTy = Bool.false := by decide)
    (henv2_noproj : (LLBCSharp.toSymbolicTy τ_Env2).hasProjTy = Bool.false := by decide)
    (hr_ns : r_env ≠ LLBCSharp.staticRegion := by decide) :
    ExternFnBodySound st (GF := GF) MSpecs lp
      (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  let hm1 := (LLBCSharp.toSymbolicTy τ_Env1).hasNonStaticMutBorrows
  let hm2 := (LLBCSharp.toSymbolicTy τ_Env2).hasNonStaticMutBorrows
  have hret1_nb_sym : (LLBCSharp.toSymbolicTy τ_R1).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R1).trans hret1_nb
  have hret2_nb_sym : (LLBCSharp.toSymbolicTy τ_R2).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R2).trans hret2_nb
  have hret1_mut_sym : (LLBCSharp.toSymbolicTy τ_R1).hasNonStaticMutBorrows = Bool.false :=
    hasNonStaticMutBorrows_false_of_hasMutBorrows_false
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hret1_nb_sym)
  have hret2_mut_sym : (LLBCSharp.toSymbolicTy τ_R2).hasNonStaticMutBorrows = Bool.false :=
    hasNonStaticMutBorrows_false_of_hasMutBorrows_false
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hret2_nb_sym)
  dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub] at hl_llbc hl_hvs
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa using hl_llbc
  have hlen_hvs : i.arg_hvs.length = 2 := by simpa using hl_hvs
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hi_fd, scope2Extern, scope2Sig] using i.hlen_pls
  obtain ⟨vs1, vs2, hvs_eq⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v1, v2, hv_eq⟩ := list_exists_2_of_len_eq hlen_llbc
  obtain ⟨hv1, hv2, hhv_eq⟩ := list_exists_2_of_len_eq hlen_hvs
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub, List.map,
    List.zip_cons_cons, List.zip_nil_left] at htm hshr
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hshr
  cases htm with
  | cons htm1 htm_rest =>
    cases htm_rest with
    | cons htm2 htm_nil =>
      cases htm_nil
      obtain ⟨shrArgs1, shrArgs2, hshr_eq, hsm1, hsm2⟩ :=
        LLBCSharp.IrisWP.ShrTokMatch.split_append hshr
      rw [hvs_eq, hv_eq, hshr_eq, List.map_append]
      simp only [List.zip_cons_cons, List.zip_nil_left,
        BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
      iintro #Hprog #HAll ⟨⟨%hll1, Hown1⟩, ⟨%hll2, Hown2⟩, -⟩ Htoks Hwp
        %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
      obtain ⟨hpb_len, hlb_len, hcal⟩ := hframe
      have hpb_eq : paramBlocks.length = 2 := by simpa using hpb_len
      have hlb_eq : localBlocks'.length = 8 := by simpa [scope2Extern, scope2PLDecl] using hlb_len
      rcases paramBlocks with _ | ⟨b_env1, _ | ⟨b_env2, _ | _⟩⟩ <;> try cases hpb_eq
      rcases localBlocks' with _ | ⟨b_ch1, _ | ⟨b_ch2, _ | ⟨b_tag1, _ | ⟨b_cond1, _ | ⟨b_ok1,
          _ | ⟨b_tag2, _ | ⟨b_cond2, _ | ⟨b_ok2, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb_eq
      have henv1 : calleeEnv "env1" = some b_env1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "env1"
      have henv2 : calleeEnv "env2" = some b_env2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "env2"
      have hch1 : calleeEnv "ch1" = some b_ch1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ch1"
      have hch2 : calleeEnv "ch2" = some b_ch2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ch2"
      have htag1 : calleeEnv "tag1" = some b_tag1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "tag1"
      have hcond1 : calleeEnv "cond1" = some b_cond1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "cond1"
      have hok1 : calleeEnv "ok1" = some b_ok1 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ok1"
      have htag2 : calleeEnv "tag2" = some b_tag2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "tag2"
      have hcond2 : calleeEnv "cond2" = some b_cond2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "cond2"
      have hok2 : calleeEnv "ok2" = some b_ok2 := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ok2"
      have hret : calleeEnv "ret" = some retBlock := by
        simpa [scope2Extern, scope2PLDecl, PL.lookupVarBlock] using hcal "ret"
      iunfold LLBC.Iris.ownVal at Hown1
      icases Hown1 with ⟨Hc1, Hno1⟩
      ihave %hlen_v1 := LLBC.Iris.HasValConcretizes.length_eq $$ Hc1
      ihave Hown1 : LLBC.Iris.ownVal γt v1 vs1 $$ [Hc1 Hno1]
      · iunfold LLBC.Iris.ownVal; iframe Hc1 Hno1
      iunfold LLBC.Iris.ownVal at Hown2
      icases Hown2 with ⟨Hc2, Hno2⟩
      ihave %hlen_v2 := LLBC.Iris.HasValConcretizes.length_eq $$ Hc2
      ihave Hown2 : LLBC.Iris.ownVal γt v2 vs2 $$ [Hc2 Hno2]
      · iunfold LLBC.Iris.ownVal; iframe Hc2 Hno2
      have hlen_env1 : vs1.length = τ_Env1.sizeof :=
        hlen_v1.trans (htm1.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env1))
      have hlen_env2 : vs2.length = τ_Env2.sizeof :=
        hlen_v2.trans (htm2.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env2))
      have hpos1 : 1 ≤ τ_Env1.sizeof := LLBC.Ty.sizeof_pos τ_Env1
      have hpos2 : 1 ≤ τ_Env2.sizeof := LLBC.Ty.sizeof_pos τ_Env2
      have hne1 : vs1 ≠ [] := by intro h; rw [h, List.length_nil] at hlen_env1; omega
      have hne2 : vs2 ≠ [] := by intro h; rw [h, List.length_nil] at hlen_env2; omega
      icases rawShrTokBag_split_append _ _ $$ Htoks with ⟨Htoks1, Htoks2⟩
      irevert Hwp
      rw [hhv_eq]
      dsimp only [scope2Extern, scope2Sem]
      erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
      iintro Hwp
      ihave Hspec := (hscope γt
        (SpecCall.mk "scope" "scope2"
          [.adt cb1Name (.bool hm1), hv1, .adt cb2Name (.bool hm2), hv2] none .scopeJoin)
        E _ rfl) $$ Hwp
      irevert Hspec
      dsimp only [scopeExtraSpecs, magicSpecsOfCont, scopeContTbl]
      rw [condContSpec_run]
      simp only [↓reduceIte]
      rw [optContSpec_run, hcb1_sem]
      dsimp only
      rw [optContSpec_run, hcb2_sem]
      dsimp only [scope2ContSpec]
      iintro Hspec
      irevert Hblocks
      simp only [scope2PLDecl, List.zip_cons_cons, List.zip_nil_left, List.map, List.replicate,
        List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iintro ⟨Hbenv1_sz, Hbenv1_sl, Hbenv2_sz, Hbenv2_sl,
        Hbch1_sz, Hbch1_sl, Hbch2_sz, Hbch2_sl,
        Hbtag1_sz, Hbtag1_sl, Hbcond1_sz, Hbcond1_sl, Hbok1_sz, Hbok1_sl,
        Hbtag2_sz, Hbtag2_sl, Hbcond2_sz, Hbcond2_sl, Hbok2_sz, Hbok2_sl, _⟩
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ch1, 0⟩ (.own 1) .bot).mp $$ Hbch1_sl with Hbch1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ch2, 0⟩ (.own 1) .bot).mp $$ Hbch2_sl with Hbch2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_tag1, 0⟩ (.own 1) .bot).mp $$ Hbtag1_sl with Hbtag1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_cond1, 0⟩ (.own 1) .bot).mp $$ Hbcond1_sl with Hbcond1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ok1, 0⟩ (.own 1) .bot).mp $$ Hbok1_sl with Hbok1_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_tag2, 0⟩ (.own 1) .bot).mp $$ Hbtag2_sl with Hbtag2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_cond2, 0⟩ (.own 1) .bot).mp $$ Hbcond2_sl with Hbcond2_cell
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ok2, 0⟩ (.own 1) .bot).mp $$ Hbok2_sl with Hbok2_cell
      iapply LLBC.Iris.lwp_of_wp
      iapply (wp_callWrap_bind
        (lbs := [b_env1, b_env2, b_ch1, b_ch2, b_tag1, b_cond1, b_ok1, b_tag2, b_cond2, b_ok2])
        (retBlock := retBlock) (retSz := (LLBC.Ty.pair τ_R1 τ_R2).sizeof))
      dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
        PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
      rw [henv1, henv2, hch1, hch2, htag1, hok1, htag2, hok2, hret]
      dsimp only
      -- 1. Allocate ch1 and init tag := 0
      pl_steps
      iintro %bi_chan1 Hbi1_sz Hbi_sl
      have hrep_split1 : List.replicate (1 + τ_R1.sizeof) PL.Cell.bot =
          PL.Cell.bot :: List.replicate τ_R1.sizeof PL.Cell.bot := by
        rw [Nat.add_comm 1 τ_R1.sizeof, List.replicate_succ]
      irevert Hbi_sl
      rw [hrep_split1, PL.Iris.pointsToSlice_cons]
      iintro ⟨Hcell1_0, Hsl1_pad⟩
      irevert Hsl1_pad
      rw [show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
      iintro Hsl1_pad
      -- 2. Allocate ch2 and init tag := 0
      pl_steps
      iintro %bi_chan2 Hbi2_sz Hbi_sl
      have hrep_split2 : List.replicate (1 + τ_R2.sizeof) PL.Cell.bot =
          PL.Cell.bot :: List.replicate τ_R2.sizeof PL.Cell.bot := by
        rw [Nat.add_comm 1 τ_R2.sizeof, List.replicate_succ]
      irevert Hbi_sl
      rw [hrep_split2, PL.Iris.pointsToSlice_cons]
      iintro ⟨Hcell2_0, Hsl2_pad⟩
      irevert Hsl2_pad
      rw [show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
      iintro Hsl2_pad
      -- 3. Fork child 1
      pl_steps
      iapply _root_.Iris.fupd_wp
      imod Hspec with ⟨%Φ1, %Φ2, Hchild1_it, Hchild2_it, Hks⟩
      imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt1, Hth1⟩
      imod chan_alloc with ⟨%γ_ch1, Htok1, Hpend1⟩
      let Ψ1_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF
        | none => Φ1 none
        | some (r, retHVs) => iprop(
          ⌜retHVs.length =
              (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1).length⌝ ∗
          LLBCSharp.IrisWP.absMutBorrowOutputs γt id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1) retHVs ∗
          LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env shrArgs1) ∗
          Φ1 (some (r, retHVs)))
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch1) .@ (1 : Nat)))
        with ⟨%γ_res1, _, Ho_res1_full, Halloc_res1⟩
      imod Halloc_res1 $$ %(chanResInv γ_ch1 γ_res1 Ψ1_res) [Htok1] with #Hcinv1_1
      · inext; iunfold chanResInv; ileft; iexact Htok1
      isplit_half Ho_res1_full with Ho_res1_p Ho_res1_c
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch1) .@ (0 : Nat)))
        with ⟨%γ_chan1, _, Ho_chan1_full, Halloc_chan1⟩
      imod Halloc_chan1 $$ %(chanPhysInv τ_R1 bi_chan1 γ_chan1 γ_ch1) [Hcell1_0] with #Hcinv1_0
      · inext; iunfold chanPhysInv; ileft; iexact Hcell1_0
      icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan1 q)
          Qp.threeQuarters Qp.quarter).mp $$ [Ho_chan1_full] with ⟨Ho_chan1_p, Ho_chan1_c⟩
      · rw [qp_threeQuarters_add_quarter]; iexact Ho_chan1_full
      imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt2, Hth2⟩
      imod chan_alloc with ⟨%γ_ch2, Htok2, Hpend2⟩
      let Ψ2_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF
        | none => Φ2 none
        | some (r, retHVs) => iprop(
          ⌜retHVs.length =
              (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2).length⌝ ∗
          LLBCSharp.IrisWP.absMutBorrowOutputs γt id
            (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2) retHVs ∗
          LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env shrArgs2) ∗
          Φ2 (some (r, retHVs)))
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch2) .@ (1 : Nat)))
        with ⟨%γ_res2, _, Ho_res2_full, Halloc_res2⟩
      imod Halloc_res2 $$ %(chanResInv γ_ch2 γ_res2 Ψ2_res) [Htok2] with #Hcinv2_1
      · inext; iunfold chanResInv; ileft; iexact Htok2
      isplit_half Ho_res2_full with Ho_res2_p Ho_res2_c
      imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch2) .@ (0 : Nat)))
        with ⟨%γ_chan2, _, Ho_chan2_full, Halloc_chan2⟩
      imod Halloc_chan2 $$ %(chanPhysInv τ_R2 bi_chan2 γ_chan2 γ_ch2) [Hcell2_0] with #Hcinv2_0
      · inext; iunfold chanPhysInv; ileft; iexact Hcell2_0
      icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan2 q)
          Qp.threeQuarters Qp.quarter).mp $$ [Ho_chan2_full] with ⟨Ho_chan2_p, Ho_chan2_c⟩
      · rw [qp_threeQuarters_add_quarter]; iexact Ho_chan2_full
      imodintro
      rw [show [PL.Iris.Expr.val (.val vs1)] = PL.Iris.EctxItem.valExprs [vs1] from rfl]
      iapply PL.Iris.wp_fork_chan
        $$ [Hchild2_it Hks Hth2 Hown2 Htoks2 Hsl2_pad Ho_chan2_p Ho_chan2_c Ho_res2_p Ho_res2_c
             Hpend2 Ho_chan1_p Ho_res1_p
             Hbenv1_sz Hbenv1_sl Hbenv2_sz Hbenv2_sl Hbch1_sz Hbch1_cell Hbch2_sz Hbch2_cell
             Hbtag1_sz Hbtag1_cell Hbcond1_sz Hbcond1_cell Hbok1_sz Hbok1_cell
             Hbtag2_sz Hbtag2_cell Hbcond2_sz Hbcond2_cell Hbok2_sz Hbok2_cell
             Hbi1_sz Hbi2_sz Hret_sz Hret_sl]
           [Hth1 Hown1 Htoks1 Hsl1_pad Ho_chan1_c Ho_res1_c Hpend1 Hchild1_it]
      · iintro !>
        iintro !>
        -- 4. Fork child 2
        iapply PL.Iris.wp_seq
        iapply PL.Iris.wp_fork_chan_bind
        iapply PL.Iris.wp_load_cell $$ Hbch2_cell
        iintro !> Hbch2_cell
        dsimp only [PL.Iris.ForkChanArgsWP]
        iapply (PL.Iris.wp_load hlen_env2 hne2) $$ Hbenv2_sl
        iintro !> Hbenv2_sl
        dsimp only [PL.Iris.ForkChanArgsWP, List.nil_append]
        iapply PL.Iris.wp_fork_chan
          $$ [Hks Ho_chan2_p Ho_res2_p Ho_chan1_p Ho_res1_p
               Hbenv1_sz Hbenv1_sl Hbenv2_sz Hbenv2_sl Hbch1_sz Hbch1_cell Hbch2_sz Hbch2_cell
               Hbtag1_sz Hbtag1_cell Hbcond1_sz Hbcond1_cell Hbok1_sz Hbok1_cell
               Hbtag2_sz Hbtag2_cell Hbcond2_sz Hbcond2_cell Hbok2_sz Hbok2_cell
               Hbi1_sz Hbi2_sz Hret_sz Hret_sl]
             [Hth2 Hown2 Htoks2 Hsl2_pad Ho_chan2_c Ho_res2_c Hpend2 Hchild2_it]
        · iintro !>
          iintro !>
          -- 5. Poll ch1
          iapply PL.Iris.wp_seq
          iapply (_root_.Iris.wp_wand) $$ [Ho_chan1_p Hbch1_cell Hbtag1_cell Hbcond1_cell]
          · iapply (wp_chan_poll_loop hsub calleeEnv "ch1" "tag1" "cond1" hch1 htag1 hcond1)
              $$ Hcinv1_0 Ho_chan1_p Hbch1_cell Hbtag1_cell Hbcond1_cell
          iintro %w1 ⟨%tag1, %vs_pad1, %c_cond1', %⟨rfl, htag1_cases, hlen_pad1⟩,
            Hbch1_cell, Hbtag1_cell, Hbcond1_cell, Hbi1_cell0, Hbi1_sl1, Htok1_ch, Hres1_branch⟩
          dsimp only
          iintro !>
          -- 6. Poll ch2
          iapply PL.Iris.wp_seq
          iapply (_root_.Iris.wp_wand) $$ [Ho_chan2_p Hbch2_cell Hbtag2_cell Hbcond2_cell]
          · iapply (wp_chan_poll_loop hsub calleeEnv "ch2" "tag2" "cond2" hch2 htag2 hcond2)
              $$ Hcinv2_0 Ho_chan2_p Hbch2_cell Hbtag2_cell Hbcond2_cell
          iintro %w2 ⟨%tag2, %vs_pad2, %c_cond2', %⟨rfl, htag2_cases, hlen_pad2⟩,
            Hbch2_cell, Hbtag2_cell, Hbcond2_cell, Hbi2_cell0, Hbi2_sl1, Htok2_ch, Hres2_branch⟩
          dsimp only
          iintro !>
          -- 7. Compute ok1 := (tag1 == 1)
          pl_steps
          dsimp only [PL.PLVal.int, ↓reduceIte]
          pl_steps
          have hpos_r1 : 1 ≤ τ_R1.sizeof := LLBC.Ty.sizeof_pos τ_R1
          have hpos_r2 : 1 ≤ τ_R2.sizeof := LLBC.Ty.sizeof_pos τ_R2
          have hlen_full1 : (.lit (.int tag1) :: vs_pad1).length = 1 + τ_R1.sizeof := by
            simp only [List.length_cons, hlen_pad1, Nat.add_comm]
          have hlen_full2 : (.lit (.int tag2) :: vs_pad2).length = 1 + τ_R2.sizeof := by
            simp only [List.length_cons, hlen_pad2, Nat.add_comm]
          rcases htag1_cases with rfl | rfl
          · -- tag1 = 1
            simp only [↓reduceIte]
            icases Hres1_branch with ⟨%v_ret1, %r_hv1, %retHVs1, %γt_src1, %hplain1, Hown_ret1, #Hshot1⟩
            -- 8. Compute ok2 := (tag2 == 1)
            pl_steps
            dsimp only [PL.PLVal.int, ↓reduceIte]
            pl_steps
            rcases htag2_cases with rfl | rfl
            · -- (tag1 = 1, tag2 = 1)
              simp only [↓reduceIte]
              icases Hres2_branch with ⟨%v_ret2, %r_hv2, %retHVs2, %γt_src2, %hplain2, Hown_ret2, #Hshot2⟩
              -- Cancel both result invariants now so ok2 store strips ▷
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := some (r_hv1, retHVs1)))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hshot1 with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := some (r_hv2, retHVs2)))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hshot2 with HΨ2_res
              have hne_pad1 : vs_pad1 ≠ [] := by
                intro h; rw [h, List.length_nil] at hlen_pad1; omega
              have hne_pad2 : vs_pad2 ≠ [] := by
                intro h; rw [h, List.length_nil] at hlen_pad2; omega
              have hne_rep_pair : List.replicate (LLBC.Ty.pair τ_R1 τ_R2).sizeof PL.Cell.bot ≠ [] := by
                intro h; have h1 := congrArg List.length h
                simp only [List.length_replicate, LLBC.Ty.sizeof] at h1
                exact absurd h1 (Nat.ne_of_gt (Nat.add_pos_left hpos_r1 _))
              have hlen_pair : (vs_pad1 ++ vs_pad2).length = (LLBC.Ty.pair τ_R1 τ_R2).sizeof := by
                simp only [List.length_append, hlen_pad1, hlen_pad2, LLBC.Ty.sizeof]
              have hlen_store_pair : (vs_pad1 ++ vs_pad2).length =
                  (List.replicate (LLBC.Ty.pair τ_R1 τ_R2).sizeof PL.Cell.bot).length := by
                simpa [List.length_replicate] using hlen_pair
              imodintro
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              dsimp only [Ψ1_res, Ψ2_res]
              icases HΨ1_res with ⟨%hlen_r1, Hborr1, Hshr1, HΦ1⟩
              icases HΨ2_res with ⟨%hlen_r2, Hborr2, Hshr2, HΦ2⟩
              -- Free ch1 and ch2
              ihave Hbi1_sl_full' : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad1))
                  $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              ihave Hbi2_sl_full' : (⟨bi_chan2, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad2))
                  $$ [Hbi2_cell0 Hbi2_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan2 } : PL.Addr).shift 1 = ⟨bi_chan2, 1⟩ from rfl]
                iframe Hbi2_cell0 Hbi2_sl1
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              -- Execute fupd continuation for (some [(r_hv1, retHVs1), (r_hv2, retHVs2)])
              iapply _root_.Iris.fupd_wp
              irevert Hks
              iapply wand_and_l_iprop
              iintro Hk1
              imod Hk1 $$ %r_hv1 %retHVs1 %r_hv2 %retHVs2 HΦ1 HΦ2 with Hwp_ret
              irevert Hwp_ret
              rw [LeanDev.ITree.Iris.wpWithFail_ret]
              iintro HΨ
              imod HΨ
              imodintro
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              repeat iapply _root_.Iris.BI.later_intro
              pl_steps
              have hown_send1 : LLBC.Iris.ownVal (GF := GF) γt_src1 v_ret1 vs_pad1 ⊢
                  LLBC.Iris.ownVal (GF := GF) γt v_ret1 vs_pad1 :=
                LLBC.Iris.ownVal_send hret1_send hplain1
              have hown_send2 : LLBC.Iris.ownVal (GF := GF) γt_src2 v_ret2 vs_pad2 ⊢
                  LLBC.Iris.ownVal (GF := GF) γt v_ret2 vs_pad2 :=
                LLBC.Iris.ownVal_send hret2_send hplain2
              ihave Hown_ret1_p : LLBC.Iris.ownVal γt v_ret1 vs_pad1 $$ [Hown_ret1]
              · iapply hown_send1; iexact Hown_ret1
              ihave Hown_ret2_p : LLBC.Iris.ownVal γt v_ret2 vs_pad2 $$ [Hown_ret2]
              · iapply hown_send2; iexact Hown_ret2
              ihave Hown_pair : LLBC.Iris.ownVal γt (.pair v_ret1 v_ret2) (vs_pad1 ++ vs_pad2)
                  $$ [Hown_ret1_p Hown_ret2_p]
              · iunfold LLBC.Iris.ownVal at Hown_ret1_p
                iunfold LLBC.Iris.ownVal at Hown_ret2_p
                iunfold LLBC.Iris.ownVal
                icases Hown_ret1_p with ⟨Hc1, Hnc1⟩
                icases Hown_ret2_p with ⟨Hc2, Hnc2⟩
                isplitl [Hc1 Hc2]
                · dsimp only [LLBC.Iris.HasValConcretizes]
                  iexists vs_pad1, vs_pad2
                  isplit; · ipureintro; rfl
                  iframe Hc1 Hc2
                · dsimp only [LLBC.Iris.ownValCellsNoAddr]
                  iframe Hnc1 Hnc2
              have hsz1 : (LLBCSharp.toSymbolicTy τ_R1).sizeof = τ_R1.sizeof := sizeof_toSymbolicTy τ_R1
              have hsz2 : (LLBCSharp.toSymbolicTy τ_R2).sizeof = τ_R2.sizeof := sizeof_toSymbolicTy τ_R2
              have hplain1_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ_R1) v_ret1 r_hv1).mpr
                (by rw [toLLBCTy_toSymbolicTy τ_R1]; exact hplain1)
              have hplain2_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ_R2) v_ret2 r_hv2).mpr
                (by rw [toLLBCTy_toSymbolicTy τ_R2]; exact hplain2)
              have htm_pair : LLBCSharp.IrisWP.TyMatchesLLBC
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2))
                  (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) :=
                .pair (.plain hret1_nb_sym hplain1_sym) (.plain hret2_nb_sym hplain2_sym)
              have hnb_pair_sym : (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).hasBorrows = Bool.false := by
                simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, hret1_nb_sym, hret2_nb_sym,
                  Bool.or_self]
              have hmut_pair_sym : (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).hasMutBorrows = Bool.false :=
                LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_pair_sym
              have hleaves_pair : LLBCSharp.IrisWP.llbcShrLeaves
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)) (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] :=
                llbcShrLeaves_eq_nil_of_hasBorrows hnb_pair_sym htm_pair
              have hplain_pair : LLBC.OwnPlainValLLBC (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) :=
                .pair hplain1.to_ownPlainValLLBC hplain2.to_ownPlainValLLBC
              have hsz_pair : (v_ret1.pair v_ret2).sizeof =
                  (LLBCSharp.toSymbolicTy (.pair τ_R1 τ_R2)).sizeof := by
                simp only [LLBC.Val.sizeof, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof,
                  hplain1.sizeof_eq, hplain2.sizeof_eq, hsz1, hsz2]
              ihave Hshr_all : LLBCSharp.IrisWP.rawShrTokBag γt (LLBCSharp.IrisWP.shrTokAt r_env i.shrArgs)
                  $$ [Hshr1 Hshr2]
              · rw [hshr_eq, shrTokAt_append]
                iapply rawShrTokBag_append; iframe Hshr1 Hshr2
              have hret1_noproj : (LLBCSharp.toSymbolicTy τ_R1).hasProjTy = Bool.false :=
                LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret1_nb_sym
              have hret2_noproj : (LLBCSharp.toSymbolicTy τ_R2).hasProjTy = Bool.false :=
                LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret2_nb_sym
              have hscope_noproj :
                  (scope2Extern r_env cb1Name cb2Name τ_Env1 τ_Env2 τ_R1 τ_R2 name).sig.toSymbolicStub.hasProjSig =
                    Bool.false := by
                dsimp only [scope2Extern, scope2Sig, LLBCSharp.FunDecl.hasProjSig,
                  LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
                  List.isEmpty, List.map, List.any]
                rw [hret1_noproj, hret2_noproj, henv1_noproj, henv2_noproj]
                rfl
              unfold LLBCSharp.IrisWP.funSpecPost
              rw [hi_fd, hscope_noproj]
              dsimp only [scope2Extern, scope2Sig, LLBC.FunSig.toSymbolicStub,
                LLBCSharp.FunDecl.hasNonStaticMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
                LLBCSharp.Ty.hasNonStaticMutBorrows]
              rw [hret1_mut_sym, hret2_mut_sym]
              simp only [Bool.or_false, Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              cases hmut_any : (hm1 || hm2) with
              | false =>
                dsimp only [hm1, hm2] at hmut_any
                simp only [Bool.false_eq_true, ↓reduceIte]
                iexists (.pair v_ret1 v_ret2), (.pair r_hv1 r_hv2), [], []
                isplit
                · ipureintro
                  refine ⟨by simpa [LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, hsz1, hsz2] using hlen_pair,
                    hplain_pair.isLLBC, hplain_pair.hasOuterLoan_false,
                    by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof] using hsz_pair,
                    htm_pair, rfl, ?_⟩
                  rw [show LLBCSharp.IrisWP.llbcShrLeaves (.pair (LLBCSharp.toSymbolicTy τ_R1) (LLBCSharp.toSymbolicTy τ_R2))
                      (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] from hleaves_pair]
                  exact .nil
                isplitl [Hown_pair]; · iexact Hown_pair
                isplitl []
                · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
                isplitl [HΨ]
                · imodintro; iexact HΨ
                rw [hv_eq]
                simp only [List.zip_cons_cons, List.zip_nil_left]
                iapply BI.BigSepL.bigSepL_singleton.mpr
                have hmut_both : hm1 = Bool.false ∧ hm2 = Bool.false := Bool.or_eq_false_iff.mp hmut_any
                have hloans1_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1 = [] :=
                  LLBCSharp.IrisWP.llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hr_ns v1 hmut_both.1
                have hloans2_nil : LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2 = [] :=
                  LLBCSharp.IrisWP.llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hr_ns v2 hmut_both.2
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                rw [show LLBCSharp.IrisWP.llbcLoansAt r_env
                      ((LLBCSharp.toSymbolicTy τ_R1).pair (LLBCSharp.toSymbolicTy τ_R2))
                      (v_ret1.pair v_ret2) = [] from
                      llbcLoansAt_eq_nil_of_hasBorrows r_env hnb_pair_sym,
                    hloans1_nil, hloans2_nil,
                    show LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] from rfl]
                rw [List.nil_append]
                iapply (concreteAbsInterpG_shr_in_trivial (MSpecs γt)
                  (LLBCSharp.IrisWP.shrTokAt r_env i.shrArgs))
                iexact Hshr_all
              | true =>
                dsimp only [hm1, hm2] at hmut_any
                simp only [↓reduceIte]
                iexists (.pair v_ret1 v_ret2), (.pair r_hv1 r_hv2),
                  [fun _ => .ret (retHVs1 ++ retHVs2)], []
                isplit
                · ipureintro
                  refine ⟨by simpa [LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, hsz1, hsz2] using hlen_pair,
                    hplain_pair.isLLBC, hplain_pair.hasOuterLoan_false,
                    by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof] using hsz_pair,
                    htm_pair, rfl, ?_⟩
                  rw [show LLBCSharp.IrisWP.llbcShrLeaves (.pair (LLBCSharp.toSymbolicTy τ_R1) (LLBCSharp.toSymbolicTy τ_R2))
                      (.pair v_ret1 v_ret2) (.pair r_hv1 r_hv2) = [] from hleaves_pair]
                  exact .nil
                isplitl [Hown_pair]; · iexact Hown_pair
                isplitl []
                · unfold LLBCSharp.IrisWP.rawShrTokBag; dsimp only [List.map]; itrivial
                isplitl [HΨ]
                · imodintro; iexact HΨ
                rw [hv_eq]
                simp only [List.zip_cons_cons, List.zip_nil_left]
                iapply BI.BigSepL.bigSepL_singleton.mpr
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                rw [show LLBCSharp.IrisWP.llbcLoansAt r_env
                      ((LLBCSharp.toSymbolicTy τ_R1).pair (LLBCSharp.toSymbolicTy τ_R2))
                      (v_ret1.pair v_ret2) = [] from
                      llbcLoansAt_eq_nil_of_hasBorrows r_env hnb_pair_sym,
                    show LLBCSharp.IrisWP.shrTokAt r_env ([] : List _) = [] from rfl]
                ihave Hborr_all : LLBCSharp.IrisWP.absMutBorrowOutputs γt id
                    (LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env1) v1 ++
                      LLBCSharp.IrisWP.llbcLoansAt r_env (LLBCSharp.toSymbolicTy τ_Env2) v2)
                    (retHVs1 ++ retHVs2)
                    $$ [Hborr1 Hborr2]
                · iapply absMutBorrowOutputs_append hlen_r1
                  iframe Hborr1 Hborr2
                iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG
                isplit
                · iintro _ _; imodintro; iexact Hshr_all
                · iintro %loanHVs %Φ_fail %Ψ_b %hlen_l Hwp_b _ _
                  have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
                  subst hnil_l
                  irevert Hwp_b
                  dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
                  rw [LeanDev.ITree.Iris.wpWithAbort_ret]
                  iintro Hwp_b
                  imod Hwp_b
                  imodintro
                  iexists (retHVs1 ++ retHVs2)
                  isplit; · ipureintro; simp only [List.length_append, hlen_r1, hlen_r2]
                  iframe Hwp_b Hborr_all Hshr_all
            · -- (tag1 = 1, tag2 = -1)
              simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := some (r_hv1, retHVs1)))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hshot1 with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := none))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hres2_branch with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int 1) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res (some (r_hv1, retHVs1)) ∗ Ψ2_res none) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_abort hlen_pad2
                  iprop(Ψ1_res (some (r_hv1, retHVs1)) ∗ Ψ2_res none))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res]
              icases H1 with ⟨-, -, -, HΦ1⟩
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_l_iprop
              iintro Hk2
              imod Hk2 $$ %r_hv1 %retHVs1 HΦ1 H2 with Hwp_ab
              irevert Hwp_ab
              rw [LeanDev.ITree.Iris.wpWithFail_abort]
              iintro Hab
              imod Hab
              iapply extern_post_abort
              imodintro
              iexact Hab
          · -- tag1 = -1
            simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
            pl_steps
            dsimp only [PL.PLVal.int, ↓reduceIte]
            pl_steps
            rcases htag2_cases with rfl | rfl
            · -- (tag1 = -1, tag2 = 1)
              irevert Hres2_branch
              simp only [↓reduceIte]
              iintro Hres2_branch
              icases Hres2_branch with ⟨%v_ret2, %r_hv2, %retHVs2, %γt_src2, %hplain2, Hown_ret2, #Hshot2⟩
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := none))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hres1_branch with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := some (r_hv2, retHVs2)))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hshot2 with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int (-1)) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res none ∗ Ψ2_res (some (r_hv2, retHVs2))) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_abort hlen_pad2
                  iprop(Ψ1_res none ∗ Ψ2_res (some (r_hv2, retHVs2))))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res]
              icases H2 with ⟨-, -, -, HΦ2⟩
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iapply wand_and_l_iprop
              iintro Hk3
              imod Hk3 $$ %r_hv2 %retHVs2 H1 HΦ2 with Hwp_ab
              irevert Hwp_ab
              rw [LeanDev.ITree.Iris.wpWithFail_abort]
              iintro Hab
              imod Hab
              iapply extern_post_abort
              imodintro
              iexact Hab
            · -- (tag1 = -1, tag2 = -1)
              simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
              pl_steps
              iapply _root_.Iris.fupd_wp
              imod (chan_cancel_res hsub (cid := γ_ch1) (γ_ch := γ_ch1) (γ_res := γ_res1)
                  (Φ_child := Ψ1_res) (opt_r := none))
                $$ Hcinv1_1 Ho_res1_p Htok1_ch Hres1_branch with HΨ1_res
              imod (chan_cancel_res hsub (cid := γ_ch2) (γ_ch := γ_ch2) (γ_res := γ_res2)
                  (Φ_child := Ψ2_res) (opt_r := none))
                $$ Hcinv2_1 Ho_res2_p Htok2_ch Hres2_branch with HΨ2_res
              imodintro
              ihave Hbi1_sl_f : (⟨bi_chan1, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad1)) $$ [Hbi1_cell0 Hbi1_sl1]
              · rw [PL.Iris.pointsToSlice_cons,
                  show ({ blockId := bi_chan1 } : PL.Addr).shift 1 = ⟨bi_chan1, 1⟩ from rfl]
                iframe Hbi1_cell0 Hbi1_sl1
              iapply (PL.Iris.wp_free (bi := bi_chan1) (sz := 1 + τ_R1.sizeof)
                  (vs := .lit (.int (-1)) :: vs_pad1) hlen_full1) $$ Hbi1_sz Hbi1_sl_f
              iintro !> !>
              ihave Hlat : iprop(Ψ1_res none ∗ Ψ2_res none) $$ [HΨ1_res HΨ2_res]
              · iframe HΨ1_res HΨ2_res
              iapply (wp_free_two_channels_abort hlen_pad2
                  iprop(Ψ1_res none ∗ Ψ2_res none))
                $$ Hbch2_cell Hbi2_sz Hbi2_cell0 Hbi2_sl1 Hlat [Hks]
              iintro ⟨H1, H2⟩
              dsimp only [Ψ1_res, Ψ2_res]
              irevert Hks
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iapply wand_and_r_iprop
              iintro Hk4
              imod Hk4 $$ H1 H2 with Hwp_ab
              irevert Hwp_ab
              rw [LeanDev.ITree.Iris.wpWithFail_abort]
              iintro Hab
              imod Hab
              iapply extern_post_abort
              imodintro
              iexact Hab
        · -- Forked thread 2 root
          iintro !>
          ihave Hchild2_it_c :
              LeanDev.ITree.Iris.wpWith (MSpecs γt2) ⊤ (Φ2 none)
                (scopeBranchITree hm2 cb2_sem hv2) (fun res => Φ2 (some res)) $$ [Hchild2_it]
          · iapply Hchild2_it
          iapply (wp_threadRoot_chan_child_with (MSpecs)
              (lp := lp) (cbName := cb2Name) (cb_sig := cb2_sig)
              (cb_sem := cb2_sem) (τ_Env := τ_Env2) (τ_R := τ_R2) (regions := [r_env])
              hcb2_fd hcb2_sem hsig2_eq (Or.inr ⟨r_env, rfl⟩) hret2_nb henv2_send
              (fun h => by cases h) (henv_noproj := henv2_noproj) hll2 htm2 hsm2
              (hr_ns := fun _ h => (List.mem_singleton.mp h) ▸ hr_ns)
              (cid := γ_ch2) (bi_chan := bi_chan2) (γ_chan := γ_chan2) (γ_ch := γ_ch2)
              (γ_res := γ_res2) (Φ_child := Φ2) (Ψ_res := Ψ2_res)
              (hm := hm2) (hm_eq := rfl)
              (Hpack_none := BI.entails_refl)
              (Hpack_some := fun r_hv retHVs => by
                dsimp only [Ψ2_res]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                iintro Hctx HΦ
                ihave ⟨Hborr, Hshr⟩ := Hctx $$ %r_env %rfl
                ihave %hlen_b := absMutBorrowOutputs_length $$ Hborr
                isplit; · ipureintro; exact hlen_b
                iframe Hborr Hshr HΦ))
            $$ HAll Hth2 Hown2 Htoks2 Hsl2_pad Hcinv2_0 Ho_chan2_c Hcinv2_1 Ho_res2_c Hpend2 [Hchild2_it_c]
          · iintro !>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            dsimp only [wpMWith]
            iexact Hchild2_it_c
      · -- Forked thread 1 root
        iintro !>
        ihave Hchild1_it_c :
            LeanDev.ITree.Iris.wpWith (MSpecs γt1) ⊤ (Φ1 none)
              (scopeBranchITree hm1 cb1_sem hv1) (fun res => Φ1 (some res)) $$ [Hchild1_it]
        · iapply Hchild1_it
        iapply (wp_threadRoot_chan_child_with (MSpecs)
            (lp := lp) (cbName := cb1Name) (cb_sig := cb1_sig)
            (cb_sem := cb1_sem) (τ_Env := τ_Env1) (τ_R := τ_R1) (regions := [r_env])
            hcb1_fd hcb1_sem hsig1_eq (Or.inr ⟨r_env, rfl⟩) hret1_nb henv1_send
            (fun h => by cases h) (henv_noproj := henv1_noproj) hll1 htm1 hsm1
            (hr_ns := fun _ h => (List.mem_singleton.mp h) ▸ hr_ns)
            (cid := γ_ch1) (bi_chan := bi_chan1) (γ_chan := γ_chan1) (γ_ch := γ_ch1)
            (γ_res := γ_res1) (Φ_child := Φ1) (Ψ_res := Ψ1_res)
            (hm := hm1) (hm_eq := rfl)
            (Hpack_none := BI.entails_refl)
            (Hpack_some := fun r_hv retHVs => by
              dsimp only [Ψ1_res]
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              iintro Hctx HΦ
              ihave ⟨Hborr, Hshr⟩ := Hctx $$ %r_env %rfl
              ihave %hlen_b := absMutBorrowOutputs_length $$ Hborr
              isplit; · ipureintro; exact hlen_b
              iframe Hborr Hshr HΦ))
          $$ HAll Hth1 Hown1 Htoks1 Hsl1_pad Hcinv1_0 Ho_chan1_c Hcinv1_1 Ho_res1_c Hpend1 [Hchild1_it_c]
        · iintro !>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          dsimp only [wpMWith]
          iexact Hchild1_it_c


end ScopedThreads2

end LeanDev.LLBC.SpawnLib
