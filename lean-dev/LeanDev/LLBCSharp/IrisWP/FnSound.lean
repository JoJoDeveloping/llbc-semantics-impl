import LeanDev.LLBCSharp.IrisWP.StmtSound
import LeanDev.LLBCSharp.HLLC.TypingHLLC
import LeanDev.HLLC.Simplifier.Semantics

/-!
# Function Body, Whole-Program Fixpoint, and Closed Entry-Point Soundness (`FnSound`)

Proves:
1. **`fn_body_sound_sym` & `fn_body_sound`**: per-call-index callee body verification for any
   borrow-checked function `BorrowChecksHLLC prog_sym prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc`.
2. **`prog_fnSpecs_sound`**: modular mutual-recursion fixpoint (`□ ProgFnSpecs`) via
   `LLBC.Iris.wp_prog_specs`.
3. **`hllc_wpWith_to_pl_wp` / `hllc_wp_to_pl_wp` & `pl_safe_of_borrowChecksHLLC_wp`**: closed
   entry-point soundness bridging `HLLC.Iris.wpWith` / `HLLC.Iris.wp` (on raw or simplified
   `HLLC.Prog`) to `PL.Iris` `WP` and stuck-free / panic-free compiled `PL` execution.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `OwnPlainValTy` & `TyMatchesLLBC` Helpers -/

theorem OwnPlainValTy.hasNoLoanShr {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v_llbc hv) : v_llbc.hasNoLoanShr = Bool.true := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasNoLoanShr, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => exact ih

theorem OwnPlainValTy.valHasType_nil {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainValTy τ v_llbc hv) : HLLC.ValHasType [] hv (eraseTySharp τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem TyMatchesLLBC.hasOuterLoan_false {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.hasOuterLoan = Bool.false := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.hasOuterLoan_false
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | «mut» _ _ | shr _ => rfl

theorem TyMatchesLLBC.sizeof_eq {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.sizeof = τ.sizeof := by
  induction h with
  | plain _ hp => exact hp.sizeof_eq
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, Ty.sizeof, ih₀, ih₁]
  | «mut» _ _ | shr _ => rfl

theorem TyMatchesLLBC.isLLBC {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.isLLBC = Bool.true := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.isLLBC
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, ih₀, ih₁]
  | «mut» _ hp => exact hp.to_ownPlainVal.isLLBC
  | shr _ => rfl

theorem llbcShrLeaves_eq_nil_of_hasBorrows_false' {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    ∀ (v_llbc : LLBC.Val) (hv : HLLC.Val), llbcShrLeaves τ v_llbc hv = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    intro v_llbc hv
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ _ | sum _ _ _ _ | refMut _ _ _ =>
    intro v_llbc hv; cases v_llbc <;> rfl

theorem ShrTokMatch.split_append {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {l₀ l₁ : List (RegionVar × LLBC.Loan × Ty × HLLC.Val)}
    (h : ShrTokMatch xs (l₀ ++ l₁)) :
    ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧ ShrTokMatch xs₀ l₀ ∧ ShrTokMatch xs₁ l₁ := by
  induction l₀ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons a l₀ ih =>
    cases h with
    | @cons x _ xs' _ hx hrest =>
      obtain ⟨xs₀, xs₁, rfl, h₀, h₁⟩ := ih hrest
      exact ⟨x :: xs₀, xs₁, rfl, .cons hx h₀, h₁⟩

/-- Paired mutable-borrow leaf from `InitExtern` + `ProjOutput` + `TyMatchesLLBC`. -/
structure InitMutLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_ext : Loan
  ℓ_pl : LLBC.Loan
  τ : Ty

/-- Paired shared-borrow leaf from `InitExtern` + `ProjOutput` + `TyMatchesLLBC` + `ShrTokMatch`. -/
structure InitShrLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_ext : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : HLLC.Val
  σ : SymId
  τ : Ty

/-- Paired symbolic leaf from `ProjOutput` + `TyMatchesLLBC` / `ShrTokMatch`. -/
structure InitSymLeaf where
  σ : SymId
  τ : Ty
  v_llbc : LLBC.Val
  hv : HLLC.Val

theorem TyMatchesLLBC.inv_pair {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.pair τ₀ τ₁) v_llbc hv) :
    ∃ v₀ v₁ hv₀ hv₁, v_llbc = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      TyMatchesLLBC τ₀ v₀ hv₀ ∧ TyMatchesLLBC τ₁ v₁ hv₁ := by
  cases h with
  | pair hm₀ hm₁ => exact ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩
  | plain hnb hp =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases hp with
    | pair hp₀ hp₁ => exact ⟨_, _, _, _, rfl, rfl, .plain hnb.1 hp₀, .plain hnb.2 hp₁⟩

theorem TyMatchesLLBC.inv_plain {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBC τ v_llbc hv) :
    OwnPlainValTy τ v_llbc hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | «mut» _ _ | shr _ => simp [Ty.hasBorrows] at hnb

theorem TyMatchesLLBC.inv_mut {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.refMut ρ τ) v_llbc hv) :
    ∃ ℓ_pl v_in, v_llbc = .borrowMut ℓ_pl v_in ∧ τ.hasBorrows = Bool.false ∧ OwnPlainValTy τ v_in hv := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | «mut» hnb hp => exact ⟨_, _, rfl, hnb, hp⟩

theorem TyMatchesLLBC.inv_shr {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl ∧ τ.hasBorrows = Bool.false := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | shr hnb => exact ⟨_, rfl, hnb⟩

theorem InitExtern.inv_empty_of_hasBorrows_false {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hnb : τ.hasBorrows = Bool.false) (h : InitExtern Ω τ A_ext) :
    ∀ r, A_ext r = [] := by
  induction h with
  | symbolic _ => intro _; rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro r; simp [ih₀ hnb.1 r, ih₁ hnb.2 r]
  | shared _ _ | «mut» _ _ => simp [Ty.hasBorrows] at hnb

theorem InitExtern.inv_pair {Ω : State} {τ₀ τ₁ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω (.pair τ₀ τ₁) A_ext) :
    ∃ A₀ A₁, (∀ r, A_ext r = A₀ r ++ A₁ r) ∧ InitExtern Ω τ₀ A₀ ∧ InitExtern Ω τ₁ A₁ ∧ DisjAbsLoan A₀ A₁ := by
  cases h with
  | pair h₀ h₁ hdisj => exact ⟨_, _, fun _ => rfl, h₀, h₁, hdisj⟩
  | symbolic hnb =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact ⟨fun _ => [], fun _ => [], fun _ => rfl, .symbolic hnb.1, .symbolic hnb.2,
      fun _ ⟨_, _, hw, _⟩ => nomatch hw⟩

theorem InitExtern.inv_shared {Ω : State} {ρ : RegionVar} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω (.ref ρ τ) A_ext) :
    ∃ ℓ_ext, Ω.FreshLoan ℓ_ext ∧ τ.hasBorrows = Bool.false ∧
      ∀ r, A_ext r = if r == ρ then [.borrowShr ℓ_ext τ] else [] := by
  cases h with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | @shared _ _ ℓ_ext hnb hfl => exact ⟨ℓ_ext, hfl, hnb, fun _ => rfl⟩

theorem InitExtern.inv_mut {Ω : State} {ρ : RegionVar} {τ : Ty} {A_ext : RegionVar → List Val}
    (h : InitExtern Ω (.refMut ρ τ) A_ext) :
    ∃ ℓ_ext, Ω.FreshLoan ℓ_ext ∧ τ.hasBorrows = Bool.false ∧
      ∀ r, A_ext r = if r == ρ then [.borrowMut ℓ_ext (.ignored τ)] else [] := by
  cases h with
  | symbolic hnb => simp [Ty.hasBorrows] at hnb
  | @«mut» _ _ ℓ_ext hnb hfl => exact ⟨ℓ_ext, hfl, hnb, fun _ => rfl⟩

theorem projOutput_valLiveAgree_expandShrLoans {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_param A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_sym : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ σ τ', w = .sym σ τ') :
    ValLiveAgree (v_param.expandShrLoans As) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (ih₀ hm₀) (ih₁ hm₁)
  | @shared ρ τ₀ σ₀ ℓ₀ _ _ _ =>
    dsimp only [Val.expandShrLoans]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => exact .borrowShr ℓ₀ τ₀ hv
    | some w =>
      obtain ⟨σ', τ', rfl⟩ := hshr_sym ℓ₀ w hfs
      exact .sym σ' τ' hv
  | «mut» _ _ _ => exact .borrowMut _ (.sym _ _ hv)

/-- Complete pure leaf decomposition of a single parameter `(InitExtern, ProjOutput, TyMatchesLLBC, ShrTokMatch)`. -/
structure InitParamBundle (τ : Ty) (A_ext : RegionVar → List Val) (v_param : Val)
    (A_out : RegionVar → List Val) (v_llbc : LLBC.Val) (hv : HLLC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (syms : List InitSymLeaf) : Prop where
  shrArgs_eq : shrArgs = shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)
  shr_plain : ∀ e ∈ shrs,
    e.τ.hasBorrows = Bool.false ∧ OwnPlainValTy e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
      (e.σ, e.τ, e.u_pl, e.hv) ∈ syms.map fun s => (s.σ, s.τ, s.v_llbc, s.hv)
  sym_plain : ∀ s ∈ syms,
    s.τ.hasBorrows = Bool.false ∧ OwnPlainValTy s.τ s.v_llbc s.hv ∧ s.v_llbc.sizeof = s.τ.sizeof
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ A_out r ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out (.sym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ A_ext r ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  val_syms : ∀ σ τ', (σ, τ') ∈ valAllSymTys v_param → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms, v_param.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_out s.σ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (shrs.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : HLLCEnv),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (.sym e.σ e.τ)) →
    (∀ s ∈ syms, (bindValSymsEnv (v_param.expandShrLoans As) hv ρ).lookup? (symVar s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ symVar s.σ) →
      (bindValSymsEnv (v_param.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y)

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false (r : RegionVar) {τ : Ty}
    (hnb : τ.hasBorrows = Bool.false) : ∀ v_llbc, llbcLoansAt r τ v_llbc = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro v_llbc; cases v_llbc <;> simp [llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ _ | refMut _ _ _ => simp [Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | sum _ _ _ _ => intro v_llbc; cases v_llbc <;> rfl

private theorem InitParamBundle.of_symbolic {Ω_e : State} {τ : Ty} {σ : SymId}
    {A_ext : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hext : InitExtern Ω_e τ A_ext)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv)) :
    InitParamBundle τ A_ext (.sym σ τ) (fun _ => []) v_llbc hv shrArgs [] [] [⟨σ, τ, v_llbc, hv⟩] := by
  have hp := htm.inv_plain hnb
  rw [llbcShrLeaves_eq_nil_of_hasBorrows_false' hnb] at hsm
  cases hsm
  have hext_nil := InitExtern.inv_empty_of_hasBorrows_false hnb hext
  refine ⟨rfl, (by nofun), ?_, (by nofun), fun _ => rfl, fun r => by simp [hext_nil r],
    fun r => llbcLoansAt_eq_nil_of_hasBorrows_false r hnb v_llbc,
    fun r w => by simp, fun r w => by simp [hext_nil r],
    fun σ' τ' hm => ?_, fun s hs => ?_, .nil, .nil, .nil, .nil,
    (by nofun), (by nofun), by simp, fun As ρ _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs
    exact ⟨hnb, hp, hp.sizeof_eq⟩
  · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨⟨σ, τ, v_llbc, hv⟩, .head _, hm.1.symm, hm.2.symm⟩
  · simp only [List.mem_singleton] at hs; subst hs
    exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsEnv]
    · have hne : y ≠ symVar σ := hy ⟨σ, τ, v_llbc, hv⟩ (.head _)
      simp [Val.expandShrLoans, bindValSymsEnv, hne]

private theorem InitParamBundle.of_mut {Ω_e : State} {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {A_ext : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hext : InitExtern Ω_e (.refMut ρ₀ τ) A_ext)
    (htm : TyMatchesLLBC (.refMut ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves (.refMut ρ₀ τ) v_llbc hv)) :
    ∃ ℓ_ext ℓ_pl v_in,
      InitParamBundle (.refMut ρ₀ τ) A_ext (.borrowMut ℓ_out (.sym σ τ))
        (fun r => if r == ρ₀ then [.loanMut ℓ_out τ] else []) v_llbc hv shrArgs
        [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl, τ⟩] [] [⟨σ, τ, v_in, hv⟩] := by
  obtain ⟨ℓ_pl, v_in, rfl, _, hp⟩ := htm.inv_mut
  obtain ⟨ℓ_ext, _, _, hext_eq⟩ := InitExtern.inv_mut hext
  dsimp only [llbcShrLeaves] at hsm
  cases hsm
  refine ⟨ℓ_ext, ℓ_pl, v_in, rfl, (by nofun), ?_, ?_, fun r => ?_, fun r => ?_, fun r => ?_,
    fun r w => ?_, fun r w => ?_, fun σ' τ' hm => ?_, fun s hs => ?_,
    by simp, .nil, .nil, by simp, (by nofun), (by nofun), by simp, fun As ρ _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs
    exact ⟨hnb, hp, hp.sizeof_eq⟩
  · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hnb
  · by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeLoanMutTys]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · rw [hext_eq r]
    by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeBorrowMutTys, Val.ty]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
  · by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, h_ne]
  · rw [hext_eq r]
    by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, h_ne]
  · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨_, .head _, hm.1.symm, hm.2.symm⟩
  · simp only [List.mem_singleton] at hs; subst hs
    exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsEnv]
    · have hne : y ≠ symVar σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsEnv, hne]

private theorem InitParamBundle.of_shared {Ω_e : State} {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {A_ext : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (hext : InitExtern Ω_e (.ref ρ₀ τ) A_ext)
    (htm : TyMatchesLLBC (.ref ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves (.ref ρ₀ τ) v_llbc hv)) :
    ∃ ℓ_ext ℓ_pl q u_pl,
      InitParamBundle (.ref ρ₀ τ) A_ext (.borrowShr ℓ_out τ)
        (fun r => if r == ρ₀ then [.loanShr ℓ_out (.sym σ τ)] else []) v_llbc hv shrArgs
        [] [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl, q, u_pl, hv, σ, τ⟩] [⟨σ, τ, u_pl, hv⟩] := by
  obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr
  obtain ⟨ℓ_ext, _, _, hext_eq⟩ := InitExtern.inv_shared hext
  dsimp only [llbcShrLeaves] at hsm
  cases hsm with
  | @cons x _ xs' _ hx hrest =>
    cases hrest
    rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
    dsimp only at hx
    rcases hx with ⟨hr_eq, hℓ_eq, hp, hsz⟩
    cases hr_eq; cases hℓ_eq
    refine ⟨ℓ_ext, ℓ_pl, q, u_pl, rfl, ?_, ?_, (by nofun), fun r => ?_, fun r => ?_, fun r => ?_,
      fun r w => ?_, fun r w => ?_, fun σ' τ' hm => by simp [valAllSymTys] at hm,
      fun s hs => ?_, .nil, by simp, by simp, .nil, (by nofun), (by nofun), by simp,
      fun As ρ hexp => ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he
      exact ⟨hnb, hp, hsz, .head _⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs
      exact ⟨hnb, hp, hsz⟩
    · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys]
    · rw [hext_eq r]; by_cases hr : r == ρ₀ <;> simp [hr, activeBorrowMutTys]
    · rfl
    · by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
        simp [hr, h_ne]
    · rw [hext_eq r]
      by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
        simp [hr, h_ne]
    · simp only [List.mem_singleton] at hs; subst hs
      exact .inr ⟨ρ₀, .loanShr ℓ_out (.sym σ τ), by simp, by simp [Val.containsSym]⟩
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]
      refine ⟨fun s hs => ?_, fun y hy => ?_⟩
      · simp only [List.mem_singleton] at hs; subst hs; simp [bindValSymsEnv]
      · have hne : y ≠ symVar σ := hy _ (.head _)
        simp [bindValSymsEnv, hne]

private theorem InitParamBundle.out_loan_occurs {τ : Ty} {A_ext : RegionVar → List Val} {v_param : Val}
    {A_out : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms) :
    (∀ e ∈ shrs, AbsMap.containsLoan A_out e.ℓ_out) ∧
    (∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out) ∧
    (∀ e ∈ shrs, AbsMap.containsLoan A_ext e.ℓ_ext) ∧
    (∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext) := by
  refine ⟨fun e he => ⟨e.ρ, _, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩,
    fun m hm => ⟨m.ρ, _, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩,
    fun e he => ⟨e.ρ, _, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩,
    fun m hm => ⟨m.ρ, _, (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩

private theorem InitParamBundle.of_pair {τ₀ τ₁ : Ty} {A₀_e A₁_e A_ext : RegionVar → List Val}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val} {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ sh₁ : List InitShrLeaf} {sy₀ sy₁ : List InitSymLeaf}
    (hext_eq : ∀ r, A_ext r = A₀_e r ++ A₁_e r)
    (hdisj_e : DisjAbsLoan A₀_e A₁_e) (hdisj_o : DisjProjOutput v₀ A₀ v₁ A₁)
    (hb₀ : InitParamBundle τ₀ A₀_e v₀ A₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀)
    (hb₁ : InitParamBundle τ₁ A₁_e v₁ A₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁) :
    InitParamBundle (.pair τ₀ τ₁) A_ext (.pair v₀ v₁) (fun r => A₀ r ++ A₁ r)
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) := by
  obtain ⟨hso₀, hmo₀, hse₀, hme₀⟩ := hb₀.out_loan_occurs
  obtain ⟨hso₁, hmo₁, hse₁, hme₁⟩ := hb₁.out_loan_occurs
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨by rw [hb₀.shrArgs_eq, hb₁.shrArgs_eq, List.map_append],
    fun e he => (List.mem_append.mp he).elim
      (fun h => let p := hb₀.shr_plain e h; ⟨p.1, p.2.1, p.2.2.1, by rw [List.map_append]; exact List.mem_append_left _ p.2.2.2⟩)
      (fun h => let p := hb₁.shr_plain e h; ⟨p.1, p.2.1, p.2.2.1, by rw [List.map_append]; exact List.mem_append_right _ p.2.2.2⟩),
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_plain s) (hb₁.sym_plain s),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [hext_eq r, List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r],
    fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, fun σ' τ' hm => ?_, fun s hs => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun As ρ hexp => ?_⟩
  · intro r w
    rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩))
          (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩))
          (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r w
    rw [hext_eq r, List.mem_append, hb₀.ext_mem r w, hb₁.ext_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩))
          (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩))
          (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · rcases List.mem_append.mp hm with h₀ | h₁
    · obtain ⟨s, hs, h1, h2⟩ := hb₀.val_syms σ' τ' h₀; exact ⟨s, List.mem_append_left _ hs, h1, h2⟩
    · obtain ⟨s, hs, h1, h2⟩ := hb₁.val_syms σ' τ' h₁; exact ⟨s, List.mem_append_right _ hs, h1, h2⟩
  · rcases List.mem_append.mp hs with h₀ | h₁
    · rcases hb₀.sym_occurs s h₀ with hc | ⟨r, w, hw, hc⟩
      · exact .inl (by simp [Val.containsSym, hc])
      · exact .inr ⟨r, w, List.mem_append_left _ hw, hc⟩
    · rcases hb₁.sym_occurs s h₁ with hc | ⟨r, w, hw, hc⟩
      · exact .inl (by simp [Val.containsSym, hc])
      · exact .inr ⟨r, w, List.mem_append_right _ hw, hc⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hmo₀ a ha_m))).2 (heq ▸ hmo₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hso₀ a ha_m))).2 (heq ▸ hso₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hse₀ a ha_m) (heq ▸ hse₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hme₀ a ha_m) (heq ▸ hme₁ b hb_m)
  · intro m hm e he heq
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (hmo₀ m hm₀))).2 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (hso₀ e he₀))).2 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · intro m hm e he heq
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.ext_mut_shr_disj m hm₀ e he₀ heq
    · exact hdisj_e m.ℓ_ext (hme₀ m hm₀) (heq ▸ hse₁ e he₁)
    · exact hdisj_e e.ℓ_ext (hse₀ e he₀) (heq.symm ▸ hme₁ m hm₁)
    · exact hb₁.ext_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (List.mem_append_left _ he))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsEnv (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (List.mem_append_right _ he))
    dsimp only [Val.expandShrLoans, bindValSymsEnv]
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (symVar s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (symVar_inj.mp h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]

def shrOutHalfFold (shrs : List InitShrLeaf) : FracMap :=
  shrs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) acc) FracMap.empty

theorem shrOutHalfFold_append (xs ys : List InitShrLeaf) :
    shrOutHalfFold (xs ++ ys) = FracMap.add (shrOutHalfFold xs) (shrOutHalfFold ys) := by
  induction xs with
  | nil => simp [shrOutHalfFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (shrOutHalfFold (xs ++ ys)) = FracMap.add (FracMap.add _ (shrOutHalfFold xs)) _
    rw [ih, FracMap.add_assoc]

theorem InitParamBundle.exists_of_projOutput {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω_e Ω_o : State} {τ : Ty}
    {A_ext A_out : RegionVar → List Val} {v_param : Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExtern Ω_e τ A_ext) (hout : ProjOutput Ω_o τ v_param A_out)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrArgs (llbcShrLeaves τ v_llbc hv)) :
    ∃ (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (syms : List InitSymLeaf),
      InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms ∧
      ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (symVar s.σ) = some s.hv) →
        rawShrTokBag (GF := GF) (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          OwnValLoanFrac L S ρ (shrOutHalfFold shrs) FracMap.empty v_param v_llbc hv ∗
          ([∗list] e ∈ shrs, optShrTok L S e.ℓ_out (some e.q.half.toShrFrac)) := by
  induction hout generalizing A_ext v_llbc hv shrArgs with
  | @symbolic τ σ hnb _ =>
    have hb := InitParamBundle.of_symbolic (σ := σ) hnb hext htm hsm
    have hp := htm.inv_plain hnb
    refine ⟨[], [], [⟨σ, τ, v_llbc, hv⟩], hb, fun L S ρ _ _ hρ => ?_⟩
    iintro _
    isplitl []
    · dsimp only [OwnValLoanFrac, shrOutHalfFold, List.foldr_nil]
      ipureintro; exact ⟨hρ _ (.head _), hp, hp.sizeof_eq, rfl, rfl⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | @«mut» ρ₀ τ σ ℓ_out hnb _ _ =>
    obtain ⟨ℓ_ext, ℓ_pl, v_in, hb⟩ := InitParamBundle.of_mut (σ := σ) (ℓ_out := ℓ_out) hnb hext htm hsm
    obtain ⟨ℓ_pl', v_in', heq_v, _, hp⟩ := htm.inv_mut
    have hmut_eq : ℓ_pl' = ℓ_pl := by
      have := hb.mut_llbc ρ₀
      rw [heq_v] at this; simp [llbcLoansAt] at this; exact this
    subst heq_v hmut_eq
    refine ⟨[⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl', τ⟩], [], [⟨σ, τ, v_in, hv⟩], hb, fun L S ρ hL _ hρ => ?_⟩
    iintro _
    isplitl []
    · dsimp only [OwnValLoanFrac, shrOutHalfFold, List.foldr_nil]
      iexists v_in'
      isplitl []; · ipureintro; rw [hL _ (.head _)]
      · ipureintro; exact ⟨hρ _ (.head _), hp, hp.sizeof_eq, rfl, rfl⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | @shared ρ₀ τ σ ℓ_out hnb _ _ =>
    obtain ⟨ℓ_ext, ℓ_pl, q, u_pl, hb⟩ := InitParamBundle.of_shared (σ := σ) (ℓ_out := ℓ_out) hnb hext htm hsm
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr
    have hargs := hb.shrArgs_eq
    have hllbc_eq : ℓ_pl' = ℓ_pl := by
      dsimp only [llbcShrLeaves] at hsm; rw [hargs] at hsm
      cases hsm with | cons hx _ => exact hx.2.1.symm
    subst hllbc_eq
    refine ⟨[], [⟨ρ₀, ℓ_out, ℓ_ext, ℓ_pl', q, u_pl, hv, σ, τ⟩], [⟨σ, τ, u_pl, hv⟩], hb,
      fun L S ρ _ hLS _ => ?_⟩
    obtain ⟨hL, hS⟩ := hLS _ (.head _)
    rw [hargs]; dsimp only [List.map, rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, _⟩
    icases (shrLoanTokFrac_half (GF := GF) (ℓ := ℓ_pl') (f := q.toShrFrac) (v := u_pl)).mp $$ Hshr
      with ⟨H₁, H₂⟩
    isplitl [H₁]
    · dsimp only [OwnValLoanFrac, shrOutHalfFold, List.foldr_cons, List.foldr_nil]
      rw [FracMap.add_empty]; iexists q.half, a_pl, u_pl, hv
      isplitl []; · ipureintro; exact ⟨by rw [hL], hS, rfl, rfl, rfl⟩
      · rw [hL, PosFrac.half_toShrFrac]; iframe H₁ Haddr
    · iapply (BI.BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      dsimp only [optShrTok]
      iexists a_pl, u_pl, hv; isplitl []; · ipureintro; exact hS
      · rw [hL, PosFrac.half_toShrFrac]; iframe H₂ Haddr
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj_o ih₀ ih₁ =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    obtain ⟨A₀_e, A₁_e, hext_eq, he₀, he₁, hdisj_e⟩ := InitExtern.inv_pair hext
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, hb₀, halloc₀⟩ := ih₀ he₀ hm₀ hsm₀
    obtain ⟨m₁, sh₁, sy₁, hb₁, halloc₁⟩ := ih₁ he₁ hm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁,
      InitParamBundle.of_pair hext_eq hdisj_e hdisj_o hb₀ hb₁, fun L S ρ hL hLS hρ => ?_⟩
    rw [List.map_append]; iintro Hraw
    icases (rawShrTokBag_append _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
    icases halloc₀ L S ρ (fun m hm => hL m (List.mem_append_left _ hm))
      (fun e he => hLS e (List.mem_append_left _ he))
      (fun s hs => hρ s (List.mem_append_left _ hs)) $$ Hr₀ with ⟨Hv₀, Htok₀⟩
    icases halloc₁ L S ρ (fun m hm => hL m (List.mem_append_right _ hm))
      (fun e he => hLS e (List.mem_append_right _ he))
      (fun s hs => hρ s (List.mem_append_right _ hs)) $$ Hr₁ with ⟨Hv₁, Htok₁⟩
    isplitl [Hv₀ Hv₁]
    · dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, shrOutHalfFold sh₀, shrOutHalfFold sh₁, FracMap.empty, FracMap.empty
      isplitl []; · ipureintro; exact ⟨rfl, rfl, shrOutHalfFold_append sh₀ sh₁, (FracMap.empty_add _).symm⟩
      · iframe Hv₀ Hv₁
    · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁

/-- List-level decomposition across `params : List (Var × Ty)` for `InitSym`. -/
structure InitParamsBundle (params : List (Var × Ty)) (A_ext : RegionVar → List Val)
    (paramVals : List Val) (A_out : RegionVar → List Val)
    (arg_llbcs : List LLBC.Val) (arg_hvs : List HLLC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf))
    (syms : List InitSymLeaf) : Prop where
  len_shrs : paramShrs.length = params.length
  shrArgs_eq : shrArgs = paramShrs.flatten.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)
  shr_plain : ∀ e ∈ paramShrs.flatten,
    e.τ.hasBorrows = Bool.false ∧ OwnPlainValTy e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
      (e.σ, e.τ, e.u_pl, e.hv) ∈ syms.map fun s => (s.σ, s.τ, s.v_llbc, s.hv)
  sym_plain : ∀ s ∈ syms,
    s.τ.hasBorrows = Bool.false ∧ OwnPlainValTy s.τ s.v_llbc s.hv ∧ s.v_llbc.sizeof = s.τ.sizeof
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_ext : ∀ r, (A_ext r).flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ A_out r ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .loanShr e.ℓ_out (.sym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  ext_mem : ∀ r w, w ∈ A_ext r ↔
    (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  val_syms : ∀ v ∈ paramVals, ∀ σ τ', (σ, τ') ∈ valAllSymTys v → ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  sym_occurs : ∀ s ∈ syms,
    (paramVals.any (fun v => v.containsSym s.σ)) = Bool.true ∨ AbsMap.containsSym A_out s.σ
  param_shr_mem : ∀ {k : Nat} (hk : k < params.length) (hk_v : k < paramVals.length) {ℓ : Loan},
    (paramVals[k]'hk_v).containsBorrowShrRes ℓ = Bool.true →
    ∃ e ∈ paramShrs[k]'(by omega), e.ℓ_out = ℓ
  muts_out_nodup : (muts.map InitMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_out).Nodup
  shrs_ext_nodup : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_out ≠ e.ℓ_out
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_ext ≠ e.ℓ_ext
  syms_nodup : (syms.map InitSymLeaf.σ).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : HLLCEnv),
    (∀ e ∈ paramShrs.flatten, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (.sym e.σ e.τ)) →
    let ρ' := (((params.map Prod.fst).zip paramVals).zip arg_hvs).foldl
      (fun acc (p, hv) => bindValSymsEnv (p.2.expandShrLoans As) hv acc) ρ
    (∀ s ∈ syms, ρ'.lookup? (symVar s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ symVar s.σ) → ρ'.lookup? y = ρ.lookup? y)

private theorem projOutput_containsBorrowShrRes_mem_shrs {Ω : State} {τ : Ty} {v_param : Val}
    {A_ext A_out : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {shrs : List InitShrLeaf} {syms : List InitSymLeaf}
    (hout : ProjOutput Ω τ v_param A_out)
    (hb : InitParamBundle τ A_ext v_param A_out v_llbc hv shrArgs muts shrs syms)
    {ℓ : Loan} (hbor : v_param.containsBorrowShrRes ℓ = Bool.true) :
    ∃ e ∈ shrs, e.ℓ_out = ℓ := by
  have hhas : ∃ ρ, ∃ u ∈ A_out ρ, u.containsLoanShr ℓ = Bool.true := by
    clear hb
    induction hout with
    | symbolic _ _ | «mut» _ _ _ => simp [Val.containsBorrowShrRes] at hbor
    | @shared ρ₀ τ₀ σ₀ _ _ _ _ =>
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hbor; subst hbor
      exact ⟨ρ₀, .loanShr ℓ (.sym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
    | pair _ _ _ ih₀ ih₁ =>
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor
      exact hbor.elim (fun h => let ⟨ρ, u, hu, hl⟩ := ih₀ h; ⟨ρ, u, List.mem_append_left _ hu, hl⟩)
        (fun h => let ⟨ρ, u, hu, hl⟩ := ih₁ h; ⟨ρ, u, List.mem_append_right _ hu, hl⟩)
  obtain ⟨ρ, u, hu, hls⟩ := hhas
  rcases (hb.out_mem ρ u).mp hu with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
  · simp only [Val.containsLoanShr, Bool.or_false, beq_iff_eq] at hls
    exact ⟨e, he, hls.symm⟩
  · simp [Val.containsLoanShr] at hls

private theorem InitParamsBundle.of_cons {p : Var × Ty} {ps : List (Var × Ty)}
    {A₀_e A₁_e : RegionVar → List Val} {v₀ : Val} {vs : List Val}
    {A₀ A₁ : RegionVar → List Val} {l₀ : LLBC.Val} {ls : List LLBC.Val}
    {hv₀ : HLLC.Val} {hvs : List HLLC.Val}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List InitMutLeaf} {sh₀ : List InitShrLeaf} {psh₁ : List (List InitShrLeaf)}
    {sy₀ sy₁ : List InitSymLeaf} {Ω : State}
    (h₀ : ProjOutput Ω p.2 v₀ A₀) (hdisj_e : DisjAbsLoan A₀_e A₁_e)
    (hdisj_o : DisjProjOutputList v₀ A₀ vs A₁)
    (hb₀ : InitParamBundle p.2 A₀_e v₀ A₀ l₀ hv₀ xs₀ m₀ sh₀ sy₀)
    (hb₁ : InitParamsBundle ps A₁_e vs A₁ ls hvs xs₁ m₁ psh₁ sy₁) :
    InitParamsBundle (p :: ps) (fun r => A₀_e r ++ A₁_e r) (v₀ :: vs) (fun r => A₀ r ++ A₁ r)
      (l₀ :: ls) (hv₀ :: hvs) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ :: psh₁) (sy₀ ++ sy₁) := by
  obtain ⟨hso₀, hmo₀, hse₀, hme₀⟩ := hb₀.out_loan_occurs
  have hso₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, _, (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hmo₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, _, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hse₁ : ∀ e ∈ psh₁.flatten, AbsMap.containsLoan A₁_e e.ℓ_ext := fun e he =>
    ⟨e.ρ, _, (hb₁.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hme₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁_e m.ℓ_ext := fun m hm =>
    ⟨m.ρ, _, (hb₁.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨by simp [hb₁.len_shrs],
    by simp [List.flatten_cons, List.map_append, hb₀.shrArgs_eq, hb₁.shrArgs_eq],
    fun e he => (List.mem_append.mp (by simpa [List.flatten_cons] using he)).elim
      (fun h => let q := hb₀.shr_plain e h; ⟨q.1, q.2.1, q.2.2.1, by rw [List.map_append]; exact List.mem_append_left _ q.2.2.2⟩)
      (fun h => let q := hb₁.shr_plain e h; ⟨q.1, q.2.1, q.2.2.1, by rw [List.map_append]; exact List.mem_append_right _ q.2.2.2⟩),
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_plain s) (hb₁.sym_plain s),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [List.filter_append, hb₀.mut_ext r, hb₁.mut_ext r],
    fun r => by simp [List.zip_cons_cons, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun As ρ hexp => ?_⟩
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r w; rw [List.mem_append, List.flatten_cons, hb₀.ext_mem r w, hb₁.ext_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro v hv σ' τ' hm
    rcases List.mem_cons.mp hv with rfl | hv'
    · obtain ⟨s, hs, h1, h2⟩ := hb₀.val_syms σ' τ' hm; exact ⟨s, List.mem_append_left _ hs, h1, h2⟩
    · obtain ⟨s, hs, h1, h2⟩ := hb₁.val_syms v hv' σ' τ' hm; exact ⟨s, List.mem_append_right _ hs, h1, h2⟩
  · intro s hs
    rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [hc])) (fun ⟨r, w, hw, hc⟩ => .inr ⟨r, w, List.mem_append_left _ hw, hc⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [hc])) (fun ⟨r, w, hw, hc⟩ => .inr ⟨r, w, List.mem_append_right _ hw, hc⟩)
  · intro k hk hk_v ℓ hbor
    cases k with
    | zero => exact projOutput_containsBorrowShrRes_mem_shrs h₀ hb₀ hbor
    | succ k' => exact hb₁.param_shr_mem (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk_v) hbor
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hmo₀ a ha_m))).2 (heq ▸ hmo₁ b hb_m)
  · rw [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hso₀ a ha_m))).2 (heq ▸ hso₁ b hb_m)
  · rw [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_ext_nodup, hb₁.shrs_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hse₀ a ha_m) (heq ▸ hse₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_ext_nodup, hb₁.muts_ext_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hdisj_e a.ℓ_ext (hme₀ a ha_m) (heq ▸ hme₁ b hb_m)
  · intro m hm e he heq
    rw [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (hmo₀ m hm₀))).2 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (hso₀ e he₀))).2 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · intro m hm e he heq
    rw [List.flatten_cons] at he
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.ext_mut_shr_disj m hm₀ e he₀ heq
    · exact hdisj_e m.ℓ_ext (hme₀ m hm₀) (heq ▸ hse₁ e he₁)
    · exact hdisj_e e.ℓ_ext (hse₀ e he₀) (heq.symm ▸ hme₁ m hm₁)
    · exact hb₁.ext_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (by simp [List.flatten_cons, he]))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsEnv (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (by simp [List.flatten_cons, he]))
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (symVar s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (symVar_inj.mp h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]

theorem InitParamsBundle.exists_of_projOutputList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω_e Ω_o : State}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hext : InitExternList Ω_e (params.map Prod.snd) A_ext)
    (hout : ProjOutputList Ω_o (params.map Prod.snd) paramVals A_out)
    (hlen_l : arg_llbcs.length = params.length) (hlen_h : arg_hvs.length = params.length)
    (htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      params (arg_llbcs.zip arg_hvs))
    (hsm : ShrTokMatch shrArgs ((params.zip (arg_llbcs.zip arg_hvs)).flatMap
      fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)) :
    ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf)) (syms : List InitSymLeaf),
      InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms ∧
      ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv),
        (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ paramShrs.flatten, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ.lookup? (symVar s.σ) = some s.hv) →
        rawShrTokBag (GF := GF) (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
          ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
            OwnValLoanFrac L S ρ (shrOutHalfFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2) ∗
          ([∗list] e ∈ paramShrs.flatten, optShrTok L S e.ℓ_out (some e.q.half.toShrFrac)) := by
  induction params generalizing A_ext A_out paramVals arg_llbcs arg_hvs shrArgs with
  | nil =>
    cases hext; cases hout
    simp only [List.length_nil, List.length_eq_zero_iff] at hlen_l hlen_h
    subst hlen_l hlen_h
    dsimp only [List.zip_nil_left, List.flatMap_nil] at hsm; cases hsm
    refine ⟨[], [], [], ?_, fun L S ρ _ _ _ => ?_⟩
    · exact {
        len_shrs := rfl
        shrArgs_eq := rfl
        shr_plain := by nofun
        sym_plain := by nofun
        mut_noBor := by nofun
        mut_out := fun _ => rfl
        mut_ext := fun _ => rfl
        mut_llbc := fun _ => rfl
        out_mem := fun _ _ => by simp
        ext_mem := fun _ _ => by simp
        val_syms := by nofun
        sym_occurs := by nofun
        param_shr_mem := fun hk => nomatch hk
        muts_out_nodup := .nil
        shrs_out_nodup := .nil
        shrs_ext_nodup := .nil
        muts_ext_nodup := .nil
        out_mut_shr_disj := by nofun
        ext_mut_shr_disj := by nofun
        syms_nodup := .nil
        bind_syms := fun _ _ _ => ⟨by nofun, fun _ _ => rfl⟩ }
    · simp only [List.zip_nil_left, List.flatten_nil]
      iintro _
      isplitl [] <;> (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
  | cons p ps ih =>
    cases arg_llbcs with | nil => simp at hlen_l | cons l₀ ls =>
    cases arg_hvs with | nil => simp at hlen_h | cons hv₀ hvs =>
    cases hext with | @cons _ _ A₀_e A₁_e he₀ he₁ hdisj_e =>
    cases hout with | @cons _ _ v₀ vs A₀ A₁ ho₀ ho₁ hdisj_o =>
    cases htm with | cons htm₀ htm₁ =>
    simp only [List.zip_cons_cons, List.flatMap_cons] at hsm
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, hb₀, halloc₀⟩ :=
      InitParamBundle.exists_of_projOutput (GF := GF) he₀ ho₀ htm₀ hsm₀
    obtain ⟨m₁, psh₁, sy₁, hb₁, halloc₁⟩ :=
      ih he₁ ho₁ (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm₁ hsm₁
    refine ⟨m₀ ++ m₁, sh₀ :: psh₁, sy₀ ++ sy₁,
      InitParamsBundle.of_cons ho₀ hdisj_e hdisj_o hb₀ hb₁, fun L S ρ hL hLS hρ => ?_⟩
    rw [List.map_append]; iintro Hraw
    icases (rawShrTokBag_append _ _).mp $$ Hraw with ⟨Hr₀, Hr₁⟩
    icases halloc₀ L S ρ (fun m hm => hL m (List.mem_append_left _ hm))
      (fun e he => hLS e (by simp [List.flatten_cons, he]))
      (fun s hs => hρ s (List.mem_append_left _ hs)) $$ Hr₀ with ⟨Hv₀, Htok₀⟩
    icases halloc₁ L S ρ (fun m hm => hL m (List.mem_append_right _ hm))
      (fun e he => hLS e (by simp [List.flatten_cons, he]))
      (fun s hs => hρ s (List.mem_append_right _ hs)) $$ Hr₁ with ⟨Hvs, Htok₁⟩
    simp only [List.zip_cons_cons, List.flatten_cons]
    isplitl [Hv₀ Hvs]
    · dsimp only [BI.bigSepL]; iframe Hv₀ Hvs
    · iapply BI.BigSepL.bigSepL_append.mpr; iframe Htok₀ Htok₁

/-- Return shared-borrow leaf extracted from `ProjOutput` + `OwnValLoanFrac` at `FinalSym`. -/
structure RetShrLeaf where
  ρ : RegionVar
  ℓ_ret : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : HLLC.Val
  σ : SymId
  τ : Ty

def retShrFold (shrs : List RetShrLeaf) : FracMap :=
  shrs.foldr (fun e acc => FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) acc) FracMap.empty

theorem retShrFold_append (xs ys : List RetShrLeaf) :
    retShrFold (xs ++ ys) = FracMap.add (retShrFold xs) (retShrFold ys) := by
  induction xs with
  | nil => simp [retShrFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (retShrFold (xs ++ ys)) = FracMap.add (FracMap.add _ (retShrFold xs)) _
    rw [ih, FracMap.add_assoc]

structure RetProjBundle (L : Loan → LLBC.Loan) (S : ShrCtx) (τ : Ty)
    (A_out_ret : RegionVar → List Val) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val)
    (f_bor f_loan : FracMap)
    (muts : List (RegionVar × Loan × Ty)) (shrs : List RetShrLeaf) : Prop where
  f_loan_empty : f_loan = FracMap.empty
  f_bor_eq : f_bor = retShrFold shrs
  ty_match : TyMatchesLLBC τ v_ret_llbc hv_ret
  shr_match : ShrTokMatch (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))
    (llbcShrLeaves τ v_ret_llbc hv_ret)
  shr_LS : ∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)
  mut_out : ∀ r, (A_out_ret r).flatMap activeLoanMutTys =
    (muts.filter (fun m => m.1 == r)).map Prod.snd
  mut_llbc : ∀ r, llbcLoansAt r τ v_ret_llbc =
    (muts.filter (fun m => m.1 == r)).map fun m => (L m.2.1, m.2.2)
  out_mem : ∀ r w, w ∈ A_out_ret r ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret (.sym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.1 = r ∧ w = .loanMut m.2.1 m.2.2)
  shrs_nodup : (shrs.map RetShrLeaf.ℓ_ret).Nodup

theorem retProjOutput_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω₀ : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {τ : Ty} {v_out : Val} {A_out_ret : RegionVar → List Val}
    (hret : ProjOutput Ω₀ τ v_out A_out_ret)
    (hshr_val : ∀ r ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_out_ret r →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ (.sym σ τ') u_pl hv_s) :
    ∀ {f_bor f_loan : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val},
      OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v_out v_ret_llbc hv_ret ⊢
        ∃ (muts : List (RegionVar × Loan × Ty)) (shrs : List RetShrLeaf),
          ⌜RetProjBundle L S τ A_out_ret v_ret_llbc hv_ret f_bor f_loan muts shrs⌝ ∗
          rawShrTokBag (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  induction hret with
  | @symbolic τ σ hnb _ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %hp, %_, %hfb, %hfl⟩
    iexists [], []
    isplitl []
    · ipureintro
      refine ⟨hfl, hfb, .plain hnb hp, ?_, (by nofun), fun _ => rfl,
        fun r => llbcLoansAt_eq_nil_of_hasBorrows_false r hnb v_ret_llbc,
        fun _ _ => by simp, .nil⟩
      rw [llbcShrLeaves_eq_nil_of_hasBorrows_false' hnb]; exact .nil
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  | @«mut» ρ₀ τ σ ℓ_ret hnb _ _ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %hveq, %_, %hp, %_, %hfb, %hfl⟩
    subst hveq
    iexists [(ρ₀, ℓ_ret, τ)], []
    isplitl []
    · ipureintro
      refine ⟨hfl, hfb, .mut hnb hp, .nil, (by nofun), fun r => ?_, fun r => ?_, fun r w => ?_, .nil⟩
      · by_cases hr : r == ρ₀
        · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
          simp [hr, hr', activeLoanMutTys]
        · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, hr']
      · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, h_ne]
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  | @shared ρ₀ τ σ ℓ_ret hnb _ _ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfb, %hfl⟩, Hshr, #Haddr⟩
    subst hveq hheq
    obtain ⟨u', hv', hS', _, hp, hsz⟩ := hshr_val ρ₀ ℓ_ret σ τ (by simp)
    rw [hS] at hS'; cases hS'
    iexists [], [⟨ρ₀, ℓ_ret, L ℓ_ret, q, u_pl, hv_ret, σ, τ⟩]
    isplitl []
    · ipureintro
      refine ⟨hfl, ?_, .shr hnb, .cons ⟨rfl, rfl, hp, hsz⟩ .nil, ?_, fun r => ?_, fun _ => rfl, fun r w => ?_, by simp⟩
      · simp [retShrFold, hfb, FracMap.add_empty]
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, hS⟩
      · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys]
      · by_cases hr : r == ρ₀
        · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
        · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm)
          simp [hr, h_ne]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro f_bor f_loan v_ret_llbc hv_ret
    dsimp only [OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfb, %hfl⟩, Hv₀, Hv₁⟩
    subst hveq hheq
    icases ih₀ (fun r ℓ σ τ' hm => hshr_val r ℓ σ τ' (List.mem_append_left _ hm)) $$ Hv₀ with
      ⟨%m₀, %sh₀, %hb₀, Hraw₀⟩
    icases ih₁ (fun r ℓ σ τ' hm => hshr_val r ℓ σ τ' (List.mem_append_right _ hm)) $$ Hv₁ with
      ⟨%m₁, %sh₁, %hb₁, Hraw₁⟩
    iexists m₀ ++ m₁, sh₀ ++ sh₁
    isplitl []
    · ipureintro
      refine ⟨by rw [hfl, hb₀.f_loan_empty, hb₁.f_loan_empty, FracMap.empty_add],
        by rw [hfb, hb₀.f_bor_eq, hb₁.f_bor_eq, retShrFold_append],
        .pair hb₀.ty_match hb₁.ty_match,
        by simp only [List.map_append, llbcShrLeaves]; exact hb₀.shr_match.append hb₁.shr_match,
        fun e he => (List.mem_append.mp he).elim (hb₀.shr_LS e) (hb₁.shr_LS e),
        fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
        fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
        ?_, ?_⟩
      · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
        constructor
        · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
          · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
          · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
        · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
          · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
          · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
      · rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_nodup, hb₁.shrs_nodup, fun _ ha _ hb heq => ?_⟩
        obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
        have hlo₀ : AbsMap.containsLoan A₀ a.ℓ_ret :=
          ⟨a.ρ, _, (hb₀.out_mem a.ρ _).mpr (.inl ⟨a, ha_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩
        have hlo₁ : AbsMap.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, _, (hb₁.out_mem b.ρ _).mpr (.inl ⟨b, hb_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩
        exact (hdisj.2 a.ℓ_ret (.inr hlo₀)).2 (heq ▸ hlo₁)
    · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr; iframe Hraw₀ Hraw₁

/-! ## Section 2: `InitSym` Well-Formedness & Callee Entry Ownership -/

private theorem partialWF_set_bot {Ω : State} (hwf : PartialStateWF Ω)
    (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean) (id : Ident) (τ : Ty) :
    PartialStateWF (Ω.set id (.bot τ)) ∧
    (Ω.set id (.bot τ)).UniqueLoanShr ∧
    (Ω.set id (.bot τ)).LoanShrClean := by
  have hnl : ∀ ℓ, ¬ (∃ id' v, (Ω.set id (.bot τ)) id' = some v ∧ v.containsLoan ℓ = Bool.true ∧ ¬ Ω id' = some v) := by
    rintro ℓ ⟨id', v, hg, hc, hne_g⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; cases hg; simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ he] at hg; exact hne_g hg
  have hsub_ls : ∀ ℓ, (Ω.set id (.bot τ)).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id', v, hg, hc⟩ | hA)
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanShr] at hc
      · rw [State.set_ne _ _ he] at hg; exact .inl ⟨id', v, hg, hc⟩
    · exact .inr hA
  refine ⟨⟨hwf.allUniqueAbs, ?_, ?_, ?_, ?_, hwf.noStackedLoanShr.set id rfl, ?_, ?_⟩,
    fun ℓ => (hu ℓ).of_set_zero_general id rfl,
    ⟨fun id' v hg => ?_, hclean.2⟩⟩
  · intro ℓ hshr
    obtain ⟨hlm, hbm⟩ := hwf.noMixedLoans ℓ (hsub_ls ℓ hshr)
    refine ⟨?_, ?_⟩
    · rintro (⟨id', v, hg, hc⟩ | hA)
      · by_cases he : id' = id
        · subst he; rw [State.set_self] at hg; cases hg; simp [Val.containsLoanMut] at hc
        · rw [State.set_ne _ _ he] at hg; exact hlm (.inl ⟨id', v, hg, hc⟩)
      · exact hlm (.inr hA)
    · rintro (⟨id', v, hg, hc⟩ | hA)
      · by_cases he : id' = id
        · subst he; rw [State.set_self] at hg; cases hg; simp [Val.containsBorrowMut] at hc
        · rw [State.set_ne _ _ he] at hg; exact hbm (.inl ⟨id', v, hg, hc⟩)
      · exact hbm (.inr hA)
  · intro σ; rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (hwf.uniqueSym σ)).of_set_zero_general id rfl
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hwf.uniqueLoanMut ℓ)).of_set_zero_general id rfl
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hwf.uniqueBorrowMut ℓ)).of_set_zero_general id rfl
  · intro id' v hg
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; cases hg; rfl
    · rw [State.set_ne _ _ he] at hg; exact hwf.envIsEnvVal id' v hg
  · intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hwf.sharedLoansTyped ℓ
    refine ⟨τ_ref, ⟨fun id' v hg => ?_, hzl.2⟩, ⟨fun id' v hg => ?_, hzb.2⟩⟩
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg; cases hg; rfl
      · rw [State.set_ne _ _ he] at hg; exact hzl.1 id' v hg
    · by_cases he : id' = id
      · subst he; rw [State.set_self] at hg; cases hg; rfl
      · rw [State.set_ne _ _ he] at hg; exact hzb.1 id' v hg
  · by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; cases hg; rfl
    · rw [State.set_ne _ _ he] at hg; exact hclean.1 id' v hg

private theorem partialWF_bindBotVars {Ω : State} (hwf : PartialStateWF Ω)
    (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean) (ls : List (Var × Ty)) :
    PartialStateWF (Ω.bindBotVars ls) ∧
    (Ω.bindBotVars ls).UniqueLoanShr ∧
    (Ω.bindBotVars ls).LoanShrClean := by
  induction ls generalizing Ω with
  | nil => exact ⟨hwf, hu, hclean⟩
  | cons p rest ih =>
    obtain ⟨h1, h2, h3⟩ := partialWF_set_bot hwf hu hclean (.var p.1) p.2
    exact ih h1 h2 h3

private theorem sum_regions_nodup_ite {regions : List RegionVar} (hnd : regions.Nodup)
    (ρ₀ : RegionVar) (c : Nat) (hc : c ≤ 1) :
    (regions.map (fun r => if r == ρ₀ then c else 0)).sum ≤ 1 := by
  induction regions with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hnot, hnd_rs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hr : r == ρ₀
    · have heq := beq_iff_eq.mp hr; subst heq
      have hz : (rs.map (fun r' => if r' == r then c else 0)).sum = 0 :=
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
          have hne : (r' == r) = Bool.false := beq_false_of_ne fun h => hnot (h ▸ hr')
          simp [hne]
      simp only [hr, ↓reduceIte, hz, Nat.add_zero]; exact hc
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih hnd_rs

private theorem list_sum_pos_exists {α : Type} {xs : List α} {f : α → Nat}
    (hp : 1 ≤ (xs.map f).sum) : ∃ x ∈ xs, 1 ≤ f x := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hp
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, .tail _ hy, hfy⟩

private theorem val_counts_zero_of_containsLoan_false {ℓ : Loan} {w : Val}
    (hw : w.containsLoan ℓ = Bool.false) :
    w.countLoanMut ℓ = 0 ∧ w.countLoanShr ℓ = 0 ∧ w.countBorrowMut ℓ = 0 ∧ w.countBorrowShrRes ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | ignored _ =>
    simp [Val.countLoanMut, Val.countLoanShr, Val.countBorrowMut, Val.countBorrowShrRes]
  | left u _ ih | right u _ ih =>
    simpa [Val.containsLoan, Val.countLoanMut, Val.countLoanShr, Val.countBorrowMut, Val.countBorrowShrRes] using ih hw
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m₀, s₀, bm₀, bs₀⟩ := ih₀ hw.1
    obtain ⟨m₁, s₁, bm₁, bs₁⟩ := ih₁ hw.2
    exact ⟨by simp [Val.countLoanMut, m₀, m₁], by simp [Val.countLoanShr, s₀, s₁],
      by simp [Val.countBorrowMut, bm₀, bm₁], by simp [Val.countBorrowShrRes, bs₀, bs₁]⟩
  | loanMut ℓ' _ =>
    simp only [Val.containsLoan] at hw
    exact ⟨by simp [Val.countLoanMut, hw], rfl, rfl, rfl⟩
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsLoan] at hw
    exact ⟨rfl, rfl, rfl, by simp [Val.countBorrowShrRes, hw]⟩
  | borrowMut ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m, s, bm, bs⟩ := ih hw.2
    exact ⟨m, s, by simp [Val.countBorrowMut, hw.1, bm], bs⟩
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hw
    obtain ⟨m, s, bm, bs⟩ := ih hw.2
    exact ⟨m, by simp [Val.countLoanShr, hw.1, s], bm, bs⟩

private theorem projOutput_wf_counts {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0 ∧
      (∀ r w, w ∈ A r → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, v.countLoanShr ℓ = 0 ∧ v.countLoanMut ℓ = 0 ∧
        (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r))).sum = 0)) ∧
    (∀ σ, v.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A r))).sum ≤ 1) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum ≤ 1 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum ≤ 1 ∧
      v.countBorrowMut ℓ ≤ 1 ∧
      (1 ≤ (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum →
        (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum = 0 ∧ v.countBorrowMut ℓ = 0) ∧
      ∃ τ_c, v.badBorrowShrResTy ℓ τ_c = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r))).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | @symbolic τ₀ σ₀ _ _ =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    refine ⟨⟨rfl, rfl, rfl, (by nofun), fun _ => ⟨rfl, rfl, hz0 _⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hz0]; by_cases h : σ == σ₀ <;> simp [Val.countSym, h]
    · refine ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [Val.countBorrowMut],
        fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _⟩
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.loanMut ℓ₀ τ₀) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.loanMut ℓ₀ τ₀] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun ℓ => ⟨rfl, rfl, hz_ite _ rfl⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hz_ite _ rfl]; by_cases hs : σ == σ₀ <;> simp [Val.countSym, hs]
    · have hls0 := hz_ite (Val.countLoanShr ℓ) rfl
      refine ⟨?_, by rw [hls0]; omega, by by_cases hl : ℓ == ℓ₀ <;> simp [Val.countBorrowMut, hl],
        fun hp => by rw [hls0] at hp; omega, .unit, rfl, hz_ite _ rfl⟩
      have hle : ∀ r, listSumCnt (Val.countLoanMut ℓ) (if r == ρ₀ then [.loanMut ℓ₀ τ₀] else []) =
          if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
        intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countLoanMut]
      simp only [hle]
      exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.loanShr ℓ₀ (.sym σ₀ τ₀)) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨⟨rfl, rfl, rfl, fun r w hw => by
        by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean, Val.badInShared, Val.outerLoanShr?],
      fun ℓ => ⟨rfl, rfl, hz_ite _ rfl⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · have hle : ∀ r, listSumCnt (Val.countSym σ) (if r == ρ₀ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []) =
          if r == ρ₀ then (if σ == σ₀ then 1 else 0) else 0 := by
        intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countSym]
      simp only [Val.countSym, Nat.zero_add, hle]
      exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hs : σ == σ₀ <;> simp [hs])
    · have hlm0 := hz_ite (Val.countLoanMut ℓ) rfl
      have hls_le : (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ)
          (if r == ρ₀ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []))).sum ≤ 1 := by
        have hle : ∀ r, listSumCnt (Val.countLoanShr ℓ) (if r == ρ₀ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []) =
            if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
          intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countLoanShr]
        simp only [hle]
        exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
      refine ⟨by rw [hlm0]; omega, hls_le, by simp [Val.countBorrowMut], fun _ => ⟨hlm0, rfl⟩, τ₀, ?_, ?_⟩
      · by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl]
      · refine hz_ite _ ?_
        by_cases hl : ℓ == ℓ₀ <;> simp [Val.badLoanShrTy, Val.ty, hl, EqUpToRegions.refl]
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀⟩, hsym₀, hl₀⟩ := ih₀
    obtain ⟨⟨hns₁, hev₁, hcl₁, hAw₁, hz₁⟩, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f (A₀ r ++ A₁ r))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r))).sum +
        (regions.map (fun r => listSumCnt f (A₁ r))).sum := by
      intro f
      simp only [fun r => listSumCnt_append f (A₀ r) (A₁ r), list_sum_add]
    have hsym_disj : ∀ σ,
        v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r))).sum = 0 ∨
        v₁.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r))).sum = 0 := by
      intro σ
      by_cases hp : 1 ≤ v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r))).sum
      · right
        have hocc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
          by_cases hv : 1 ≤ v₀.countSym σ
          · exact .inl (Val.containsSym_iff_countSym_pos.mpr hv)
          · obtain ⟨r, _, hr_pos⟩ :=
              list_sum_pos_exists (xs := regions) (f := fun r => listSumCnt (Val.countSym σ) (A₀ r)) (by omega)
            obtain ⟨w, hw, hw_pos⟩ := list_sum_pos_exists (xs := A₀ r) (f := Val.countSym σ) hr_pos
            exact .inr ⟨r, w, hw, Val.containsSym_iff_countSym_pos.mpr hw_pos⟩
        obtain ⟨hvn₁, han₁⟩ := hdisj.1 σ hocc
        have hv1z : v₁.countSym σ = 0 := Classical.byContradiction fun hne => by
          have hpos : 1 ≤ v₁.countSym σ := Nat.pos_of_ne_zero hne
          rw [Val.containsSym_iff_countSym_pos.mpr hpos] at hvn₁; cases hvn₁
        have ha1z : (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r))).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact Classical.byContradiction fun hne =>
                han₁ ⟨r, w, hw, Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)⟩
        omega
      · left; omega
    have hloan_disj : ∀ ℓ,
        (v₀.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₀ ℓ) ∨
        (v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ) := by
      intro ℓ
      by_cases hc : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
      · exact .inr (hdisj.2 ℓ hc)
      · exact .inl ⟨Bool.eq_false_iff.mpr (fun h => hc (.inl h)), fun h => hc (.inr h)⟩
    refine ⟨⟨by simp [Val.noStackedLoanShr, hns₀, hns₁], by simp [Val.isEnvVal, hev₀, hev₁],
      by simp [Val.badLoanShrClean, hcl₀, hcl₁],
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by simp [Val.countLoanShr, (hz₀ ℓ).1, (hz₁ ℓ).1],
        by simp [Val.countLoanMut, (hz₀ ℓ).2.1, (hz₁ ℓ).2.1],
        by rw [hsum_A, (hz₀ ℓ).2.2, (hz₁ ℓ).2.2]⟩⟩,
      fun σ => ?_, fun ℓ => ?_⟩
    · rw [show (Val.pair v₀ v₁).countSym σ = v₀.countSym σ + v₁.countSym σ from rfl, hsum_A]
      have h0 := hsym₀ σ; have h1 := hsym₁ σ
      rcases hsym_disj σ with hz | hz <;> omega
    · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbl₀⟩ := hl₀ ℓ
      obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbl₁⟩ := hl₁ ℓ
      have hz_abs : ∀ {A : RegionVar → List Val}, ¬ AbsMap.containsLoan A ℓ →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
          (regions.map (fun r => listSumCnt f (A r))).sum = 0 := fun hnot f hf =>
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun m hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, w, hw, hc⟩)
      have hz_lm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanMut ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).1
      have hz_ls : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanShr ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
        fun w hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
      have hz_bl : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badLoanShrTy ℓ τ_r = 0 := fun τ_r w hw => by
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w; have := hz_ls w hw; omega
      have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
        have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
        have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      rcases hloan_disj ℓ with ⟨hv₀_nl, hA₀_nl⟩ | ⟨hv₁_nl, hA₁_nl⟩
      · have a0 := hz_abs hA₀_nl _ hz_lm; have b0 := hz_abs hA₀_nl _ hz_ls; have c0 := hz_bm v₀ hv₀_nl
        refine ⟨by rw [hsum_A, a0]; omega, by rw [hsum_A, b0]; omega,
          by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; omega,
          fun hp => ?_, τ₁_c,
          by change v₀.badBorrowShrResTy ℓ τ₁_c + v₁.badBorrowShrResTy ℓ τ₁_c = 0; rw [hz_bb _ v₀ hv₀_nl, hbb₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bl τ₁_c), hbl₁]⟩
        rw [hsum_A, b0, Nat.zero_add] at hp
        obtain ⟨hm1, hb1⟩ := hmix₁ hp
        exact ⟨by rw [hsum_A, a0, hm1], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; omega⟩
      · have a1 := hz_abs hA₁_nl _ hz_lm; have b1 := hz_abs hA₁_nl _ hz_ls; have c1 := hz_bm v₁ hv₁_nl
        refine ⟨by rw [hsum_A, a1]; omega, by rw [hsum_A, b1]; omega,
          by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ ≤ 1; omega,
          fun hp => ?_, τ₀_c,
          by change v₀.badBorrowShrResTy ℓ τ₀_c + v₁.badBorrowShrResTy ℓ τ₀_c = 0; rw [hbb₀, hz_bb _ v₁ hv₁_nl],
          by rw [hsum_A, hbl₀, hz_abs hA₁_nl _ (hz_bl τ₀_c)]⟩
        rw [hsum_A, b1, Nat.add_zero] at hp
        obtain ⟨hm0, hb0⟩ := hmix₀ hp
        exact ⟨by rw [hsum_A, hm0, a1], by change v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ = 0; omega⟩

private theorem projOutputList_wf_counts {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (h : ProjOutputList Ω τs vs A)
    {regions : List RegionVar} (hnd : regions.Nodup) :
    ((∀ v ∈ vs, v.noStackedLoanShr = Bool.true ∧ v.isEnvVal = Bool.true ∧ v.badLoanShrClean = 0) ∧
      (∀ r w, w ∈ A r → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
      (∀ ℓ, listSumCnt (Val.countLoanShr ℓ) vs = 0 ∧ listSumCnt (Val.countLoanMut ℓ) vs = 0 ∧
        (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r))).sum = 0)) ∧
    (∀ σ, listSumCnt (Val.countSym σ) vs + (regions.map (fun r => listSumCnt (Val.countSym σ) (A r))).sum ≤ 1) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum ≤ 1 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum ≤ 1 ∧
      listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 ∧
      (1 ≤ (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum →
        (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum = 0 ∧
        listSumCnt (Val.countBorrowMut ℓ) vs = 0) ∧
      ∃ τ_c, listSumCnt (Val.badBorrowShrResTy ℓ τ_c) vs = 0 ∧
        (regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A r))).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    refine ⟨⟨by nofun, by nofun, fun _ => ⟨rfl, rfl, hz0 _⟩⟩, fun _ => by rw [hz0]; simp [listSumCnt], fun _ => ?_⟩
    exact ⟨by rw [hz0]; omega, by rw [hz0]; omega, by simp [listSumCnt],
      fun hp => by rw [hz0] at hp; omega, .unit, rfl, hz0 _⟩
  | @cons τ₀ τs₀ v₀ vs₁ A₀ A₁ h₀ h₁ hdisj ih₁ =>
    obtain ⟨⟨hns₀, hev₀, hcl₀, hAw₀, hz₀⟩, hsym₀, hl₀⟩ := projOutput_wf_counts h₀ hnd
    obtain ⟨⟨hv₁_all, hAw₁, hz₁⟩, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f (A₀ r ++ A₁ r))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r))).sum +
        (regions.map (fun r => listSumCnt f (A₁ r))).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r) (A₁ r), list_sum_add]
    have hsum_v : ∀ f : Val → Nat, listSumCnt f (v₀ :: vs₁) = f v₀ + listSumCnt f vs₁ :=
      fun f => by simp [listSumCnt]
    refine ⟨⟨fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨hns₀, hev₀, hcl₀⟩) (hv₁_all v),
      fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun ℓ => ⟨by rw [hsum_v, (hz₀ ℓ).1, (hz₁ ℓ).1], by rw [hsum_v, (hz₀ ℓ).2.1, (hz₁ ℓ).2.1],
        by rw [hsum_A, (hz₀ ℓ).2.2, (hz₁ ℓ).2.2]⟩⟩, fun σ => ?_, fun ℓ => ?_⟩
    · rw [hsum_v, hsum_A]
      have h0 := hsym₀ σ; have h1 := hsym₁ σ
      by_cases hp : 1 ≤ v₀.countSym σ + (regions.map (fun r => listSumCnt (Val.countSym σ) (A₀ r))).sum
      · have hocc : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
          by_cases hv : 1 ≤ v₀.countSym σ
          · exact .inl (Val.containsSym_iff_countSym_pos.mpr hv)
          · obtain ⟨r, _, hr_p⟩ := list_sum_pos_exists (xs := regions) (f := fun r => listSumCnt (Val.countSym σ) (A₀ r)) (by omega)
            obtain ⟨w, hw, hw_p⟩ := list_sum_pos_exists (xs := A₀ r) (f := Val.countSym σ) hr_p
            exact .inr ⟨r, w, hw, Val.containsSym_iff_countSym_pos.mpr hw_p⟩
        obtain ⟨hvn₁, han₁⟩ := hdisj.1 σ hocc
        have hv1z : listSumCnt (Val.countSym σ) vs₁ = 0 := list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact Classical.byContradiction fun hne => by
            have hall := List.any_eq_false.mp hvn₁ w hw
            simp [Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)] at hall
        have ha1z : (regions.map (fun r => listSumCnt (Val.countSym σ) (A₁ r))).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
              exact Classical.byContradiction fun hne =>
                han₁ ⟨r, w, hw, Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)⟩
        omega
      · omega
    · obtain ⟨hlm₀, hls₀, hbm₀, hmix₀, τ₀_c, hbb₀, hbl₀⟩ := hl₀ ℓ
      obtain ⟨hlm₁, hls₁, hbm₁, hmix₁, τ₁_c, hbb₁, hbl₁⟩ := hl₁ ℓ
      have hz_abs : ∀ {A : RegionVar → List Val}, ¬ AbsMap.containsLoan A ℓ →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
          (regions.map (fun r => listSumCnt f (A r))).sum = 0 := fun hnot f hf =>
        list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
          exact list_sum_eq_zero_iff.mpr fun m hm => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
            exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, w, hw, hc⟩)
      have hz_vs : (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false →
          ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f vs₁ = 0 :=
        fun hnot f hf => list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
      have hz_lm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanMut ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).1
      have hz_ls : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countLoanShr ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1
      have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 := fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
      have hz_bl : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badLoanShrTy ℓ τ_r = 0 := fun τ_r w hw => by
        have := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w; have := hz_ls w hw; omega
      have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
        have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w; have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
      by_cases hc₀ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
      · obtain ⟨hvs₁_nl, hA₁_nl⟩ := hdisj.2 ℓ hc₀
        have a1 := hz_abs hA₁_nl _ hz_lm; have b1 := hz_abs hA₁_nl _ hz_ls; have c1 := hz_vs hvs₁_nl _ hz_bm
        refine ⟨by rw [hsum_A, a1]; omega, by rw [hsum_A, b1]; omega, by rw [hsum_v, c1]; omega,
          fun hp => ?_, τ₀_c, by rw [hsum_v, hbb₀, hz_vs hvs₁_nl _ (hz_bb τ₀_c)],
          by rw [hsum_A, hbl₀, hz_abs hA₁_nl _ (hz_bl τ₀_c)]⟩
        rw [hsum_A, b1, Nat.add_zero] at hp
        obtain ⟨hm0, hb0⟩ := hmix₀ hp
        exact ⟨by rw [hsum_A, hm0, a1], by rw [hsum_v, hb0, c1]⟩
      · have hv₀_nl : v₀.containsLoan ℓ = Bool.false := Bool.eq_false_iff.mpr fun h => hc₀ (.inl h)
        have hA₀_nl : ¬ AbsMap.containsLoan A₀ ℓ := fun h => hc₀ (.inr h)
        have a0 := hz_abs hA₀_nl _ hz_lm; have b0 := hz_abs hA₀_nl _ hz_ls; have c0 := hz_bm v₀ hv₀_nl
        refine ⟨by rw [hsum_A, a0]; omega, by rw [hsum_A, b0]; omega, by rw [hsum_v, c0]; omega,
          fun hp => ?_, τ₁_c, by rw [hsum_v, hz_bb τ₁_c v₀ hv₀_nl, hbb₁],
          by rw [hsum_A, hz_abs hA₀_nl _ (hz_bl τ₁_c), hbl₁]⟩
        rw [hsum_A, b0, Nat.zero_add] at hp
        obtain ⟨hm1, hb1⟩ := hmix₁ hp
        exact ⟨by rw [hsum_A, a0, hm1], by rw [hsum_v, c0, hb1]⟩

private theorem initExtern_wf_counts {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (h : InitExtern Ω τ A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (∀ r w, w ∈ A r → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map (fun r => listSumCnt (Val.countSym σ) (A r))).sum = 0) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r))).sum ≤ 1 ∧
      ∃ τ_e, (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r))).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | symbolic _ =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
  | @shared ρ₀ τ₀ ℓ₀ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.borrowShr ℓ₀ τ₀) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.borrowShr ℓ₀ τ₀] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => hz_ite _ rfl, fun ℓ => ⟨hz_ite _ rfl, hz_ite _ rfl, by rw [hz_ite _ rfl]; omega, τ₀, ?_⟩⟩
    exact hz_ite _ (by by_cases hl : ℓ == ℓ₀ <;> simp [Val.badBorrowShrResTy, hl, EqUpToRegions.refl])
  | @«mut» ρ₀ τ₀ ℓ₀ _ _ =>
    have hz_ite : ∀ (f : Val → Nat), f (.borrowMut ℓ₀ (.ignored τ₀)) = 0 →
        (regions.map (fun r => listSumCnt f (if r == ρ₀ then [.borrowMut ℓ₀ (.ignored τ₀)] else []))).sum = 0 :=
      fun f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, hf]
    refine ⟨fun r w hw => by by_cases hr : r == ρ₀ <;> simp_all [Val.noStackedLoanShr, Val.badLoanShrClean],
      fun _ => hz_ite _ rfl, fun ℓ => ⟨hz_ite _ rfl, hz_ite _ rfl, ?_, .unit, hz_ite _ rfl⟩⟩
    have hle : ∀ r, listSumCnt (Val.countBorrowMut ℓ) (if r == ρ₀ then [.borrowMut ℓ₀ (.ignored τ₀)] else []) =
        if r == ρ₀ then (if ℓ == ℓ₀ then 1 else 0) else 0 := by
      intro r; by_cases hr : r == ρ₀ <;> simp [hr, listSumCnt, Val.countBorrowMut]
    simp only [hle]
    exact sum_regions_nodup_ite hnd ρ₀ _ (by by_cases hl : ℓ == ℓ₀ <;> simp [hl])
  | @pair τ₀ τ₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hAw₀, hsym₀, hl₀⟩ := ih₀
    obtain ⟨hAw₁, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f (A₀ r ++ A₁ r))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r))).sum +
        (regions.map (fun r => listSumCnt f (A₁ r))).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r) (A₁ r), list_sum_add]
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun σ => by rw [hsum_A, hsym₀ σ, hsym₁ σ], fun ℓ => ?_⟩
    obtain ⟨hlm₀, hls₀, hbm₀, τ₀_e, hbb₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, τ₁_e, hbb₁⟩ := hl₁ ℓ
    have hz_abs : ∀ {A : RegionVar → List Val}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map (fun r => listSumCnt f (A r))).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, w, hw, hc⟩)
    have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
      fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
    have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
      have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
      have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
    by_cases hc₀ : AbsMap.containsLoan A₀ ℓ
    · have hA₁_nl := hdisj ℓ hc₀
      exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hA₁_nl _ hz_bm]; omega, τ₀_e, by rw [hsum_A, hbb₀, hz_abs hA₁_nl _ (hz_bb τ₀_e)]⟩
    · exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hc₀ _ hz_bm]; omega, τ₁_e, by rw [hsum_A, hz_abs hc₀ _ (hz_bb τ₁_e), hbb₁]⟩

private theorem initExternList_wf_counts {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (h : InitExternList Ω τs A) {regions : List RegionVar} (hnd : regions.Nodup) :
    (∀ r w, w ∈ A r → w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0) ∧
    (∀ σ, (regions.map (fun r => listSumCnt (Val.countSym σ) (A r))).sum = 0) ∧
    (∀ ℓ, (regions.map (fun r => listSumCnt (Val.countLoanMut ℓ) (A r))).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A r))).sum = 0 ∧
      (regions.map (fun r => listSumCnt (Val.countBorrowMut ℓ) (A r))).sum ≤ 1 ∧
      ∃ τ_e, (regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_e) (A r))).sum = 0) := by
  have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction h with
  | nil =>
    have hz0 : ∀ f : Val → Nat, (regions.map (fun _ => listSumCnt f ([] : List Val))).sum = 0 :=
      fun f => list_sum_eq_zero_iff.mpr fun n hn => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn; rfl
    exact ⟨by nofun, fun _ => hz0 _, fun _ => ⟨hz0 _, hz0 _, by rw [hz0]; omega, .unit, hz0 _⟩⟩
  | @cons τ₀ τs₀ A₀ A₁ h₀ _ hdisj ih₁ =>
    obtain ⟨hAw₀, hsym₀, hl₀⟩ := initExtern_wf_counts h₀ hnd
    obtain ⟨hAw₁, hsym₁, hl₁⟩ := ih₁
    have hsum_A : ∀ f : Val → Nat,
        (regions.map (fun r => listSumCnt f (A₀ r ++ A₁ r))).sum =
        (regions.map (fun r => listSumCnt f (A₀ r))).sum +
        (regions.map (fun r => listSumCnt f (A₁ r))).sum :=
      fun f => by simp only [fun r => listSumCnt_append f (A₀ r) (A₁ r), list_sum_add]
    refine ⟨fun r w hw => (List.mem_append.mp hw).elim (hAw₀ r w) (hAw₁ r w),
      fun σ => by rw [hsum_A, hsym₀ σ, hsym₁ σ], fun ℓ => ?_⟩
    obtain ⟨hlm₀, hls₀, hbm₀, τ₀_e, hbb₀⟩ := hl₀ ℓ
    obtain ⟨hlm₁, hls₁, hbm₁, τ₁_e, hbb₁⟩ := hl₁ ℓ
    have hz_abs : ∀ {A : RegionVar → List Val}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (regions.map (fun r => listSumCnt f (A r))).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, w, hw, hc⟩)
    have hz_bm : ∀ w : Val, w.containsLoan ℓ = Bool.false → w.countBorrowMut ℓ = 0 :=
      fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1
    have hz_bb : ∀ τ_r (w : Val), w.containsLoan ℓ = Bool.false → w.badBorrowShrResTy ℓ τ_r = 0 := fun τ_r w hw => by
      have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
      have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega
    by_cases hc₀ : AbsMap.containsLoan A₀ ℓ
    · have hA₁_nl := hdisj ℓ hc₀
      exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hA₁_nl _ hz_bm]; omega, τ₀_e, by rw [hsum_A, hbb₀, hz_abs hA₁_nl _ (hz_bb τ₀_e)]⟩
    · exact ⟨by rw [hsum_A, hlm₀, hlm₁], by rw [hsum_A, hls₀, hls₁],
        by rw [hsum_A, hz_abs hc₀ _ hz_bm]; omega, τ₁_e, by rw [hsum_A, hz_abs hc₀ _ (hz_bb τ₁_e), hbb₁]⟩

private theorem zip_nodup_cnt_le {cnt : Val → Nat} {xs : List Var} {vs : List Val}
    (hnd : xs.Nodup) {x₁ x₂ : Var} {v₁ v₂ : Val}
    (hm₁ : (x₁, v₁) ∈ xs.zip vs) (hm₂ : (x₂, v₂) ∈ xs.zip vs) :
    cnt v₁ ≤ listSumCnt cnt vs ∧ (x₁ ≠ x₂ → cnt v₁ + cnt v₂ ≤ listSumCnt cnt vs) := by
  have mem_le : ∀ {ys : List Val} {v : Val}, v ∈ ys → cnt v ≤ listSumCnt cnt ys := by
    intro ys v hv; induction ys with
    | nil => cases hv
    | cons y ys ih =>
      change cnt v ≤ cnt y + listSumCnt cnt ys
      rcases List.mem_cons.mp hv with rfl | htl
      · omega
      · have := ih htl; omega
  refine ⟨mem_le (List.of_mem_zip hm₁).2, fun hne => ?_⟩
  induction xs generalizing vs with
  | nil => simp at hm₁
  | cons x xs ih =>
    cases vs with
    | nil => simp at hm₁
    | cons v vs =>
      obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm₁ hm₂
      change cnt v₁ + cnt v₂ ≤ cnt v + listSumCnt cnt vs
      rcases hm₁ with ⟨rfl, rfl⟩ | hm₁'
      · rcases hm₂ with ⟨rfl, _⟩ | hm₂'
        · exact absurd rfl hne
        · have := mem_le (List.of_mem_zip hm₂').2; omega
      · rcases hm₂ with ⟨rfl, rfl⟩ | hm₂'
        · have := mem_le (List.of_mem_zip hm₁').2; omega
        · have := ih hnd_xs hm₁' hm₂'; omega

private theorem InitSym.env_lookup_cases {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) {id : Ident} {v : Val}
    (hg : Ω₀ id = some v) :
    (∃ τ, v = .bot τ) ∨ ∃ x, id = .var x ∧ (x, v) ∈ (fd.params.map Prod.fst).zip paramVals := by
  cases id with
  | unnamed u => rw [InitSym.lookup?_unnamed_none hinit u] at hg; cases hg
  | var x =>
    by_cases hret : x = fd.retVar
    · subst hret; rw [InitSym.lookup?_retVar hinit] at hg; cases hg; exact .inl ⟨_, rfl⟩
    · by_cases hloc : x ∈ fd.locals.map Prod.fst
      · obtain ⟨⟨x', τ⟩, hm, rfl⟩ := List.mem_map.mp hloc
        rw [InitSym.bindBotVars_lookup? hinit hm] at hg; cases hg; exact .inl ⟨τ, rfl⟩
      · by_cases hpar : x ∈ fd.params.map Prod.fst
        · have hlen : (fd.params.map Prod.fst).length = paramVals.length := by
            rw [List.length_map, InitSym.params_length hinit]
          obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hpar
          have hidx_p : idx < fd.params.length := by simpa using hidx
          have hidx_v : idx < paramVals.length := hlen ▸ hidx
          have hzm : (x, paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
            have hmem := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx)
              (by simp [List.length_zip]; omega)
            simpa [List.getElem_zip, hx_eq] using hmem
          rw [InitSym.bindVars_lookup? hinit hzm] at hg; cases hg
          exact .inr ⟨x, rfl, hzm⟩
        · rw [InitSym.lookup?_other hinit hret hpar hloc] at hg; cases hg

private theorem zip_map_snd_eq {α β γ : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) (g : β → γ) :
    (xs.zip ys).map (fun p => g p.2) = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (g y :: ·) (ih (Nat.succ.inj hlen))

private theorem InitSym.amo_and_zero_helpers {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals + absSumCnt cnt Ω₀.abs ≤ 1 → AtMostOneOf cnt Ω₀) ∧
    (∀ cnt : Val → Nat, (∀ τ, cnt (.bot τ) = 0) →
      listSumCnt cnt paramVals = 0 → absSumCnt cnt Ω₀.abs = 0 → IsZeroOf cnt Ω₀) := by
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    have hnd := InitSym.nodup_vars hinit
    simp only [List.nodup_cons, List.nodup_append] at hnd; exact hnd.2.1
  refine ⟨fun cnt hbot hsum => ⟨?_, ?_, by omega, ?_⟩, fun cnt hbot hvp habs => ⟨?_, habs⟩⟩
  · intro id v hg
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot]; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rcases InitSym.env_lookup_cases hinit h₁ with ⟨τ, rfl⟩ | ⟨x₁, rfl, hm₁⟩
    · rw [hbot] at hp₁; omega
    · rcases InitSym.env_lookup_cases hinit h₂ with ⟨τ, rfl⟩ | ⟨x₂, rfl, hm₂⟩
      · exact hbot τ
      · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm₁ hm₂).2 (fun h => hne (congrArg Ident.var h))
        omega
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · rw [hbot] at hp; omega
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega
  · intro id v hg
    rcases InitSym.env_lookup_cases hinit hg with ⟨τ, rfl⟩ | ⟨x, _, hm⟩
    · exact hbot τ
    · have := (zip_nodup_cnt_le (cnt := cnt) hnd_p hm hm).1; omega

theorem InitSym.partialWF_and_loanShr {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    PartialStateWF Ω₀ ∧ Ω₀.UniqueLoanShr ∧ Ω₀.LoanShrClean := by
  obtain ⟨amo, zero⟩ := InitSym.amo_and_zero_helpers hinit
  cases hinit with
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions =>
    rename_i A_out_params A_in
    have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
      .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions
    obtain ⟨⟨hv_all, hAp_w, hz_p⟩, hsym_p, hl_p⟩ := projOutputList_wf_counts hparams hnodupRegions
    obtain ⟨hAe_w, hsym_e, hl_e⟩ := initExternList_wf_counts hext hnodupRegions
    have list_sum_add : ∀ {α : Type} (xs : List α) (f g : α → Nat),
        (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
      intro α xs f g; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have habs_cnt : ∀ cnt : Val → Nat,
        absSumCnt cnt (fd.initSymState paramVals A_in).abs =
        (fd.regions.map (fun r => listSumCnt cnt (A_ext r))).sum +
        (fd.regions.map (fun r => listSumCnt cnt (A_out_params r))).sum := by
      intro cnt
      rw [FunDecl.initSymState_abs, hA_in]
      unfold absSumCnt
      rw [List.map_map]
      have hfn : ((fun A : RegionAbs => listSumCnt cnt A.vals) ∘
          fun (id, ρ) => ({ absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ } : RegionAbs)) =
          (fun p : AbsId × RegionVar => listSumCnt cnt (A_ext p.2) + listSumCnt cnt (A_out_params p.2)) :=
        funext fun (_, r) => listSumCnt_append cnt (A_ext r) (A_out_params r)
      rw [hfn, zip_map_snd_eq hlenAbs (fun r => listSumCnt cnt (A_ext r) + listSumCnt cnt (A_out_params r)),
        list_sum_add]
    have hz_abs : ∀ {A : RegionVar → List Val} {ℓ : Loan}, ¬ AbsMap.containsLoan A ℓ →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) →
        (fd.regions.map (fun r => listSumCnt f (A r))).sum = 0 := fun hnot f hf =>
      list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
        exact list_sum_eq_zero_iff.mpr fun m hm => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          exact hf w (Bool.eq_false_iff.mpr fun hc => hnot ⟨r, w, hw, hc⟩)
    have hz_vs : ∀ {ℓ : Loan}, (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false →
        ∀ (f : Val → Nat), (∀ w, w.containsLoan ℓ = Bool.false → f w = 0) → listSumCnt f paramVals = 0 :=
      fun hnot f hf => list_sum_eq_zero_iff.mpr fun n hn => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        exact hf w (Bool.eq_false_iff.mpr fun hc => by have h := List.any_eq_false.mp hnot w hw; simp [hc] at h)
    have hall : (fd.initSymState paramVals A_in).AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [FunDecl.initSymState_abs, hA_in, List.map_map]
      have hfst : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length →
          (xs.zip ys).map (RegionAbs.absId ∘ fun (id, ρ) =>
            ({ absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ } : RegionAbs)) = xs := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => simp
        | cons x xs ih =>
          cases ys with
          | nil => simp at hl
          | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x :: ·) (ih (Nat.succ.inj hl))
      rw [hfst hlenAbs]; exact hnodupAbs
    refine ⟨⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · -- NoMixedLoans
      intro ℓ hshr
      have ls_pos_of_true : ∀ u : Val, u.containsLoanShr ℓ = Bool.true → 1 ≤ u.countLoanShr ℓ := by
        intro u hu; induction u with
        | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          simp [Val.containsLoanShr] at hu
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
          simpa [Val.containsLoanShr, Val.countLoanShr] using ih hu
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
          rcases hu with h | h
          · have := ih₀ h; omega
          · have := ih₁ h; omega
        | loanShr ℓ' u ih =>
          simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true] at hu ⊢
          rcases hu with h | h
          · simp [h]
          · have := ih h; omega
      have hpos : 1 ≤ (fd.regions.map (fun r => listSumCnt (Val.countLoanShr ℓ) (A_out_params r))).sum := by
        have h1 : 1 ≤ listSumCnt (Val.countLoanShr ℓ) paramVals +
            absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
          rcases hshr with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
          · rcases InitSym.env_lookup_cases h_init hg with ⟨τ, rfl⟩ | ⟨_, _, hm⟩
            · simp [Val.containsLoanShr] at hc
            · have hle : v.countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) paramVals :=
                (zip_nodup_cnt_le (by have h := InitSym.nodup_vars h_init; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.1) hm hm).1
              have hvp := ls_pos_of_true v hc
              omega
          · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            have hwp := ls_pos_of_true w hwc
            have mem_sum_le : ∀ (f : Val → Nat) {ys : List Val} {z : Val}, z ∈ ys → f z ≤ listSumCnt f ys := by
              intro f ys z hm; induction ys with
              | nil => cases hm
              | cons y ys ih =>
                change f z ≤ f y + listSumCnt f ys
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            have abs_sum_le : ∀ (f : Val → Nat) {As : List RegionAbs} {B : RegionAbs}, B ∈ As →
                listSumCnt f B.vals ≤ absSumCnt f As := by
              intro f As B hm; induction As with
              | nil => cases hm
              | cons C As ih =>
                change listSumCnt f B.vals ≤ listSumCnt f C.vals + absSumCnt f As
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            have hAp : 1 ≤ listSumCnt (Val.countLoanShr ℓ) A.vals := by
              have := mem_sum_le (Val.countLoanShr ℓ) hw; omega
            have habsp : 1 ≤ absSumCnt (Val.countLoanShr ℓ) (fd.initSymState paramVals A_in).abs := by
              have := abs_sum_le (Val.countLoanShr ℓ) hA; omega
            omega
        rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1] at h1; omega
      have hne_ext : ¬ AbsMap.containsLoan A_ext ℓ := fun hc_ext => by
        have h0 := hz_abs (hdisjExtParams ℓ hc_ext).2 (Val.countLoanShr ℓ)
          (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.1)
        omega
      obtain ⟨hlm_z, hbm_z⟩ := (hl_p ℓ).2.2.2.1 hpos
      have hbe_z := hz_abs hne_ext (Val.countBorrowMut ℓ) (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1)
      have hz_lm_all : IsZeroOf (Val.countLoanMut ℓ) (fd.initSymState paramVals A_in) :=
        zero _ (fun _ => rfl) (hz_p ℓ).2.1 (by rw [habs_cnt, (hl_e ℓ).1, hlm_z])
      have hz_bm_all : IsZeroOf (Val.countBorrowMut ℓ) (fd.initSymState paramVals A_in) :=
        zero _ (fun _ => rfl) hbm_z (by rw [habs_cnt, hbe_z, (hz_p ℓ).2.2])
      have abs_sum_le' : ∀ (f : Val → Nat) {As : List RegionAbs} {B : RegionAbs}, B ∈ As →
          listSumCnt f B.vals ≤ absSumCnt f As := by
        intro f As B hm; induction As with
        | nil => cases hm
        | cons C As ih =>
          change listSumCnt f B.vals ≤ listSumCnt f C.vals + absSumCnt f As
          rcases List.mem_cons.mp hm with rfl | htl
          · omega
          · have := ih htl; omega
      refine ⟨?_, ?_⟩
      · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
        · have hp := Val.containsLoanMut_iff_countLoanMut_pos.mp hc; have := hz_lm_all.1 id v hg; omega
        · have hp := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp hc
          have hle : A.countLoanMut ℓ ≤ absSumCnt (Val.countLoanMut ℓ) (fd.initSymState paramVals A_in).abs :=
            abs_sum_le' (Val.countLoanMut ℓ) hA
          have := hz_lm_all.2; omega
      · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
        · have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc; have := hz_bm_all.1 id v hg; omega
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
          have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwc
          have h1 : w.countBorrowMut ℓ ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals := by
            have mem_le : ∀ {ys : List Val}, w ∈ ys → w.countBorrowMut ℓ ≤ listSumCnt (Val.countBorrowMut ℓ) ys := by
              intro ys hm; induction ys with
              | nil => cases hm
              | cons y ys ih =>
                change _ ≤ Val.countBorrowMut ℓ y + listSumCnt _ ys
                rcases List.mem_cons.mp hm with rfl | htl
                · omega
                · have := ih htl; omega
            exact mem_le hw
          have h2 := abs_sum_le' (Val.countBorrowMut ℓ) hA
          have := hz_bm_all.2; omega
    · -- UniqueSym
      intro σ; rw [atMostOneSym_iff]
      exact amo _ (fun _ => rfl) (by rw [habs_cnt, hsym_e σ]; have := hsym_p σ; omega)
    · -- UniqueLoanMut
      intro ℓ; rw [atMostOneLoanMut_iff]
      exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).2.1, habs_cnt, (hl_e ℓ).1]; have := (hl_p ℓ).1; omega)
    · -- UniqueBorrowMut
      intro ℓ; rw [atMostOneBorrowMut_iff]
      refine amo _ (fun _ => rfl) ?_
      rw [habs_cnt, (hz_p ℓ).2.2, Nat.add_zero]
      by_cases hc_e : AbsMap.containsLoan A_ext ℓ
      · rw [hz_vs (hdisjExtParams ℓ hc_e).1 _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.zero_add]
        exact (hl_e ℓ).2.2.1
      · rw [hz_abs hc_e _ (fun _ hw => (val_counts_zero_of_containsLoan_false hw).2.2.1), Nat.add_zero]
        exact (hl_p ℓ).2.2.1
    · -- NoStackedLoanShr
      refine ⟨fun id v hg => ?_, fun A hA w hw => ?_⟩
      · rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
        · rfl
        · exact (hv_all v (List.of_mem_zip hm).2).1
      · rw [FunDecl.initSymState_abs, hA_in] at hA
        obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
        exact (List.mem_append.mp hw).elim (fun h => (hAe_w r w h).1) (fun h => (hAp_w r w h).1)
    · -- EnvIsEnvVal
      intro id v hg
      rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
      · rfl
      · exact (hv_all v (List.of_mem_zip hm).2).2.1
    · -- SharedLoansTyped
      intro ℓ
      obtain ⟨_, _, _, _, τ_c, hbb_p, hbl_p⟩ := hl_p ℓ
      obtain ⟨hlm_e, hls_e, _, τ_e, hbb_e⟩ := hl_e ℓ
      have hbl_e_any : ∀ τ_r, (fd.regions.map (fun r => listSumCnt (Val.badLoanShrTy ℓ τ_r) (A_ext r))).sum = 0 := by
        intro τ_r; refine list_sum_eq_zero_iff.mpr fun n hn => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        refine list_sum_eq_zero_iff.mpr fun m hm => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
        have hrz : listSumCnt (Val.countLoanShr ℓ) (A_ext r) = 0 :=
          list_sum_eq_zero_iff.mp hls_e _ (List.mem_map_of_mem hr)
        have hwz : w.countLoanShr ℓ = 0 := list_sum_eq_zero_iff.mp hrz _ (List.mem_map_of_mem hw)
        omega
      have hbl_v_any : ∀ τ_r, listSumCnt (Val.badLoanShrTy ℓ τ_r) paramVals = 0 := by
        intro τ_r; refine list_sum_eq_zero_iff.mpr fun n hn => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_r w
        have hwz : w.countLoanShr ℓ = 0 := list_sum_eq_zero_iff.mp (hz_p ℓ).1 _ (List.mem_map_of_mem hw)
        omega
      have hbb_p_abs_any : ∀ τ_r, (fd.regions.map (fun r => listSumCnt (Val.badBorrowShrResTy ℓ τ_r) (A_out_params r))).sum = 0 := by
        intro τ_r; refine list_sum_eq_zero_iff.mpr fun n hn => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        refine list_sum_eq_zero_iff.mpr fun m hm => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
        have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_r w
        have hno : w.countBorrowShrRes ℓ = 0 := by
          have go_one : ∀ {τ v A_p}, ProjOutput State.empty τ v A_p → w ∈ A_p r → w.countBorrowShrRes ℓ = 0 := by
            intro τ v A_p h₀ hm; induction h₀ with
            | symbolic _ _ => cases hm
            | «mut» _ _ _ => dsimp only at hm; split at hm <;> simp_all [Val.countBorrowShrRes]
            | shared _ _ _ => dsimp only at hm; split at hm <;> simp_all [Val.countBorrowShrRes]
            | pair _ _ _ ih₀ ih₁ => exact (List.mem_append.mp hm).elim ih₀ ih₁
          have go : ∀ {τs vs A_p}, ProjOutputList State.empty τs vs A_p → w ∈ A_p r → w.countBorrowShrRes ℓ = 0 := by
            intro τs vs A_p hp hmem; induction hp with
            | nil => cases hmem
            | cons h₀ _ _ ih => exact (List.mem_append.mp hmem).elim (go_one h₀) ih
          exact go hparams hw
        omega
      by_cases hc_e : AbsMap.containsLoan A_ext ℓ
      · obtain ⟨hvs_nl, hAp_nl⟩ := hdisjExtParams ℓ hc_e
        refine ⟨τ_e, zero _ (fun _ => rfl) (hbl_v_any τ_e) ?_, zero _ (fun _ => rfl) ?_ ?_⟩
        · rw [habs_cnt, hbl_e_any τ_e, hz_abs hAp_nl _ (fun w hw => by
            have := Val.badLoanShrTy_le_countLoanShr ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.1; omega)]
        · exact hz_vs hvs_nl _ (fun w hw => by
            have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_e w
            have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega)
        · rw [habs_cnt, hbb_e, hbb_p_abs_any τ_e]
      · refine ⟨τ_c, zero _ (fun _ => rfl) (hbl_v_any τ_c) (by rw [habs_cnt, hbl_e_any τ_c, hbl_p]),
          zero _ (fun _ => rfl) hbb_p ?_⟩
        rw [habs_cnt, hz_abs hc_e _ (fun w hw => by
          have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c w
          have := (val_counts_zero_of_containsLoan_false hw).2.2.2; omega), hbb_p_abs_any τ_c]
    · -- UniqueLoanShr
      intro ℓ
      exact amo _ (fun _ => rfl) (by rw [(hz_p ℓ).1, habs_cnt, (hl_e ℓ).2.1]; have := (hl_p ℓ).2.1; omega)
    · -- LoanShrClean
      refine zero _ (fun _ => rfl) ?_ ?_
      · exact list_sum_eq_zero_iff.mpr fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn; exact (hv_all w hw).2.2
      · rw [habs_cnt]
        have h1 : (fd.regions.map (fun r => listSumCnt Val.badLoanShrClean (A_ext r))).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAe_w r w hw).2
        have h2 : (fd.regions.map (fun r => listSumCnt Val.badLoanShrClean (A_out_params r))).sum = 0 :=
          list_sum_eq_zero_iff.mpr fun n hn => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
            exact list_sum_eq_zero_iff.mpr fun m hm => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact (hAp_w r w hw).2
        rw [h1, h2]

/-! ### Section 2B: Entry Maps, Initial `OwnAbsList`, and `OwnStateFrameAt` -/

private theorem projOutput_mem_allRegions {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val} (h : ProjOutput Ω τ v A) {r : RegionVar} {w : Val}
    (hw : w ∈ A r) : r ∈ τ.allRegions := by
  induction h with
  | symbolic _ _ => cases hw
  | «mut» _ _ _ | shared _ _ _ =>
    dsimp only at hw; split at hw
    · rename_i heq; rw [beq_iff_eq.mp heq]; exact .head _
    · cases hw
  | pair _ _ _ ih₀ ih₁ =>
    exact List.mem_append.mpr ((List.mem_append.mp hw).imp ih₀ ih₁)

private theorem projOutputList_mem_allRegions {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (h : ProjOutputList Ω τs vs A) {r : RegionVar} {w : Val}
    (hw : w ∈ A r) : ∃ τ ∈ τs, r ∈ τ.allRegions := by
  induction h with
  | nil => cases hw
  | cons h₀ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ⟨_, .head _, projOutput_mem_allRegions h₀ hw₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hw₁; exact ⟨τ, .tail _ hτ, hr⟩

def shrOutFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es => FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)

def shrExtFullFold : List InitShrLeaf → FracMap
  | [] => FracMap.empty
  | e :: es => FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)

def initLoanExt (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : Option LLBC.Loan :=
  match muts.find? (fun m => m.ℓ_ext == ℓ) with
  | some m => some m.ℓ_pl
  | none => (shrs.find? (fun e => e.ℓ_ext == ℓ)).map InitShrLeaf.ℓ_pl

def initLoanMap (muts : List InitMutLeaf) (shrs : List InitShrLeaf) (ℓ : Loan) : LLBC.Loan :=
  match initLoanExt muts shrs ℓ with
  | some ℓ_pl => ℓ_pl
  | none =>
    match muts.find? (fun m => m.ℓ_out == ℓ) with
    | some m => m.ℓ_pl
    | none =>
      match shrs.find? (fun e => e.ℓ_out == ℓ) with
      | some e => e.ℓ_pl
      | none => 0

def initShrExt (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × HLLC.Val) :=
  (shrs.find? (fun e => e.ℓ_ext == ℓ)).map fun e => (e.u_pl, e.hv)

def initShrCtx (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × HLLC.Val) :=
  match initShrExt shrs ℓ with
  | some p => some p
  | none => (shrs.find? (fun e => e.ℓ_out == ℓ)).map fun e => (e.u_pl, e.hv)

private theorem list_find?_unique_key {α β : Type} [DecidableEq β] (key : α → β)
    {xs : List α} (hnd : (xs.map key).Nodup) {a : α} (ha : a ∈ xs) :
    xs.find? (fun x => key x == key a) = some a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | htl
    · simp
    · have hne : (key x == key a) = Bool.false :=
        beq_false_of_ne fun h => hx_not (h ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd_xs htl]

private theorem shrOutFullFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutFullFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    simp only [shrOutFullFold, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

private theorem shrExtFullFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) (ℓ : Loan) :
    shrExtFullFold es ℓ = ((es.find? (fun e => e.ℓ_ext == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    simp only [shrExtFullFold, FracMap.add_apply, FracMap.single_apply, List.find?_cons]
    by_cases h : e.ℓ_ext == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_ext == e.ℓ_ext) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_ext := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

private theorem shrOutHalfFold_apply {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) (ℓ : Loan) :
    shrOutHalfFold es ℓ = ((es.find? (fun e => e.ℓ_out == ℓ)).map fun e => e.q.half.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrOutHalfFold (e :: es) ℓ =
        optQpAdd (FracMap.single e.ℓ_out e.q.half.toShrFrac ℓ) (shrOutHalfFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_out == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_out == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_out := fun he => h (he ▸ beq_self_eq_true _)
      rw [ih hnd_es]; simp [hne, h, optQpAdd]

private theorem InitParamsBundle.maps_agree {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) :
    (∀ m ∈ muts,
      initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten m.ℓ_out = none) ∧
    (∀ e ∈ paramShrs.flatten,
      initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
      initLoanExt muts paramShrs.flatten e.ℓ_out = none ∧
      initShrCtx paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      initShrCtx paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) ∧
      initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) ∧
      initShrExt paramShrs.flatten e.ℓ_out = none) := by
  have hm_out : ∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out := fun m hm =>
    ⟨m.ρ, .loanMut m.ℓ_out m.τ, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have he_out : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_out e.ℓ_out := fun e he =>
    ⟨e.ρ, .loanShr e.ℓ_out (.sym e.σ e.τ), (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hm_ext : ∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .borrowMut m.ℓ_ext (.ignored m.τ), (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have he_ext : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_ext e.ℓ_ext := fun e he =>
    ⟨e.ρ, .borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hno_ext_of_out : ∀ {ℓ}, AbsMap.containsLoan A_out ℓ →
      muts.find? (fun m => m.ℓ_ext == ℓ) = none ∧ paramShrs.flatten.find? (fun e => e.ℓ_ext == ℓ) = none :=
    fun {ℓ} hout =>
      ⟨List.find?_eq_none.mpr fun m hm hc => hdisjExt _ (hm_ext m hm) ((beq_iff_eq.mp hc) ▸ hout),
       List.find?_eq_none.mpr fun e he hc => hdisjExt _ (he_ext e he) ((beq_iff_eq.mp hc) ▸ hout)⟩
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (hm_out m hm)
    have hle_out : initLoanExt muts paramShrs.flatten m.ℓ_out = none := by simp [initLoanExt, hm_ne, hs_ne]
    have hle_ext : initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := by
      simp [initLoanExt, list_find?_unique_key InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm]
    have hm_find := list_find?_unique_key InitMutLeaf.ℓ_out hb.muts_out_nodup hm
    exact ⟨by simp [initLoanMap, hle_out, hm_find], by simp [initLoanMap, hle_ext], hle_ext, hle_out⟩
  · obtain ⟨hm_ne, hs_ne⟩ := hno_ext_of_out (he_out e he)
    have hle_out : initLoanExt muts paramShrs.flatten e.ℓ_out = none := by simp [initLoanExt, hm_ne, hs_ne]
    have hm_ext_none : muts.find? (fun m => m.ℓ_ext == e.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hm_out_none : muts.find? (fun m => m.ℓ_out == e.ℓ_out) = none :=
      List.find?_eq_none.mpr fun m hm hc => hb.out_mut_shr_disj m hm e he (beq_iff_eq.mp hc)
    have hse_find := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
    have hso_find := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
    have hle_ext : initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl := by
      simp [initLoanExt, hm_ext_none, hse_find]
    have hse_ext : initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := by simp [initShrExt, hse_find]
    have hse_out : initShrExt paramShrs.flatten e.ℓ_out = none := by simp [initShrExt, hs_ne]
    exact ⟨by simp [initLoanMap, hle_out, hm_out_none, hso_find],
      by simp [initLoanMap, hle_ext], hle_ext, hle_out,
      by simp [initShrCtx, hse_out, hso_find],
      by simp [initShrCtx, hse_ext], hse_ext, hse_out⟩

private theorem shrTokBag_out_to_ext {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {es : List InitShrLeaf}
    (hnd_out : (es.map InitShrLeaf.ℓ_out).Nodup)
    (hnd_ext : (es.map InitShrLeaf.ℓ_ext).Nodup)
    (hLS : ∀ e ∈ es, L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    {ls_in : List Loan} (hnd_in : ls_in.Nodup)
    (hcov_in : ∀ ℓ, (shrOutFullFold es ℓ).isSome = Bool.true → ℓ ∈ ls_in) :
    shrTokBag (GF := GF) L S (shrOutFullFold es) ls_in ⊢
      shrTokBag L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
  have hfind_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hrel : shrTokBag (GF := GF) L S (shrOutFullFold es) ls_in ⊢
      shrTokBag L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
    (shrTokBag_relist (L := L) (S := S) (f := shrOutFullFold es) hnd_in hnd_out hcov_in fun ℓ hs => by
      rw [shrOutFullFold_apply hnd_out] at hs
      cases hf : es.find? (fun e => e.ℓ_out == ℓ) with
      | none => simp [hf] at hs
      | some e =>
        obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
        exact heq ▸ List.mem_map_of_mem hm).1
  refine hrel.trans ?_
  clear hrel ls_in hnd_in hcov_in
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    obtain ⟨hno_o, hnd_o⟩ := List.nodup_cons.mp hnd_out
    obtain ⟨hno_e, hnd_e⟩ := List.nodup_cons.mp hnd_ext
    simp only [shrOutFullFold, shrExtFullFold, List.map_cons]
    have h1 := (shrTokBag_add (GF := GF) L S (FracMap.single e.ℓ_out e.q.toShrFrac) (shrOutFullFold es)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)).mp
    have h2 := (shrTokBag_add (GF := GF) L S (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es)
      (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext)).mpr
    have hrest_o : shrTokBag (GF := GF) L S (shrOutFullFold es) (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) ⊢
        shrTokBag L S (shrOutFullFold es) (es.map InitShrLeaf.ℓ_out) :=
      (shrTokBag_relist (L := L) (S := S) (f := shrOutFullFold es) hnd_out hnd_o
        (fun ℓ hs => by
          rw [shrOutFullFold_apply hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
            exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hm))
        (fun ℓ hs => by
          rw [shrOutFullFold_apply hnd_o] at hs
          cases hf : es.find? (fun e' => e'.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
            exact heq ▸ List.mem_map_of_mem hm)).1
    have hrest_e : shrTokBag (GF := GF) L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        shrTokBag (GF := GF) L S (shrExtFullFold es) (e.ℓ_ext :: es.map InitShrLeaf.ℓ_ext) :=
      (shrTokBag_relist (L := L) (S := S) (f := shrExtFullFold es) hnd_e hnd_ext
        (fun ℓ hs => by
          rw [shrExtFullFold_apply hnd_e] at hs
          cases hf : es.find? (fun e' => e'.ℓ_ext == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
            exact heq ▸ List.mem_map_of_mem hm)
        (fun ℓ hs => by
          rw [shrExtFullFold_apply hnd_e] at hs
          cases hf : es.find? (fun e' => e'.ℓ_ext == ℓ) with
          | none => simp [hf] at hs
          | some e' =>
            obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
            exact List.mem_cons_of_mem _ (heq ▸ List.mem_map_of_mem hm))).1
    iintro H
    icases h1 $$ H with ⟨Hhead, Htail⟩
    icases (shrTokBag_single (List.mem_cons_self) hnd_out).mp $$ Hhead with Htok
    iapply h2
    isplitl [Htok]
    · iapply (shrTokBag_single (List.mem_cons_self) hnd_ext).mpr
      obtain ⟨hLe, hSe⟩ := hLS e (.head _)
      dsimp only [optShrTok]
      icases Htok with ⟨%a_pl, %u_pl, %hv_s, %hS_eq, Hshr, Haddr⟩
      iexists a_pl, u_pl, hv_s
      rw [← hLe, ← hSe]; isplitl []; · ipureintro; exact hS_eq
      iframe Hshr Haddr
    · iapply hrest_e
      iapply (ih hnd_o hnd_e (fun e' he' => hLS e' (.tail _ he')))
      iapply hrest_o $$ Htail

private theorem absMutLoanInputs_to_borrowOutputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {ms : List InitMutLeaf}
    (hL : ∀ m ∈ ms, L m.ℓ_out = L m.ℓ_ext) (hvs : List HLLC.Val) :
    absMutLoanInputs (GF := GF) L (ms.map fun m => (m.ℓ_out, m.τ)) hvs ⊢
      absMutBorrowOutputs L (ms.map fun m => (m.ℓ_ext, m.τ)) hvs := by
  induction ms generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons m ms ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs =>
      simp only [List.map_cons, absMutLoanInputs, absMutBorrowOutputs]
      rw [hL m (.head _)]
      exact BI.sep_mono .rfl (ih (fun m' hm' => hL m' (.tail _ hm')) hvs)

private theorem initAbsEntry_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {ρ : HLLCEnv} {id_r : AbsId} {r : RegionVar}
    (hback : ρ.lookup? (backVar id_r) = some (.lam (tmpVar 0) (.var (tmpVar 0)))) :
    ⊢@{IProp GF} OwnAbsEntry E prog_hllc
      (initLoanMap muts paramShrs.flatten) (initShrCtx paramShrs.flatten) ρ
      (shrOutFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      (shrExtFullFold (paramShrs.flatten.filter (fun e => e.ρ == r)))
      { absId := id_r, regions := [r], vals := A_ext r ++ A_out r } := by
  let shrs := paramShrs.flatten
  let shrs_r := shrs.filter (fun e => e.ρ == r)
  let L := initLoanMap muts shrs
  let S := initShrCtx shrs
  let A_r : RegionAbs := { absId := id_r, regions := [r], vals := A_ext r ++ A_out r }
  change ⊢ OwnAbsEntry E prog_hllc L S ρ (shrOutFullFold shrs_r) (shrExtFullFold shrs_r) A_r
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree hdisjExt
  have hnd_out_r : (shrs_r.map InitShrLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_out (List.filter_sublist)).nodup hb.shrs_out_nodup
  have hnd_ext_r : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext (List.filter_sublist)).nodup hb.shrs_ext_nodup
  have hmut_in : regionAbsLoanMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys, A_r]
    rw [List.flatMap_append, hb.mut_out r]
    have hempty : (A_ext r).flatMap activeLoanMutTys = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
      rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hempty, List.nil_append]
  have hmut_out : regionAbsBorrowMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, A_r]
    rw [List.flatMap_append, hb.mut_ext r]
    have hempty : (A_out r).flatMap activeBorrowMutTys = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
      rcases (hb.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hempty, List.append_nil]
  have hnum_in : A_r.numLoansMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)).length := by
    have : A_r.numLoansMut = (regionAbsLoanMutTys A_r).length := by
      dsimp only [RegionAbs.numLoansMut, RegionAbs.loansMut, regionAbsLoanMutTys]
      induction A_r.vals with
      | nil => rfl
      | cons v vs ih => simp [ ← activeLoanMutTys_map_fst, List.length_append, ih]
    rw [this, hmut_in]
  have hnum_out : A_r.numBorrowsMut = ((muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)).length := by
    have : A_r.numBorrowsMut = (regionAbsBorrowMutTys A_r).length := by
      dsimp only [RegionAbs.numBorrowsMut, RegionAbs.borrowsMut, regionAbsBorrowMutTys]
      induction A_r.vals with
      | nil => rfl
      | cons v vs ih =>
        have hlen : (activeBorrowMutTys v).length = v.activeBorrowsMut.length := by
          induction v <;> simp [activeBorrowMutTys, Val.activeBorrowsMut, *]
        simp [← hlen, List.length_append, ih]
    rw [this, hmut_out]
  dsimp only [OwnAbsEntry]
  isplitl []
  · iapply TriplesAddrAgree.of_noNested
    intro w hw
    rcases List.mem_append.mp hw with hw_e | hw_o
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    · rcases (hb.out_mem r w).mp hw_o with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  iexists (.lam (tmpVar 0) (.var (tmpVar 0))), []
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ hs => ?_⟩
    rw [shrOutFullFold_apply hnd_out_r] at hs
    cases hf : shrs_r.find? (fun e => e.ℓ_out == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq : e.ℓ_out = ℓ := by
        have := List.find?_some (p := fun x : InitShrLeaf => x.ℓ_out == ℓ) hf
        exact beq_iff_eq.mp this
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      exact List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (.sym e.σ e.τ),
        List.mem_append_right _ ((hb.out_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
        by simp [Val.containsLoanShr, he_eq]⟩
  isplitl []
  · dsimp only [rawShrTokBag]; ipureintro; trivial
  dsimp only [InterpAbs]
  isplitl []
  · ipureintro; refine ⟨⟨_, _, rfl⟩, fun ℓ => ?_⟩
    rw [shrExtFullFold_apply hnd_ext_r]
    cases hf : shrs_r.find? (fun e => e.ℓ_ext == ℓ) with
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      obtain ⟨he_shrs, hr_eq⟩ := List.mem_filter.mp hm
      have hc : A_r.containsBorrowShrRes ℓ = Bool.true :=
        List.any_eq_true.mpr ⟨.borrowShr e.ℓ_ext e.τ,
          List.mem_append_left _ ((hb.ext_mem r _).mpr (.inl ⟨e, he_shrs, beq_iff_eq.mp hr_eq, rfl⟩)),
          by simp [Val.containsBorrowShrRes, he_eq]⟩
      simp [hc]
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq]
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨e, he_s, hr_e, rfl⟩ | ⟨m, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc
          have hm_r : e ∈ shrs_r := List.mem_filter.mpr ⟨he_s, beq_iff_eq.mpr hr_e⟩
          have hnone := List.find?_eq_none.mp hf e hm_r
          simp [hwc] at hnone
        · simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.out_mem r w).mp hw_o with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [Val.containsBorrowShrRes] at hwc
  have hcov_ext : (shrs_r.map InitShrLeaf.ℓ_ext).Nodup ∧
      ∀ ℓ, (shrExtFullFold shrs_r ℓ).isSome = Bool.true → ℓ ∈ shrs_r.map InitShrLeaf.ℓ_ext := by
    refine ⟨hnd_ext_r, fun ℓ hs => ?_⟩
    rw [shrExtFullFold_apply hnd_ext_r] at hs
    cases hf : shrs_r.find? (fun e => e.ℓ_ext == ℓ) with
    | none => simp [hf] at hs
    | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      exact he_eq ▸ List.mem_map_of_mem hm
  isplit
  · iintro _ %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr _
    imodintro
    iexists (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact hcov_ext
    iapply (shrTokBag_out_to_ext hnd_out_r hnd_ext_r (fun e he => by
      have he' := (List.mem_filter.mp he).1
      exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
        (hmap_s e he').2.2.2.2.1.trans (hmap_s e he').2.2.2.2.2.1.symm⟩) hnd_in hcov_in) $$ Hshr
  · iintro %loanHVs %Ψ %ls_in ⟨%hlen_lvs, %hnd_in, %hcov_in⟩ Hwp Hmut Hshr _
    irevert Hwp
    simp only [HLLC.Iris.wpM, HLLC.Iris.wpWith_app_val, HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte,
      HLLC.Iris.wpWith_val]
    iintro Hwp
    imod Hwp with HΨ
    imodintro
    iexists loanHVs, (shrs_r.map InitShrLeaf.ℓ_ext)
    isplitl []
    · ipureintro; exact ⟨by rw [hnum_out]; rw [hnum_in] at hlen_lvs; simpa using hlen_lvs, hcov_ext⟩
    iframe HΨ
    isplitl [Hmut]
    · irevert Hmut; rw [hmut_in, hmut_out]; iintro Hmut
      iapply (absMutLoanInputs_to_borrowOutputs fun m hm => by
        have hm' := (List.mem_filter.mp hm).1
        exact (hmap_m m hm').1.trans (hmap_m m hm').2.1.symm) $$ Hmut
    · iapply (shrTokBag_out_to_ext hnd_out_r hnd_ext_r (fun e he => by
        have he' := (List.mem_filter.mp he).1
        exact ⟨(hmap_s e he').1.trans (hmap_s e he').2.1.symm,
          (hmap_s e he').2.2.2.2.1.trans (hmap_s e he').2.2.2.2.2.1.symm⟩) hnd_in hcov_in) $$ Hshr

def initRegionOf (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : Option RegionVar :=
  ((absIds.zip regions).find? (fun p => p.1 == id)).map Prod.snd

def initFracsReq (shrs : List InitShrLeaf) (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : FracMap :=
  match initRegionOf absIds regions id with
  | some r => shrOutFullFold (shrs.filter (fun e => e.ρ == r))
  | none => FracMap.empty

def initFracsOut (shrs : List InitShrLeaf) (absIds : List AbsId) (regions : List RegionVar) (id : AbsId) : FracMap :=
  match initRegionOf absIds regions id with
  | some r => shrExtFullFold (shrs.filter (fun e => e.ρ == r))
  | none => FracMap.empty

private theorem initRegionOf_mem {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd : absIds.Nodup)
    {id : AbsId} {r : RegionVar} (hm : (id, r) ∈ absIds.zip regions) :
    initRegionOf absIds regions id = some r := by
  have hfst : ((absIds.zip regions).map Prod.fst).Nodup := by
    have : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
      intro xs ys hl; induction xs generalizing ys with
      | nil => simp
      | cons x xs ih =>
        cases ys with
        | nil => simp at hl
        | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (x :: ·) (ih (Nat.succ.inj hl))
    rw [this hlen]; exact hnd
  unfold initRegionOf
  rw [list_find?_unique_key Prod.fst hfst hm]; rfl

private theorem initAbsList_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hregs : ∀ e ∈ paramShrs.flatten, e.ρ ∈ regions)
    {ρ : HLLCEnv}
    (hbacks : ∀ id ∈ absIds, ρ.lookup? (backVar id) = some (.lam (tmpVar 0) (.var (tmpVar 0)))) :
    let shrs := paramShrs.flatten
    let A_in := (absIds.zip regions).map fun (id, r) =>
      ({ absId := id, regions := [r], vals := A_ext r ++ A_out r } : RegionAbs)
    (foldAbsFrac A_in (initFracsOut shrs absIds regions) = shrExtFullFold shrs) ∧
    (⊢@{IProp GF} OwnAbsList E prog_hllc (initLoanMap muts shrs) (initShrCtx shrs) ρ
      (initFracsReq shrs absIds regions) (initFracsOut shrs absIds regions) A_in) := by
  intro shrs A_in
  refine ⟨?_, ?_⟩
  · funext ℓ
    have hfold_eq : foldAbsFrac A_in (initFracsOut shrs absIds regions) ℓ =
        (regions.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
          FracMap.empty) ℓ := by
      have go : ∀ (ps : List (AbsId × RegionVar)),
          (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2) →
          foldAbsFrac (ps.map fun (id, r) => ({ absId := id, regions := [r], vals := A_ext r ++ A_out r } : RegionAbs))
            (initFracsOut shrs absIds regions) =
          (ps.map Prod.snd).foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun e => e.ρ == r))) acc)
            FracMap.empty := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨id, r⟩
          simp only [List.map_cons, foldAbsFrac_cons, List.foldr_cons]
          have hr : initFracsOut shrs absIds regions id = shrExtFullFold (shrs.filter (fun e => e.ρ == r)) := by
            simp [initFracsOut, hps (id, r) (.head _)]
          rw [hr, ih (fun q hq => hps q (.tail _ hq))]
      have hsnd : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => cases ys <;> simp at hl ⊢
        | cons x xs ih =>
          cases ys with
          | nil => simp at hl
          | cons y ys => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
      rw [go (absIds.zip regions) (fun ⟨id, r⟩ hm => initRegionOf_mem hlen hnd_abs hm), hsnd hlen]
    rw [hfold_eq, shrExtFullFold_apply hb.shrs_ext_nodup]
    have hfilt_nd : ∀ r, ((shrs.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext).Nodup :=
      fun r => (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
    have hz_list : ∀ {rs : List RegionVar},
        (∀ r ∈ rs, (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none) →
        (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ = none := by
      intro rs hall; induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.foldr_cons, FracMap.add_apply, shrExtFullFold_apply (hfilt_nd r),
          hall r (.head _), ih (fun r' hr' => hall r' (.tail _ hr')), optQpAdd, Option.map_none]
    cases hf : shrs.find? (fun e => e.ℓ_ext == ℓ) with
    | none =>
      exact hz_list fun r _ =>
        List.find?_eq_none.mpr fun e he hc => List.find?_eq_none.mp hf e (List.mem_filter.mp he).1 hc
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_eq := beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_ext == ℓ) hf)
      have hne_none : ∀ {r : RegionVar}, e.ρ ≠ r →
          (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_ext == ℓ) = none := fun {r} hne =>
        List.find?_eq_none.mpr fun x hx hc => by
          obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hx_m
          rw [beq_iff_eq.mp hc, hf] at h1
          exact hne ((Option.some.inj h1.symm) ▸ beq_iff_eq.mp hx_r)
      have go_some : ∀ {rs : List RegionVar}, rs.Nodup → e.ρ ∈ rs →
          (rs.foldr (fun r acc => FracMap.add (shrExtFullFold (shrs.filter (fun x => x.ρ == r))) acc) FracMap.empty) ℓ =
            some e.q.toShrFrac := by
        intro rs hnd_r hm_r; induction rs with
        | nil => cases hm_r
        | cons r rs ih =>
          obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_r
          simp only [List.foldr_cons, FracMap.add_apply, shrExtFullFold_apply (hfilt_nd r)]
          rcases List.mem_cons.mp hm_r with rfl | htl
          · have he_r : e ∈ shrs.filter (fun x => x.ρ == e.ρ) := List.mem_filter.mpr ⟨he_mem, beq_self_eq_true _⟩
            have hf_r : (shrs.filter (fun x => x.ρ == e.ρ)).find? (fun x => x.ℓ_ext == ℓ) = some e := by
              subst he_eq; exact list_find?_unique_key InitShrLeaf.ℓ_ext (hfilt_nd e.ρ) he_r
            rw [hf_r, hz_list (fun r' hr' => hne_none fun h => hr_not (by rw [h]; exact hr'))]
            simp [optQpAdd]
          · rw [hne_none (fun h => hr_not (by rw [← h]; exact htl)), ih hnd_rs htl]; simp [optQpAdd]
      exact go_some hnd_reg (hregs e he_mem)
  · unfold OwnAbsList
    have go : ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, initRegionOf absIds regions p.1 = some p.2 ∧
          ρ.lookup? (backVar p.1) = some (.lam (tmpVar 0) (.var (tmpVar 0)))) →
        ⊢@{IProp GF} [∗list] A ∈ ps.map (fun (id, r) => ({ absId := id, regions := [r], vals := A_ext r ++ A_out r } : RegionAbs)),
          OwnAbsEntry E prog_hllc (initLoanMap muts shrs) (initShrCtx shrs) ρ
            (initFracsReq shrs absIds regions A.absId) (initFracsOut shrs absIds regions A.absId) A := by
      intro ps hps; induction ps with
      | nil => dsimp only [List.map]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons p ps ih =>
        rcases p with ⟨id, r⟩
        obtain ⟨hr_eq, hb_eq⟩ := hps (id, r) (.head _)
        dsimp only [List.map]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl []
        · simp only [initFracsReq, initFracsOut, hr_eq]
          iapply initAbsEntry_own hb hdisjExt hb_eq
        · iapply ih fun q hq => hps q (.tail _ hq)
    exact go (absIds.zip regions) fun ⟨id, r⟩ hm =>
      ⟨initRegionOf_mem hlen hnd_abs hm, hbacks id (List.of_mem_zip hm).1⟩

private theorem register_param_blocks {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {paramBlocks : List PL.BlockId} {arg_pls : List PL.PLVal}
    {arg_llbcs : List LLBC.Val} {u_anons : List LLBC.Unnamed}
    (hb_len : paramBlocks.length = arg_pls.length)
    (hl_len : arg_llbcs.length = arg_pls.length)
    (hu_len : u_anons.length = arg_pls.length)
    (hnoLoan : ∀ v ∈ arg_llbcs, v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗
      PL.Iris.ownBlocks (paramBlocks.zip arg_pls) -∗
      ([∗list] p ∈ arg_pls.zip (arg_llbcs.zip u_anons),
        LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) ={E}=∗
      ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var q.2)) := by
  induction arg_pls generalizing paramBlocks arg_llbcs u_anons with
  | nil =>
    cases paramBlocks <;> simp at hb_len
    cases arg_llbcs <;> simp at hl_len
    iintro _ _ _; imodintro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons vs pls ih =>
    cases paramBlocks with | nil => simp at hb_len | cons bi bs =>
    cases arg_llbcs with | nil => simp at hl_len | cons v ls =>
    cases u_anons with | nil => simp at hu_len | cons u us =>
    simp only [List.zip_cons_cons, PL.Iris.ownBlocks_cons]
    iintro #Hinv ⟨Hsz, Hsl, Hbs⟩ ⟨⟨#Hvc, Hanon⟩, Hrest⟩
    imod (LLBC.Iris.llbcInv_register_block_from_anon hsub (hnoLoan v (.head _))) $$
      Hinv Hvc Hsz Hsl Hanon with ⟨Hvar, _⟩
    imod (ih (Nat.succ.inj hb_len) (Nat.succ.inj hl_len) (Nat.succ.inj hu_len)
      (fun w hw => hnoLoan w (.tail _ hw))) $$ Hinv Hbs Hrest with Hvars
    imodintro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

private theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    toLLBCTy (toSymbolicTy t) = t := by
  induction t <;> simp_all [toSymbolicTy, toLLBCTy]

private theorem register_bot_blocks {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {localBlocks' : List PL.BlockId} {locals : List (LLBC.Var × LLBC.Ty)}
    (hlen : localBlocks'.length = locals.length) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗
      PL.Iris.ownBlocks (localBlocks'.zip (locals.map fun p => List.replicate p.2.sizeof .bot)) ={E}=∗
      ([∗list] q ∈ locals.zip localBlocks', (q.2 ↦var .bot (toLLBCTy (toSymbolicTy q.1.2)))) := by
  induction locals generalizing localBlocks' with
  | nil =>
    cases localBlocks' <;> simp at hlen
    iintro _ _; imodintro
    simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons p ls ih =>
    cases localBlocks' with | nil => simp at hlen | cons bi bs =>
    simp only [List.map_cons, List.zip_cons_cons, PL.Iris.ownBlocks_cons, List.length_replicate]
    rw [← toLLBCTy_toSymbolicTy_eq p.2]
    iintro #Hinv ⟨Hsz, Hsl, Hbs⟩
    imod (LLBC.Iris.llbcInv_register_block_bot (τ := toLLBCTy (toSymbolicTy p.2)) hsub) $$
      Hinv Hsz Hsl with Hvar
    imod (ih (Nat.succ.inj hlen)) $$ Hinv Hbs with Hvars
    imodintro
    iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hvar Hvars

def bindBMap (bMap : Var → Option PL.BlockId) : List (Var × PL.BlockId) → (Var → Option PL.BlockId)
  | [] => bMap
  | (x, bi) :: rest => bindBMap (fun x' => if x' == x then some bi else bMap x') rest

private theorem ownStateWith_register_bot_list {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {locals : List (Var × Ty)} {bs : List PL.BlockId}
    (hlen : bs.length = locals.length)
    (hnd : (locals.map Prod.fst).Nodup)
    (hnone : ∀ p ∈ locals, Ω (.var p.1) = none)
    (hu : Ω.UniqueLoanShr) :
    ∃ fracsEnv' loanFracsEnv',
      ⊢@{IProp GF} OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        ([∗list] q ∈ locals.zip bs, (q.2 ↦var .bot (toLLBCTy q.1.2))) -∗
        OwnStateWith E prog_hllc L S uMap (bindBMap bMap ((locals.map Prod.fst).zip bs))
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
          (Ω.bindBotVars locals) ρ := by
  induction locals generalizing bMap fracsEnv loanFracsEnv Ω bs with
  | nil =>
    cases bs <;> simp at hlen
    exact ⟨fracsEnv, loanFracsEnv, by
      simp only [List.map_nil, List.zip_nil_left, bindBMap, State.bindBotVars]
      iintro H _; iexact H⟩
  | cons p ls ih =>
    cases bs with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_ls⟩ := List.nodup_cons.mp hnd
    have hnone_ls : ∀ q ∈ ls, (Ω.set (.var x) (.bot τ)) (.var q.1) = none := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.set_ne _ _ hne]; exact hnone q (.tail _ hq)
    have hu' : (Ω.set (.var x) (.bot τ)).UniqueLoanShr := fun ℓ => (hu ℓ).of_set_zero_general _ rfl
    obtain ⟨fe'', lfe'', Hstep⟩ := ih (bMap := fun x' => if x' == x then some bi else bMap x')
      (fracsEnv := fun id' => if id' == .var x then FracMap.empty else fracsEnv id')
      (loanFracsEnv := fun id' => if id' == .var x then FracMap.empty else loanFracsEnv id')
      (Nat.succ.inj hlen) hnd_ls hnone_ls hu'
    refine ⟨fe'', lfe'', ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, bindBMap, State.bindBotVars]
    iintro Hst Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hbi, Hbs⟩
    ihave Hst₁ := OwnStateWith.register_block_bot τ (hnone (x, τ) (.head _)) hu $$ Hst Hbi
    iapply Hstep $$ Hst₁ Hbs

private theorem shrPool_from_list {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_out).Nodup) :
    ([∗list] e ∈ es, optShrTok (GF := GF) L S e.ℓ_out (some e.q.half.toShrFrac)) ⊢
      shrTokBag L S (shrOutHalfFold es) (es.map InitShrLeaf.ℓ_out) := by
  induction es with
  | nil =>
    dsimp only [shrOutHalfFold, List.map, shrTokBag]
    iintro _; ipureintro; trivial
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : shrOutHalfFold (e :: es) =
        FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrOutHalfFold es) := rfl
    rw [hcons, List.map_cons]
    have hrest : shrTokBag (GF := GF) L S (shrOutHalfFold es) (es.map InitShrLeaf.ℓ_out) ⊢
        shrTokBag L S (shrOutHalfFold es) (e.ℓ_out :: es.map InitShrLeaf.ℓ_out) :=
      (shrTokBag_relist (L := L) (S := S) (f := shrOutHalfFold es) hnd_es hnd
        (fun ℓ hs => by
          rw [shrOutHalfFold_apply hnd_es] at hs
          cases hf : es.find? (fun x => x.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some x =>
            have hx_eq := beq_iff_eq.mp (List.find?_some (p := fun y : InitShrLeaf => y.ℓ_out == ℓ) hf)
            exact hx_eq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
        (fun ℓ hs => by
          rw [shrOutHalfFold_apply hnd_es] at hs
          cases hf : es.find? (fun x => x.ℓ_out == ℓ) with
          | none => simp [hf] at hs
          | some x =>
            have hx_eq := beq_iff_eq.mp (List.find?_some (p := fun y : InitShrLeaf => y.ℓ_out == ℓ) hf)
            exact List.mem_cons_of_mem _ (hx_eq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)))).1
    iintro Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhead, Htail⟩
    iapply (shrTokBag_add L S (FracMap.single e.ℓ_out e.q.half.toShrFrac) (shrOutHalfFold es)
      (e.ℓ_out :: es.map InitShrLeaf.ℓ_out)).mpr
    isplitl [Hhead]
    · iapply (shrTokBag_single List.mem_cons_self hnd).mpr; iexact Hhead
    · iapply hrest; iapply (ih hnd_es) $$ Htail

private theorem foldEnvFrac_set_of_none_aux {Ω : State} (fracs : Ident → FracMap)
    {id : Ident} {v : Val} (f_new : FracMap) (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id v).env (fun id' => if id' == id then f_new else fracs id') =
      FracMap.add f_new (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
  dsimp only [State.set]
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun heq => by rw [heq, hnone'] at hg; cases hg
  simp [hne]

private theorem bindVars_ownIdEntries {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv : Ident → FracMap} {Ω : State}
    {xs : List Var} {bs : List PL.BlockId} {paramShrs : List (List InitShrLeaf)}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    (hnd : xs.Nodup) (hb_len : bs.length = xs.length) (hs_len : paramShrs.length = xs.length)
    (hv_len : paramVals.length = xs.length) (hl_len : arg_llbcs.length = xs.length)
    (hh_len : arg_hvs.length = xs.length)
    (hnone : ∀ x ∈ xs, Ω (.var x) = none)
    (hρ : List.Forall₂ (fun x hv => ρ.lookup? (progVar x) = some hv) xs arg_hvs) :
    ∃ fracsEnv',
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env fracsEnv' =
        FracMap.add (shrOutHalfFold paramShrs.flatten) (foldEnvFrac Ω.env fracsEnv) ∧
      foldEnvFrac (Ω.bindVars (xs.zip paramVals)).env (fun _ => FracMap.empty) =
        foldEnvFrac Ω.env (fun _ => FracMap.empty) ∧
      (⊢@{IProp GF}
        ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry L S ρ uMap bMap fracsEnv (fun _ => FracMap.empty) id v) -∗
        ([∗list] q ∈ bs.zip arg_llbcs, (q.1 ↦var q.2)) -∗
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
          OwnValLoanFrac L S ρ (shrOutHalfFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2) -∗
        ([∗map] id ↦ v ∈ (Ω.bindVars (xs.zip paramVals)).env,
          OwnIdEntry L S ρ uMap (bindBMap bMap (xs.zip bs)) fracsEnv' (fun _ => FracMap.empty) id v)) := by
  induction xs generalizing bMap fracsEnv Ω bs paramShrs paramVals arg_llbcs arg_hvs with
  | nil =>
    cases paramShrs <;> simp at hs_len
    refine ⟨fracsEnv, ?_, rfl, ?_⟩
    · simp only [List.zip_nil_left, State.bindVars, List.flatten_nil]
      change _ = FracMap.add FracMap.empty _; rw [FracMap.empty_add]
    · simp only [List.zip_nil_left, State.bindVars, bindBMap]
      iintro Henv _ _; iexact Henv
  | cons x xs ih =>
    cases bs with | nil => simp at hb_len | cons bi bs =>
    cases paramShrs with | nil => simp at hs_len | cons sh₀ shs =>
    cases paramVals with | nil => simp at hv_len | cons v₀ vs =>
    cases arg_llbcs with | nil => simp at hl_len | cons vl₀ vls =>
    cases arg_hvs with | nil => simp at hh_len | cons hv₀ hvs =>
    cases hρ with | cons hρ₀ hρ_tl =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    let bMap₁ := fun x' => if x' == x then some bi else bMap x'
    let fe₁ := fun id' => if id' == Ident.var x then shrOutHalfFold sh₀ else fracsEnv id'
    have hx_none := hnone x (.head _)
    have hnone_xs : ∀ y ∈ xs, (Ω.set (.var x) v₀) (.var y) = none := fun y hy => by
      have hne : Ident.var y ≠ Ident.var x := fun h => hx_not ((by injection h : y = x) ▸ hy)
      rw [State.set_ne _ _ hne]; exact hnone y (.tail _ hy)
    obtain ⟨fe', hfe', hfle', Hstep⟩ := ih (bMap := bMap₁) (fracsEnv := fe₁) (Ω := Ω.set (.var x) v₀)
      hnd_xs (Nat.succ.inj hb_len) (Nat.succ.inj hs_len) (Nat.succ.inj hv_len)
      (Nat.succ.inj hl_len) (Nat.succ.inj hh_len) hnone_xs hρ_tl
    refine ⟨fe', ?_, ?_, ?_⟩
    · simp only [List.zip_cons_cons, State.bindVars, List.flatten_cons]
      rw [hfe', foldEnvFrac_set_of_none_aux fracsEnv (shrOutHalfFold sh₀) hx_none,
        shrOutHalfFold_append, ← FracMap.add_assoc,
        FracMap.add_comm (shrOutHalfFold shs.flatten) (shrOutHalfFold sh₀), FracMap.add_assoc]
    · simp only [List.zip_cons_cons, State.bindVars]
      rw [hfle']
      have := foldEnvFrac_set_of_none_aux (v := v₀) (fun _ => FracMap.empty) FracMap.empty hx_none
      simp only [ite_self] at this
      rw [this, FracMap.empty_add]
    · simp only [List.zip_cons_cons, State.bindVars, bindBMap]
      iintro Henv Hbvs Hlfs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hbvs with ⟨Hbi, Hbvs_tl⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hlfs with ⟨Hlf₀, Hlfs_tl⟩
      ihave Henv₁ : ([∗map] id ↦ v ∈ (Ω.set (.var x) v₀).env,
          OwnIdEntry L S ρ uMap bMap₁ fe₁ (fun _ => FracMap.empty) id v) $$ [Henv Hbi Hlf₀]
      · dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert (M := StateF) hx_none).2
        isplitl [Hbi Hlf₀]
        · dsimp only [OwnIdEntry]; unfold OwnVarEntry
          simp only [bMap₁, fe₁, beq_self_eq_true, ↓reduceIte]
          iexists bi, vl₀, hv₀
          isplitl []; · ipureintro; exact ⟨rfl, fun _ => hρ₀⟩
          iframe Hbi Hlf₀
        · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id' u'} hg' => by
            have hg'_s : Ω id' = some u' := hg'
            have hne : id' ≠ .var x := fun heq => by rw [heq, hx_none] at hg'_s; cases hg'_s
            exact (OwnIdEntry.congr_bMap fun x' heq => by
              subst heq; have hne_x : x' ≠ x := fun h => hne (congrArg _ h); simp [bMap₁, hne_x]).trans
              (OwnIdEntry.congr_frac (by simp [fe₁, hne]) rfl)) $$ Henv
      iapply Hstep $$ Henv₁ Hbvs_tl Hlfs_tl

private theorem bindBMap_append (bMap : Var → Option PL.BlockId) (ps₁ ps₂ : List (Var × PL.BlockId)) :
    bindBMap bMap (ps₁ ++ ps₂) = bindBMap (bindBMap bMap ps₁) ps₂ := by
  induction ps₁ generalizing bMap with
  | nil => rfl
  | cons p ps₁ ih => rcases p with ⟨x, bi⟩; exact ih _

private theorem bindBMap_not_mem (bMap : Var → Option PL.BlockId) {ps : List (Var × PL.BlockId)}
    {x : Var} (hx : x ∉ ps.map Prod.fst) :
    bindBMap bMap ps x = bMap x := by
  induction ps generalizing bMap with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨y, bi⟩
    have hne : (x == y) = Bool.false := beq_false_of_ne fun h => hx (h ▸ .head _)
    rw [bindBMap, ih _ (fun hm => hx (.tail _ hm))]
    simp [hne]

private theorem bindBMap_eq_lookupVarBlock {ps : List (Var × PL.BlockId)}
    (hnd : (ps.map Prod.fst).Nodup) (x : Var) :
    bindBMap (fun _ => none) ps x = PL.lookupVarBlock ps x := by
  have go : ∀ (bMap : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      (qs.map Prod.fst).Nodup →
      bindBMap bMap qs x = match PL.lookupVarBlock qs x with
        | some bi => some bi
        | none => bMap x := by
    intro bMap qs hnd_q; induction qs generalizing bMap with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, bi⟩
      obtain ⟨hy_not, hnd_qs⟩ := List.nodup_cons.mp hnd_q
      dsimp only [bindBMap, PL.lookupVarBlock]
      by_cases hx : x == y
      · have heq := beq_iff_eq.mp hx; subst heq
        rw [bindBMap_not_mem _ hy_not]; simp
      · rw [ih _ hnd_qs]; simp [hx]
  rw [go _ ps hnd]
  cases PL.lookupVarBlock ps x <;> rfl

private theorem lookup?_zip_eq_setList {xs : List LLBC.Var} {vs : List HLLC.Val}
    (hnd : xs.Nodup) (y : LLBC.Var) :
    HLLCEnv.lookup? (xs.zip vs) y = (setList HLLCEnv.empty (xs.zip vs)).lookup? y := by
  have hnone_zip : ∀ {ys : List LLBC.Var} {ws : List HLLC.Val} {z : LLBC.Var},
      z ∉ ys → HLLCEnv.lookup? (ys.zip ws) z = none := by
    intro ys ws z hz; induction ys generalizing ws with
    | nil => rfl
    | cons z' ys ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        have hne : z' ≠ z := fun h => hz (h ▸ .head _)
        dsimp only [List.zip_cons_cons, HLLCEnv.lookup?]
        simp [hne, ih (fun hm => hz (.tail _ hm))]
  have go : ∀ (ρ : HLLCEnv) (ys : List LLBC.Var) (ws : List HLLC.Val),
      ys.Nodup →
      (setList ρ (ys.zip ws)).lookup? y =
        match HLLCEnv.lookup? (ys.zip ws) y with
        | some v => some v
        | none => ρ.lookup? y := by
    intro ρ ys ws hnd_y; induction ys generalizing ρ ws with
    | nil => rfl
    | cons z ys ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        obtain ⟨hz_not, hnd_ys⟩ := List.nodup_cons.mp hnd_y
        dsimp only [List.zip_cons_cons, setList, HLLCEnv.lookup?]
        rw [ih _ ws hnd_ys]
        by_cases hy : y = z
        · subst hy; rw [hnone_zip hz_not]; simp [HLLCEnv.lookup?_set]
        · have hzy : z ≠ y := Ne.symm hy
          cases HLLCEnv.lookup? (ys.zip ws) y <;> simp [hy, hzy, HLLCEnv.lookup?_set]
  rw [go HLLCEnv.empty xs vs hnd]
  cases HLLCEnv.lookup? (xs.zip vs) y <;> rfl

private theorem initSym_rho0_props {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out : RegionVar → List Val} {paramVals : List Val} {As : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hnd_p : (fd.params.map Prod.fst).Nodup)
    (hnd_abs : absIds.Nodup)
    (hh_len : arg_hvs.length = fd.params.length)
    (hexp : ∀ e ∈ paramShrs.flatten,
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some (.sym e.σ e.τ)) :
    let ρ_init := initHLLCEnv fd arg_hvs
    let ρ_syms := (((fd.params.map Prod.fst).zip paramVals).zip arg_hvs).foldl
      (fun acc (p, hv) => bindValSymsEnv (p.2.expandShrLoans As) hv acc) ρ_init
    let ρ₀ := setList ρ_syms (absIds.map fun absId => (backVar absId, .lam (tmpVar 0) (.var (tmpVar 0))))
    ρ₀.NoTmpVars ∧
    (∀ s ∈ syms, ρ₀.lookup? (symVar s.σ) = some s.hv) ∧
    (∀ id ∈ absIds, ρ₀.lookup? (backVar id) = some (.lam (tmpVar 0) (.var (tmpVar 0)))) ∧
    List.Forall₂ (fun x hv => ρ₀.lookup? (progVar x) = some hv) (fd.params.map Prod.fst) arg_hvs := by
  intro ρ_init ρ_syms ρ₀
  have hbs := hb.bind_syms As ρ_init hexp
  have hnot_back : ∀ {y : LLBC.Var}, (∀ id ∈ absIds, y ≠ backVar id) → ρ₀.lookup? y = ρ_syms.lookup? y :=
    fun {y} hy => lookup?_setList_of_not_mem ρ_syms _ fun hm => by
      obtain ⟨id, hid, heq⟩ := List.mem_map.mp hm
      simp only [List.mem_map] at hid; obtain ⟨id', hid', rfl⟩ := hid
      exact hy id' hid' heq.symm
  refine ⟨fun idx => ?_, fun s hs => ?_, fun id hid => ?_, ?_⟩
  · rw [hnot_back (fun id _ => (backVar_ne_tmpVar id idx).symm),
        hbs.2 _ (fun s _ => (symVar_ne_tmpVar s.σ idx).symm)]
    exact initHLLCEnv_noTmpVars fd arg_hvs idx
  · rw [hnot_back (fun id _ => symVar_ne_backVar s.σ id), hbs.1 s hs]
  · have go_back : ∀ (ρ : HLLCEnv) (ids : List AbsId), ids.Nodup → id ∈ ids →
        (setList ρ (ids.map fun absId => (backVar absId, HLLC.Val.lam (tmpVar 0) (.var (tmpVar 0))))).lookup?
          (backVar id) = some (.lam (tmpVar 0) (.var (tmpVar 0))) := by
      intro ρ ids hnd_i hm_i; induction ids generalizing ρ with
      | nil => cases hm_i
      | cons a ids ih =>
        obtain ⟨ha_not, hnd_ids⟩ := List.nodup_cons.mp hnd_i
        simp only [List.map_cons, setList_cons]
        rcases List.mem_cons.mp hm_i with rfl | htl
        · rw [lookup?_setList_of_not_mem _ _ (fun hm => by
            obtain ⟨_, ha', heq⟩ := List.mem_map.mp hm
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
            exact ha_not ((backVar_inj.mp heq) ▸ hb))]
          simp [HLLCEnv.lookup?_set]
        · exact ih _ hnd_ids htl
    exact go_back ρ_syms absIds hnd_abs hid
  · have hf_p := initHLLCEnv_lookup?_params hnd_p hh_len
    have lift : ∀ {ps : List (Var × Ty)} {hvs : List HLLC.Val},
        List.Forall₂ (fun p hv => ρ_init.lookup? (progVar p.1) = some hv) ps hvs →
        List.Forall₂ (fun x hv => ρ₀.lookup? (progVar x) = some hv) (ps.map Prod.fst) hvs := by
      intro ps hvs h; induction h with
      | nil => exact .nil
      | @cons p hv _ _ hp _ ih =>
        refine .cons ?_ ih
        rw [hnot_back (fun id _ => progVar_ne_backVar p.1 id),
            hbs.2 _ (fun s _ => progVar_ne_symVar p.1 s.σ)]
        exact hp
    exact lift hf_p

private theorem initSym_findSharedLoan_props {fd : FunDecl} {absIds : List AbsId}
    {A_ext A_out : RegionVar → List Val} {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hinit : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in))
    (hA_in : A_in = (absIds.zip fd.regions).map fun (id, r) =>
      { absId := id, regions := [r], vals := A_ext r ++ A_out r })
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out)
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) :
    let Ω₀ := fd.initSymState paramVals A_in
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    (∀ e ∈ paramShrs.flatten, e.ρ ∈ fd.regions) ∧
    (∀ m ∈ muts, m.ρ ∈ fd.regions) ∧
    (∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ) ∧
    (∀ e ∈ paramShrs.flatten, Ω₀.findSharedLoanVal? e.ℓ_out = some (.sym e.σ e.τ)) ∧
    (∀ ℓ w, Ω₀.findSharedLoanVal? ℓ = some w →
      ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ ∧ w = .sym e.σ e.τ) := by
  intro Ω₀ Ω_p
  obtain ⟨hwf₀, hu₀, _⟩ := InitSym.partialWF_and_loanShr hinit
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have he_reg : ∀ e ∈ paramShrs.flatten, e.ρ ∈ fd.regions := fun e he => by
    have hw := (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hregs p hp e.ρ hr
  have hm_reg : ∀ m ∈ muts, m.ρ ∈ fd.regions := fun m hm => by
    have hw := (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := projOutputList_mem_allRegions hparams hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hregs p hp m.ρ hr
  have hv_none : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o →
      ∀ v ∈ vs, ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro τs vs A_o hp; induction hp with
    | nil => nofun
    | cons h₀ _ _ ih =>
      intro v hv ℓ
      exact (List.mem_cons.mp hv).elim (fun h => h ▸ ProjOutput.val_findSharedLoan?_eq_none h₀ ℓ) (fun h => ih v h ℓ)
  have henv_none_of : ∀ {Ω : State} (h : ∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) (ℓ : Loan),
      Ω.findSharedLoanVal? ℓ = Ω.abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) := by
    intro Ω h ℓ
    unfold State.findSharedLoanVal?
    have hn : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none :=
      List.findSome?_eq_none_iff.mpr fun ⟨id, v⟩ hm =>
        h id v ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm) ℓ
    rw [hn]; rfl
  have hΩ₀_env : ∀ id v, Ω₀ id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    intro id v hg ℓ
    rcases InitSym.env_lookup_cases hinit hg with ⟨_, rfl⟩ | ⟨_, _, hm⟩
    · rfl
    · exact hv_none hparams v (List.of_mem_zip hm).2 ℓ
  have hΩp_env : ∀ id v, Ω_p id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none) →
        (∀ p ∈ ps, ∀ ℓ, p.2.findSharedLoan? ℓ = none) →
        ∀ id v, (Ω.bindVars ps) id = some v → ∀ ℓ, v.findSharedLoan? ℓ = none := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' ℓ => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _) ℓ
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg' ℓ
    exact go (State.empty.pushAbsList A_in) _ (fun id v hg => by simp [State.pushAbsList_apply, State.empty_apply] at hg)
      (fun p hp ℓ => hv_none hparams p.2 (List.of_mem_zip hp).2 ℓ)
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : Ω₀.abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  have hA_eq_Ω₀ : ∀ ℓ, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩ₀_env ℓ, hΩ₀_abs]
  have hΩp_eq_Ω₀ : ∀ ℓ, Ω_p.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ :=
    fun ℓ => by rw [henv_none_of hΩp_env ℓ, hΩp_abs, hA_eq_Ω₀ ℓ]
  refine ⟨he_reg, hm_reg, hΩp_eq_Ω₀, hA_eq_Ω₀, fun e he => ?_, fun ℓ w hfind => ?_⟩
  · have hr_m := he_reg e he
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr_m
    have hidx_a : idx < absIds.length := hlen_abs.symm ▸ hidx
    let A_r : RegionAbs := { absId := absIds[idx]'hidx_a, regions := [e.ρ], vals := A_ext e.ρ ++ A_out e.ρ }
    have hA_mem : A_r ∈ Ω₀.abs := by
      rw [hΩ₀_abs, hA_in]
      have hz := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip]; omega)
      refine List.mem_map.mpr ⟨(absIds[idx]'hidx_a, e.ρ), ?_, rfl⟩
      simpa [List.getElem_zip, hr_eq] using hz
    have hw_mem : Val.loanShr e.ℓ_out (.sym e.σ e.τ) ∈ A_r.vals :=
      List.mem_append_right _ ((hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩))
    obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem hw_mem
    have hlook : Ω₀.lookup (.abs A_r.absId j) = some (.loanShr e.ℓ_out (.sym e.σ e.τ)) := by
      have hfind_abs : Ω₀.findAbs? A_r.absId = some A_r :=
        list_find?_unique_key RegionAbs.absId hwf₀.allUniqueAbs hA_mem
      simp [State.lookup, hfind_abs, hj, hw_eq]
    exact State.findSharedLoanVal?_of_lookup_loanShr (hu₀ e.ℓ_out) hlook (hwf₀.allUniqueAbs.uniqueAbsIn _)
  · rw [← hA_eq_Ω₀ ℓ] at hfind
    obtain ⟨_, A, _, hA_eq, hAf, _⟩ := List.findSome?_eq_some_iff.mp hfind
    have hAm : A ∈ A_in := by rw [hA_eq]; simp
    obtain ⟨_, z, _, hz_eq, hzf, _⟩ := List.findSome?_eq_some_iff.mp hAf
    have hzm : z ∈ A.vals := by rw [hz_eq]; simp
    rw [hA_in] at hAm
    obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hAm
    rcases List.mem_append.mp hzm with hz_e | hz_o
    · rcases (hb.ext_mem r z).mp hz_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.findSharedLoan?] at hzf
    · rcases (hb.out_mem r z).mp hz_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [Val.findSharedLoan?] at hzf
        by_cases hl : e.ℓ_out == ℓ
        · simp only [hl, ↓reduceIte, Option.some.injEq] at hzf
          exact ⟨e, he, beq_iff_eq.mp hl, hzf.symm⟩
        · simp [hl] at hzf
      · simp [Val.findSharedLoan?] at hzf

private theorem initSym_ownState_params {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {A_ext A_out : RegionVar → List Val}
    {paramVals : List Val} {A_in : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    (hinit : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in))
    (hA_in : A_in = (absIds.zip fd.regions).map fun (id, r) =>
      { absId := id, regions := [r], vals := A_ext r ++ A_out r })
    (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hb : InitParamsBundle fd.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hregs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions)
    {paramBlocks : List PL.BlockId} {ρ₀ : HLLCEnv}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_len : arg_llbcs.length = fd.params.length)
    (hh_len : arg_hvs.length = fd.params.length)
    (hnoTmp : ρ₀.NoTmpVars)
    (hsym_ρ : ∀ s ∈ syms, ρ₀.lookup? (symVar s.σ) = some s.hv)
    (hback_ρ : ∀ id ∈ absIds, ρ₀.lookup? (backVar id) = some (.lam (tmpVar 0) (.var (tmpVar 0))))
    (hpar_ρ : List.Forall₂ (fun x hv => ρ₀.lookup? (progVar x) = some hv) (fd.params.map Prod.fst) arg_hvs)
    (halloc : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv),
      (∀ m ∈ muts, L m.ℓ_out = m.ℓ_pl) →
      (∀ e ∈ paramShrs.flatten, L e.ℓ_out = e.ℓ_pl ∧ S e.ℓ_out = some (e.u_pl, e.hv)) →
      (∀ s ∈ syms, ρ.lookup? (symVar s.σ) = some s.hv) →
      rawShrTokBag (GF := GF) (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        ([∗list] q ∈ paramShrs.zip (paramVals.zip (arg_llbcs.zip arg_hvs)),
          OwnValLoanFrac L S ρ (shrOutHalfFold q.1) FracMap.empty q.2.1 q.2.2.1 q.2.2.2) ∗
        ([∗list] e ∈ paramShrs.flatten, optShrTok L S e.ℓ_out (some e.q.half.toShrFrac))) :
    let shrs := paramShrs.flatten
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)
    ∃ fracsEnv_p,
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗
        ([∗list] q ∈ paramBlocks.zip arg_llbcs, (q.1 ↦var q.2)) -∗
        rawShrTokBag (shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
        OwnStateWith E prog_hllc (initLoanMap muts shrs) (initShrCtx shrs) (fun _ => none)
          (bindBMap (fun _ => none) ((fd.params.map Prod.fst).zip paramBlocks))
          fracsEnv_p (fun _ => FracMap.empty)
          (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
          (shrOutHalfFold shrs) (shrExtFullFold shrs) (shrs.map InitShrLeaf.ℓ_out)
          (initLoanExt muts shrs) (initShrExt shrs) Ω_p ρ₀ := by
  intro shrs Ω_p
  obtain ⟨hwf₀, _, _⟩ := InitSym.partialWF_and_loanShr hinit
  have hnd_vars := InitSym.nodup_vars hinit
  have hnd_p : (fd.params.map Prod.fst).Nodup := by
    simp only [List.nodup_cons, List.nodup_append] at hnd_vars; exact hnd_vars.2.1
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have hnd_reg := InitSym.nodup_regions hinit
  have hv_len : paramVals.length = fd.params.length := InitSym.params_length hinit
  obtain ⟨he_reg, hm_reg, hΩp_eq_Ω₀, _, hfind_out, hfind_inv⟩ :=
    initSym_findSharedLoan_props hinit hA_in hparams hb hregs
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree (fun ℓ hc => (hdisjExt ℓ hc).2)
  obtain ⟨hfold_out, Habs_own⟩ := initAbsList_own (GF := GF) (E := E) (prog_hllc := prog_hllc)
    hb (fun ℓ hc => (hdisjExt ℓ hc).2) hlen_abs hnd_abs hnd_reg he_reg hback_ρ
  have hΩp_abs : Ω_p.abs = A_in := by simp [Ω_p, State.pushAbsList, State.empty]
  have hΩ₀_abs : (fd.initSymState paramVals A_in).abs = A_in := FunDecl.initSymState_abs fd paramVals A_in
  obtain ⟨fe_p, hfe_p, hfle_p, Henv_own⟩ := bindVars_ownIdEntries (GF := GF)
    (L := initLoanMap muts shrs) (S := initShrCtx shrs) (ρ := ρ₀)
    (uMap := fun _ => none) (bMap := fun _ => none) (fracsEnv := fun _ => FracMap.empty)
    (Ω := State.empty.pushAbsList A_in)
    hnd_p (by simpa using hb_len) (by simpa using hb.len_shrs)
    (by simpa using hv_len) (by simpa using hl_len) (by simpa using hh_len)
    (fun _ _ => rfl) hpar_ρ
  have hfe_empty : foldEnvFrac (State.empty.pushAbsList A_in).env (fun _ => FracMap.empty) = FracMap.empty := rfl
  rw [hfe_empty] at hfle_p; rw [hfe_empty, FracMap.add_empty] at hfe_p
  have hfind_mem : ∀ {xs : List InitShrLeaf} (key : InitShrLeaf → Loan) {ℓ : Loan} {x : InitShrLeaf},
      xs.find? (fun e => key e == ℓ) = some x → x ∈ xs ∧ key x = ℓ := by
    intro xs key ℓ x hf; induction xs with
    | nil => simp at hf
    | cons y ys ih =>
      simp only [List.find?_cons] at hf
      cases hy : key y == ℓ <;> simp only [hy] at hf
      · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
      · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
  have hΩp_env_mem : ∀ {id v}, Ω_p id = some v → v ∈ paramVals := by
    have go : ∀ (Ω : State) (ps : List (Var × Val)),
        (∀ id v, Ω id = some v → v ∈ paramVals) →
        (∀ p ∈ ps, p.2 ∈ paramVals) →
        ∀ id v, (Ω.bindVars ps) id = some v → v ∈ paramVals := by
      intro Ω ps hΩ hps; induction ps generalizing Ω with
      | nil => exact hΩ
      | cons p ps ih =>
        rcases p with ⟨x, u⟩
        refine ih (Ω.set (.var x) u) (fun id' w' hg' => ?_) (fun q hq => hps q (.tail _ hq))
        by_cases hx : id' = .var x
        · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _)
        · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg'
    intro id v hg
    exact go (State.empty.pushAbsList A_in) _
      (fun _ _ h => by simp [State.pushAbsList_apply, State.empty_apply] at h)
      (fun p hp => (List.of_mem_zip hp).2) id v hg
  have hv_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
    have go_one : ∀ {τ v A_o}, ProjOutput State.empty τ v A_o → ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
      intro τ v A_o h₀ ℓ; induction h₀ <;> simp_all [Val.containsLoanShr, Val.containsLoanMut]
    have go : ∀ {τs vs A_o}, ProjOutputList State.empty τs vs A_o → ∀ v ∈ vs, ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false := by
      intro τs vs A_o hp; induction hp with
      | nil => nofun
      | cons h₀ _ _ ih =>
        intro v hv ℓ
        exact (List.mem_cons.mp hv).elim (fun h => h ▸ go_one h₀ ℓ) (fun h => ih v h ℓ)
    exact go hparams
  have hA_mem_of_reg : ∀ {r : RegionVar}, r ∈ fd.regions →
      ∃ id_r, ({ absId := id_r, regions := [r], vals := A_ext r ++ A_out r } : RegionAbs) ∈ Ω_p.abs := by
    intro r hr
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
    have hidx_a : idx < absIds.length := hlen_abs.symm ▸ hidx
    refine ⟨absIds[idx]'hidx_a, ?_⟩
    rw [hΩp_abs, hA_in]
    have hz := List.getElem_mem (l := absIds.zip fd.regions) (n := idx) (by simp [List.length_zip]; omega)
    refine List.mem_map.mpr ⟨(absIds[idx]'hidx_a, r), ?_, rfl⟩
    simpa [List.getElem_zip, hr_eq] using hz
  have hft_eq : FracMap.add (shrOutHalfFold shrs)
      (FracMap.add (foldEnvFrac Ω_p.env fe_p)
        (foldAbsFrac Ω_p.abs (initFracsOut shrs absIds fd.regions))) =
      FracMap.add (shrOutHalfFold shrs) (FracMap.add (shrOutHalfFold shrs) (shrExtFullFold shrs)) := by
    rw [hfe_p, hΩp_abs, hA_in, hfold_out]
  refine ⟨fe_p, ?_⟩
  iintro #Hinv Hbvs Hraw
  icases halloc (initLoanMap muts shrs) (initShrCtx shrs) ρ₀
    (fun m hm => (hmap_m m hm).1)
    (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1⟩)
    hsym_ρ $$ Hraw with ⟨Hlfs, Htoks⟩
  ihave Hpool := shrPool_from_list hb.shrs_out_nodup $$ Htoks
  ihave Henv₀ : ([∗map] id ↦ v ∈ (State.empty.pushAbsList A_in).env,
      OwnIdEntry (GF := GF) (initLoanMap muts shrs) (initShrCtx shrs) ρ₀
        (fun _ => none) (fun _ => none) (fun _ => FracMap.empty) (fun _ => FracMap.empty) id v) $$ []
  · have hemp : (State.empty.pushAbsList A_in).env = (∅ : Env) := rfl
    rw [hemp]
    iapply (BI.BigSepM.bigSepM_empty (PROP := IProp GF) (M := StateF)).mpr
    ipureintro; trivial
  ihave Henv := Henv_own $$ Henv₀ Hbvs Hlfs
  ihave Habs := Habs_own
  unfold OwnStateWith
  isplitl []
  · ipureintro
    rw [hft_eq]
    dsimp only [shrs]
    have hdisj_eo : ∀ e ∈ paramShrs.flatten, ∀ e' ∈ paramShrs.flatten, e.ℓ_ext ≠ e'.ℓ_out := fun e he e' he' h =>
      (hdisjExt e.ℓ_ext ⟨e.ρ, .borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
        by simp [Val.containsLoan]⟩).2
        (h ▸ ⟨e'.ρ, .loanShr e'.ℓ_out (.sym e'.σ e'.τ), (hb.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩),
          by simp [Val.containsLoan]⟩)
    have hcls_mem : ∀ {ℓ}, Ω_p.containsLoanShr ℓ → ∃ e ∈ paramShrs.flatten, e.ℓ_out = ℓ := by
      rintro ℓ (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
      · rw [(hv_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
      · rw [hΩp_abs, hA_in] at hA; obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hwc
        · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · simp only [Val.containsLoanShr, Bool.or_false, beq_iff_eq] at hwc; exact ⟨e, he, hwc.symm⟩
          · simp [Val.containsLoanShr] at hwc
    have hft_out : ∀ e ∈ paramShrs.flatten,
        FracMap.add (shrOutHalfFold paramShrs.flatten)
          (FracMap.add (shrOutHalfFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)) e.ℓ_out =
          some e.q.toShrFrac := fun e he => by
      have hf_o := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
      have hf_e : paramShrs.flatten.find? (fun x => x.ℓ_ext == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun x hx hc => hdisj_eo x hx e he (beq_iff_eq.mp hc)
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup, hf_o, hf_e]
      simp [optQpAdd]
    have hft_ext : ∀ e ∈ paramShrs.flatten,
        FracMap.add (shrOutHalfFold paramShrs.flatten)
          (FracMap.add (shrOutHalfFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)) e.ℓ_ext =
          some e.q.toShrFrac := fun e he => by
      have hf_e := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
      have hf_o : paramShrs.flatten.find? (fun x => x.ℓ_out == e.ℓ_ext) = none :=
        List.find?_eq_none.mpr fun x hx hc => hdisj_eo e he x hx (beq_iff_eq.mp hc).symm
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup, hf_o, hf_e]
      simp [optQpAdd]
    refine ⟨hnoTmp, by rw [hΩp_abs, ← hΩ₀_abs]; exact hwf₀.allUniqueAbs, hb.shrs_out_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ hs; rw [shrOutHalfFold_apply hb.shrs_out_nodup] at hs
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | none => rw [hf] at hs; simp at hs
      | some e => obtain ⟨hm, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf; exact heq ▸ List.mem_map_of_mem hm
    · intro ℓ hcls; obtain ⟨e, he, rfl⟩ := hcls_mem hcls
      rw [shrOutHalfFold_apply hb.shrs_out_nodup, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he]
      exact optFracIsPos_some_toShrFrac e.q.half
    · rintro ℓ ⟨id, v, hg, hc⟩; rw [(hv_no_ls v (hΩp_env_mem hg) ℓ).1] at hc; cases hc
    · intro ℓ A hA hc
      obtain ⟨e, he, rfl⟩ := hcls_mem (.inr ⟨A, hA, hc⟩)
      rw [hft_out e he]
      dsimp only [initFracsReq]
      cases initRegionOf absIds fd.regions A.absId with
      | none => trivial
      | some r =>
        dsimp only
        have hnd_r : ((paramShrs.flatten.filter (fun x => x.ρ == r)).map InitShrLeaf.ℓ_out).Nodup :=
          (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
        rw [shrOutFullFold_apply hnd_r]
        cases hf : (paramShrs.flatten.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_out == e.ℓ_out) with
        | none => trivial
        | some e' =>
          obtain ⟨hm_f, heq⟩ := hfind_mem InitShrLeaf.ℓ_out hf
          have he' : e' = e := by
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup (List.mem_filter.mp hm_f).1
            rw [heq, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he] at h1
            exact Option.some.inj h1.symm
          subst he'; exact optQpLe_refl _
    · intro ℓ q hqt
      rw [shrExtFullFold_apply hb.shrs_ext_nodup] at hqt
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
      | none => rw [hf] at hqt; simp at hqt
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hqt; subst hqt
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
        obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (he_reg e he)
        have hcbr : Ω_p.containsBorrowShrRes e.ℓ_ext := .inr ⟨_, hA_m, List.any_eq_true.mpr
          ⟨.borrowShr e.ℓ_ext e.τ, List.mem_append_left _ ((hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
            by simp [Val.containsBorrowShrRes]⟩⟩
        exact ⟨hcbr, fun hcls => by obtain ⟨e', he', heq⟩ := hcls_mem hcls; exact hdisj_eo e he e' he' heq.symm,
          hft_ext e he⟩
    · intro ℓ hs
      rw [FracMap.add_apply, FracMap.add_apply, shrOutHalfFold_apply hb.shrs_out_nodup,
        shrExtFullFold_apply hb.shrs_ext_nodup] at hs
      cases hfo : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | some e => obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_out hfo; simp [(hmap_s e he).2.2.2.2.1]
      | none =>
        cases hfe : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
        | some e => obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hfe; simp [(hmap_s e he).2.2.2.2.2.1]
        | none => rw [hfo, hfe] at hs; simp [optQpAdd] at hs
    · intro ℓ v_shr hfv
      rw [hΩp_eq_Ω₀] at hfv
      obtain ⟨e, he, rfl, rfl⟩ := hfind_inv ℓ v_shr hfv
      obtain ⟨_, hplain, hsize, hsym_m⟩ := hb.shr_plain e he
      obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
      injection hp with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
      refine ⟨e.u_pl, e.hv, (hmap_s e he).2.2.2.2.1, hplain.hasNoLoanShr, ?_⟩
      dsimp only [ValMatchesLLBC]
      exact ⟨h1.symm ▸ h4.symm ▸ hsym_ρ s hs, hplain, hsize⟩
    · intro ℓ u_pl hv_s hqt hS
      rw [shrExtFullFold_apply hb.shrs_ext_nodup] at hqt
      have hfe_none : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) = none := by
        cases h : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) <;> simp_all
      dsimp only [initShrCtx, initShrExt] at hS
      rw [hfe_none] at hS; dsimp only [Option.map] at hS
      cases hfo : paramShrs.flatten.find? (fun x => x.ℓ_out == ℓ) with
      | none => rw [hfo] at hS; simp at hS
      | some e =>
        rw [hfo] at hS; dsimp only [Option.map] at hS
        injection hS with hS'; injection hS' with hu_eq hhv_eq; subst hu_eq hhv_eq
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_out hfo
        obtain ⟨_, _, _, hsym_m⟩ := hb.shr_plain e he
        obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
        injection hp with h1 h2; injection h2 with _ h3; injection h3 with _ h4
        have hl_e : ρ₀.lookup? (symVar e.σ) = some e.hv := by rw [← h1, ← h4]; exact hsym_ρ s hs
        exact ⟨.sym e.σ e.τ, (hΩp_eq_Ω₀ e.ℓ_out).trans (hfind_out e he), by rw [← hl_e]; exact EvalVal.sym e.σ e.τ⟩
    · intro ℓ ℓ_pl hLe
      have hfind_mut : ∀ {xs : List InitMutLeaf} {ℓ' : Loan} {x : InitMutLeaf},
          xs.find? (fun m => m.ℓ_ext == ℓ') = some x → x ∈ xs ∧ x.ℓ_ext = ℓ' := by
        intro xs ℓ' x hf; induction xs with
        | nil => simp at hf
        | cons y ys ih =>
          simp only [List.find?_cons] at hf
          cases hy : y.ℓ_ext == ℓ' <;> simp only [hy] at hf
          · obtain ⟨hm, heq⟩ := ih hf; exact ⟨.tail _ hm, heq⟩
          · cases hf; exact ⟨.head _, beq_iff_eq.mp hy⟩
      have hno_mut : ∀ {ℓ'}, AbsMap.containsLoan A_ext ℓ' → ¬ Ω_p.containsLoanShr ℓ' ∧ ¬ Ω_p.containsLoanMut ℓ' := by
        intro ℓ' hc_e
        refine ⟨fun hcls => ?_, ?_⟩
        · obtain ⟨e', he', rfl⟩ := hcls_mem hcls
          exact (hdisjExt _ hc_e).2 ⟨e'.ρ, .loanShr e'.ℓ_out (.sym e'.σ e'.τ),
            (hb.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩), by simp [Val.containsLoan]⟩
        · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
          · rw [(hv_no_ls v (hΩp_env_mem hg) ℓ').2] at hc; cases hc
          · rw [hΩp_abs, hA_in] at hA; obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            rcases List.mem_append.mp hw with hw_e | hw_o
            · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
                simp [Val.containsLoanMut] at hwc
            · exact (hdisjExt _ hc_e).2 ⟨r, w, hw_o, Val.containsLoan_of_containsLoanMut hwc⟩
      dsimp only [initLoanExt] at hLe
      cases hfm : muts.find? (fun x => x.ℓ_ext == ℓ) with
      | some m =>
        rw [hfm, Option.some.injEq] at hLe; subst hLe
        obtain ⟨hm, rfl⟩ := hfind_mut hfm
        obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (hm_reg m hm)
        have hc_e : AbsMap.containsLoan A_ext m.ℓ_ext :=
          ⟨m.ρ, .borrowMut m.ℓ_ext (.ignored m.τ), (hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
            by simp [Val.containsLoan]⟩
        have hcl : Ω_p.containsLoan m.ℓ_ext := .inr ⟨_, hA_m, List.any_eq_true.mpr
          ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
            List.mem_append_left _ ((hb.ext_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)),
            by simp [Val.containsLoan]⟩⟩
        exact ⟨hcl, (hno_mut hc_e).1, (hno_mut hc_e).2, (hmap_m m hm).2.1⟩
      | none =>
        rw [hfm] at hLe
        cases hfs : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
        | none => rw [hfs] at hLe; simp at hLe
        | some e =>
          rw [hfs, Option.map_some, Option.some.injEq] at hLe; subst hLe
          obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hfs
          obtain ⟨id_r, hA_m⟩ := hA_mem_of_reg (he_reg e he)
          have hc_e : AbsMap.containsLoan A_ext e.ℓ_ext :=
            ⟨e.ρ, .borrowShr e.ℓ_ext e.τ, (hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
              by simp [Val.containsLoan]⟩
          have hcl : Ω_p.containsLoan e.ℓ_ext := .inr ⟨_, hA_m, List.any_eq_true.mpr
            ⟨.borrowShr e.ℓ_ext e.τ,
              List.mem_append_left _ ((hb.ext_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
              by simp [Val.containsLoan]⟩⟩
          exact ⟨hcl, (hno_mut hc_e).1, (hno_mut hc_e).2, (hmap_s e he).2.1⟩
    · intro ℓ us hSe
      dsimp only [initShrExt] at hSe
      cases hf : paramShrs.flatten.find? (fun x => x.ℓ_ext == ℓ) with
      | none => rw [hf] at hSe; simp at hSe
      | some e =>
        rw [hf, Option.map_some, Option.some.injEq] at hSe; subst hSe
        obtain ⟨he, rfl⟩ := hfind_mem InitShrLeaf.ℓ_ext hf
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, hf]
        exact ⟨rfl, (hmap_s e he).2.2.2.2.2.1⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]; · iexact Henv
  isplitl [Habs]; · rw [hΩp_abs, hA_in]; iexact Habs
  · iexact Hpool

private theorem initSymState_eq_pushAbs_first (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    fd.initSymState paramVals A_in =
      ((((State.empty.pushAbsList A_in).bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)) := by
  have push_set : ∀ (Ω : State) (id : Ident) (v : Val),
      (Ω.set id v).pushAbsList A_in = (Ω.pushAbsList A_in).set id v := fun _ _ _ => rfl
  have push_bv : ∀ (Ω : State) (ps : List (Var × Val)),
      (Ω.bindVars ps).pushAbsList A_in = (Ω.pushAbsList A_in).bindVars ps := by
    intro Ω ps; induction ps generalizing Ω with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨x, v⟩; exact ih (Ω.set (.var x) v)
  have push_bb : ∀ (Ω : State) (ls : List (Var × Ty)),
      (Ω.bindBotVars ls).pushAbsList A_in = (Ω.pushAbsList A_in).bindBotVars ls := by
    intro Ω ls; induction ls generalizing Ω with
    | nil => rfl
    | cons p ls ih => rcases p with ⟨x, τ⟩; exact ih (Ω.set (.var x) (.bot τ))
  dsimp only [FunDecl.initSymState]
  rw [push_set, push_bb, push_bv]

private theorem bMap_entry_matches_calleeEnv {fd : LLBC.FunDecl}
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hnd : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup)
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_len : localBlocks'.length = fd.locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    let fd_sym := toSymbolicFunDecl fd
    let bMap_p := bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks)
    let bMap_pl := bindBMap bMap_p ((fd_sym.locals.map Prod.fst).zip localBlocks')
    let bMap := fun x' => if x' == fd_sym.retVar then some retBlock else bMap_pl x'
    EnvMatchesBMap bMap calleeEnv := by
  intro fd_sym bMap_p bMap_pl bMap x bi hbx
  have hcomp_p : (PL.compileFunDecl fd).params = fd_sym.params.map Prod.fst := by
    simp [PL.compileFunDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hcomp_r : (PL.compileFunDecl fd).retVar = fd_sym.retVar := rfl
  have hcomp_l : (PL.compileFunDecl fd).locals.map Prod.fst = fd_sym.locals.map Prod.fst := by
    simp [PL.compileFunDecl, PL.compileVarDecl, fd_sym, toSymbolicFunDecl, toSymbolicVarTy, List.map_map, Function.comp_def]
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hb_len' : paramBlocks.length = (fd_sym.params.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hb_len]
  have hl_len' : localBlocks'.length = (fd_sym.locals.map Prod.fst).length := by simp [fd_sym, toSymbolicFunDecl, hl_len]
  rw [hcomp_p, hcomp_r, hcomp_l] at hnd henv
  have hnd_list : (((fd_sym.params.map Prod.fst).zip paramBlocks ++
      (fd_sym.retVar, retBlock) :: (fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst).Nodup := by
    simpa [List.map_append, hfst_zip hb_len', hfst_zip hl_len'] using hnd
  rw [henv x, ← bindBMap_eq_lookupVarBlock hnd_list x]
  rw [bindBMap_append, bindBMap]
  dsimp only [bMap, bMap_pl, bMap_p] at hbx
  have hret_not_l : fd_sym.retVar ∉ ((fd_sym.locals.map Prod.fst).zip localBlocks').map Prod.fst := by
    rw [hfst_zip hl_len']
    simp only [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1
  have hcomm : ∀ (bm : Var → Option PL.BlockId) (qs : List (Var × PL.BlockId)),
      fd_sym.retVar ∉ qs.map Prod.fst →
      bindBMap (fun y => if y == fd_sym.retVar then some retBlock else bm y) qs x =
        if x == fd_sym.retVar then some retBlock else bindBMap bm qs x := by
    intro bm qs hnot; induction qs generalizing bm with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨y, b⟩
      have hy_ne : y ≠ fd_sym.retVar := fun h => hnot (h ▸ .head _)
      simp only [bindBMap]
      have hfn : (fun x' => if x' == y then some b else if x' == fd_sym.retVar then some retBlock else bm x') =
          (fun x' => if x' == fd_sym.retVar then some retBlock else if x' == y then some b else bm x') := by
        funext x'
        by_cases hr : x' == fd_sym.retVar
        · have heq := beq_iff_eq.mp hr; subst heq
          have hny : (fd_sym.retVar == y) = Bool.false := beq_false_of_ne hy_ne.symm
          simp [hny]
        · simp [hr]
      rw [hfn, ih _ (fun hm => hnot (.tail _ hm))]
  rw [hcomm bMap_p _ hret_not_l, hbx]

abbrev entryBMap (fd_sym : FunDecl) (paramBlocks localBlocks' : List PL.BlockId)
    (retBlock : PL.BlockId) : Var → Option PL.BlockId :=
  fun x' => if x' == fd_sym.retVar then some retBlock
    else bindBMap (bindBMap (fun _ => none) ((fd_sym.params.map Prod.fst).zip paramBlocks))
      ((fd_sym.locals.map Prod.fst).zip localBlocks') x'

private theorem initSym_entry_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    {fd_hllc : HLLC.FunDecl} (hfind_hllc : prog_hllc.findFun? i.fnName = some fd_hllc)
    {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val}
    {Ω₀ : State} {e_body : HLLC.Expr}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hregs : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hbody_hllc : fd_hllc.body = initSymWrapHLLC (toSymbolicFunDecl fd) absIds paramVals Ω₀.abs e_body)
    (hparams_hllc : fd_hllc.params = (toSymbolicFunDecl fd).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = i.arg_pls.length)
    (hl_len : localBlocks'.length = (PL.compileFunDecl fd).locals.length)
    (henv : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd).params.zip paramBlocks ++
        ((PL.compileFunDecl fd).retVar, retBlock) ::
          ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗
      funSpecPre E i -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) ={E}=∗
      ∃ (muts : List InitMutLeaf) (paramShrs : List (List InitShrLeaf)) (syms : List InitSymLeaf)
          (A_out : RegionVar → List Val) (ρ₀ : HLLCEnv),
        ⌜InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs i.shrArgs
            muts paramShrs syms ∧
          (∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) ∧
          EnvMatchesBMap (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock) calleeEnv ∧
          ReorgWF Ω₀ ρ₀⌝ ∗
        OwnStateFrameAt E prog_hllc (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
          (shrExtFullFold paramShrs.flatten)
          (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₀ ρ₀ ∗
        HLLC.Iris.wpM E prog_hllc (e_body.substMany ρ₀) i.Ψ_hllc := by
  let fd_sym := toSymbolicFunDecl fd
  let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
  obtain ⟨_, _, hnd_pl⟩ := InitSym.nodup_plCompileFunDecl hinit
  have hlen_p_sym : fd_sym.params.length = fd.params.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_l_sym : fd_sym.locals.length = fd.locals.length := by simp [fd_sym, toSymbolicFunDecl]
  have hlen_pls : i.arg_pls.length = fd_sym.params.length := by
    dsimp only [fd_sym]; rw [← hi_fd]; exact i.hlen_pls
  have hb_len_f : paramBlocks.length = fd.params.length := hb_len.trans (hlen_pls.trans hlen_p_sym)
  have hl_len_f : localBlocks'.length = fd.locals.length := by
    simpa [PL.compileFunDecl] using hl_len
  have hbmap_env : EnvMatchesBMap bMap calleeEnv :=
    bMap_entry_matches_calleeEnv hnd_pl hb_len_f hl_len_f henv
  obtain ⟨hwf₀, hu₀, hclean₀⟩ := InitSym.partialWF_and_loanShr hinit
  obtain ⟨henv_bor₀, hshr_bor₀⟩ := InitSym.borrowsHaveLoan hinit hregs
  cases hinit with
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions =>
    rename_i A_out A_in
    have h_init : InitSym fd_sym absIds A_ext paramVals (fd_sym.initSymState paramVals A_in) :=
      .mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions
    iintro #Hinv Hpre Hret_sz Hret_sl Hblocks
    unfold funSpecPre
    icases Hpre with ⟨%u_anons, ⟨%hl_len, %hh_len, %hu_len, %htm, %hsm⟩, Hanons, Hraw, Hwp⟩
    rw [hi_fd] at hl_len hh_len hu_len htm hsm
    obtain ⟨muts, paramShrs, syms, hb, halloc⟩ :=
      InitParamsBundle.exists_of_projOutputList (GF := GF) hext hparams hl_len hh_len htm hsm
    obtain ⟨_, _, _, hA_eq_Ω₀, hfind_out, hfind_inv⟩ :=
      initSym_findSharedLoan_props h_init hA_in hparams hb hregs
    have hexp : ∀ e ∈ paramShrs.flatten,
        (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
          some (.sym e.σ e.τ) := fun e he => by
      rw [FunDecl.initSymState_abs, hA_eq_Ω₀ e.ℓ_out]; exact hfind_out e he
    have hnd_p : (fd_sym.params.map Prod.fst).Nodup := by
      simp only [List.nodup_cons, List.nodup_append] at hnodupVars; exact hnodupVars.2.1
    let ρ_init := initHLLCEnv fd_sym i.arg_hvs
    let ρ_syms := (((fd_sym.params.map Prod.fst).zip paramVals).zip i.arg_hvs).foldl
      (fun acc (p, hv) => bindValSymsEnv (p.2.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv acc) ρ_init
    let ρ₀ := setList ρ_syms (absIds.map fun absId => (backVar absId, .lam (tmpVar 0) (.var (tmpVar 0))))
    obtain ⟨hnoTmp, hsym_ρ, hback_ρ, hpar_ρ⟩ := initSym_rho0_props hb hnd_p hnodupAbs hh_len hexp
    have hnoLoan_args : ∀ v ∈ i.arg_llbcs, v.hasOuterLoan = Bool.false := by
      intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
      have hidx_p : idx < fd_sym.params.length := hl_len ▸ hidx
      have hidx_h : idx < i.arg_hvs.length := hh_len.trans hl_len.symm ▸ hidx
      have hfor_get : ∀ {α β} {R : α → β → Prop} {xs : List α} {ys : List β},
          List.Forall₂ R xs ys → ∀ k (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k] := by
        intro α β R xs ys hf; induction hf with
        | nil => intro k hk; cases hk
        | cons hr _ ih => intro k hk hy; cases k with | zero => exact hr | succ k => exact ih k _ _
      have htm_k := hfor_get htm idx hidx_p (by simp [List.length_zip]; omega)
      simp only [List.getElem_zip] at htm_k
      exact htm_k.hasOuterLoan_false
    icases (PL.Iris.ownBlocks_append _ _).mp $$ Hblocks with ⟨Hp_blocks, Hl_blocks⟩
    imod (register_param_blocks hsub hb_len (hl_len.trans hlen_pls.symm) (hu_len.trans hlen_pls.symm)
      hnoLoan_args) $$ Hinv Hp_blocks Hanons with Hp_vars
    have hcomp_l_eq : (PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 PL.Cell.bot) =
        fd.locals.map (fun p => List.replicate p.2.sizeof PL.Cell.bot) := by
      simp [PL.compileFunDecl, PL.compileVarDecl, List.map_map, Function.comp_def]
    irevert Hl_blocks; rw [hcomp_l_eq]; iintro Hl_blocks
    imod (register_bot_blocks hsub hl_len_f) $$ Hinv Hl_blocks with Hl_vars
    have hret_ty_eq : toLLBCTy fd_sym.retTy = fd.retTy := toLLBCTy_toSymbolicTy_eq fd.retTy
    irevert Hret_sz Hret_sl; rw [← hret_ty_eq]; iintro Hret_sz Hret_sl
    imod (LLBC.Iris.llbcInv_register_block_bot (τ := toLLBCTy fd_sym.retTy) hsub) $$
      Hinv Hret_sz Hret_sl with Hret_var
    obtain ⟨fe_p, Hst_p_ent⟩ := initSym_ownState_params (GF := GF) (E := E) (prog_hllc := prog_hllc)
      h_init hA_in hparams hdisjExtParams hb hregs (hb_len_f.trans hlen_p_sym.symm) hl_len hh_len
      hnoTmp hsym_ρ hback_ρ hpar_ρ halloc
    ihave Hst_p := Hst_p_ent $$ Hinv Hp_vars Hraw
    let Ω_p := (State.empty.pushAbsList A_in).bindVars ((fd_sym.params.map Prod.fst).zip paramVals)
    have hnd_loc : (fd_sym.locals.map Prod.fst).Nodup := by
      have h := hnodupVars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.1
    have hdisj_pl : ∀ x ∈ fd_sym.params.map Prod.fst, ∀ y ∈ fd_sym.locals.map Prod.fst, x ≠ y := by
      have h := hnodupVars; simp only [List.nodup_cons, List.nodup_append] at h; exact h.2.2.2
    have hnone_loc : ∀ q ∈ fd_sym.locals, Ω_p (.var q.1) = none := fun q hq => by
      dsimp only [Ω_p]
      rw [State.bindVars_apply_of_not_mem _ _ (fun r hr heq => by
        injection heq with heq'
        exact hdisj_pl r.1 (List.of_mem_zip hr).1 q.1 (List.mem_map_of_mem (f := Prod.fst) hq) heq'.symm)]
      rfl
    have hu_p : Ω_p.UniqueLoanShr := fun ℓ => by
      have hu_eq : ∀ {id v}, Ω_p id = some v → v.countLoanShr ℓ = 0 := by
        have go : ∀ (Ω : State) (ps : List (Var × Val)),
            (∀ id v, Ω id = some v → v.countLoanShr ℓ = 0) →
            (∀ p ∈ ps, p.2.countLoanShr ℓ = 0) →
            ∀ id v, (Ω.bindVars ps) id = some v → v.countLoanShr ℓ = 0 := by
          intro Ω ps hΩ hps; induction ps generalizing Ω with
          | nil => exact hΩ
          | cons p ps ih =>
            rcases p with ⟨x, u⟩
            refine ih (Ω.set (.var x) u) (fun id' w' hg' => ?_) (fun r hr => hps r (.tail _ hr))
            by_cases hx : id' = .var x
            · subst hx; rw [State.set_self] at hg'; cases hg'; exact hps (x, u) (.head _)
            · rw [State.set_ne _ _ hx] at hg'; exact hΩ id' w' hg'
        obtain ⟨⟨_, _, hz_p⟩, _, _⟩ := projOutputList_wf_counts hparams hnodupRegions
        intro id v hg
        exact go (State.empty.pushAbsList A_in) _ (fun _ _ h => by simp [State.pushAbsList_apply, State.empty_apply] at h)
          (fun p hp => list_sum_eq_zero_iff.mp (hz_p ℓ).1 _ (List.mem_map_of_mem (List.of_mem_zip hp).2)) id v hg
      have habs_le : absSumCnt (Val.countLoanShr ℓ) Ω_p.abs ≤ 1 := by
        have h : Ω_p.abs = (fd_sym.initSymState paramVals A_in).abs := by simp [Ω_p, State.pushAbsList, State.empty]
        rw [h]; exact (hu₀ ℓ).2.2.1
      exact ⟨fun id v hg => by rw [hu_eq hg]; omega, fun _ id₂ _ v₂ _ _ h₂ _ => hu_eq h₂,
        habs_le, fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hu_eq hg] at hp; omega⟩
    have hl_vars_sym : ∀ (ls : List (LLBC.Var × LLBC.Ty)) (bs : List PL.BlockId),
        ([∗list] q ∈ ls.zip bs, (q.2 ↦var .bot (toLLBCTy (toSymbolicTy q.1.2)))) ⊢@{IProp GF}
        ([∗list] q ∈ (ls.map toSymbolicVarTy).zip bs, (q.2 ↦var .bot (toLLBCTy q.1.2))) := by
      intro ls bs; induction ls generalizing bs with
      | nil => simp only [List.zip_nil_left, List.map_nil]; exact .rfl
      | cons l ls ih =>
        cases bs with
        | nil => simp only [List.zip_nil_right]; exact .rfl
        | cons b bs =>
          simp only [List.map_cons, List.zip_cons_cons, toSymbolicVarTy]
          iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨H0, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [H0]; · iexact H0
          · iapply ih bs $$ Htl
    ihave Hl_vars : ([∗list] q ∈ fd_sym.locals.zip localBlocks', (q.2 ↦var .bot (toLLBCTy q.1.2))) $$ [Hl_vars]
    · dsimp only [fd_sym, toSymbolicFunDecl]
      iapply hl_vars_sym fd.locals localBlocks' $$ Hl_vars
    obtain ⟨fe_pl, lfe_pl, Hreg_l⟩ := ownStateWith_register_bot_list (GF := GF)
      (hl_len_f.trans hlen_l_sym.symm) hnd_loc hnone_loc hu_p
    ihave Hst_pl := Hreg_l $$ Hst_p Hl_vars
    have hnone_ret : (Ω_p.bindBotVars fd_sym.locals) (.var fd_sym.retVar) = none := by
      have hnd_r := hnodupVars; simp only [List.nodup_cons, List.mem_append, not_or] at hnd_r
      rw [State.bindBotVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
        injection heq with h'; exact hnd_r.1.2 (h' ▸ List.mem_map_of_mem (f := Prod.fst) hq))]
      dsimp only [Ω_p]
      rw [State.bindVars_apply_of_not_mem (id := .var fd_sym.retVar) _ _ (fun q hq heq => by
        injection heq with h'; exact hnd_r.1.1 (h' ▸ (List.of_mem_zip hq).1))]
      rfl
    have hu_pl : (Ω_p.bindBotVars fd_sym.locals).UniqueLoanShr := by
      have go : ∀ (Ω : State) (ls : List (Var × Ty)), Ω.UniqueLoanShr → (Ω.bindBotVars ls).UniqueLoanShr := by
        intro Ω ls hu; induction ls generalizing Ω with
        | nil => exact hu
        | cons l ls ih => exact ih _ (fun ℓ => (hu ℓ).of_set_zero_general _ rfl)
      exact go Ω_p fd_sym.locals hu_p
    ihave Hst_all := OwnStateWith.register_block_bot fd_sym.retTy hnone_ret hu_pl $$ Hst_pl Hret_var
    irevert Hst_all; rw [← initSymState_eq_pushAbs_first fd_sym paramVals A_in]; iintro Hst_all
    ihave Hfr : OwnStateFrameAt (GF := GF) E prog_hllc bMap (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        (fd_sym.initSymState paramVals A_in) ρ₀ $$ [Hst_all]
    · unfold OwnStateFrameAt
      iexists (initLoanMap muts paramShrs.flatten), (initShrCtx paramShrs.flatten), (fun _ => none),
        _, _, (initFracsReq paramShrs.flatten absIds fd_sym.regions),
        (initFracsOut paramShrs.flatten absIds fd_sym.regions),
        (shrOutHalfFold paramShrs.flatten), (paramShrs.flatten.map InitShrLeaf.ℓ_out)
      iexact Hst_all
    have habs_sym : ∀ σ τ, (∃ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∃ w ∈ A.vals,
        valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ) := by
      rintro σ τ ⟨A, hA, w, hw, hwc⟩
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [valContainsSymWithTy] at hwc
      · rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hwc
          rcases hwc with ⟨rfl, rfl⟩
          obtain ⟨_, hpl, _, hsym_m⟩ := hb.shr_plain e he
          obtain ⟨s, hs, hp⟩ := List.mem_map.mp hsym_m
          injection hp with h1 h2; injection h2 with _ h3; injection h3 with _ h4
          exact ⟨e.hv, by rw [← h1, ← h4]; exact hsym_ρ s hs, hpl.valHasType_nil⟩
        · simp [valContainsSymWithTy] at hwc
    have habs_nr : ∀ A ∈ (fd_sym.initSymState paramVals A_in).abs, ∀ w ∈ A.vals,
        absValNoNestedRef w = Bool.true := by
      intro A hA w hw
      rw [FunDecl.initSymState_abs, hA_in] at hA
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hw with hw_e | hw_o
      · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      · rcases (hb.out_mem r w).mp hw_o with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    icases ReorgWF.of_frame_and_abs hwf₀ hu₀ hclean₀ (.inr henv_bor₀) hshr_bor₀ habs_sym habs_nr $$
      Hfr with ⟨%hrwf₀, Hfr⟩
    have hwp_eq : HLLC.Iris.wpM E prog_hllc (.call i.fnName (i.arg_hvs.map HLLC.Expr.val)) i.Ψ_hllc =
        HLLC.Iris.wpM E prog_hllc (e_body.substMany ρ₀) i.Ψ_hllc := by
      have hlen_hllc : fd_hllc.params.length = i.arg_hvs.length := by
        rw [hparams_hllc, List.length_map, hh_len]
      have hcall := HLLC.Iris.wpWith_call_vals (MSpecs := HLLC.Iris.HasMagicSpecs.mspecs) (E := E) (prog := prog_hllc) hfind_hllc hlen_hllc i.Ψ_hllc
      have hp_fst : fd_hllc.params.map Prod.fst = fd_sym.params.map (fun p => progVar p.1) := by
        dsimp only [fd_sym]; rw [hparams_hllc, List.map_map]; rfl
      have hnd_pv : (fd_sym.params.map (fun p => progVar p.1)).Nodup := by
        have hm : fd_sym.params.map (fun p => progVar p.1) = (fd_sym.params.map Prod.fst).map progVar := by
          simp [List.map_map, Function.comp_def]
        rw [hm]; exact nodup_map_of_inj (fun _ _ h => progVar_inj.mp h) hnd_p
      have hsub_eq : fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip i.arg_hvs) =
          fd_hllc.body.substMany ρ_init :=
        substMany_congr_lookup fun y _ => by rw [hp_fst]; exact lookup?_zip_eq_setList hnd_pv y
      have hshr_sym : ∀ ℓ w,
          (fd_sym.initSymState paramVals A_in).abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) =
            some w → ∃ σ τ', w = .sym σ τ' := fun ℓ w hw => by
        rw [FunDecl.initSymState_abs, hA_eq_Ω₀ ℓ] at hw
        obtain ⟨e, _, _, rfl⟩ := hfind_inv ℓ w hw
        exact ⟨e.σ, e.τ, rfl⟩
      have hfor_init : List.Forall₂ (fun p hv =>
          ρ_init.lookup? (progVar p.1) = some hv ∧
          ValLiveAgree (p.2.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
          ((fd_sym.params.map Prod.fst).zip paramVals) i.arg_hvs := by
        have h1 := initHLLCEnv_lookup?_params hnd_p hh_len
        have go : ∀ {ps : List (Var × Ty)} {vs : List Val} {A_o : RegionVar → List Val}
            {vls : List LLBC.Val} {hvs : List HLLC.Val},
            ProjOutputList State.empty (ps.map Prod.snd) vs A_o →
            List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps (vls.zip hvs) →
            List.Forall₂ (fun p hv => ρ_init.lookup? (progVar p.1) = some hv) ps hvs →
            vls.length = ps.length → hvs.length = ps.length →
            List.Forall₂ (fun p hv =>
              ρ_init.lookup? (progVar p.1) = some hv ∧
              ValLiveAgree (p.2.expandShrLoans (fd_sym.initSymState paramVals A_in).abs) hv hv)
              ((ps.map Prod.fst).zip vs) hvs := by
          intro ps vs A_o vls hvs hp htm' hl' hvl hhl
          induction ps generalizing vs A_o vls hvs with
          | nil =>
            cases hp
            cases hvs with
            | nil => exact .nil
            | cons _ _ => simp at hhl
          | cons p ps ih =>
            cases vls with | nil => simp at hvl | cons vl vls =>
            cases hvs with | nil => simp at hhl | cons hv hvs =>
            cases hp with | cons hp₀ hp₁ _ =>
            cases htm' with | cons ht₀ ht₁ =>
            cases hl' with | cons hl₀ hl₁ =>
            exact .cons ⟨hl₀, projOutput_valLiveAgree_expandShrLoans _ hp₀ ht₀ hshr_sym⟩
              (ih hp₁ ht₁ hl₁ (Nat.succ.inj hvl) (Nat.succ.inj hhl))
        exact go hparams htm h1 hl_len hh_len
      change HLLC.Iris.wpM E prog_hllc (.call i.fnName (HLLC.Iris.EctxItem.valExprs i.arg_hvs)) i.Ψ_hllc = _
      dsimp only [HLLC.Iris.wpM]
      rw [hcall, hsub_eq, hbody_hllc]
      exact wp_substMany_initSymWrapHLLC fd_sym absIds paramVals _ e_body hfor_init i.Ψ_hllc
    imodintro
    iexists muts, paramShrs, syms, A_out, ρ₀
    isplitl []
    · ipureintro; exact ⟨hb, fun ℓ hc => (hdisjExtParams ℓ hc).2, hbmap_env, hrwf₀⟩
    isplitl [Hfr]; · iexact Hfr
    · rw [← hwp_eq]; iexact Hwp

/-! ## Section 3: Return Epilogue (`finalSym_exit_to_funSpecPost`) -/

private theorem finalContHLLC_hasVar_tmpVar_false (fd : FunDecl) (absIds : List AbsId) (idx : Nat) :
    (finalContHLLC fd absIds).hasVar (tmpVar idx) = Bool.false := by
  have heret : (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
      else HLLC.Expr.var (progVar fd.retVar)).hasVar (tmpVar idx) = Bool.false := by
    cases fd.retTy == .unit <;> simp [HLLC.Expr.hasVar, progVar_ne_tmpVar]
  have hmk : ∀ (ids : List AbsId),
      (mkTupleExpr (ids.map fun id => HLLC.Expr.var (backVar id))).hasVar (tmpVar idx) = Bool.false := by
    intro ids; induction ids with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => simp [mkTupleExpr, HLLC.Expr.hasVar, backVar_ne_tmpVar]
      | cons b tl' => simp [mkTupleExpr, HLLC.Expr.hasVar, backVar_ne_tmpVar]; exact ih
  dsimp only [finalContHLLC]
  cases fd.hasMutSignature with
  | false => exact heret
  | true =>
    cases absIds with
    | nil => exact heret
    | cons a tl => exact Bool.or_eq_false_iff.mpr ⟨heret, hmk (a :: tl)⟩

private theorem optShrTok_of_le {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ : Loan} {r x : Option ShrFrac} (h : optQpLe r x) :
    optShrTok (GF := GF) L S ℓ x ⊢ optShrTok L S ℓ r := by
  rw [← optQpAdd_optQpSub_cancel h]
  iintro H
  icases (optShrTok_split L S ℓ r (optQpSub x r)).mp $$ H with ⟨Hr, _⟩
  iexact Hr

private theorem shrTokBag_list_append {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (L : Loan → LLBC.Loan) (S : ShrCtx) (f : FracMap) (xs ys : List Loan) :
    shrTokBag (GF := GF) L S f (xs ++ ys) ⊣⊢ shrTokBag L S f xs ∗ shrTokBag L S f ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons ℓ xs ih =>
    dsimp only [List.cons_append, shrTokBag]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem shrTokBag_focus_sublist {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f : FracMap} {ls_pool ls_sub : List Loan}
    (hnd_pool : ls_pool.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_sub : ls_sub.Nodup) :
    shrTokBag (GF := GF) L S f ls_pool ⊢ shrTokBag L S f ls_sub := by
  let f_sub : FracMap := fun ℓ => if ℓ ∈ ls_sub then f ℓ else none
  have hmono : ∀ ls, shrTokBag (GF := GF) L S f ls ⊢ shrTokBag L S f_sub ls := fun ls => by
    induction ls with
    | nil => exact .rfl
    | cons ℓ ls ih =>
      dsimp only [shrTokBag, f_sub]
      split
      · exact BI.sep_mono .rfl ih
      · iintro ⟨_, Htl⟩; isplitl []; · (dsimp only [optShrTok]; ipureintro; trivial)
        · iapply ih $$ Htl
  have heq_sub : shrTokBag (GF := GF) L S f_sub ls_sub ⊢ shrTokBag L S f ls_sub := by
    have go : ∀ {xs : List Loan}, (∀ ℓ ∈ xs, ℓ ∈ ls_sub) →
        shrTokBag (GF := GF) L S f_sub xs ⊢ shrTokBag L S f xs := by
      intro xs hxs; induction xs with
      | nil => exact .rfl
      | cons ℓ xs ih =>
        dsimp only [shrTokBag, f_sub]; simp only [hxs ℓ (.head _), ↓reduceIte]
        exact BI.sep_mono .rfl (ih fun ℓ' hm => hxs ℓ' (.tail _ hm))
    exact go fun _ h => h
  have hcov₁ : ∀ ℓ, (f_sub ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
    dsimp only [f_sub] at hs; split at hs; · exact hcov ℓ hs
    · simp at hs
  have hcov₂ : ∀ ℓ, (f_sub ℓ).isSome = Bool.true → ℓ ∈ ls_sub := fun ℓ hs => by
    dsimp only [f_sub] at hs; split at hs; · assumption
    · simp at hs
  exact (hmono ls_pool).trans ((shrTokBag_relist (f := f_sub) hnd_pool hnd_sub hcov₁ hcov₂).1.trans heq_sub)

private theorem retShrFold_apply {es : List RetShrLeaf}
    (hnd : (es.map RetShrLeaf.ℓ_ret).Nodup) (ℓ : Loan) :
    retShrFold es ℓ = ((es.find? (fun e => e.ℓ_ret == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    have hcons : retShrFold (e :: es) ℓ = optQpAdd (FracMap.single e.ℓ_ret e.q.toShrFrac ℓ) (retShrFold es ℓ) := rfl
    rw [hcons, List.find?_cons, FracMap.single_apply]
    by_cases h : e.ℓ_ret == ℓ
    · have heq := beq_iff_eq.mp h; subst heq
      have hnone : es.find? (fun e' => e'.ℓ_ret == e.ℓ_ret) = none :=
        List.find?_eq_none.mpr fun e' he' hc => hnot ((beq_iff_eq.mp hc) ▸ List.mem_map_of_mem he')
      rw [ih hnd_es, hnone]; simp [optQpAdd]
    · have hne : ℓ ≠ e.ℓ_ret := fun he => h (he ▸ beq_self_eq_true _)
      simp [hne, h, ih hnd_es, optQpAdd]

private theorem shrTokAt_map_eq {α : Type} (r : RegionVar) (ρ_of : α → RegionVar)
    (tok_of : α → LLBC.Loan × PosFrac × LLBC.Val) (xs : List α) :
    shrTokAt r (xs.map fun x => (ρ_of x, tok_of x)) =
      (xs.filter (fun x => ρ_of x == r)).map (fun x =>
        let t := tok_of x; (t.1, t.2.1.toShrFrac, t.2.2)) := by
  unfold shrTokAt
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases ρ_of x == r <;> simp [ih]

private theorem exit_shr_in_to_req {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool q_req : FracMap} {es : List RetShrLeaf}
    (hLS : ∀ e ∈ es, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hle : ∀ e ∈ es, optQpLe (q_req e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac))) :
    shrTokBag (GF := GF) L S f_pool (es.map RetShrLeaf.ℓ_ret) ∗
      rawShrTokBag (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag L S q_req (es.map RetShrLeaf.ℓ_ret) := by
  induction es with
  | nil =>
    dsimp only [List.map, shrTokBag, rawShrTokBag]
    iintro ⟨_, _⟩; ipureintro; trivial
  | cons e es ih =>
    dsimp only [List.map, shrTokBag, rawShrTokBag, rawShrTok]
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    iintro ⟨⟨Hp_hd, Hp_tl⟩, ⟨⟨%a_pl, Hshr, Haddr⟩, Hr_tl⟩⟩
    isplitl [Hp_hd Hshr Haddr]
    · iapply optShrTok_of_le (hle e (.head _))
      iapply (optShrTok_split L S e.ℓ_ret (f_pool e.ℓ_ret) (some e.q.toShrFrac)).mpr
      isplitl [Hp_hd]; · iexact Hp_hd
      · dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
        rw [← hLe]; isplitl []; · ipureintro; exact hSe
        · iframe Hshr Haddr
    · iapply (ih (fun x hx => hLS x (.tail _ hx)) (fun x hx => hle x (.tail _ hx)))
      iframe Hp_tl Hr_tl

private theorem exit_shr_out_to_raw {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {f_pool f_out : FracMap} {es : List InitShrLeaf}
    (hLS : ∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hsum : ∀ e ∈ es, optQpAdd (f_pool e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    shrTokBag (GF := GF) L S f_pool (es.map InitShrLeaf.ℓ_ext) ∗
      shrTokBag L S f_out (es.map InitShrLeaf.ℓ_ext) ⊢
      rawShrTokBag (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  induction es with
  | nil =>
    dsimp only [List.map, shrTokBag, rawShrTokBag]
    iintro ⟨_, _⟩; ipureintro; trivial
  | cons e es ih =>
    dsimp only [List.map, shrTokBag, rawShrTokBag, rawShrTok]
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    iintro ⟨⟨Hp_hd, Hp_tl⟩, ⟨Ho_hd, Ho_tl⟩⟩
    ihave Hcomb : optShrTok L S e.ℓ_ext (some e.q.toShrFrac) $$ [Hp_hd Ho_hd]
    · rw [← hsum e (.head _)]
      iapply (optShrTok_split L S e.ℓ_ext (f_pool e.ℓ_ext) (f_out e.ℓ_ext)).mpr
      iframe Hp_hd Ho_hd
    dsimp only [optShrTok]
    icases Hcomb with ⟨%a_pl, %u_pl, %hv_s, %hS_eq, Hshr, Haddr⟩
    rw [hSe] at hS_eq; cases hS_eq
    isplitl [Hshr Haddr]
    · rw [hLe]; iexists a_pl; iframe Hshr Haddr
    · iapply (ih (fun x hx => hLS x (.tail _ hx)) (fun x hx => hsum x (.tail _ hx)))
      iframe Hp_tl Ho_tl

private theorem absMutLoanInputs_id_map {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (L : Loan → LLBC.Loan)
    (xs : List (Loan × Ty)) (hvs : List HLLC.Val) :
    absMutLoanInputs (GF := GF) id (xs.map fun p => (L p.1, p.2)) hvs ⊢
      absMutLoanInputs L xs hvs := by
  induction xs generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons p xs ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs => exact BI.sep_mono .rfl (ih hvs)

private theorem absMutBorrowOutputs_map_id {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {ms : List InitMutLeaf}
    (hL : ∀ m ∈ ms, L m.ℓ_ext = m.ℓ_pl) (hvs : List HLLC.Val) :
    absMutBorrowOutputs (GF := GF) L (ms.map fun m => (m.ℓ_ext, m.τ)) hvs ⊢
      absMutBorrowOutputs id (ms.map fun m => (m.ℓ_pl, m.τ)) hvs := by
  induction ms generalizing hvs with
  | nil => cases hvs <;> exact .rfl
  | cons m ms ih =>
    cases hvs with
    | nil => exact .rfl
    | cons hv hvs =>
      simp only [List.map_cons, absMutBorrowOutputs, id_eq]; rw [hL m (.head _)]
      exact BI.sep_mono .rfl (ih (fun m' hm' => hL m' (.tail _ hm')) hvs)

private theorem exitAbsEntry_to_concreteAbsInterpG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ₁ : HLLCEnv}
    {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val} {f_bor_ret f_loan_ret f_pool : FracMap}
    {muts_ret : List (RegionVar × Loan × Ty)} {shrs_ret : List RetShrLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hb_ret : RetProjBundle L S retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret muts_ret shrs_ret)
    {id_r : AbsId} {r : RegionVar} {q_req f_out : FracMap} (hasMut : Bool)
    (hno_mut : hasMut = Bool.false →
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧
      llbcLoansAt r retTy v_ret_llbc = [])
    (hL_mut : ∀ m ∈ muts, m.ρ = r → L m.ℓ_ext = m.ℓ_pl)
    (hLS_in : ∀ e ∈ paramShrs.flatten, e.ρ = r → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hle_req : ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (q_req e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)))
    (hsum_out : ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac)
    (hshr_pure : shrArgs = [] ∨ HLLC.Iris.pureShrM GF = Bool.true) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ₁ q_req f_out
      { absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } ∗
      shrTokBag L S f_pool ((shrs_ret.filter (fun e => e.ρ == r)).map RetShrLeaf.ℓ_ret) ∗
      shrTokBag L S f_pool ((paramShrs.flatten.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext) ⊢
      ∃ v_back_act,
        ⌜ρ₁.lookup? (backVar id_r) = some v_back_act⌝ ∗
        ConcreteAbsInterpG E prog_hllc
          (llbcLoansAt r retTy v_ret_llbc)
          ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
          (shrTokAt r (shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)))
          (shrTokAt r shrArgs)
          (if hasMut then v_back_act else unitBackHV) := by
  let A_r : RegionAbs := { absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r }
  let shrs_ret_r := shrs_ret.filter (fun e => e.ρ == r)
  let shrs_in_r := paramShrs.flatten.filter (fun e => e.ρ == r)
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hb_ret.shrs_nodup
  have hnd_in_r : (shrs_in_r.map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
  have hmut_in_eq : regionAbsLoanMutTys A_r = (muts_ret.filter (fun m => m.1 == r)).map Prod.snd := by
    dsimp only [regionAbsLoanMutTys, A_r]
    rw [List.flatMap_append, hb_ret.mut_out r]
    have hemp : (A_ext r).flatMap activeLoanMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hemp, List.append_nil]
  have hmut_out_eq : regionAbsBorrowMutTys A_r = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
    dsimp only [regionAbsBorrowMutTys, A_r]
    rw [List.flatMap_append, hb.mut_ext r]
    have hemp : (A_out_ret r).flatMap activeBorrowMutTys = [] :=
      List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb_ret.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [hemp, List.nil_append]
  have hlen_loans_eq : (llbcLoansAt r retTy v_ret_llbc).length = A_r.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A_r, hmut_in_eq, hb_ret.mut_llbc r]; simp
  have hlen_bors_eq : ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length = A_r.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A_r, hmut_out_eq, hb.mut_llbc r]; simp
  dsimp only [OwnAbsEntry, InterpAbs, ConcreteAbsInterpG]
  iintro ⟨⟨_, %v_back_act, %rawHeld, ⟨%hlook, %hq_dom⟩, Hraw_held, ⟨%hlam_act, %_⟩, Hcall_both⟩, Hpool_ret, Hpool_in⟩
  iexists v_back_act
  isplitl []; · ipureintro; exact hlook
  isplitl []
  · ipureintro
    cases hasMut with
    | true => simpa using hlam_act
    | false => exact ⟨tmpVar 0, .val (.lit .unit), rfl⟩
  have hcov_in : ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret := fun ℓ hs => by
    obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp (hq_dom ℓ hs)
    rcases List.mem_append.mp hw with hw_o | hw_e
    · rcases (hb_ret.out_mem r w).mp hw_o with ⟨e, he, hr_e, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [Val.containsLoanShr, Bool.or_false, beq_iff_eq] at hwc
        exact hwc ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hr_e⟩)
      · simp [Val.containsLoanShr] at hwc
    · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hwc
  have hp_in : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup ∧
      ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret := ⟨hnd_ret_r, hcov_in⟩
  isplit
  · rcases hshr_pure with hnil | hpure
    · iintro _ _
      imodintro
      rw [hnil]
      dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]
      ipureintro; trivial
    · icases BI.and_elim_l $$ Hcall_both with Hrel
      iintro _ Hshr_in
      ihave Hshr_req : shrTokBag L S q_req (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hpool_ret Hshr_in]
      · irevert Hshr_in
        rw [shrTokAt_map_eq r RetShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) shrs_ret]
        iintro Hshr_in
        iapply (exit_shr_in_to_req (fun e he => hb_ret.shr_LS e (List.mem_filter.mp he).1)
          (fun e he => hle_req e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
        iframe Hpool_ret Hshr_in
      imod Hrel $$ %hpure %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_in Hshr_req Hraw_held
        with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out⟩
      imodintro
      rw [hb.shrArgs_eq, shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
      ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
      iapply (exit_shr_out_to_raw
        (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
        (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
      iframe Hpool_in Hshr_out'
  · iintro %loanHVs %Ψ %hlen_lvs Hwp Hmut_in Hshr_in
    have hlen_in : loanHVs.length = A_r.numLoansMut := hlen_lvs.trans hlen_loans_eq
    ihave Hshr_req : shrTokBag L S q_req (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hpool_ret Hshr_in]
    · irevert Hshr_in
      rw [shrTokAt_map_eq r RetShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) shrs_ret]
      iintro Hshr_in
      iapply (exit_shr_in_to_req (fun e he => hb_ret.shr_LS e (List.mem_filter.mp he).1)
        (fun e he => hle_req e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
      iframe Hpool_ret Hshr_in
    cases hasMut with
    | true =>
      icases BI.and_elim_r $$ Hcall_both with Hcall
      ihave Hmut_in' : absMutLoanInputs L (regionAbsLoanMutTys A_r) loanHVs $$ [Hmut_in]
      · rw [hmut_in_eq]
        have hmap_mut : llbcLoansAt r retTy v_ret_llbc =
            ((muts_ret.filter (fun m => m.1 == r)).map Prod.snd).map (fun p => (L p.1, p.2)) := by
          rw [hb_ret.mut_llbc r, List.map_map]; rfl
        irevert Hmut_in; rw [hmap_mut]; iintro Hmut_in
        iapply absMutLoanInputs_id_map L _ loanHVs $$ Hmut_in
      irevert Hwp; simp only [↓reduceIte]; iintro Hwp
      have hp_call : loanHVs.length = A_r.numLoansMut ∧
          (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup ∧
          ∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ shrs_ret_r.map RetShrLeaf.ℓ_ret :=
        ⟨hlen_in, hp_in⟩
      imod Hcall $$ %loanHVs %Ψ %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_call Hwp Hmut_in' Hshr_req Hraw_held
        with ⟨%retHVs, %ls_out, ⟨%hlen_out, %hnd_out, %hcov_out⟩, HΨ, Hmut_out, Hshr_out⟩
      have hlen_bor : retHVs.length = ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length :=
        hlen_out.trans hlen_bors_eq.symm
      imodintro
      iexists retHVs
      isplitl []; · ipureintro; exact hlen_bor
      iframe HΨ
      isplitl [Hmut_out]
      · rw [hb.mut_llbc r]; irevert Hmut_out; rw [hmut_out_eq]; iintro Hmut_out
        iapply (absMutBorrowOutputs_map_id fun m hm =>
          hL_mut m (List.mem_filter.mp hm).1 (beq_iff_eq.mp (List.mem_filter.mp hm).2)) $$ Hmut_out
      · rw [hb.shrArgs_eq, shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
        ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
        iapply (exit_shr_out_to_raw
          (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
          (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
        iframe Hpool_in Hshr_out'
    | false =>
      obtain ⟨hbors_nil, hloans_nil⟩ := hno_mut rfl
      have hlvs_nil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_lvs, hloans_nil]; rfl)
      subst hlvs_nil
      irevert Hwp
      simp only [Bool.false_eq_true, ↓reduceIte, HLLC.Iris.wpM, unitBackHV, mkTupleVal,
        HLLC.Iris.wpWith_app_val, HLLC.Expr.subst, HLLC.Iris.wpWith_val]
      iintro Hwp
      imod Hwp with HΨ
      rcases hshr_pure with hnil | hpure
      · imodintro
        iexists ([] : List HLLC.Val)
        isplitl []; · ipureintro; simp [hbors_nil]
        isplitl [HΨ]; · dsimp only [mkTupleVal]; iexact HΨ
        isplitl []
        · rw [hbors_nil]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
        · rw [hnil]; dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
      · icases BI.and_elim_l $$ Hcall_both with Hrel
        imod Hrel $$ %hpure %(shrs_ret_r.map RetShrLeaf.ℓ_ret) %hp_in Hshr_req Hraw_held
          with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out⟩
        imodintro
        iexists ([] : List HLLC.Val)
        isplitl []; · ipureintro; simp [hbors_nil]
        isplitl [HΨ]; · dsimp only [mkTupleVal]; iexact HΨ
        isplitl []
        · rw [hbors_nil]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
        · rw [hb.shrArgs_eq, shrTokAt_map_eq r InitShrLeaf.ρ (fun e => (e.ℓ_pl, e.q, e.u_pl)) paramShrs.flatten]
          ihave Hshr_out' := shrTokBag_focus_sublist hnd_out hcov_out hnd_in_r $$ Hshr_out
          iapply (exit_shr_out_to_raw
            (fun e he => hLS_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2))
            (fun e he => hsum_out e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)))
          iframe Hpool_in Hshr_out'

private theorem exitAbsList_to_concreteAbsInterpG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ₁ : HLLCEnv}
    {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val} {f_bor_ret f_loan_ret f_pool : FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {ls_pool : List Loan}
    {muts_ret : List (RegionVar × Loan × Ty)} {shrs_ret : List RetShrLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hb_ret : RetProjBundle L S retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret muts_ret shrs_ret)
    {absIds : List AbsId} {regions : List RegionVar} (hasMut : Bool)
    (hlen : absIds.length = regions.length) (hnd_reg : regions.Nodup)
    (hnd_pool : ls_pool.Nodup) (hcov_pool : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hno_mut : hasMut = Bool.false → ∀ r, ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧ llbcLoansAt r retTy v_ret_llbc = [])
    (hL_mut : ∀ m ∈ muts, L m.ℓ_ext = m.ℓ_pl)
    (hLS_in : ∀ e ∈ paramShrs.flatten, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hle_req : ∀ (id_r : AbsId) (r : RegionVar), (id_r, r) ∈ absIds.zip regions →
      ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (fracsAbsReq id_r e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)))
    (hsum_out : ∀ (id_r : AbsId) (r : RegionVar), (id_r, r) ∈ absIds.zip regions →
      ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac)
    (hshr_pure : shrArgs = [] ∨ HLLC.Iris.pureShrM GF = Bool.true) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ₁ fracsAbsReq fracsAbsOut
      ((absIds.zip regions).map fun (id_r, r) => { absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r }) ∗
      shrTokBag L S f_pool ls_pool ⊢
      ∃ backHVs_act,
        ⌜List.Forall₂ (fun id hv => ρ₁.lookup? (backVar id) = some hv) absIds backHVs_act⌝ ∗
        ([∗list] p ∈ regions.zip (if hasMut then backHVs_act else regions.map fun _ => unitBackHV),
          ConcreteAbsInterpG E prog_hllc
            (llbcLoansAt p.1 retTy v_ret_llbc)
            ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 (shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)))
            (shrTokAt p.1 shrArgs) p.2) := by
  let sliceOf (r : RegionVar) : List Loan :=
    (shrs_ret.filter (fun e => e.ρ == r)).map RetShrLeaf.ℓ_ret ++
    (paramShrs.flatten.filter (fun e => e.ρ == r)).map InitShrLeaf.ℓ_ext
  have hnd_one : ∀ r, (sliceOf r).Nodup := fun r => by
    refine List.nodup_append.mpr ⟨(List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hb_ret.shrs_nodup,
      (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup, fun _ ha _ hc heq => ?_⟩
    obtain ⟨er, her, rfl⟩ := List.mem_map.mp ha; obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp hc
    exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq
  have hdisj_two : ∀ {r₁ r₂ : RegionVar}, r₁ ≠ r₂ → ∀ x ∈ sliceOf r₁, ∀ y ∈ sliceOf r₂, x ≠ y := by
    intro r₁ r₂ hne x hx y hy heq; subst heq
    rcases List.mem_append.mp hx with hx_r | hx_i <;> rcases List.mem_append.mp hy with hy_r | hy_i
    · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx_r; obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hy_r
      have h1 := list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup (List.mem_filter.mp he₁).1
      rw [← heq, list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup (List.mem_filter.mp he₂).1] at h1
      exact hne ((beq_iff_eq.mp (List.mem_filter.mp he₁).2).symm.trans
        ((Option.some.inj h1) ▸ beq_iff_eq.mp (List.mem_filter.mp he₂).2))
    · obtain ⟨er, her, rfl⟩ := List.mem_map.mp hx_r; obtain ⟨ei, hei, heq⟩ := List.mem_map.mp hy_i
      exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq.symm
    · obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp hx_i; obtain ⟨er, her, heq⟩ := List.mem_map.mp hy_r
      exact hdisj_ri er (List.mem_filter.mp her).1 ei (List.mem_filter.mp hei).1 heq
    · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx_i; obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hy_i
      have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup (List.mem_filter.mp he₁).1
      rw [← heq, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup (List.mem_filter.mp he₂).1] at h1
      exact hne ((beq_iff_eq.mp (List.mem_filter.mp he₁).2).symm.trans
        ((Option.some.inj h1) ▸ beq_iff_eq.mp (List.mem_filter.mp he₂).2))
  have hnd_all : (regions.flatMap sliceOf).Nodup := by
    have go : ∀ {rs : List RegionVar}, rs.Nodup → (rs.flatMap sliceOf).Nodup := by
      intro rs hr; induction rs with
      | nil => exact .nil
      | cons r rs ih =>
        obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hr
        refine List.nodup_append.mpr ⟨hnd_one r, ih hnd_rs, fun x hx y hy => ?_⟩
        obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
        exact hdisj_two (fun heq => hr_not (by subst heq; exact hr')) x hx y hy'
    exact go hnd_reg
  have hstep : OwnAbsList (GF := GF) E prog_hllc L S ρ₁ fracsAbsReq fracsAbsOut
        ((absIds.zip regions).map fun (id_r, r) => { absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r }) ∗
        shrTokBag L S f_pool (regions.flatMap sliceOf) ⊢
      ∃ backHVs_act,
        ⌜List.Forall₂ (fun id hv => ρ₁.lookup? (backVar id) = some hv) absIds backHVs_act⌝ ∗
        ([∗list] p ∈ regions.zip (if hasMut then backHVs_act else regions.map fun _ => unitBackHV),
          ConcreteAbsInterpG E prog_hllc
            (llbcLoansAt p.1 retTy v_ret_llbc)
            ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 (shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)))
            (shrTokAt p.1 shrArgs) p.2) := by
    clear ls_pool hnd_pool hcov_pool hnd_all
    unfold OwnAbsList
    induction regions generalizing absIds with
    | nil =>
      cases absIds <;> simp at hlen
      iintro ⟨_, _⟩; iexists []; isplitl []; · ipureintro; exact .nil
      · cases hasMut <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_nil, List.zip_nil_left] <;>
          (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    | cons r rs ih =>
      cases absIds with | nil => simp at hlen | cons id_r ids =>
      obtain ⟨_, hnd_rs⟩ := List.nodup_cons.mp hnd_reg
      simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons]
      iintro ⟨Habs, Hpool_sub⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Habs with ⟨Ha_hd, Ha_tl⟩
      icases (shrTokBag_list_append L S f_pool (sliceOf r) (rs.flatMap sliceOf)).mp $$ Hpool_sub
        with ⟨Hp_r, Hp_rs⟩
      icases (shrTokBag_list_append L S f_pool _ _).mp $$ Hp_r with ⟨Hp_ret_r, Hp_in_r⟩
      icases (exitAbsEntry_to_concreteAbsInterpG hb hb_ret hasMut (fun hf => hno_mut hf r)
        (fun m hm _ => hL_mut m hm) (fun e he _ => hLS_in e he)
        (hle_req id_r r (.head _)) (hsum_out id_r r (.head _)) hshr_pure) $$
        [Ha_hd Hp_ret_r Hp_in_r] with ⟨%vb₀, %hlook₀, Hc₀⟩
      · iframe Ha_hd Hp_ret_r Hp_in_r
      icases (ih (Nat.succ.inj hlen) hnd_rs
        (fun id' r' hm => hle_req id' r' (.tail _ hm))
        (fun id' r' hm => hsum_out id' r' (.tail _ hm))) $$ [Ha_tl Hp_rs] with ⟨%vbs, %hlooks, Hcs⟩
      · iframe Ha_tl Hp_rs
      iexists (vb₀ :: vbs)
      isplitl []; · ipureintro; exact .cons hlook₀ hlooks
      · cases hasMut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons]
          iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hc₀ Hcs
        · simp only [↓reduceIte, List.zip_cons_cons]
          iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hc₀ Hcs
  exact (BI.sep_mono .rfl (shrTokBag_focus_sublist hnd_pool hcov_pool hnd_all)).trans hstep

private theorem unregister_bot_vars_bMap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : HLLCEnv}
    {vars : List (Var × Ty)} {blocks : List PL.BlockId}
    (hlen : blocks.length = vars.length)
    (hnd : (vars.map Prod.fst).Nodup)
    (hget : ∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2))
    (hb : ∀ k (hv : k < vars.length) (hb_k : k < blocks.length), bMap (vars[k]'hv).1 = some (blocks[k]'hb_k))
    (hu : Ω.UniqueLoanShr) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ vs_llbc,
        ⌜blocks.length = vs_llbc.length ∧ ∀ v ∈ vs_llbc, v.hasOuterLoan = Bool.false⌝ ∗
        ([∗list] q ∈ blocks.zip vs_llbc, (q.1 ↦var q.2)) ∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (vars.foldl (fun acc p => acc.erase (.var p.1)) Ω) ρ := by
  induction vars generalizing Ω blocks with
  | nil =>
    cases blocks <;> simp at hlen
    simp only [List.zip_nil_left, List.foldl_nil]
    iintro Hst; iexists []; isplitl []; · ipureintro; exact ⟨rfl, by nofun⟩
    isplitl []; · (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    · iexact Hst
  | cons p vs ih =>
    cases blocks with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hu' : (Ω.erase (.var x)).UniqueLoanShr := fun ℓ => (hu ℓ).of_erase (.var x)
    iintro Hst
    icases OwnStateWith.unregister_block (hget (x, τ) (.head _)) hu rfl $$ Hst with ⟨Hvar, Hst'⟩
    unfold OwnVarEntry OwnValLoanFrac
    icases Hvar with ⟨%bi', %v_llbc, %_, ⟨%hb₀, %_⟩, Hbi, %τ_llbc, %hv_eq, %_, %_, %_⟩
    have hbi_eq : bi' = bi := by
      have h0 := hb 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      exact Option.some.inj (hb₀.symm.trans h0)
    subst hbi_eq hv_eq
    icases (ih (Nat.succ.inj hlen) hnd_vs hget_vs
      (fun k hv hb_k => hb (k + 1) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ hb_k)) hu') $$ Hst'
      with ⟨%vs_tl, ⟨%hlen_tl, %hloan_tl⟩, Hbs, Hst_fin⟩
    simp only [List.foldl_cons]
    iexists (LLBC.Val.bot τ_llbc :: vs_tl)
    isplitl []
    · ipureintro; exact ⟨congrArg Nat.succ hlen_tl,
        fun v hv => (List.mem_cons.mp hv).elim (fun h => by subst h; rfl) (hloan_tl v)⟩
    isplitl [Hbi Hbs]
    · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hbi Hbs
    · iexact Hst_fin

private theorem entryBMap_props {fd_sym : FunDecl} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hnd : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_len : localBlocks'.length = fd_sym.locals.length) :
    let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
    let vars := fd_sym.params ++ fd_sym.locals
    let blocks := paramBlocks ++ localBlocks'
    bMap fd_sym.retVar = some retBlock ∧
    ∀ k (hv : k < vars.length) (hb_k : k < blocks.length),
      bMap (vars[k]'hv).1 = some (blocks[k]'hb_k) := by
  intro bMap vars blocks
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnd
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hlvb_get : ∀ {xs : List Var} {bs : List PL.BlockId}, xs.Nodup → bs.length = xs.length →
      ∀ k (hx : k < xs.length) (hb_k : k < bs.length), PL.lookupVarBlock (xs.zip bs) (xs[k]'hx) = some (bs[k]'hb_k) := by
    intro xs bs hnd_x hl; induction xs generalizing bs with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      cases bs with | nil => simp at hl | cons b bs =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd_x
      intro k hx hb_k; cases k with
      | zero => simp [PL.lookupVarBlock]
      | succ k =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
        have hne : (xs[k]'(Nat.lt_of_succ_lt_succ hx) == x) = Bool.false :=
          beq_false_of_ne fun h => hx_not (h ▸ List.getElem_mem _)
        rw [hne]; exact ih hnd_xs (Nat.succ.inj hl) k _ _
  refine ⟨by simp [bMap, entryBMap], fun k hv hb_k => ?_⟩
  have hmem_k : (vars[k]'hv).1 ∈ fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst := by
    rw [← List.map_append]; exact List.mem_map.mpr ⟨vars[k]'hv, List.getElem_mem _, rfl⟩
  have hne_ret : ((vars[k]'hv).1 == fd_sym.retVar) = Bool.false :=
    beq_false_of_ne fun h => hr_not (h ▸ hmem_k)
  dsimp only [bMap, entryBMap]; rw [hne_ret]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← bindBMap_append, ← List.zip_append (by simp [hb_len])]
  have hlen_all : blocks.length = (vars.map Prod.fst).length := by simp [vars, blocks, hb_len, hl_len]
  have hnd_zip : (((fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst).zip blocks).map Prod.fst).Nodup := by
    rw [hfst_zip (by simp [blocks, hb_len, hl_len])]; exact hnd_pl
  rw [bindBMap_eq_lookupVarBlock hnd_zip]
  rw [← List.map_append]
  have hget_map : (vars[k]'hv).1 = (vars.map Prod.fst)[k]'(by simp [hv]) := (List.getElem_map _).symm
  rw [hget_map]
  exact hlvb_get (by rwa [List.map_append]) hlen_all k _ hb_k

private theorem finalSym_foldl_erase_props {fd_sym : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State} {v_out : Val}
    (hinit : InitSym fd_sym absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁)
    (hret_get : Ω₁ (.var fd_sym.retVar) = some v_out) :
    let vars := fd_sym.params ++ fd_sym.locals
    let Ω_rem := vars.foldl (fun acc p => acc.erase (.var p.1)) Ω₁
    (∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2)) ∧
    Ω_rem (.var fd_sym.retVar) = some v_out ∧
    Ω_rem.abs = Ω₁.abs ∧
    (∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar)) := by
  intro vars Ω_rem
  have hnd := InitSym.nodup_vars hinit
  obtain ⟨hr_not, _⟩ := List.nodup_cons.mp hnd
  have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
      (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
        if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
    intro qs Ω id; induction qs generalizing Ω with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
      by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
      · simp [hmem]
      · simp only [hmem, or_false]
        by_cases heq : id = .var q.1
        · subst heq; simp [State.erase_apply]
        · simp [heq, State.erase_apply, beq_false_of_ne heq]
  have habs_eq : Ω_rem.abs = Ω₁.abs := by
    have go : ∀ (qs : List (Var × Ty)) (Ω : State),
        (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω).abs = Ω.abs := by
      intro qs Ω; induction qs generalizing Ω with
      | nil => rfl
      | cons _ qs ih => exact ih _
    exact go vars Ω₁
  have hret_rem : Ω_rem (.var fd_sym.retVar) = some v_out := by
    rw [herase_list]
    have hnot : Ident.var fd_sym.retVar ∉ vars.map fun p => Ident.var p.1 := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      injection heq with heq'
      exact hr_not (heq' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp [hnot, hret_get]
  refine ⟨fun p hp => (List.mem_append.mp hp).elim
    (FinalSym.lookup?_param_bot hinit hfinal) (FinalSym.lookup?_local_bot hinit hfinal),
    hret_rem, habs_eq, fun fracsEnv => ?_⟩
  rw [foldEnvFrac_delete fracsEnv hret_rem]
  have hdel_empty : foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω_rem.env (.var fd_sym.retVar)) fracsEnv =
      FracMap.empty := by
    unfold foldEnvFrac
    have hnil : Iris.Std.FiniteMap.toList (M := StateF)
        (Iris.Std.PartialMap.delete (M := StateF) Ω_rem.env (.var fd_sym.retVar)) = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨id', u'⟩ hm => ?_
      have hg := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      by_cases hr : id' = .var fd_sym.retVar
      · subst hr; rw [Iris.Std.LawfulPartialMap.get?_delete_eq (M := StateF) rfl] at hg; cases hg
      · rw [Iris.Std.LawfulPartialMap.get?_delete_ne (M := StateF) (Ne.symm hr)] at hg
        have hg' : Ω_rem id' = some u' := hg
        rw [herase_list] at hg'
        split at hg'
        · cases hg'
        · rename_i hnot_v
          cases id' with
          | unnamed u => rw [FinalSym.lookup?_unnamed_none hfinal u] at hg'; cases hg'
          | var x =>
            have hx_ne : x ≠ fd_sym.retVar := fun h => hr (congrArg _ h)
            have hxp : x ∉ fd_sym.params.map Prod.fst := fun hm_p => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_p
              exact hnot_v (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)
            have hxl : x ∉ fd_sym.locals.map Prod.fst := fun hm_l => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_l
              exact hnot_v (List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩)
            rw [FinalSym.lookup?_other hfinal hx_ne hxp hxl] at hg'; cases hg'
    rw [hnil]; rfl
  rw [hdel_empty, FracMap.add_empty]

private theorem ownAbsList_extract_fout_dom {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs ⊢
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ⌝ := by
  unfold OwnAbsList
  induction abs with
  | nil =>
    iintro H; isplitl [H]; · iexact H
    · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    have hA_dom : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
        OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
        ⌜∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      unfold OwnAbsEntry InterpAbs; iintro ⟨_, %_, %_, _, _, ⟨_, %hf⟩, _⟩; ipureintro; exact hf
    icases hA_dom $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

private theorem projOutput_freshLoan {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (h : ProjOutput Ω τ v_out A_out) {ℓ : Loan} (hc : AbsMap.containsLoan A_out ℓ) :
    Ω.FreshLoan ℓ := by
  have hv := (ProjOutput.containsLoan_abs_iff h ℓ).mp hc
  clear hc
  induction h with
  | symbolic _ _ => simp [Val.containsLoan] at hv
  | shared _ _ hfr | «mut» _ _ hfr =>
    simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hv; exact hv ▸ hfr
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hv; exact hv.elim ih₀ ih₁

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) (r : RegionVar) (v_l : LLBC.Val) :
    llbcLoansAt r τ v_l = [] := by
  induction τ generalizing v_l with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v_l <;> simp [llbcLoansAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => simp [Ty.hasMutBorrows] at h
  | bool | int | unit | rawPtr _ _ | sum _ _ _ _ | ref _ _ _ => cases v_l <;> rfl

private theorem finalSym_absFrac_values
    {params : List (Var × Ty)} {retTy : Ty} {A_ext A_out A_out_ret : RegionVar → List Val}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val}
    {f_bor_ret f_loan_ret : FracMap} {muts_ret : List (RegionVar × Loan × Ty)} {shrs_ret : List RetShrLeaf}
    (hb : InitParamsBundle params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hb_ret : RetProjBundle L S retTy A_out_ret v_ret_llbc hv_ret f_bor_ret f_loan_ret muts_ret shrs_ret)
    {absIds : List AbsId} {regions : List RegionVar} {fracsAbsOut : AbsId → FracMap}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hfout_dom : ∀ A ∈ ((absIds.zip regions).map fun (id_r, r) =>
      ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs)),
      ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ) :
    let A_sig := (absIds.zip regions).map fun (id_r, r) =>
      ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs)
    (∀ e_r ∈ shrs_ret, foldAbsFrac A_sig fracsAbsOut e_r.ℓ_ret = none) ∧
    (∀ e_i ∈ paramShrs.flatten, retShrFold shrs_ret e_i.ℓ_ext = none) ∧
    (∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∀ e_i ∈ paramShrs.flatten, e_i.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e_i.ℓ_ext = fracsAbsOut id_r e_i.ℓ_ext) := by
  intro A_sig
  have hnone_of : ∀ {As : List RegionAbs} {ℓ : Loan},
      (∀ B ∈ As, fracsAbsOut B.absId ℓ = none) → foldAbsFrac As fracsAbsOut ℓ = none := by
    intro As ℓ hall; induction As with
    | nil => rfl
    | cons B Bs ih => simp [foldAbsFrac_cons, FracMap.add_apply, hall B (.head _), ih (fun C hC => hall C (.tail _ hC)), optQpAdd]
  have hA_nd : (A_sig.map RegionAbs.absId).Nodup := by
    have : A_sig.map RegionAbs.absId = absIds := by
      dsimp only [A_sig]; rw [List.map_map]
      have go : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
        intro xs ys hl; induction xs generalizing ys with
        | nil => simp
        | cons x xs ih => cases ys with | nil => simp at hl | cons _ ys => simp [ih (Nat.succ.inj hl)]
      exact go hlen
    rwa [this]
  have hzip_inj_r : ∀ {xs : List AbsId} {ys : List RegionVar},
      xs.length = ys.length → xs.Nodup → ys.Nodup →
      ∀ {id₁ id₂ : AbsId} {r : RegionVar}, (id₁, r) ∈ xs.zip ys → (id₂, r) ∈ xs.zip ys → id₁ = id₂ := by
    intro xs ys; induction ys generalizing xs with
    | nil => intro _ _ _ _ _ _ h₁; simp at h₁
    | cons r₀ rs ih =>
      intro hl hnd_x hnd_y id₁ id₂ r h₁ h₂
      cases xs with | nil => simp at hl | cons a₀ as_tl =>
      obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_y
      obtain ⟨_, hnd_as⟩ := List.nodup_cons.mp hnd_x
      rcases List.mem_cons.mp h₁ with h₁_eq | h₁_tl <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂_tl
      · cases h₁_eq; cases h₂_eq; rfl
      · cases h₁_eq; exact absurd (List.of_mem_zip h₂_tl).2 hr_not
      · cases h₂_eq; exact absurd (List.of_mem_zip h₁_tl).2 hr_not
      · exact ih (Nat.succ.inj hl) hnd_as hnd_rs h₁_tl h₂_tl
  have hfold_unique : ∀ {As : List RegionAbs} {A : RegionAbs} {ℓ : Loan},
      (As.map RegionAbs.absId).Nodup → A ∈ As →
      (∀ B ∈ As, B.absId ≠ A.absId → fracsAbsOut B.absId ℓ = none) →
      foldAbsFrac As fracsAbsOut ℓ = fracsAbsOut A.absId ℓ := by
    intro As A ℓ hnd_as hA hall; induction As with
    | nil => cases hA
    | cons B Bs ih =>
      obtain ⟨hB_not, hnd_bs⟩ := List.nodup_cons.mp hnd_as
      simp only [foldAbsFrac_cons, FracMap.add_apply]
      rcases List.mem_cons.mp hA with rfl | htl
      · rw [hnone_of fun C hC => hall C (.tail _ hC) fun heq => hB_not (heq ▸ List.mem_map_of_mem hC)]
        cases fracsAbsOut A.absId ℓ <;> rfl
      · have hne : B.absId ≠ A.absId := fun heq => hB_not (heq ▸ List.mem_map_of_mem htl)
        rw [hall B (.head _) hne, ih hnd_bs htl (fun C hC => hall C (.tail _ hC))]
        cases fracsAbsOut A.absId ℓ <;> rfl
  refine ⟨fun e_r her => hnone_of fun B hB => ?_, fun e_i hei => ?_, fun id_r r hz e_i hei hr_eq => ?_⟩
  · have hdom := hfout_dom B hB e_r.ℓ_ret
    obtain ⟨⟨id_b, r_b⟩, _, rfl⟩ := List.mem_map.mp hB
    have hnb : (RegionAbs.mk id_b [r_b] (A_out_ret r_b ++ A_ext r_b)).containsBorrowShrRes e_r.ℓ_ret = Bool.false := by
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hwo | hwe
      · rcases (hb_ret.out_mem r_b w).mp hwo with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.ext_mem r_b w).mp hwe with ⟨ei, hei, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc; exact hdisj_ri e_r her ei hei hwc
        · simp [Val.containsBorrowShrRes] at hwc
    rw [hnb] at hdom; cases h : fracsAbsOut id_b e_r.ℓ_ret <;> simp_all
  · rw [retShrFold_apply hb_ret.shrs_nodup]
    have hnf : shrs_ret.find? (fun e => e.ℓ_ret == e_i.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun er her hc => hdisj_ri er her e_i hei (beq_iff_eq.mp hc)
    simp [hnf]
  · have hAr_mem : ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs) ∈ A_sig :=
      List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩
    refine hfold_unique hA_nd hAr_mem fun B hB_m hB_ne => ?_
    have hdom := hfout_dom B hB_m e_i.ℓ_ext
    obtain ⟨⟨id_b, r_b⟩, hzb, rfl⟩ := List.mem_map.mp hB_m
    have hnb : (RegionAbs.mk id_b [r_b] (A_out_ret r_b ++ A_ext r_b)).containsBorrowShrRes e_i.ℓ_ext = Bool.false := by
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hw with hwo | hwe
      · rcases (hb_ret.out_mem r_b w).mp hwo with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsBorrowShrRes] at hwc
      · rcases (hb.ext_mem r_b w).mp hwe with ⟨e', he', hr', rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hwc
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he'
          rw [← hwc, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei] at h1
          have hrb : r_b = r := hr'.symm.trans ((Option.some.inj h1) ▸ hr_eq)
          subst hrb
          exact absurd (hzip_inj_r hlen hnd_abs hnd_reg hzb hz) hB_ne
        · simp [Val.containsBorrowShrRes] at hwc
    rw [hnb] at hdom; cases h : fracsAbsOut id_b e_i.ℓ_ext <;> simp_all

private theorem finalSym_state_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E) {prog_hllc : HLLC.Prog}
    {fd_sym : FunDecl} {absIds : List AbsId} {A_ext A_out : RegionVar → List Val}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List HLLC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {Ω₀ Ω' Ω₁ : State} {ρ₁ : HLLCEnv}
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : InitSym fd_sym absIds A_ext paramVals Ω₀)
    (hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁)
    (hregs_ret : ∀ ρ ∈ fd_sym.retTy.allRegions, ρ ∈ fd_sym.regions)
    (hb : InitParamsBundle fd_sym.params A_ext paramVals A_out arg_llbcs arg_hvs shrArgs muts paramShrs syms)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_loc_len : localBlocks'.length = fd_sym.locals.length)
    (hrwf₁ : ReorgWF Ω₁ ρ₁)
    (hshr_pure : shrArgs = [] ∨ HLLC.Iris.pureShrM GF = Bool.true) :
    OwnStateFrameAt (GF := GF) E prog_hllc
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁ ρ₁ ⊢ |={E}=>
      ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val)
          (backHVs_act : List HLLC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
        ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
          TyMatchesLLBC fd_sym.retTy v_ret_llbc hv_ret ∧
          ShrTokMatch shrRets (llbcShrLeaves fd_sym.retTy v_ret_llbc hv_ret) ∧
          (if fd_sym.retTy == .unit then hv_ret = .lit .unit
            else ρ₁.lookup? (progVar fd_sym.retVar) = some hv_ret) ∧
          List.Forall₂ (fun id hv => ρ₁.lookup? (backVar id) = some hv) absIds backHVs_act⌝ ∗
        LLBC.Iris.LLBCInv ∗ PL.Iris.ownBlocks bvs ∗ (retBlock ↦var v_ret_llbc) ∗
        rawShrTokBag (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        ([∗list] p ∈ fd_sym.regions.zip
            (if fd_sym.hasMutSignature then backHVs_act
              else fd_sym.regions.map fun _ => unitBackHV),
          ConcreteAbsInterpG E prog_hllc
            (llbcLoansAt p.1 fd_sym.retTy v_ret_llbc)
            ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2) := by
  have hnd_vars := InitSym.nodup_vars hinit
  have hlen_abs := InitSym.regions_length hinit
  have hnd_abs := InitSym.nodup_absIds hinit
  have hnd_reg := InitSym.nodup_regions hinit
  obtain ⟨hmap_m, hmap_s⟩ := hb.maps_agree hdisjExt
  cases hfinal with
  | @mk v_out A_out_ret A_sig hret₀ hret' hA_sig =>
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    have hfinal' : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁_st := .mk hret₀ hret' hA_sig
    obtain ⟨hb_ret_blk, hb_vars⟩ := entryBMap_props hnd_vars hb_len hl_loc_len
    obtain ⟨hget_vars, hret_rem, habs_rem, hfe_rem⟩ :=
      finalSym_foldl_erase_props hinit hfinal' (FunDecl.finalSymState_retVar fd_sym v_out A_sig)
    have hnd_pl : ((fd_sym.params ++ fd_sym.locals).map Prod.fst).Nodup := by
      rw [List.map_append]; exact (List.nodup_cons.mp hnd_vars).2
    have hlen_pl_blk : (paramBlocks ++ localBlocks').length = (fd_sym.params ++ fd_sym.locals).length := by
      simp [hb_len, hl_loc_len]
    unfold OwnStateFrameAt
    iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hst₁⟩
    have hextr_val : OwnStateWith (GF := GF) E prog_hllc L S uMap
        (entryBMap fd_sym paramBlocks localBlocks' retBlock) fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool (shrExtFullFold paramShrs.flatten) ls_pool
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ⊢
      OwnStateWith E prog_hllc L S uMap
        (entryBMap fd_sym paramBlocks localBlocks' retBlock) fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool (shrExtFullFold paramShrs.flatten) ls_pool
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ∗
      ⌜∀ ℓ v_shr, Ω₁_st.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ₁ v_shr u_pl hv_s⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      unfold OwnStateWith
      iintro ⟨⟨_, _, _, _, _, _, _, _, _, %hv, _, _, _⟩, _, _, _, _⟩
      ipureintro; intro ℓ v_shr hf; obtain ⟨u_pl, hv_s, hS, _, hvm⟩ := hv ℓ v_shr hf; exact ⟨u_pl, hv_s, hS, hvm⟩
    icases hextr_val $$ Hst₁ with ⟨Hst₁, %hval₁⟩
    icases unregister_bot_vars_bMap hlen_pl_blk hnd_pl hget_vars hb_vars hrwf₁.uniqueLoanShr $$ Hst₁
      with ⟨%vs_llbc, ⟨%hlen_vs, %hloan_vs⟩, Hbvars, Hst_rem⟩
    unfold OwnStateWith
    icases Hst_rem with ⟨⟨%_, %_, %hls_nd, %hcov_pool, %_, %_, %hshr_a, %hqt, %_, %_, %_, %hL_ext, %hS_ext⟩,
      #Hinv, Henv_rem, Habs_rem, Hpool⟩
    imod (llbcInv_unregister_blocks hsub (paramBlocks ++ localBlocks') vs_llbc hlen_vs hloan_vs) $$
      Hinv Hbvars with ⟨%bvs, %hbvs_fst, Hbvs, _⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hret_rem).1 $$ Henv_rem with ⟨Hret_id, _⟩
    dsimp only [OwnIdEntry]; unfold OwnVarEntry
    icases Hret_id with ⟨%bi_r, %v_ret_llbc, %hv_ret, ⟨%hbi_r, %hρ_ret_fn⟩, Hret_pt, Hv_ret⟩
    have hbi_eq : bi_r = retBlock := Option.some.inj (hbi_r.symm.trans hb_ret_blk)
    subst hbi_eq
    have hshr_val : ∀ r ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_out_ret r →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ₁ (.sym σ τ') u_pl hv_s := by
      intro r ℓ σ τ' hm
      obtain ⟨idx_r, hidx_r, hr_eq⟩ := List.getElem_of_mem (hregs_ret r (projOutput_mem_allRegions hret₀ hm))
      have hidx_a : idx_r < absIds.length := hlen_abs.symm ▸ hidx_r
      let A_r : RegionAbs := { absId := absIds[idx_r]'hidx_a, regions := [r], vals := A_out_ret r ++ A_ext r }
      have hA_mem : A_r ∈ Ω₁_st.abs := by
        rw [FunDecl.finalSymState_abs, hA_sig]
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx_r) (by simp [List.length_zip]; omega)
        refine List.mem_map.mpr ⟨(absIds[idx_r]'hidx_a, r), ?_, rfl⟩
        simpa [List.getElem_zip, hr_eq] using hz
      obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem (List.mem_append_left (A_ext r) hm)
      have hlook : Ω₁_st.lookup (.abs A_r.absId j) = some (.loanShr ℓ (.sym σ τ')) := by
        have hfa : Ω₁_st.findAbs? A_r.absId = some A_r :=
          list_find?_unique_key RegionAbs.absId hrwf₁.wf.allUniqueAbs hA_mem
        unfold State.lookup; rw [hfa]; exact List.getElem?_eq_some_iff.mpr ⟨hj, hw_eq⟩
      exact hval₁ ℓ _ (State.findSharedLoanVal?_of_lookup_loanShr (hrwf₁.uniqueLoanShr ℓ) hlook
        (hrwf₁.wf.allUniqueAbs.uniqueAbsIn _))
    icases retProjOutput_extract hret₀ hshr_val $$ Hv_ret with ⟨%muts_ret, %shrs_ret, %hb_ret, Hraw_ret⟩
    have hft_eq : ∀ ℓ,
        FracMap.add f_pool (FracMap.add
          (foldEnvFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).env) fracsEnv)
          (foldAbsFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs) fracsAbsOut)) ℓ =
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ)
          (foldAbsFrac ((absIds.zip fd_sym.regions).map fun (id_r, r) =>
            ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs)) fracsAbsOut ℓ)) := by
      intro ℓ
      rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, habs_rem, FunDecl.finalSymState_abs, hA_sig]
      rfl
    rw [habs_rem, FunDecl.finalSymState_abs, hA_sig] at hshr_a
    irevert Habs_rem; rw [habs_rem, FunDecl.finalSymState_abs, hA_sig]; iintro Habs_rem
    icases ownAbsList_extract_fout_dom _ $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
    have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext := by
      intro e_r her e_i hei heq
      have h_ext_q : shrExtFullFold paramShrs.flatten e_i.ℓ_ext = some e_i.q.toShrFrac := by
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei]; rfl
      have hncls := (hqt e_i.ℓ_ext e_i.q.toShrFrac h_ext_q).2.1
      obtain ⟨idx_r, hidx_r, hr_eq⟩ := List.getElem_of_mem (hregs_ret e_r.ρ
        (projOutput_mem_allRegions hret₀ ((hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩))))
      have hidx_a : idx_r < absIds.length := hlen_abs.symm ▸ hidx_r
      have hAr_m : ({ absId := absIds[idx_r]'hidx_a, regions := [e_r.ρ], vals := A_out_ret e_r.ρ ++ A_ext e_r.ρ } : RegionAbs) ∈
          ((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs := by
        rw [habs_rem, FunDecl.finalSymState_abs, hA_sig]
        have hz := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := idx_r) (by simp [List.length_zip]; omega)
        refine List.mem_map.mpr ⟨(absIds[idx_r]'hidx_a, e_r.ρ), ?_, rfl⟩
        simpa [List.getElem_zip, hr_eq] using hz
      have hcls : ((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).containsLoanShr e_r.ℓ_ret :=
        .inr ⟨_, hAr_m, List.any_eq_true.mpr ⟨.loanShr e_r.ℓ_ret (.sym e_r.σ e_r.τ),
          List.mem_append_left _ ((hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩)),
          by simp [Val.containsLoanShr]⟩⟩
      exact hncls (heq ▸ hcls)
    obtain ⟨hfa_ret, hrf_in, hfa_in⟩ :=
      finalSym_absFrac_values hb hb_ret hlen_abs hnd_abs hnd_reg hdisj_ri hfout_dom
    have hno_mut : fd_sym.hasMutSignature = Bool.false →
        ∀ r, ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = [] ∧
          llbcLoansAt r fd_sym.retTy v_ret_llbc = [] := by
      intro hno r
      obtain ⟨_, hno_p, hno_ret⟩ := (FunDecl.hasMutSignature_eq_false_iff fd_sym).mp hno
      refine ⟨List.flatMap_eq_nil_iff.mpr fun q hq => ?_, llbcLoansAt_eq_nil_of_hasMutBorrows_false hno_ret r v_ret_llbc⟩
      exact llbcLoansAt_eq_nil_of_hasMutBorrows_false
        (Bool.eq_false_iff.mpr (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1)) r q.2
    have hle_req : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
        ∀ e ∈ shrs_ret, e.ρ = r → optQpLe (fracsAbsReq id_r e.ℓ_ret) (optQpAdd (f_pool e.ℓ_ret) (some e.q.toShrFrac)) := by
      intro id_r r hz e her hr_e
      have hAr_m : ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs) ∈
          ((absIds.zip fd_sym.regions).map fun (id_r, r) =>
            ({ absId := id_r, regions := [r], vals := A_out_ret r ++ A_ext r } : RegionAbs)) :=
        List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩
      have hcls : (RegionAbs.mk id_r [r] (A_out_ret r ++ A_ext r)).containsLoanShr e.ℓ_ret = Bool.true :=
        List.any_eq_true.mpr ⟨.loanShr e.ℓ_ret (.sym e.σ e.τ),
          List.mem_append_left _ ((hb_ret.out_mem r _).mpr (.inl ⟨e, her, hr_e, rfl⟩)),
          by simp [Val.containsLoanShr]⟩
      have hle := hshr_a e.ℓ_ret _ hAr_m hcls
      change optQpLe (fracsAbsReq id_r e.ℓ_ret)
        (optQpAdd (f_pool e.ℓ_ret) (optQpAdd (foldEnvFrac _ fracsEnv e.ℓ_ret) (foldAbsFrac _ fracsAbsOut e.ℓ_ret))) at hle
      rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, retShrFold_apply hb_ret.shrs_nodup,
        list_find?_unique_key RetShrLeaf.ℓ_ret hb_ret.shrs_nodup her, hfa_ret e her] at hle
      simpa [optQpAdd] using hle
    have hsum_out : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
        ∀ e ∈ paramShrs.flatten, e.ρ = r → optQpAdd (f_pool e.ℓ_ext) (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac := by
      intro id_r r hz e hei hr_e
      have h_ext_q : shrExtFullFold paramShrs.flatten e.ℓ_ext = some e.q.toShrFrac := by
        rw [shrExtFullFold_apply hb.shrs_ext_nodup, list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup hei]; rfl
      have hft := (hqt e.ℓ_ext e.q.toShrFrac h_ext_q).2.2
      rw [hft_eq e.ℓ_ext, hrf_in e hei, hfa_in id_r r hz e hei hr_e] at hft
      simpa [optQpAdd] using hft
    icases (exitAbsList_to_concreteAbsInterpG hb hb_ret fd_sym.hasMutSignature
      hlen_abs hnd_reg hls_nd hcov_pool hdisj_ri hno_mut
      (fun m hm => (hL_ext m.ℓ_ext m.ℓ_pl (hmap_m m hm).2.2.1).2.2.2)
      (fun e he => ⟨(hL_ext e.ℓ_ext e.ℓ_pl (hmap_s e he).2.2.1).2.2.2,
        (hS_ext e.ℓ_ext (e.u_pl, e.hv) (hmap_s e he).2.2.2.2.2.2.1).2⟩)
      hle_req hsum_out hshr_pure) $$ [Habs_rem Hpool] with ⟨%backHVs_act, %hbacks, Hconcs⟩
    · iframe Habs_rem Hpool
    have hret_cond : if fd_sym.retTy == .unit then hv_ret = .lit .unit
        else ρ₁.lookup? (progVar fd_sym.retVar) = some hv_ret := by
      by_cases hu : fd_sym.retTy == .unit
      · have htm := hb_ret.ty_match; rw [beq_iff_eq.mp hu] at htm
        cases htm with | plain _ hp => cases hp; simp [hu]
      · simp [hu, hρ_ret_fn (ProjOutput.isBot_false hret₀)]
    imodintro
    iexists bvs, v_ret_llbc, hv_ret, backHVs_act, (shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))
    isplitl []
    · ipureintro; exact ⟨hbvs_fst, hb_ret.ty_match, hb_ret.shr_match, hret_cond, hbacks⟩
    isplitl []; · iexact Hinv
    isplitl [Hbvs]; · iexact Hbvs
    isplitl [Hret_pt]; · iexact Hret_pt
    isplitl [Hraw_ret]
    · have hms : ((shrs_ret.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)).map
          fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrs_ret.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl) := by rw [List.map_map]; rfl
      rw [hms]; iexact Hraw_ret
    · iexact Hconcs

theorem finalSym_exit_to_funSpecPost {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    {absIds : List AbsId} {A_ext A_out : RegionVar → List Val} {paramVals : List Val}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf}
    {Ω₀ : State} {S_out : List (Outcome × State)} {K_out : List HLLC.Expr}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hregs_ret : ∀ ρ ∈ (toSymbolicFunDecl fd).retTy.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs i.shrArgs
        muts paramShrs syms)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    (hlen_SK : S_out.length = K_out.length)
    (hexit : ∀ (idx : Nat) (hidx : idx < S_out.length),
      (∃ Ω', S_out[idx]'hidx = (.panic, Ω') ∧ K_out[idx]'(hlen_SK ▸ hidx) = .panic) ∨
      (∃ Ω' Ω₁, S_out[idx]'hidx = (.ret, Ω') ∧
        FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁ ∧
        StateRelHLLC Ω' Ω₁ (finalContHLLC (toSymbolicFunDecl fd) absIds) (K_out[idx]'(hlen_SK ▸ hidx))))
    (hshr_pure : i.shrArgs = [] ∨ HLLC.Iris.pureShrM GF = Bool.true)
    (w : PL.Iris.RtVal) :
    BranchPost (GF := GF) E prog_hllc
      (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      S_out K_out i.Ψ_hllc w ⊢
      WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val w)) @ st ; E
        {{ funSpecPost E i }} := by
  let fd_sym := toSymbolicFunDecl fd
  have hb_len_s : paramBlocks.length = fd_sym.params.length := by simpa [fd_sym, toSymbolicFunDecl] using hb_len
  have hl_loc_s : localBlocks'.length = fd_sym.locals.length := by simpa [fd_sym, toSymbolicFunDecl] using hl_loc_len
  have hret_sz_eq : fd_sym.retTy.sizeof = fd.retTy.sizeof := by
    have := sizeof_toLLBCTy fd_sym.retTy
    dsimp only [fd_sym, toSymbolicFunDecl] at this
    rw [toLLBCTy_toSymbolicTy_eq fd.retTy] at this; exact this.symm
  iintro Hbr; unfold BranchPost
  icases Hbr with (⟨%hw, HΨ⟩ | ⟨%idx, %hidx, %hk, %ρ', ⟨%hw, %hne_p, %hrwf'⟩, Hfr, Hwp⟩)
  · subst hw
    iapply LLBC.Iris.wp_callWrap_panic
    iintro !>; unfold funSpecPost; imodintro; iexact HΨ
  · rcases hexit idx hidx with ⟨Ω', hS_eq, _⟩ | ⟨Ω', Ω₁, hS_eq, hfinal, hrel⟩
    · rw [hS_eq] at hne_p; exact absurd rfl hne_p
    · rw [hS_eq] at hw hrwf'; irevert Hfr; rw [hS_eq]; iintro Hfr
      dsimp only [outcomeToRtVal] at hw; subst hw
      iapply _root_.Iris.fupd_wp
      imod (stateRelHLLC_sound hsub hrel hrwf' (finalContHLLC_hasVar_tmpVar_false fd_sym absIds)) $$
        Hfr Hwp with ⟨%ρ₁, %hrwf₁, Hfr₁, Hwp₁⟩
      imod (finalSym_state_extract hsub hinit hfinal hregs_ret hb hdisjExt hb_len_s hl_loc_s hrwf₁ hshr_pure) $$
        Hfr₁ with ⟨%bvs, %v_ret_llbc, %hv_ret, %backHVs_act, %shrRets,
          ⟨%hbvs_fst, %htm_ret, %hsm_ret, %hret_cond, %hbacks⟩, #Hinv, Hbvs, Hret_pt, Hraw_ret, Hconcs⟩
      imodintro
      have hwp_eq := wp_substMany_finalContHLLC (MSpecs := HLLC.Iris.HasMagicSpecs.mspecs) (E := E) (prog := prog_hllc) fd_sym absIds hret_cond hbacks i.Ψ_hllc
      irevert Hwp₁; dsimp only [HLLC.Iris.wpM]; rw [hwp_eq]; iintro Hwp₁
      have hlen_backs_act : backHVs_act.length = fd_sym.regions.length :=
        hbacks.length_eq.symm.trans (InitSym.regions_length hinit)
      have hisEmpty_eq : absIds.isEmpty = fd_sym.regions.isEmpty := by
        have hlr := InitSym.regions_length hinit
        dsimp only [fd_sym]
        cases absIds with
        | nil => cases hrs : (toSymbolicFunDecl fd).regions with | nil => rfl | cons _ _ => rw [hrs] at hlr; simp at hlr
        | cons _ _ => cases hrs : (toSymbolicFunDecl fd).regions with | nil => rw [hrs] at hlr; simp at hlr | cons _ _ => rfl
      iapply (LLBC.Iris.wp_callWrap_llbc_ret bvs hsub hbvs_fst htm_ret.hasOuterLoan_false
        (htm_ret.sizeof_eq.trans hret_sz_eq)) $$ Hinv Hbvs Hret_pt
      iintro !> %vs_ret %u_ret %hlen_vs_ret #Hvc Hanon
      unfold funSpecPost; dsimp only []; rw [hi_fd]
      dsimp only [fd_sym] at hlen_backs_act hisEmpty_eq hwp_eq ⊢
      rw [show (!(toSymbolicFunDecl fd).emitBack) = Bool.true from rfl]
      irevert Hwp₁ Hconcs; rw [hisEmpty_eq]
      cases hm : (toSymbolicFunDecl fd).hasMutSignature
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        iintro Hwp₁ Hconcs
        iexists v_ret_llbc, u_ret, hv_ret, [], shrRets
        isplitl []
        · ipureintro; exact ⟨hlen_vs_ret.trans hret_sz_eq.symm, htm_ret.hasOuterLoan_false,
            htm_ret.sizeof_eq, htm_ret, rfl, hsm_ret⟩
        iframe Hvc Hanon Hraw_ret Hwp₁ Hconcs
      · simp only [Bool.true_and, ↓reduceIte]
        iintro Hwp₁ Hconcs
        iexists v_ret_llbc, u_ret, hv_ret, backHVs_act, shrRets
        isplitl []
        · ipureintro; exact ⟨hlen_vs_ret.trans hret_sz_eq.symm, htm_ret.hasOuterLoan_false,
            htm_ret.sizeof_eq, htm_ret, hlen_backs_act, hsm_ret⟩
        iframe Hvc Hanon Hraw_ret Hwp₁ Hconcs

/-! ## Section 4: Callee Body Verification (`fn_body_sound_sym`, `fn_body_sound`) & Mutual Fixpoint (`prog_fnSpecs_sound`) -/

private theorem llbcShrLeaves_eq_nil_of_hasShrBorrows_false {τ : Ty}
    (h : τ.hasShrBorrows = Bool.false) (v : LLBC.Val) (hv : HLLC.Val) :
    llbcShrLeaves τ v hv = [] := by
  induction τ generalizing v hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ => simp [Ty.hasShrBorrows] at h
  | _ => cases v <;> cases hv <;> rfl

private theorem funSpecPre_extract_shrArgs_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset}
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc) :
    funSpecPre E i ⊢
      funSpecPre E i ∗
      ⌜i.fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.false → i.shrArgs = []⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  unfold funSpecPre
  iintro ⟨%_, ⟨_, _, _, _, %hsm⟩, _, _, _⟩
  ipureintro
  intro hno
  have hnil : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
    have hp_mem : q.1 ∈ i.fd.params := (List.of_mem_zip hq).1
    have hfalse : q.1.2.hasShrBorrows = Bool.false :=
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 hp_mem)
    exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false hfalse q.2.1 q.2.2
  rw [hnil] at hsm
  cases h : i.shrArgs
  · rfl
  · rw [h] at hsm; cases hsm

private theorem concreteAbsInterpG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (inst₁ inst₂ : HLLC.Iris.HasMagicSpecs GF)
    (hm : inst₁.mspecs = inst₂.mspecs) (E : CoPset) (prog_hllc : HLLC.Prog)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : HLLC.Val) (pureShr : Bool) :
    @ConcreteAbsInterpG hlc GF _ inst₁ E prog_hllc loansIn borrowsOut shrIn shrOut v_back pureShr =
    @ConcreteAbsInterpG hlc GF _ inst₂ E prog_hllc loansIn borrowsOut shrIn shrOut v_back pureShr := by
  unfold ConcreteAbsInterpG HLLC.Iris.wpM
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

private theorem funSpecPre_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (inst₁ inst₂ : HLLC.Iris.HasMagicSpecs GF)
    (hm : inst₁.mspecs = inst₂.mspecs) (E : CoPset) {prog : Prog} {prog_hllc : HLLC.Prog} :
    @funSpecPre hlc E GF _ inst₁ prog prog_hllc = @funSpecPre hlc E GF _ inst₂ prog prog_hllc := by
  funext i; unfold funSpecPre HLLC.Iris.wpM
  cases inst₁; cases inst₂; dsimp only at hm; subst hm; rfl

private theorem funSpecPost_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (inst₁ inst₂ : HLLC.Iris.HasMagicSpecs GF)
    (hm : inst₁.mspecs = inst₂.mspecs) (E : CoPset) {prog : Prog} {prog_hllc : HLLC.Prog} :
    @funSpecPost hlc E GF _ inst₁ prog prog_hllc = @funSpecPost hlc E GF _ inst₂ prog prog_hllc := by
  funext i r
  cases r with
  | val vs => simp only [funSpecPost, concreteAbsInterpG_congr_mspecs inst₁ inst₂ hm]
  | eff e => cases e <;> rfl

private theorem progFnSpecs_congr_mspecs {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (inst₁ inst₂ : HLLC.Iris.HasMagicSpecs GF)
    (hm : inst₁.mspecs = inst₂.mspecs) (E : CoPset) (prog : Prog) (prog_hllc : HLLC.Prog) :
    @ProgFnSpecs hlc st E GF _ inst₁ prog prog_hllc = @ProgFnSpecs hlc st E GF _ inst₂ prog prog_hllc := by
  unfold ProgFnSpecs
  rw [funSpecPre_congr_mspecs inst₁ inst₂ hm, funSpecPost_congr_mspecs inst₁ inst₂ hm]

theorem fn_body_sound_sym {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [instM : HLLC.Iris.HasMagicSpecs GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog_sym : Prog} {prog_hllc_raw : HLLC.Prog}
    (hregions : ∀ fn fd_s, prog_sym.findFun? fn = some fd_s → fd_s.regions.Nodup)
    {fd : LLBC.FunDecl} {fd_hllc : HLLC.FunDecl}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) prog_sym prog_hllc_raw}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_hllc : prog_hllc_raw.findFun? i.fnName = some fd_hllc)
    (hbc : BorrowChecksHLLC prog_sym prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      □ ProgFnSpecs st E prog_sym prog_hllc_raw -∗
      funSpecPre E i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              ((PL.compileFunDecl fd).params.zip paramBlocks ++
                ((PL.compileFunDecl fd).retVar, retBlock) ::
                  ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body)) @ st ; E {{ funSpecPost E i }} := by
  rcases instM with ⟨ms, p₀⟩
  let instBody : HLLC.Iris.HasMagicSpecs GF :=
    { mspecs := ms
      pureShr := (toSymbolicFunDecl fd).params.any (fun (_, τ) => τ.hasShrBorrows) }
  rw [progFnSpecs_congr_mspecs ⟨ms, p₀⟩ instBody rfl,
    funSpecPre_congr_mspecs ⟨ms, p₀⟩ instBody rfl,
    funSpecPost_congr_mspecs ⟨ms, p₀⟩ instBody rfl]
  letI : HLLC.Iris.HasMagicSpecs GF := instBody
  rcases hbc with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body,
    hinit, hsym_stmt, hlen_SK, hregs_p, hregs_r, hbody_hllc, _, hparams_hllc, _, hexit, hno_emit_fd⟩
  have hK_noTmp : ∀ k ∈ K_out, ∀ j, k.hasVar (tmpVar j) = Bool.false := by
    intro k hk_m j
    obtain ⟨idx, hidx_k, rfl⟩ := List.getElem_of_mem hk_m
    have hidx_s : idx < S_out.length := hlen_SK.symm ▸ hidx_k
    rcases hexit idx hidx_s with ⟨_, _, hk_eq⟩ | ⟨_, _, _, _, hrel⟩
    · rw [hk_eq]; rfl
    · exact StateRelHLLC.hasVar_tmpVar_false hrel
        (finalContHLLC_hasVar_tmpVar_false (toSymbolicFunDecl fd) absIds) j
  iintro #Hinv #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    ⟨%hb_len, %hl_loc_len, %henv⟩ Hret_sz Hret_sl Hblocks
  icases funSpecPre_extract_shrArgs_nil i $$ Hpre with ⟨Hpre, %hshr_nil_fn⟩
  have hshr_pure : i.shrArgs = [] ∨ HLLC.Iris.pureShrM GF = Bool.true := by
    cases hp : (toSymbolicFunDecl fd).params.any (fun (_, τ) => τ.hasShrBorrows)
    · exact .inl (hshr_nil_fn (by rwa [hi_fd]))
    · exact .inr hp
  have hb_len_f : paramBlocks.length = fd.params.length := by
    have hp_eq : (toSymbolicFunDecl fd).params.length = fd.params.length := by simp [toSymbolicFunDecl]
    exact hb_len.trans ((hi_fd ▸ i.hlen_pls).trans hp_eq)
  have hl_loc_f : localBlocks'.length = fd.locals.length := by simpa [PL.compileFunDecl] using hl_loc_len
  iapply _root_.Iris.fupd_wp
  imod (initSym_entry_sound hsub hi_fd hfind_hllc hinit hregs_p hbody_hllc hparams_hllc
    hb_len hl_loc_len henv) $$ Hinv Hpre Hret_sz Hret_sl Hblocks
    with ⟨%muts, %paramShrs, %syms, %A_out, %ρ₀, ⟨%hb, %hdisjExt, %hbmap_env, %hrwf₀⟩, Hfr₀, Hwp₀⟩
  imodintro
  rw [← show (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof).fillItem
      (LLBC.Iris.toRuntimeStmt calleeEnv fd.body) =
      PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
        (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  have hbody_sym : ofSymbolicStmt (toSymbolicFunDecl fd).body = fd.body := ofSymbolicStmt_toSymbolicStmt fd.body
  rw [← hbody_sym]
  iapply (_root_.Iris.wp_mono (Φ := BranchPost E prog_hllc_raw
      (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      S_out K_out i.Ψ_hllc)
    (fun w => by
      dsimp only [PL.Iris.EctxItem.fillItem]
      exact finalSym_exit_to_funSpecPost (st := st) hsub hi_fd hinit hregs_r hb hdisjExt
        hb_len_f hl_loc_f hlen_SK hexit hshr_pure w))
  have hp_stmt : (∀ k ∈ K_out, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω₀ ρ₀ := ⟨hK_noTmp, hrwf₀⟩
  ihave Hstmt := stmt_sound (st := st) hsub hregions hbmap_env hsym_stmt hno_emit_fd
  irevert Hstmt; unfold StmtGoal; iintro Hstmt
  iapply Hstmt $$ [] %ρ₀ %(i.Ψ_hllc) %hp_stmt Hfr₀ Hwp₀
  · imodintro; iexact Hall

theorem fn_body_sound {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hregions : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s → fd_s.regions.Nodup)
    {fd : LLBC.FunDecl} {fd_hllc : HLLC.FunDecl}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (toSymbolicProg prog) prog_hllc_raw}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_hllc : prog_hllc_raw.findFun? i.fnName = some fd_hllc)
    (hbc : BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      □ ProgFnSpecs st E (toSymbolicProg prog) prog_hllc_raw -∗
      funSpecPre E i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              ((PL.compileFunDecl fd).params.zip paramBlocks ++
                ((PL.compileFunDecl fd).retVar, retBlock) ::
                  ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (LLBC.Iris.toRuntimeStmt calleeEnv fd.body)) @ st ; E {{ funSpecPost E i }} := by
  iintro #Hinv _ #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks
  rw [show LLBC.Iris.toRuntimeStmt calleeEnv fd.body =
      PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body from rfl]
  iapply (fn_body_sound_sym (st := st) hsub hregions hi_fd hfind_hllc hbc) $$
    Hinv Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks

private theorem forall2_borrowChecksHLLC_findFun {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    {fn : FunName} {fd_sym : FunDecl}
    (hfind : (toSymbolicProg prog).findFun? fn = some fd_sym) :
    ∃ fd fd_hllc,
      prog.findFun? fn = some fd ∧
      fd_sym = toSymbolicFunDecl fd ∧
      prog_hllc_raw.findFun? fn = some fd_hllc ∧
      BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc := by
  have go : ∀ {ps : List LLBC.FunDecl} {hs : List HLLC.FunDecl},
      List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (ps.map toSymbolicFunDecl) hs →
      (ps.map toSymbolicFunDecl).find? (fun d => d.name == fn) = some fd_sym →
      ∃ fd fd_hllc,
        ps.find? (fun d => d.name == fn) = some fd ∧
        fd_sym = toSymbolicFunDecl fd ∧
        hs.find? (fun d => d.name == fn) = some fd_hllc ∧
        BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc := by
    intro ps hs hf; induction ps generalizing hs with
    | nil => intro h; simp at h
    | cons d ds ih =>
      cases hs with
      | nil => cases hf
      | cons dh dhs =>
        cases hf with
        | cons hbc_d hfa_tl =>
          have hname_h := (BorrowChecksHLLC.fd_hllc_sig hbc_d).1
          have hname_s : (toSymbolicFunDecl d).name = d.name := rfl
          intro h
          simp only [List.map_cons, List.find?_cons, hname_s] at h
          by_cases heq : d.name == fn
          · simp only [heq] at h; cases h
            refine ⟨d, dh, by simp [heq], rfl, ?_, hbc_d⟩
            simp [hname_h, hname_s, heq]
          · simp only [heq] at h
            obtain ⟨fd, fd_hllc, hp, hs_eq, hh, hbc⟩ := ih hfa_tl h
            refine ⟨fd, fd_hllc, by simp [heq, hp], hs_eq, ?_, hbc⟩
            simp [hname_h, hname_s, heq, hh]
  exact go hfa hfind

theorem prog_fnSpecs_sound {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      □ ProgFnSpecs st E (toSymbolicProg prog) prog_hllc_raw := by
  have hregions : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s → fd_s.regions.Nodup := by
    intro fn fd_s hf
    obtain ⟨fd, _, _, rfl, _, _, _, _, _, _, _, _, hinit, _⟩ := forall2_borrowChecksHLLC_findFun hfa hf
    exact InitSym.nodup_regions hinit
  refine LLBC.Iris.wp_prog_specs fun i => ?_
  obtain ⟨fd, fd_hllc, hfind_llbc, hi_fd, hfind_hllc, hbc⟩ := forall2_borrowChecksHLLC_findFun hfa i.hfd
  rcases hbc with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
  have hbc' : BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw (toSymbolicFunDecl fd) fd_hllc :=
    ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
  have hp_len : (PL.compileFunDecl fd).params.length = i.arg_pls.length := by
    have h1 : (PL.compileFunDecl fd).params.length = (toSymbolicFunDecl fd).params.length := by
      simp [PL.compileFunDecl, toSymbolicFunDecl]
    exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
  exact ⟨fd, hfind_llbc, hp_len, (InitSym.nodup_plCompileFunDecl hinit).2.2,
    fn_body_sound hsub hregions hi_fd hfind_hllc hbc'⟩

/-! ## Section 5: Closed Entry-Point Transfer (`hllc_wp_to_pl_wp` & `pl_safe_of_borrowChecksHLLC_wp`) -/

private theorem simVal_eq_of_noLam : ∀ {v₁ v₂ : HLLC.Val}, HLLC.SimVal v₁ v₂ →
    hllcValHasNoLam v₁ = Bool.true → v₁ = v₂
  | _, _, .lit _, _ | _, _, .rawPtr _ _, _ => rfl
  | _, _, .pair h₀ h₁, hno => by
    simp only [hllcValHasNoLam, Bool.and_eq_true] at hno
    rw [simVal_eq_of_noLam h₀ hno.1, simVal_eq_of_noLam h₁ hno.2]
  | _, _, .inl h₀, hno => by simp only [hllcValHasNoLam] at hno; rw [simVal_eq_of_noLam h₀ hno]
  | _, _, .inr h₀, hno => by simp only [hllcValHasNoLam] at hno; rw [simVal_eq_of_noLam h₀ hno]
  | _, _, .lam _ _, hno => by simp [hllcValHasNoLam] at hno

private theorem simValStar_eq_of_noLam {v₁ v₂ : HLLC.Val} (h : HLLC.SimValStar v₁ v₂)
    (hno : hllcValHasNoLam v₁ = Bool.true) : v₁ = v₂ := by
  induction h with
  | refl _ => rfl
  | step h₁ _ ih =>
    have heq := simVal_eq_of_noLam h₁ hno; subst heq; exact ih hno

private theorem hasValConcretizes_to_valConcretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    (hp : OwnPlainVal v hv) (addrof : LLBC.Loan → PL.Addr) :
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

private theorem findFun?_toSymbolicProg_eq {prog : LLBC.Prog} {fn : FunName} {fd : LLBC.FunDecl}
    (hfind : prog.findFun? fn = some fd) :
    (toSymbolicProg prog).findFun? fn = some (toSymbolicFunDecl fd) := by
  induction prog with
  | nil => simp [LLBC.Prog.findFun?] at hfind
  | cons d ds ih =>
    have hname : (toSymbolicFunDecl d).name = d.name := rfl
    simp only [LLBC.Prog.findFun?, List.find?_cons] at hfind
    simp only [toSymbolicProg, List.map_cons, Prog.findFun?, List.find?_cons, hname]
    cases heq : d.name == fn
    · rw [heq] at hfind; exact ih hfind
    · rw [heq] at hfind; cases hfind; rfl

theorem hllc_wpWith_call_nil_to_raw {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF} {E : CoPset}
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible prog_hllc_raw MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet prog_hllc_raw := by simp)
    (φ : HLLC.Iris.RtVal → Prop) :
    HLLC.Iris.wpWith MSpecs (GF := GF) E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) ⊢
      HLLC.Iris.wpWith MSpecs E prog_hllc_raw (.call fd.name [])
        (fun r₁ => iprop(⌜∃ r₂, HLLC.SimRtValStar r₁ r₂ ∧ φ r₂⌝)) := by
  rcases hprog with rfl | rfl
  · exact HLLC.Iris.wpWith_mono fun r => BI.pure_mono fun h => ⟨r, .refl r, h⟩
  · have hprog_wt : HLLC.ProgWellTyped prog_hllc_raw := progWellTyped_of_borrowChecksHLLC hfa
    obtain ⟨fd_hllc, hfind_h, hparams_ty, _⟩ :=
      progSigsMatch_of_forall₂_borrowChecksHLLC hfa fd.name (toSymbolicFunDecl fd)
        (findFun?_toSymbolicProg_eq hfind)
    have hps_nil : (toSymbolicFunDecl fd).params = [] := by simp [toSymbolicFunDecl, hparams]
    rw [hps_nil, List.map_nil] at hparams_ty
    have hwt_call : HLLC.HasType prog_hllc_raw [] (.call fd.name []) fd_hllc.retTy :=
      .call hfind_h (by rw [hparams_ty]; exact .nil)
    have hsimp_call : HLLC.simplify (.call fd.name []) = .call fd.name [] := by
      rw [HLLC.simplify_call, List.map_nil, HLLC.simplifyHead_eq]
    have h := HLLC.wpWith_simplify_symm_pure (GF := GF) (E := E) hprog_wt hwt_call hmagic hmagic_prog
      (by simp) φ
    rwa [hsimp_call] at h

theorem hllc_wp_call_nil_to_raw {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {E : CoPset}
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (φ : HLLC.Iris.RtVal → Prop) :
    HLLC.Iris.wp (GF := GF) E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) ⊢
      HLLC.Iris.wp E prog_hllc_raw (.call fd.name [])
        (fun r₁ => iprop(⌜∃ r₂, HLLC.SimRtValStar r₁ r₂ ∧ φ r₂⌝)) :=
  hllc_wpWith_call_nil_to_raw hfa hprog hfind hparams
    (HLLC.Iris.MagicSpecs.SimCompatible.empty prog_hllc_raw) (fun fd _ => fd.body.magicRetValid_top) φ

private theorem hasMutBorrows_false_of_hasBorrows_false {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasMutBorrows = Bool.false := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.hasMutBorrows]

theorem hllc_wpWith_to_pl_wp {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible prog_hllc_raw MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet prog_hllc_raw := by simp)
    (φ : HLLC.Iris.RtVal → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      HLLC.Iris.wpWith MSpecs E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call fd.name []) @ st ; E {{ w,
        ⌜w = .eff .panic ∧ φ .panic⌝ ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (r₂ : HLLC.Iris.RtVal),
          ⌜w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
            TyMatchesLLBC (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
            HLLC.SimRtValStar (.val (if (toSymbolicTy fd.retTy).hasMutBorrows && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret)) r₂ ∧ φ r₂⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret) }} := by
  letI : HLLC.Iris.HasMagicSpecs GF := { mspecs := MSpecs }
  have hps_sym : (toSymbolicFunDecl fd).params = [] := by simp [toSymbolicFunDecl, hparams]
  have hret_sz : (toSymbolicFunDecl fd).retTy.sizeof = fd.retTy.sizeof := by
    have := sizeof_toLLBCTy (toSymbolicFunDecl fd).retTy
    dsimp only [toSymbolicFunDecl] at this; rw [toLLBCTy_toSymbolicTy_eq fd.retTy] at this; exact this.symm
  let idx : FunSpecIdx (hlc := hlc) (GF := GF) (toSymbolicProg prog) prog_hllc_raw :=
    { fnName := fd.name
      fd := toSymbolicFunDecl fd
      hfd := findFun?_toSymbolicProg_eq hfind
      arg_pls := []
      arg_llbcs := []
      arg_hvs := []
      shrArgs := []
      hlen_pls := by simp [hps_sym]
      Ψ_hllc := fun r₁ => iprop(⌜∃ r₂, HLLC.SimRtValStar r₁ r₂ ∧ φ r₂⌝) }
  iintro #Hinv #Hprog Hwp
  ihave #Hall := prog_fnSpecs_sound (st := st) hsub hfa $$ Hinv Hprog
  ihave Hwp_raw := hllc_wpWith_call_nil_to_raw hfa hprog hfind hparams hmagic hmagic_prog φ $$ Hwp
  ihave Hpre : funSpecPre E idx $$ [Hwp_raw]
  · unfold funSpecPre; iexists []
    isplitl []
    · ipureintro; dsimp only [idx]; rw [hps_sym]; exact ⟨rfl, rfl, rfl, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, List.map]; iexact Hwp_raw
  iapply _root_.Iris.wp_fupd
  iapply (_root_.Iris.wp_mono (Φ := funSpecPost E idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold funSpecPost FunDecl.hasMutSignature; dsimp only [idx]; rw [hps_sym]
      dsimp only [toSymbolicFunDecl]
      simp only [List.any_nil, Bool.false_or]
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
        unfold funSpecPost; dsimp only [idx]
        iintro Hfupd; imod Hfupd with ⟨%r₂, %hsim, %hφ⟩
        cases hsim; imodintro; ileft; ipureintro; exact ⟨rfl, hφ⟩
      | ret | brk _ | cont _ =>
        unfold funSpecPost; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show (PL.Iris.Expr.call fd.name []) =
        PL.Iris.Expr.call (funSpecFn idx) (PL.Iris.EctxItem.valExprs (funSpecArgs idx)) from rfl]
    irevert Hall; unfold ProgFnSpecs LLBC.Iris.AllFnSpecs; iintro #Hall
    iapply Hall $$ %idx Hpre

theorem hllc_wp_to_pl_wp {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (φ : HLLC.Iris.RtVal → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      HLLC.Iris.wp E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call fd.name []) @ st ; E {{ w,
        ⌜w = .eff .panic ∧ φ .panic⌝ ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (r₂ : HLLC.Iris.RtVal),
          ⌜w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
            TyMatchesLLBC (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
            HLLC.SimRtValStar (.val (if (toSymbolicTy fd.retTy).hasMutBorrows && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret)) r₂ ∧ φ r₂⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret) }} :=
  hllc_wpWith_to_pl_wp (st := st) hsub hfa hprog hfind hparams
    (HLLC.Iris.MagicSpecs.SimCompatible.empty prog_hllc_raw) (fun fd _ => fd.body.magicRetValid_top) φ

private theorem ownPlainVal_hasNoLam {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : OwnPlainVal v_llbc hv) : hllcValHasNoLam hv = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [hllcValHasNoLam, ih₀, ih₁]
  | left _ ih | right _ ih => exact ih

theorem hllc_wpWith_to_pl_wp_plain {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {MSpecs : HLLC.Iris.MagicSpecs GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    (hmagic : HLLC.Iris.MagicSpecs.SimCompatible prog_hllc_raw MSpecs)
    (hmagic_prog : HLLC.Prog.MagicRetValid hmagic.validRet prog_hllc_raw := by simp)
    (φ : HLLC.Iris.RtVal → Prop)
    (hnot_panic : ¬ φ .panic) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      HLLC.Iris.wpWith MSpecs E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call fd.name []) @ st ; E {{ w,
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
          w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
          OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
          LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
          φ (.val hv_ret)⌝ }} := by
  iintro #Hinv #Hprog Hwp
  ihave Hwp_e := hllc_wpWith_to_pl_wp (st := st) hsub hfa hprog hfind hparams hmagic hmagic_prog φ $$
    Hinv Hprog Hwp
  have hnm := hasMutBorrows_false_of_hasBorrows_false hnb
  iapply (_root_.Iris.wp_mono (fun w => by
    iintro (⟨_, %hφ⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, %r₂, ⟨%hw, %hlen, %htm, %hsim, %hφ⟩, Hvc⟩)
    · exact False.elim (hnot_panic hφ)
    · simp only [hnm, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsim
      have hp := htm.inv_plain hnb
      icases hasValConcretizes_to_valConcretizes hp.to_ownPlainVal (fun _ => default) $$ Hvc with %hvc
      cases hsim with
      | val hsv =>
        have heq := simValStar_eq_of_noLam hsv (ownPlainVal_hasNoLam hp.to_ownPlainVal)
        subst heq; ipureintro; exact ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

theorem hllc_wp_to_pl_wp_plain {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    (φ : HLLC.Iris.RtVal → Prop)
    (hnot_panic : ¬ φ .panic) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.ownLLBCProg prog -∗
      HLLC.Iris.wp E prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)) -∗
      WP (PL.Iris.Expr.call fd.name []) @ st ; E {{ w,
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
          w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
          OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
          LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
          φ (.val hv_ret)⌝ }} :=
  hllc_wpWith_to_pl_wp_plain (st := st) hsub hfa hprog hfind hparams hnb
    (HLLC.Iris.MagicSpecs.SimCompatible.empty prog_hllc_raw) (fun fd _ => fd.body.magicRetValid_top)
    φ hnot_panic

theorem pl_safe_of_borrowChecksHLLC_wp
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (φ : HLLC.Iris.RtVal → Prop)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝))) :
    let postPL : PL.Iris.RtVal → Prop := fun w =>
      (w = .eff .panic ∧ φ .panic) ∨
      ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val) (r₂ : HLLC.Iris.RtVal),
        w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
        TyMatchesLLBC (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
        HLLC.SimRtValStar (.val (if (toSymbolicTy fd.retTy).hasMutBorrows && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret)) r₂ ∧ φ r₂
    let σ₀ : PL.Iris.RtState :=
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) σ₀ (fun v _ => postPL v) := by
  intro postPL σ₀
  have Hwp_pl : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LLBC.Iris.LLBCInv -∗ LLBC.Iris.ownLLBCProg prog -∗
        WP (PL.Iris.Expr.call fd.name []) {{ v, ⌜postPL v⌝ }} := by
    intro inst
    iintro #Hinv #Hprog
    ihave Hwp_h := @hwp inferInstance
    ihave Hwp_e := hllc_wp_to_pl_wp (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
      hfa hprog hfind hparams φ $$ Hinv Hprog Hwp_h
    iapply (_root_.Iris.wp_mono (fun w => by
      iintro (%hp | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, %r₂, %h, _⟩)
      · ipureintro; exact .inl hp
      · ipureintro; exact .inr ⟨vs_ret, v_ret_llbc, hv_ret, backHVs, r₂, h⟩)) $$ Hwp_e
  exact LLBC.Iris.llbc_adequacy_prog prog (.call fd.name []) postPL Hwp_pl

theorem pl_safe_of_borrowChecksHLLC_wp_plain
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hfa : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc_raw) (toSymbolicProg prog) prog_hllc_raw)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    (φ : HLLC.Iris.RtVal → Prop)
    (hnot_panic : ¬ φ .panic)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝))) :
    let postPlain : PL.Iris.RtVal → Prop := fun w =>
      ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
        w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
        OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
        LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
        φ (.val hv_ret)
    let σ₀ : PL.Iris.RtState :=
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) σ₀ (fun v _ => postPlain v) := by
  intro postPlain σ₀
  have Hwp_pl : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LLBC.Iris.LLBCInv -∗ LLBC.Iris.ownLLBCProg prog -∗
        WP (PL.Iris.Expr.call fd.name []) {{ v, ⌜postPlain v⌝ }} := by
    intro inst
    iintro #Hinv #Hprog
    ihave Hwp_h := @hwp inferInstance
    iapply hllc_wp_to_pl_wp_plain (st := .NotStuck) (E := ⊤) CoPset.subseteq_top
      hfa hprog hfind hparams hnb φ hnot_panic $$ Hinv Hprog Hwp_h
  exact LLBC.Iris.llbc_adequacy_prog prog (.call fd.name []) postPlain Hwp_pl

end LeanDev.LLBCSharp.IrisWP
