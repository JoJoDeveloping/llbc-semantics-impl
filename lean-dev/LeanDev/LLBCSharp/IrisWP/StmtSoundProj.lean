import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound

/-!
# Stage 1a Symbolic Projectors, Call-Boundary Contract, & `expandSymSum` (`StmtSoundProj`)

Companion helper module for `StmtSound.lean`:
1. Generalized `TyMatchesLLBC`, `llbcShrLeaves`, `shrTokAt`, `ShrTokMatch`, `llbcProjSlotsAt`,
   `adtShrSlotsAt`, and backward-compatible `Send`/`Sync` lemmas.
2. `ConcreteAbsInterpG` (preserved verbatim for borrow-only signatures), `ConcreteAbsInterpProjG`
   (Stage 1a symbolic projectors), `FunDecl.hasProjSig`, and the exact
   equivalence `concreteAbsInterpG_iff_projG` on borrow-only signatures.
3. `StateProjWF` preservation helpers and 2-branch `expandSymSum` soundness.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Generalized `TyMatchesLLBC`, `llbcShrLeaves`, `ShrTokMatch`, & `Send`/`Sync` -/

section MatchersAndSendSync

def llbcLoansAt (ρ : RegionVar) : LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcLoansAt ρ τ₀ v₀ ++ llbcLoansAt ρ τ₁ v₁
  | .refMut ρ' τ, .borrowMut ℓ_pl _ => if ρ' == ρ then [(ℓ_pl, τ)] else []
  | _, _ => []

/-- General matching of an LLBC call value against a signature type, allowing borrow-only
    references (`mut`, `shr`) as well as Stage 1a sums, borrow-bearing ADTs, keyed mutable
    borrows (`mutProj`), and opaque shared borrows (`shrProj`). -/
inductive TyMatchesLLBC : LLBCSharp.Ty → LLBC.Val → DataVal → Prop where
  | plain {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_llbc hv → TyMatchesLLBC τ v_llbc hv
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : DataVal} :
      TyMatchesLLBC τ₀ v₀ hv₀ → TyMatchesLLBC τ₁ v₁ hv₁ →
      TyMatchesLLBC (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | mut {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_in_llbc hv →
      TyMatchesLLBC (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv
  | shr {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      τ.hasBorrows = Bool.false → TyMatchesLLBC (.ref ρ τ) (.borrowShr ℓ_pl) hv
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv : DataVal} :
      TyMatchesLLBC τ₀ v₀ hv → τ₁_llbc.sizeof = τ₁.sizeof →
      TyMatchesLLBC (.sum τ₀ τ₁) (.left v₀ τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv : DataVal} :
      TyMatchesLLBC τ₁ v₁ hv → τ₀_llbc.sizeof = τ₀.sizeof →
      TyMatchesLLBC (.sum τ₀ τ₁) (.right v₁ τ₀_llbc) (.inr hv)
  | adt {s s_llbc : LLBC.AdtSpec} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal} :
      s.hasBorrows = Bool.true → LLBC.AdtSpec.EqUpToRegions s_llbc s →
      LLBC.ModelValHasTy mv s_llbc.model → vs.length = s_llbc.sizeof →
      TyMatchesLLBC (.adt s) (.adt s_llbc mv ownAux vs) (.adt s.name mv)
  | mutProj {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal} :
      τ.hasBorrows = Bool.true → τ.flatMut = Bool.true → SymTyMatchesOwn τ v_in_llbc hv →
      TyMatchesLLBC (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv
  | shrProj {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {hv : DataVal} :
      τ.hasBorrows = Bool.true → τ.flatMut = Bool.true → DataValHasTy hv (eraseTyData τ) →
      TyMatchesLLBC (.ref ρ τ) (.borrowShr ℓ_pl) hv

/-- Shared-reference leaves `(ρ, ℓ_pl, τ, hv)` of a value matched by `TyMatchesLLBC`. -/
def llbcShrLeaves : LLBCSharp.Ty → LLBC.Val → DataVal →
    List (RegionVar × LLBC.Loan × LLBCSharp.Ty × DataVal)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁ => llbcShrLeaves τ₀ v₀ hv₀ ++ llbcShrLeaves τ₁ v₁ hv₁
  | .sum τ₀ _, .left v₀ _, .inl hv₀ => llbcShrLeaves τ₀ v₀ hv₀
  | .sum _ τ₁, .right v₁ _, .inr hv₁ => llbcShrLeaves τ₁ v₁ hv₁
  | .ref ρ τ, .borrowShr ℓ_pl, hv => [(ρ, ℓ_pl, τ, hv)]
  | _, _, _ => []

/-- Shared tokens `(ℓ_pl, q, u_pl)` of the leaves in region `ρ`. -/
def shrTokAt (ρ : RegionVar) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    List (LLBC.Loan × ShrFrac × LLBC.Val) :=
  (xs.filter (fun x => x.1 == ρ)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))

/-- `xs` attaches a fraction `q` and a concrete referent `u_pl` (matching `hv` at type `τ`)
    to each shared leaf `(ρ, ℓ_pl, τ, hv)`, in order. Reduces definitionally to
    `ShrPlainValTy` whenever `l.2.2.1.hasBorrows = Bool.false`. -/
def ShrTokMatch (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (leaves : List (RegionVar × LLBC.Loan × LLBCSharp.Ty × DataVal)) : Prop :=
  List.Forall₂ (fun x l =>
    x.1 = l.1 ∧ x.2.1 = l.2.1 ∧
    (if l.2.2.1.hasBorrows then SymTyMatchesShr l.2.2.1 x.2.2.2 l.2.2.2 ∧ l.2.2.1.flatMut = Bool.true
     else ShrPlainValTy l.2.2.1 x.2.2.2 l.2.2.2) ∧
    x.2.2.2.sizeof = l.2.2.1.sizeof) xs leaves

theorem TyMatchesLLBC.isLLBC {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.isLLBC = Bool.true := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.isLLBC
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, ih₀, ih₁]
  | «mut» _ hp => simp [LLBC.Val.isLLBC, hp.to_ownPlainVal.isLLBC]
  | shr _ | adt _ _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.isLLBC, ih]
  | mutProj _ _ hown => simp [LLBC.Val.isLLBC, hown.isLLBC]

theorem TyMatchesLLBC.hasOuterLoan_false {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.hasOuterLoan = Bool.false := by
  induction h with
  | plain _ hp => exact hp.to_ownPlainVal.hasOuterLoan_false
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | «mut» _ _ | shr _ | adt _ _ _ _ | mutProj _ _ _ | shrProj _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.hasOuterLoan, ih]

theorem TyMatchesLLBC.sizeof_eq {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC τ v_llbc hv) : v_llbc.sizeof = τ.sizeof := by
  induction h with
  | plain _ hp => exact hp.sizeof_eq
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | «mut» _ _ | shr _ | mutProj _ _ _ | shrProj _ _ _ => rfl
  | left _ hsz ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz]
  | right _ hsz ih => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih, hsz]
  | @adt s s_llbc _ _ _ _ heq _ _ =>
    cases heq with
    | mk hlen _ => rfl

theorem TyMatchesLLBC.of_symTyMatchesOwn {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v_llbc hv) (hflat : τ.flatMut = Bool.true) :
    TyMatchesLLBC τ v_llbc hv := by
  cases hnb : τ.hasBorrows with
  | false => exact .plain hnb (h.to_ownPlainValTy hnb)
  | true =>
    induction h with
    | bool _ | int _ | unit | rawPtr _ _ _ => simp [Ty.hasBorrows] at hnb
    | unsafeCell _ _ _ =>
      simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
      simp [Ty.hasBorrows, hflat] at hnb
    | adt heq hmv hlen _ => exact .adt hnb heq hmv hlen
    | @ref ρ' τ' ℓ hv_in ht =>
      cases hτ : τ'.hasBorrows with
      | false => exact .shr hτ
      | true => exact .shrProj hτ hflat ht
    | @refMut ρ' τ' ℓ v_in hv' his houter hnoshr hsz ht fplain =>
      have hnb₀ : τ'.hasBorrows = Bool.false := by simpa [Ty.flatMut] using hflat
      exact .mut hnb₀ (fplain hnb₀)
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ h₀ h₁ ih₀ ih₁ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      have m₀ : TyMatchesLLBC τ₀ v₀ hv₀ := by
        cases h0 : τ₀.hasBorrows with
        | false => exact .plain h0 (h₀.to_ownPlainValTy h0)
        | true => exact ih₀ hflat.1 h0
      have m₁ : TyMatchesLLBC τ₁ v₁ hv₁ := by
        cases h1 : τ₁.hasBorrows with
        | false => exact .plain h1 (h₁.to_ownPlainValTy h1)
        | true => exact ih₁ hflat.2 h1
      exact .pair m₀ m₁
    | @left τ₀ τ₁ v₀ τ₁_llbc hv₀ h₀ hsz₁ ih =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      have m₀ : TyMatchesLLBC τ₀ v₀ hv₀ := by
        cases h0 : τ₀.hasBorrows with
        | false => exact .plain h0 (h₀.to_ownPlainValTy h0)
        | true => exact ih hflat.1 h0
      exact .left m₀ hsz₁
    | @right τ₀ τ₁ v₁ τ₀_llbc hv₁ h₁ hsz₀ ih =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      have m₁ : TyMatchesLLBC τ₁ v₁ hv₁ := by
        cases h1 : τ₁.hasBorrows with
        | false => exact .plain h1 (h₁.to_ownPlainValTy h1)
        | true => exact ih hflat.2 h1
      exact .right m₁ hsz₀

theorem llbcShrLeaves_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    ∀ (v_llbc : LLBC.Val) (hv : DataVal), llbcShrLeaves τ v_llbc hv = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro v_llbc hv; cases v_llbc <;> cases hv <;> rfl

theorem llbcLoansAt_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    ∀ {r : RegionVar} {v_llbc : LLBC.Val}, llbcLoansAt r τ v_llbc = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro r v_llbc
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> simp [llbcLoansAt, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ =>
    intro _ v_llbc; cases v_llbc <;> rfl

theorem ShrTokMatch.split_append {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {l₀ l₁ : List (RegionVar × LLBC.Loan × Ty × DataVal)}
    (h : ShrTokMatch xs (l₀ ++ l₁)) :
    ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧ ShrTokMatch xs₀ l₀ ∧ ShrTokMatch xs₁ l₁ := by
  induction l₀ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons _ _ ih =>
    cases h with
    | @cons x _ xs' _ hx hrest =>
      obtain ⟨xs₀, xs₁, rfl, hm₀, hm₁⟩ := ih hrest
      exact ⟨x :: xs₀, xs₁, rfl, .cons hx hm₀, hm₁⟩

theorem TyMatchesLLBC.inv_pair {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC (.pair τ₀ τ₁) v_llbc hv) :
    ∃ v₀ v₁ hv₀ hv₁, v_llbc = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      TyMatchesLLBC τ₀ v₀ hv₀ ∧ TyMatchesLLBC τ₁ v₁ hv₁ := by
  cases h with
  | pair hm₀ hm₁ => exact ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩
  | plain hnb hp =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases hp with
    | pair hp₀ hp₁ => exact ⟨_, _, _, _, rfl, rfl, .plain hnb.1 hp₀, .plain hnb.2 hp₁⟩

theorem TyMatchesLLBC.inv_plain {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBC τ v_llbc hv) :
    OwnPlainValTy τ v_llbc hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | left _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .left (ih hnb.1) hsz
  | right _ hsz ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .right (ih hnb.2) hsz
  | «mut» _ _ | shr _ | mutProj _ _ _ | shrProj _ _ _ => simp [Ty.hasBorrows] at hnb
  | adt hbor _ _ _ => dsimp only [Ty.hasBorrows] at hnb; rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBC.inv_mut_plain {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBC (.refMut ρ τ) v_llbc hv) :
    ∃ ℓ_pl v_in, v_llbc = .borrowMut ℓ_pl v_in ∧ OwnPlainValTy τ v_in hv := by
  cases h with
  | plain hnb' _ => simp [Ty.hasBorrows] at hnb'
  | «mut» _ hp => exact ⟨_, _, rfl, hp⟩
  | mutProj hbor _ _ => rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBC.inv_shr_plain {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBC (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl := by
  cases h with
  | plain hnb' _ => simp [Ty.hasBorrows] at hnb'
  | shr _ => exact ⟨_, rfl⟩
  | shrProj hbor _ _ => rw [hbor] at hnb; cases hnb

theorem TyMatchesLLBC.inv_shr_ref {ρ : RegionVar} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl ∧ τ.flatMut = Bool.true := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | shr hnb => exact ⟨_, rfl, Ty.flatMut_of_hasBorrows_false hnb⟩
  | shrProj _ hflat _ => exact ⟨_, rfl, hflat⟩

private theorem adtSpec_flags_of_eqUpToRegions {s₁ s₂ : LLBC.AdtSpec}
    (h : LLBC.AdtSpec.EqUpToRegions s₁ s₂) : s₁.flags = s₂.flags := by
  cases h with | mk _ _ => rfl

theorem SymTyMatchesOwn.ownValCells_send {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal} {a : PL.Addr} {γt γt' : LLBC.ThreadId}
    (hsend : τ.isSend = Bool.true) (hflat : τ.flatMut = Bool.true) (h : SymTyMatchesOwn τ v hv) :
    LLBC.Iris.ownValCells (GF := GF) γt a v ⊢ LLBC.Iris.ownValCells γt' a v := by
  induction h generalizing a with
  | bool _ | int _ | unit | rawPtr _ _ _ | ref _ =>
    dsimp only [LLBC.Iris.ownValCells]; iintro $
  | unsafeCell _ _ _ =>
    dsimp only [LLBC.Iris.ownValCells]; iintro $
  | @adt s s_llbc mv ownAux vs heq hmv hlen _ =>
    have hs : s_llbc.flags.isSend = Bool.true := by
      rw [adtSpec_flags_of_eqUpToRegions heq]; simpa [Ty.isSend] using hsend
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%hlen_v, Hsl, Hadt⟩
    isplitl []; · ipureintro; exact hlen_v
    iframe Hsl
    iapply ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).hSend
      hs mv ownAux vs γt γt' hmv)
    iexact Hadt
  | @refMut ρ' τ' ℓ v_in hv' his houter hnoshr hsz ht fplain =>
    have hnb : τ'.hasBorrows = Bool.false := by simpa [Ty.flatMut] using hflat
    simp only [Ty.isSend] at hsend
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%a', #Haddr, Hptr, Hcells⟩
    iexists a'; iframe Haddr Hptr
    iapply OwnPlainValTy.ownValCells_send hsend (fplain hnb) $$ Hcells
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isSend, Ty.flatMut, Bool.and_eq_true] at hsend hflat
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨H₀, H₁⟩
    isplitl [H₀]; · iapply ih₀ hsend.1 hflat.1 $$ H₀
    · iapply ih₁ hsend.2 hflat.2 $$ H₁
  | left _ _ ih =>
    simp only [Ty.isSend, Ty.flatMut, Bool.and_eq_true] at hsend hflat
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Htag, Hv, Hpad⟩
    iframe Htag Hpad
    iapply ih hsend.1 hflat.1 $$ Hv
  | right _ _ ih =>
    simp only [Ty.isSend, Ty.flatMut, Bool.and_eq_true] at hsend hflat
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Htag, Hv, Hpad⟩
    iframe Htag Hpad
    iapply ih hsend.2 hflat.2 $$ Hv

theorem tyMatchesLLBC_send {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal} {vs_out : PL.PLVal}
    {γt γt' : LLBC.ThreadId}
    (hsend : τ.isSend = Bool.true) (htm : TyMatchesLLBC τ v_llbc hv) :
    LLBC.Iris.ownVal (GF := GF) γt v_llbc vs_out ⊢ LLBC.Iris.ownVal γt' v_llbc vs_out := by
  induction htm generalizing vs_out with
  | plain _ hp => exact OwnPlainValTy.ownVal_send hsend hp
  | @pair _ _ v₀ v₁ _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨⟨%vs₀, %vs₁, %hvs, #Hc₀, #Hc₁⟩, Hno₀, Hno₁⟩
    ihave H₀ : (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr γt v₀) $$ [Hno₀]
    · iframe Hc₀ Hno₀
    ihave H₁ : (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr γt v₁) $$ [Hno₁]
    · iframe Hc₁ Hno₁
    have ih₀' : (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v₀) ⊢
        (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt' v₀) := by
      simpa only [LLBC.Iris.ownVal] using ih₀ hsend.1
    have ih₁' : (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v₁) ⊢
        (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt' v₁) := by
      simpa only [LLBC.Iris.ownVal] using ih₁ hsend.2
    icases ih₀' $$ H₀ with ⟨-, Hno₀'⟩
    icases ih₁' $$ H₁ with ⟨-, Hno₁'⟩
    isplitl []
    · iexists vs₀, vs₁; isplitl []; · ipureintro; exact hvs
      · iframe Hc₀ Hc₁
    · iframe Hno₀' Hno₁'
  | «mut» _ hp =>
    simp only [Ty.isSend] at hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨#Hc, %a', #Haddr, Hv⟩
    iframe Hc
    iexists a'; iframe Haddr
    iapply OwnPlainValTy.ownValCells_send hsend hp $$ Hv
  | shr _ | shrProj _ _ _ =>
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro $
  | @left τ₀ τ₁ v₀ τ₁_llbc _ _ _ ih =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨⟨%vs₀, %pad, ⟨%hlen, %hvs⟩, #Hc⟩, Hno⟩
    have ih' : (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v₀) ⊢
        (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt' v₀) := by
      simpa only [LLBC.Iris.ownVal] using ih hsend.1
    ihave H₀ : (LLBC.Iris.HasValConcretizes v₀ vs₀ ∗ LLBC.Iris.ownValCellsNoAddr γt v₀) $$ [Hno]
    · iframe Hc Hno
    icases ih' $$ H₀ with ⟨-, Hno'⟩
    isplitl []
    · iexists vs₀, pad; isplitl []; · ipureintro; exact ⟨hlen, hvs⟩
      · iexact Hc
    · iexact Hno'
  | @right τ₀ τ₁ v₁ τ₀_llbc _ _ _ ih =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨⟨%vs₁, %pad, ⟨%hlen, %hvs⟩, #Hc⟩, Hno⟩
    have ih' : (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v₁) ⊢
        (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr (GF := GF) γt' v₁) := by
      simpa only [LLBC.Iris.ownVal] using ih hsend.2
    ihave H₁ : (LLBC.Iris.HasValConcretizes v₁ vs₁ ∗ LLBC.Iris.ownValCellsNoAddr γt v₁) $$ [Hno]
    · iframe Hc Hno
    icases ih' $$ H₁ with ⟨-, Hno'⟩
    isplitl []
    · iexists vs₁, pad; isplitl []; · ipureintro; exact ⟨hlen, hvs⟩
      · iexact Hc
    · iexact Hno'
  | @adt s s_llbc mv ownAux vs _ heq hmv _ =>
    have hs : s_llbc.flags.isSend = Bool.true := by
      rw [adtSpec_flags_of_eqUpToRegions heq]; simpa [Ty.isSend] using hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨#Hc, %hlen, Hadt⟩
    iframe Hc
    isplitl []; · ipureintro; exact hlen
    iapply ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).hSend
      hs mv ownAux vs γt γt' hmv)
    iexact Hadt
  | mutProj _ hflat hown =>
    simp only [Ty.isSend] at hsend
    unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨#Hc, %a', #Haddr, Hv⟩
    iframe Hc
    iexists a'; iframe Haddr
    iapply SymTyMatchesOwn.ownValCells_send hsend hflat hown $$ Hv

theorem tyMatchesLLBC_shrLeaves_isSync {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hsend : τ.isSend = Bool.true) (htm : TyMatchesLLBC τ v_llbc hv) :
    ∀ l ∈ llbcShrLeaves τ v_llbc hv, l.2.2.1.isSync = Bool.true := by
  induction htm with
  | plain hnb _ =>
    intro l hl
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hl
    cases hl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    intro l hl
    simp only [llbcShrLeaves, List.mem_append] at hl
    exact hl.elim (ih₀ hsend.1 l) (ih₁ hsend.2 l)
  | left _ _ ih =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    intro l hl
    exact ih hsend.1 l hl
  | right _ _ ih =>
    simp only [Ty.isSend, Bool.and_eq_true] at hsend
    intro l hl
    exact ih hsend.2 l hl
  | «mut» _ _ | mutProj _ _ _ => intro l hl; simp [llbcShrLeaves] at hl
  | adt _ _ _ _ => intro l hl; simp [llbcShrLeaves] at hl
  | shr _ | shrProj _ _ _ =>
    simp only [Ty.isSend] at hsend
    intro l hl; simp only [llbcShrLeaves, List.mem_singleton] at hl; subst hl; exact hsend

private theorem shrValCellsN_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {F : NFrac} {a : PL.Addr}
    {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTy τ u hv) :
    shrValCellsN (GF := GF) γt F a u ⊢ shrValCellsN γt' F a u := by
  induction hplain generalizing F a with
  | bool _ | int _ | unit | rawPtr _ _ _ => dsimp only [shrValCellsN]; iintro $
  | unsafeCell τ' cid γ_sh =>
    dsimp only [shrValCellsN]
    by_cases h : 0 < F.here.val <;> simp only [h, ↓reduceDIte]
    · iapply ShrPlainValTy.shrValCells_sync hsync (ShrPlainValTy.unsafeCell τ' cid γ_sh)
    · iintro $
  | @adt s mv aux hmv =>
    dsimp only [shrValCellsN]
    by_cases h : 0 < F.here.val <;> simp only [h, ↓reduceDIte]
    · iapply ShrPlainValTy.shrValCells_sync hsync (ShrPlainValTy.adt hmv)
    · iintro $
  | pair hp₀ hp₁ ih₀ ih₁ =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCellsN]
    iintro ⟨H₀, H₁⟩
    isplitl [H₀]; · iapply ih₀ hsync.1 $$ H₀
    · iapply ih₁ hsync.2 $$ H₁
  | left hp₀ _ ih =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCellsN]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.1 $$ Hs
  | right hp₁ _ ih =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCellsN]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.2 $$ Hs

private theorem sym_shrValCellsN_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {F : NFrac} {a : PL.Addr}
    {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hflat : τ.flatMut = Bool.true) (hshr : SymTyMatchesShr τ u hv) :
    shrValCellsN (GF := GF) γt F a u ⊢ shrValCellsN γt' F a u := by
  induction hshr generalizing F a with
  | bool _ | int _ | unit | rawPtr _ _ _ =>
    dsimp only [shrValCellsN]; iintro $
  | unsafeCell _ _ =>
    simp [Ty.isSync] at hsync
  | @adt s s_llbc mv shrAux heq hmv _ =>
    have hs : s_llbc.flags.isSync = Bool.true := by
      rw [adtSpec_flags_of_eqUpToRegions heq]; simpa [Ty.isSync] using hsync
    dsimp only [shrValCellsN]
    by_cases h : 0 < F.here.val <;> simp only [h, ↓reduceDIte]
    · dsimp only [LLBC.Iris.shrValCells]
      iapply ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc).hSync
        hs mv shrAux ⟨F.here.val, h⟩ a γt γt' hmv)
    · iintro $
  | ref _ =>
    dsimp only [shrValCellsN]; iintro $
  | @refMut ρ' τ' ℓ v_in hv' his houter hnoshr hsz ht fplain =>
    have hnb : τ'.hasBorrows = Bool.false := by simpa [Ty.flatMut] using hflat
    simp only [Ty.isSync] at hsync
    dsimp only [shrValCellsN]
    cases hact : valActive F (.borrowMut ℓ v_in) with
    | true =>
      simp only [↓reduceIte]
      iintro ⟨%a', #Haddr, Hptr, Hs⟩
      iexists a'; iframe Haddr Hptr
      iapply shrValCellsN_sync hsync (fplain hnb) $$ Hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro Hemp; iexact Hemp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isSync, Ty.flatMut, Bool.and_eq_true] at hsync hflat
    dsimp only [shrValCellsN]
    iintro ⟨H₀, H₁⟩
    isplitl [H₀]; · iapply ih₀ hsync.1 hflat.1 $$ H₀
    · iapply ih₁ hsync.2 hflat.2 $$ H₁
  | left _ _ ih =>
    simp only [Ty.isSync, Ty.flatMut, Bool.and_eq_true] at hsync hflat
    dsimp only [shrValCellsN]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.1 hflat.1 $$ Hs
  | right _ _ ih =>
    simp only [Ty.isSync, Ty.flatMut, Bool.and_eq_true] at hsync hflat
    dsimp only [shrValCellsN]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.2 hflat.2 $$ Hs

theorem rawShrTok_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {ℓ : LLBC.Loan} {q : ShrFrac}
    {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTy τ u hv) :
    rawShrTok (GF := GF) γt ℓ q u ⊢ rawShrTok γt' ℓ q u := by
  dsimp only [rawShrTok, shrLoanTokFrac]
  iintro ⟨%a, ⟨%a', #Htok, Hs⟩, #Haddr⟩
  iexists a; isplitl [Hs]
  · iexists a'; isplitl []; · iexact Htok
    · iapply shrValCellsN_sync hsync hplain $$ Hs
  · iexact Haddr

theorem sym_rawShrTok_sync {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {ℓ : LLBC.Loan} {q : ShrFrac}
    {γt γt' : LLBC.ThreadId}
    (hsync : τ.isSync = Bool.true) (hflat : τ.flatMut = Bool.true) (hshr : SymTyMatchesShr τ u hv) :
    rawShrTok (GF := GF) γt ℓ q u ⊢ rawShrTok γt' ℓ q u := by
  dsimp only [rawShrTok, shrLoanTokFrac]
  iintro ⟨%a, ⟨%a', #Htok, Hs⟩, #Haddr⟩
  iexists a; isplitl [Hs]
  · iexists a'; isplitl []; · iexact Htok
    · iapply sym_shrValCellsN_sync hsync hflat hshr $$ Hs
  · iexact Haddr

theorem shrTokMatch_send {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {leaves : List (RegionVar × LLBC.Loan × LLBCSharp.Ty × DataVal)}
    {γt γt' : LLBC.ThreadId}
    (hsync : ∀ l ∈ leaves, l.2.2.1.isSync = Bool.true)
    (hsm : ShrTokMatch xs leaves) :
    rawShrTokBag (GF := GF) γt (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
      rawShrTokBag γt' (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  induction hsm with
  | nil => dsimp only [List.map, rawShrTokBag]; iintro $
  | @cons x l xs' ls' hx _ ih =>
    dsimp only [List.map, rawShrTokBag]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · by_cases hb : l.2.2.1.hasBorrows = Bool.true
      · have hxm := hx.2.2.1
        simp only [hb, ↓reduceIte] at hxm
        iapply sym_rawShrTok_sync (hsync l (.head _)) hxm.2 hxm.1 $$ Hhd
      · have hbf : l.2.2.1.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hb
        have hxm := hx.2.2.1
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hxm
        iapply rawShrTok_sync (hsync l (.head _)) hxm $$ Hhd
    · iapply ih (fun l' hl' => hsync l' (.tail _ hl')) $$ Htl

theorem absMutBorrowOutputs_send {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt γt' : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, p.2.isSend = Bool.true) →
      absMutBorrowOutputs (GF := GF) γt L slots hvs ⊢ absMutBorrowOutputs γt' L slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, hsend => by
    dsimp only [absMutBorrowOutputs]
    iintro ⟨⟨%v_out, Hmut, %hp⟩, Hrest⟩
    isplitl [Hmut]
    · iexists v_out
      isplitl [Hmut]
      · iapply OwnPlainValTy.mutLoanTok_send (hsend (ℓ, τ) (.head _)) hp $$ Hmut
      · ipureintro; exact hp
    · iapply absMutBorrowOutputs_send (fun p hp' => hsend p (.tail _ hp')) $$ Hrest
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

end MatchersAndSendSync

/-! ## Section 2: `ConcreteAbsInterpG`, `ConcreteAbsInterpProjG`, & `FunDecl.hasProjSig` -/

section CallBoundaryContract

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Borrow-only (Stage 0) concrete interpretation of a callee region abstraction. Preserved
    verbatim for 100% backward compatibility with all existing manual extern proofs and
    `UnsafeAutomation.lean` combinators. -/
def ConcreteAbsInterpG (γt : LLBC.ThreadId) (E : CoPset)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff)
    (pureShr : Bool := Bool.true) : IProp GF :=
  iprop((⌜pureShr = Bool.true⌝ -∗ rawShrTokBag γt shrIn ={E}=∗ rawShrTokBag γt shrOut) ∧
   (∀ (loanHVs : List DataVal) (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF),
      ⌜loanHVs.length = loansIn.length⌝ -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back loanHVs) Ψ -∗
      absMutLoanInputs γt id loansIn loanHVs -∗
      rawShrTokBag γt shrIn ={E}=∗
        ∃ retHVs : List DataVal,
          ⌜retHVs.length = borrowsOut.length⌝ ∗
          Ψ retHVs ∗
          absMutBorrowOutputs γt id borrowsOut retHVs ∗
          rawShrTokBag γt shrOut))

/-- Stage 1a shared projector residual extracted from `adtProj` slots at region `r`
    (concrete `&'ρ T` leaves already live in `rawShrTokBag γt shrIn` / `shrOut`). -/
def concreteProjShr (γt : LLBC.ThreadId) (r : RegionVar) :
    List (LLBCSharp.Ty × LLBC.Val) → IProp GF
  | [] => iprop(⌜True⌝)
  | (τ, v_llbc) :: rest =>
      iprop(ProjResShr γt [r] [] τ v_llbc ∗ concreteProjShr γt r rest)

/-- Stage 1a mutable give-back projector residual at region `r`, aligned positionally with
    `projMut : List (LLBCSharp.Ty × LLBC.Val)` where each entry has `giveBackDataTy? [r] τ = some _`. -/
def concreteProjMut (γt : LLBC.ThreadId) (r : RegionVar) :
    List (LLBCSharp.Ty × LLBC.Val) → List DataVal → IProp GF
  | [], [] => iprop(⌜True⌝)
  | (τ, v_llbc) :: ps, hv :: hvs =>
      iprop(ProjResMut γt [r] τ v_llbc hv ∗ concreteProjMut γt r ps hvs)
  | _, _ => iprop(False)

/-- Concrete mutable-borrow outputs at `EndAbstraction`. -/
def concreteAbsMutOutputs (γt : LLBC.ThreadId) :
    List (LLBC.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ_pl, τ) :: rest, hv :: hvs =>
      iprop((∃ (v_out_llbc : LLBC.Val),
        (ℓ_pl ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
        concreteAbsMutOutputs γt rest hvs)
  | _, _ => iprop(False)

/-- Stage 1a concrete interpretation of a callee region abstraction matching `OwnState.InterpAbs`
    1-to-1 for symbolic projectors (`ProjResShr`, `ProjResMut`). Equivalent to `ConcreteAbsInterpG`
    whenever projector lists are empty. -/
def ConcreteAbsInterpProjG (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn : List (LLBCSharp.Ty × LLBC.Val))
    (projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutOut : List (LLBCSharp.Ty × LLBC.Val))
    (projShrOut : List (LLBCSharp.Ty × LLBC.Val))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (v_back : BackClosure Eff) (pureShr : Bool := Bool.true) : IProp GF :=
  iprop((⌜pureShr = Bool.true⌝ -∗
      rawShrTokBag γt shrIn ∗ concreteProjShr γt r projShrIn ={E}=∗
        rawShrTokBag γt shrOut ∗ concreteProjShr γt r projShrOut) ∧
   (∀ (loanHVs : List DataVal) (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF),
      ⌜loanHVs.length = loansIn.length + projMutIn.length⌝ -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back loanHVs) Ψ -∗
      absMutLoanInputs γt id loansIn (loanHVs.take loansIn.length) ∗
      concreteProjMut γt r projMutIn (loanHVs.drop loansIn.length) ∗
      rawShrTokBag γt shrIn ∗
      concreteProjShr γt r projShrIn ={E}=∗
        ∃ retHVs : List DataVal,
          ⌜retHVs.length = borrowsOut.length + projMutOut.length⌝ ∗
          Ψ retHVs ∗
          concreteAbsMutOutputs γt borrowsOut (retHVs.take borrowsOut.length) ∗
          concreteProjMut γt r projMutOut (retHVs.drop borrowsOut.length) ∗
          rawShrTokBag γt shrOut ∗
          concreteProjShr γt r projShrOut))

/-- Whether `τ` can trigger Stage 1a symbolic projectors, opaque shared borrows, or
    key-preserving mutable borrows. Evaluates to `Bool.false` on all borrow-only types
    (including polymorphic `UnsafeCell τ` when `τ.hasBorrows = Bool.false`). -/
def _root_.LeanDev.LLBCSharp.Ty.hasProjTy : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ => Ty.hasProjTy τ₀ || Ty.hasProjTy τ₁
  | .sum τ₀ τ₁ => τ₀.hasBorrows || τ₁.hasBorrows
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => τ.hasBorrows
  | .adt s => s.hasBorrows

theorem Ty.hasProjTy_eq_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasProjTy = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    dsimp only [Ty.hasProjTy]
    rw [hasProjTy_eq_false_of_hasBorrows_false h.1, hasProjTy_eq_false_of_hasBorrows_false h.2]
  | .sum _ _, h => by simpa [Ty.hasProjTy, Ty.hasBorrows] using h
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by simpa [Ty.hasProjTy, Ty.hasBorrows] using h
  | .adt _, h => by simpa [Ty.hasProjTy, Ty.hasBorrows] using h

/-- Decidable Stage 1a signature classifier for `FunDecl`: `Bool.false` on all borrow-only
    signatures (no `hasProjTy` in `params` or `retTy`). -/
def _root_.LeanDev.LLBCSharp.FunDecl.hasProjSig (fd : FunDecl) : Bool :=
  fd.retTy.hasProjTy ||
  fd.params.any (fun p => p.2.hasProjTy)

/-- Extract Stage 1a `.adt` shared projector slots from `(τ, v_llbc)` at region `r`
    (concrete `&'ρ _` leaves are tracked directly in `shrIn`/`shrOut`). -/
def adtShrSlotsAt (r : RegionVar) : LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ => adtShrSlotsAt r τ₀ v₀ ++ adtShrSlotsAt r τ₁ v₁
  | .sum τ₀ _, .left v₀ _ => adtShrSlotsAt r τ₀ v₀
  | .sum _ τ₁, .right v₁ _ => adtShrSlotsAt r τ₁ v₁
  | .adt s, v => if s.hasBorrows && s.containsRegion r then [(.adt s, v)] else []
  | _, _ => []

/-- Extract Stage 1a mutable give-back projector slots from `(τ, v_llbc)` at region `r`. -/
def llbcMutProjSlotsAt (r : RegionVar) : LLBCSharp.Ty → LLBC.Val → List (LLBCSharp.Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcMutProjSlotsAt r τ₀ v₀ ++ llbcMutProjSlotsAt r τ₁ v₁
  | .sum τ₀ τ₁, v =>
      if (.sum τ₀ τ₁ : Ty).hasBorrows && (giveBackDataTy? [r] (.sum τ₀ τ₁)).isSome then
        [(.sum τ₀ τ₁, v)]
      else []
  | .adt s, v =>
      if s.hasBorrows && (giveBackDataTy? [r] (.adt s)).isSome then
        [(.adt s, v)]
      else []
  | _, _ => []

/-- Extract mutable-borrow output slots at region `r` for parameter `(τ, v_llbc)`. -/
def llbcBorrowsOutAt (r : RegionVar) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcBorrowsOutAt r τ₀ v₀ ++ llbcBorrowsOutAt r τ₁ v₁
  | .refMut ρ' τ, .borrowMut ℓ_pl _ =>
      if ρ' == r then [(ℓ_pl, τ)] else []
  | _, _ => []

/-- List variant of `llbcBorrowsOutAt` across parameter `(τ, v_llbc)` pairs. -/
def llbcBorrowsOutListAt (r : RegionVar) :
    List (Var × LLBCSharp.Ty) → List LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | (_, τ) :: ps, v :: vs =>
      llbcBorrowsOutAt r τ v ++ llbcBorrowsOutListAt r ps vs
  | _, _ => []

theorem adtShrSlotsAt_eq_nil_of_hasProjTy_false :
    ∀ {r : RegionVar} {τ : LLBCSharp.Ty} (v_llbc : LLBC.Val),
      τ.hasProjTy = Bool.false → adtShrSlotsAt r τ v_llbc = []
  | r, .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [Ty.hasProjTy] at h
    simp only [Bool.or_eq_false_iff] at h
    dsimp only [adtShrSlotsAt]
    rw [adtShrSlotsAt_eq_nil_of_hasProjTy_false v₀ h.1,
      adtShrSlotsAt_eq_nil_of_hasProjTy_false v₁ h.2]; rfl
  | _, .sum τ₀ _, .left v₀ _, h => by
    dsimp only [Ty.hasProjTy] at h
    simp only [Bool.or_eq_false_iff] at h
    exact adtShrSlotsAt_eq_nil_of_hasProjTy_false v₀ (Ty.hasProjTy_eq_false_of_hasBorrows_false h.1)
  | _, .sum _ τ₁, .right v₁ _, h => by
    dsimp only [Ty.hasProjTy] at h
    simp only [Bool.or_eq_false_iff] at h
    exact adtShrSlotsAt_eq_nil_of_hasProjTy_false v₁ (Ty.hasProjTy_eq_false_of_hasBorrows_false h.2)
  | _, .adt s, v, h => by
    have hs : s.hasBorrows = Bool.false := h
    dsimp only [adtShrSlotsAt]; rw [hs]; rfl
  | _, .bool, _, _ | _, .int, _, _ | _, .unit, _, _ | _, .rawPtr _, _, _
  | _, .ref _ _, _, _ | _, .refMut _ _, _, _ | _, .unsafeCell _, _, _ => rfl
  | _, .pair _ _, .lit _, _ | _, .pair _ _, .rawPtr _ _, _ | _, .pair _ _, .bot _, _
  | _, .pair _ _, .left _ _, _ | _, .pair _ _, .right _ _, _
  | _, .pair _ _, .loanMut _ _, _ | _, .pair _ _, .borrowMut _ _, _
  | _, .pair _ _, .loanShr _ _, _ | _, .pair _ _, .borrowShr _, _
  | _, .pair _ _, .borrowRes _, _ | _, .pair _ _, .loc _ _, _ | _, .pair _ _, .ptr _, _
  | _, .pair _ _, .unsafeCell _ _ _, _ | _, .pair _ _, .unsafeCellShr _ _ _, _
  | _, .pair _ _, .adt _ _ _ _, _ | _, .pair _ _, .adtShr _ _ _, _ => rfl
  | _, .sum _ _, .lit _, _ | _, .sum _ _, .rawPtr _ _, _ | _, .sum _ _, .bot _, _
  | _, .sum _ _, .pair _ _, _ | _, .sum _ _, .loanMut _ _, _ | _, .sum _ _, .borrowMut _ _, _
  | _, .sum _ _, .loanShr _ _, _ | _, .sum _ _, .borrowShr _, _ | _, .sum _ _, .borrowRes _, _
  | _, .sum _ _, .loc _ _, _ | _, .sum _ _, .ptr _, _
  | _, .sum _ _, .unsafeCell _ _ _, _ | _, .sum _ _, .unsafeCellShr _ _ _, _
  | _, .sum _ _, .adt _ _ _ _, _ | _, .sum _ _, .adtShr _ _ _, _ => rfl

theorem llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false :
    ∀ {r : RegionVar} {τ : LLBCSharp.Ty} (v_llbc : LLBC.Val),
      τ.hasProjTy = Bool.false → llbcMutProjSlotsAt r τ v_llbc = []
  | r, .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [Ty.hasProjTy] at h
    simp only [Bool.or_eq_false_iff] at h
    dsimp only [llbcMutProjSlotsAt]
    rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v₀ h.1,
      llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v₁ h.2]; rfl
  | _, .sum τ₀ τ₁, v, h => by
    have hb : (Ty.sum τ₀ τ₁).hasBorrows = Bool.false := h
    dsimp only [llbcMutProjSlotsAt]; rw [hb]; rfl
  | _, .adt s, v, h => by
    have hs : s.hasBorrows = Bool.false := h
    dsimp only [llbcMutProjSlotsAt]; rw [hs]; rfl
  | _, .bool, _, _ | _, .int, _, _ | _, .unit, _, _ | _, .rawPtr _, _, _
  | _, .ref _ _, _, _ | _, .refMut _ _, _, _ | _, .unsafeCell _, _, _ => rfl
  | _, .pair _ _, .lit _, _ | _, .pair _ _, .rawPtr _ _, _ | _, .pair _ _, .bot _, _
  | _, .pair _ _, .left _ _, _ | _, .pair _ _, .right _ _, _
  | _, .pair _ _, .loanMut _ _, _ | _, .pair _ _, .borrowMut _ _, _
  | _, .pair _ _, .loanShr _ _, _ | _, .pair _ _, .borrowShr _, _
  | _, .pair _ _, .borrowRes _, _ | _, .pair _ _, .loc _ _, _ | _, .pair _ _, .ptr _, _
  | _, .pair _ _, .unsafeCell _ _ _, _ | _, .pair _ _, .unsafeCellShr _ _ _, _
  | _, .pair _ _, .adt _ _ _ _, _ | _, .pair _ _, .adtShr _ _ _, _ => rfl

theorem llbcBorrowsOutAt_eq_llbcLoansAt :
    ∀ {r : RegionVar} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val},
      llbcBorrowsOutAt r τ v_llbc = llbcLoansAt r τ v_llbc
  | r, .pair τ₀ τ₁, .pair v₀ v₁ => by
    simp [llbcBorrowsOutAt, llbcLoansAt,
      llbcBorrowsOutAt_eq_llbcLoansAt (r := r) (τ := τ₀) (v_llbc := v₀),
      llbcBorrowsOutAt_eq_llbcLoansAt (r := r) (τ := τ₁) (v_llbc := v₁)]
  | r, .refMut ρ' τ, .borrowMut ℓ_pl _ => by
    by_cases hr : ρ' == r <;> simp [llbcBorrowsOutAt, llbcLoansAt, hr]
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _
  | _, .ref _ _, _ | _, .unsafeCell _, _ | _, .adt _, _ | _, .sum _ _, _ => by
    cases ‹LLBC.Val› <;> rfl
  | _, .pair _ _, .lit _ | _, .pair _ _, .rawPtr _ _ | _, .pair _ _, .bot _
  | _, .pair _ _, .left _ _ | _, .pair _ _, .right _ _
  | _, .pair _ _, .loanMut _ _ | _, .pair _ _, .borrowMut _ _
  | _, .pair _ _, .loanShr _ _ | _, .pair _ _, .borrowShr _
  | _, .pair _ _, .borrowRes _ | _, .pair _ _, .loc _ _ | _, .pair _ _, .ptr _
  | _, .pair _ _, .unsafeCell _ _ _ | _, .pair _ _, .unsafeCellShr _ _ _
  | _, .pair _ _, .adt _ _ _ _ | _, .pair _ _, .adtShr _ _ _ => rfl
  | _, .refMut _ _, .lit _ | _, .refMut _ _, .rawPtr _ _ | _, .refMut _ _, .bot _
  | _, .refMut _ _, .pair _ _ | _, .refMut _ _, .left _ _ | _, .refMut _ _, .right _ _
  | _, .refMut _ _, .loanMut _ _ | _, .refMut _ _, .loanShr _ _
  | _, .refMut _ _, .borrowShr _ | _, .refMut _ _, .borrowRes _
  | _, .refMut _ _, .loc _ _ | _, .refMut _ _, .ptr _
  | _, .refMut _ _, .unsafeCell _ _ _ | _, .refMut _ _, .unsafeCellShr _ _ _
  | _, .refMut _ _, .adt _ _ _ _ | _, .refMut _ _, .adtShr _ _ _ => rfl

theorem llbcBorrowsOutListAt_eq_flatMap (r : RegionVar) :
    ∀ {ps : List (Var × LLBCSharp.Ty)} {vs : List LLBC.Val},
      llbcBorrowsOutListAt r ps vs =
        ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
  | [], _ => rfl
  | _ :: _, [] => by simp [llbcBorrowsOutListAt]
  | (_, τ) :: ps, v :: vs => by
    simp only [llbcBorrowsOutListAt, List.zip_cons_cons, List.flatMap_cons]
    rw [llbcBorrowsOutAt_eq_llbcLoansAt, llbcBorrowsOutListAt_eq_flatMap r]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem concreteAbsMutOutputs_eq_absMutBorrowOutputs {γt : LLBC.ThreadId} :
    ∀ {slots : List (LLBC.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      concreteAbsMutOutputs (GF := GF) γt slots hvs = absMutBorrowOutputs γt id slots hvs
  | [], [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [concreteAbsMutOutputs, absMutBorrowOutputs, id_eq]
    rw [concreteAbsMutOutputs_eq_absMutBorrowOutputs (γt := γt) (slots := rest) (hvs := hvs)]
  | [], _ :: _ | _ :: _, [] => rfl

theorem concreteAbsInterpG_iff_projG (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff)
    (pureShr : Bool := Bool.true) :
    ConcreteAbsInterpG (GF := GF) γt E loansIn borrowsOut shrIn shrOut v_back pureShr ⊣⊢
      ConcreteAbsInterpProjG γt E r loansIn [] [] borrowsOut [] [] shrIn shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpG, ConcreteAbsInterpProjG, concreteProjShr]
  constructor
  · iintro H
    isplit
    · icases BI.and_elim_l $$ H with Hpure
      iintro %hp ⟨Hsi, _⟩
      imod Hpure $$ %hp Hsi with Hso
      imodintro
      isplitl [Hso]; · iexact Hso
      · ipureintro; trivial
    · icases BI.and_elim_r $$ H with Hfull
      iintro %loanHVs %Φ_panic %Ψ %hlen Hwp ⟨Hmut, Hpmut, Hsi, _⟩
      have hlen' : loanHVs.length = loansIn.length := by simpa using hlen
      rw [List.take_of_length_le (by omega)]
      imod Hfull $$ %loanHVs %Φ_panic %Ψ %hlen' Hwp Hmut Hsi with ⟨%retHVs, %hret_len, HΨ, Hbor, Hso⟩
      imodintro
      iexists retHVs
      isplitl []
      · ipureintro; simpa using hret_len
      iframe HΨ Hso
      isplitl [Hbor]
      · rw [List.take_of_length_le (by omega), concreteAbsMutOutputs_eq_absMutBorrowOutputs]
        iexact Hbor
      · have hdrop : retHVs.drop borrowsOut.length = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]; dsimp only [concreteProjMut]
        ipureintro; trivial
  · iintro H
    isplit
    · icases BI.and_elim_l $$ H with Hpure
      iintro %hp Hsi
      ihave Hempty : (⌜True⌝ : IProp GF) $$ []
      · ipureintro; trivial
      ihave Hpair : (rawShrTokBag (GF := GF) γt shrIn ∗ ⌜True⌝) $$ [Hsi Hempty]
      · iframe Hsi Hempty
      imod Hpure $$ %hp Hpair with ⟨Hso, _⟩
      imodintro; iexact Hso
    · icases BI.and_elim_r $$ H with Hfull
      iintro %loanHVs %Φ_panic %Ψ %hlen Hwp Hmut Hsi
      have hlen' : loanHVs.length = loansIn.length + ([] : List (LLBCSharp.Ty × LLBC.Val)).length := by
        simpa using hlen
      have hdrop : loanHVs.drop loansIn.length = [] := List.drop_eq_nil_of_le (by omega)
      ihave Hpmut : concreteProjMut (GF := GF) γt r [] (loanHVs.drop loansIn.length) $$ []
      · rw [hdrop]; dsimp only [concreteProjMut]; ipureintro; trivial
      ihave Hpsi : (⌜True⌝ : IProp GF) $$ []
      · ipureintro; trivial
      ihave Hmut' : absMutLoanInputs (GF := GF) γt id loansIn (loanHVs.take loansIn.length) $$ [Hmut]
      · rw [List.take_of_length_le (by omega)]; iexact Hmut
      ihave Htuple : (absMutLoanInputs (GF := GF) γt id loansIn (loanHVs.take loansIn.length) ∗
          concreteProjMut γt r [] (loanHVs.drop loansIn.length) ∗
          rawShrTokBag γt shrIn ∗ ⌜True⌝) $$ [Hmut' Hpmut Hsi Hpsi]
      · iframe Hmut' Hpmut Hsi Hpsi
      imod Hfull $$ %loanHVs %Φ_panic %Ψ %hlen' Hwp Htuple with
        ⟨%retHVs, %hret_len, HΨ, Hbor, _, Hso, _⟩
      imodintro
      iexists retHVs
      have hret_len' : retHVs.length = borrowsOut.length := by simpa using hret_len
      isplitl []; · ipureintro; exact hret_len'
      iframe HΨ Hso
      irevert Hbor
      rw [List.take_of_length_le (by omega), concreteAbsMutOutputs_eq_absMutBorrowOutputs]
      iintro Hbor; iexact Hbor

end CallBoundaryContract

/-! ## Section 3: `StateProjWF` Helpers & 2-Branch `expandSymSum` Soundness -/

section ExpandSymSumSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem state_abs_map_projs_update {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {w : LLBCSharp.Val} (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [LLBCSharp.State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [LLBCSharp.State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSumCnt_pos_of_mem {f : LLBCSharp.Val → Nat} {A : RegionAbs}
    {As : List RegionAbs} {v : LLBCSharp.Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) (hpos : 0 < f v) : 0 < absSumCnt f As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt_cons]
    rcases List.mem_cons.mp hA with rfl | hA'
    · have hls : ∀ xs : List LLBCSharp.Val, v ∈ xs → 0 < f v → 0 < listSumCnt f xs := by
        intro xs hxs hpos'; induction xs with
        | nil => cases hxs
        | cons w ws ihw =>
          simp only [listSumCnt, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hxs with rfl | hxs'
          · omega
          · simp only [listSumCnt] at ihw; have := ihw hxs'; omega
      have := hls A.vals hv hpos; omega
    · have := ih hA'; omega

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem state_not_containsAnySym_after_replace {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole}
    {u w : LLBCSharp.Val} (_hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    {σ : SymId} (hu_sym : u.containsSym σ = Bool.true)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    ∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ := by
  have hw_cnt : w.countSym σ = 0 := by
    cases hc : w.countSym σ with
    | zero => rfl
    | succ k =>
      exfalso
      have hw_c : w.containsSym σ = Bool.true := LLBCSharp.Val.containsSym_iff_countSym_pos.mpr (by omega)
      have ⟨τ, hτ⟩ : ∃ τ, valContainsAnySymWithTy w σ τ = Bool.true := by
        clear _hall hu hlook hupd huniq hu_sym hw_sym hc k
        induction w with
        | sym σ' τ' | symB σ' τ' =>
          simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at hw_c
          exact ⟨τ', by simp [valContainsAnySymWithTy, hw_c]⟩
        | pair a b iha ihb =>
          simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hw_c
          rcases hw_c with ha | hb
          · obtain ⟨τ, hτ⟩ := iha ha; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
          · obtain ⟨τ, hτ⟩ := ihb hb; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
          simp only [LLBCSharp.Val.containsSym] at hw_c
          obtain ⟨τ, hτ⟩ := ih hw_c; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          cases hw_c
      rw [hw_sym τ] at hτ; cases hτ
  have hu_pos : 1 ≤ u.countSym σ := LLBCSharp.Val.containsSym_iff_countSym_pos.mp hu_sym
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hlook hupd huniq
  have ⟨hcnt, hpair, habs, hcross⟩ := (atMostOneSym_iff).mp (hu σ)
  have hz₁ : IsZeroOf (LLBCSharp.Val.countSym σ) Ω₁ := by
    cases hin : h.insideAbs with
    | false =>
      obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁, hle, heq⟩ := hfalse hin
      have hv₀_le := hcnt id₀ v₀ hv₀
      have hv₀'_z : v₀'.countSym σ = 0 := by omega
      have hv₀_pos : 1 ≤ v₀.countSym σ := by omega
      rw [hΩ₁]
      refine ⟨fun id' z hg' => ?_, ?_⟩
      · by_cases hid : id' = id₀
        · subst hid; rw [LLBCSharp.State.set_self] at hg'; cases hg'; exact hv₀'_z
        · rw [LLBCSharp.State.set_ne _ _ hid] at hg'; exact hpair id₀ id' v₀ z (Ne.symm hid) hv₀ hg' hv₀_pos
      · simp only [LLBCSharp.State.set_abs]
        cases ha : absSumCnt (LLBCSharp.Val.countSym σ) Ω.abs with
        | zero => rfl
        | succ m => exfalso; exact hcross ⟨⟨id₀, v₀, hv₀, hv₀_pos⟩, by omega⟩
    | true =>
      obtain ⟨henv, hle, heq⟩ := htrue hin
      have habs'_z : absSumCnt (LLBCSharp.Val.countSym σ) Ω₁.abs = 0 := by omega
      have habs_pos : 1 ≤ absSumCnt (LLBCSharp.Val.countSym σ) Ω.abs := by omega
      refine ⟨fun id' z hg' => ?_, habs'_z⟩
      have hg : Ω id' = some z := by simpa [LLBCSharp.State.get?, henv] using hg'
      cases hz_c : z.countSym σ with
      | zero => rfl
      | succ k => exfalso; exact hcross ⟨⟨id', z, hg, by omega⟩, habs_pos⟩
  intro τ hc₁
  rcases hc₁ with ⟨id', z, hg', hcz⟩ | ⟨A', hA', z, hz, hcz⟩
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    rw [hz₁.1 id' z hg'] at hpos; omega
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    have hpos_abs := absSumCnt_pos_of_mem hA' hz hpos
    rw [hz₁.2] at hpos_abs; omega

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem not_stateSymBType_of_replace_symB {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole}
    {τ₀ : Ty} {w : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym)
    {σ : SymId} (hlook : Ω.lookup h = some (.symB σ τ₀)) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    (∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ) :=
  state_not_containsAnySym_after_replace hall hu hlook hupd huniq
    (by simp [LLBCSharp.Val.containsSym]) hw_sym

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans (A : RegionAbs)
    (σ σ₀ : SymId) (τ₀ : Ty)
    (hno : A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    A.expandSymSumLeft σ σ₀ τ₀ = A := by
  dsimp only [RegionAbs.expandSymSumLeft]
  suffices h : ∀ ps : List AbsProj,
      ps.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false →
      ps.flatMap (AbsProj.expandSymSumLeft σ σ₀ τ₀) = ps by
    rw [h A.projs hno]
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hps
    rw [List.flatMap_cons, ih hps.2]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
    | projLoans σ' τ' R' =>
      have hne : (σ' == σ) = Bool.false := by simpa [AbsProj.isProjLoans, AbsProj.symId] using hps.1
      cases τ' <;> simp [AbsProj.expandSymSumLeft, hne]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem RegionAbs.expandSymSumRight_eq_self_of_no_projLoans (A : RegionAbs)
    (σ σ₁ : SymId) (τ₁ : Ty)
    (hno : A.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false) :
    A.expandSymSumRight σ σ₁ τ₁ = A := by
  dsimp only [RegionAbs.expandSymSumRight]
  suffices h : ∀ ps : List AbsProj,
      ps.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false →
      ps.flatMap (AbsProj.expandSymSumRight σ σ₁ τ₁) = ps by
    rw [h A.projs hno]
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hps
    rw [List.flatMap_cons, ih hps.2]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
    | projLoans σ' τ' R' =>
      have hne : (σ' == σ) = Bool.false := by simpa [AbsProj.isProjLoans, AbsProj.symId] using hps.1
      cases τ' <;> simp [AbsProj.expandSymSumRight, hne]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem stateValSymBs_expandSymSumLeftProjs (Ω : LLBCSharp.State) (σ σ₀ : SymId) (τ₀ : Ty) :
    stateValSymBs (Ω.expandSymSumLeftProjs σ σ₀ τ₀) = stateValSymBs Ω := by
  simp only [stateValSymBs, LLBCSharp.State.expandSymSumLeftProjs, List.flatMap_map]
  rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem stateValSymBs_expandSymSumRightProjs (Ω : LLBCSharp.State) (σ σ₁ : SymId) (τ₁ : Ty) :
    stateValSymBs (Ω.expandSymSumRightProjs σ σ₁ τ₁) = stateValSymBs Ω := by
  simp only [stateValSymBs, LLBCSharp.State.expandSymSumRightProjs, List.flatMap_map]
  rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def expandSumProjStep (isLeft : Bool) (σ σ_new : SymId) : AbsProj → List AbsProj
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    let sub := if isLeft then τ₀' else τ₁'
    if σ' == σ then
      if Ty.containsAnyRegion R sub then [.projLoans σ_new sub R] else []
    else [.projLoans σ' (.sum τ₀' τ₁') R]
  | p => [p]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_filterMap_expandSumProjStep_nodup {isLeft : Bool} {σ σ_new : SymId}
    (hne_σ : σ_new ≠ σ) {ps : List AbsProj}
    (hnd_slot : (ps.filterMap AbsProj.projLoansSlotData?).Nodup)
    (hnd_reg : ((ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup)
    (hf_new : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ_new) :
    ((ps.flatMap (expandSumProjStep isLeft σ σ_new)).filterMap AbsProj.projLoansSlotData?).Nodup := by
  have hmem_char : ∀ {qs : List AbsProj} {k : SlotKey} {dty : DataTy},
      (∀ p ∈ qs, p.isProjLoans = Bool.true → p.symId ≠ σ_new) →
      (k, dty) ∈ (qs.flatMap (expandSumProjStep isLeft σ σ_new)).filterMap AbsProj.projLoansSlotData? →
      ((k, dty) ∈ qs.filterMap AbsProj.projLoansSlotData? ∧ ∀ R, k ≠ .symProj σ_new R) ∨
      (∃ R τ₀' τ₁', k = .symProj σ_new R ∧ AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ qs ∧ R ≠ []) := by
    intro qs k dty hq_new hm
    rw [List.mem_filterMap] at hm
    obtain ⟨p', hp', hsd⟩ := hm
    rw [List.mem_flatMap] at hp'
    obtain ⟨p, hp, hp'_mem⟩ := hp'
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [expandSumProjStep, List.mem_singleton] at hp'_mem; subst hp'_mem
      simp [AbsProj.projLoansSlotData?] at hsd
    | projLoans σ' τ' R =>
      by_cases hσ : σ' = σ
      · subst hσ
        cases τ' with
        | sum τ₀' τ₁' =>
          dsimp only [expandSumProjStep] at hp'_mem
          simp only [beq_self_eq_true, ↓reduceIte] at hp'_mem
          cases hcR : Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') with
          | false => simp [hcR] at hp'_mem
          | true =>
            simp only [hcR, ↓reduceIte, List.mem_singleton] at hp'_mem; subst hp'_mem
            simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
            obtain ⟨d, hgb, heq⟩ := hsd; cases heq
            have hR : R ≠ [] := fun hr => by subst hr; rw [giveBackDataTy?_nil] at hgb; cases hgb
            exact .inr ⟨R, τ₀', τ₁', rfl, hp, hR⟩
        | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | pair _ _ | adt _ =>
          dsimp only [expandSumProjStep] at hp'_mem
          simp only [List.mem_singleton] at hp'_mem; subst hp'_mem
          refine .inl ⟨List.mem_filterMap.mpr ⟨_, hp, hsd⟩, fun R' he => ?_⟩
          simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
          obtain ⟨_, _, heq⟩ := hsd; rcases heq with ⟨rfl, rfl⟩; cases he; exact hne_σ rfl
      · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
        have hp_eq : p' = .projLoans σ' τ' R := by
          cases τ' <;> simp only [expandSumProjStep, hfalse, Bool.false_eq_true, ↓reduceIte,
            List.mem_singleton] at hp'_mem <;> exact hp'_mem
        subst hp_eq
        refine .inl ⟨List.mem_filterMap.mpr ⟨_, hp, hsd⟩, fun R' he => ?_⟩
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
        obtain ⟨_, _, heq⟩ := hsd; rcases heq with ⟨rfl, rfl⟩; cases he; exact hq_new _ hp rfl rfl
  induction ps with
  | nil => simp
  | cons p ps' ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.nodup_append]
    have hf_new' : ∀ q ∈ ps', q.isProjLoans = Bool.true → q.symId ≠ σ_new :=
      fun q hq => hf_new q (.tail _ hq)
    have hnd_slot' : (ps'.filterMap AbsProj.projLoansSlotData?).Nodup := by
      simp only [List.filterMap_cons] at hnd_slot
      cases h : p.projLoansSlotData? <;> rw [h] at hnd_slot
      · exact hnd_slot
      · exact (List.nodup_cons.mp hnd_slot).2
    have hnd_reg' : ((ps'.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Nodup := by
      simp only [List.filter_cons] at hnd_reg
      split at hnd_reg
      · simp only [List.flatMap_cons, List.nodup_append] at hnd_reg; exact hnd_reg.2.1
      · exact hnd_reg
    refine ⟨?_, ih hnd_slot' hnd_reg' hf_new', ?_⟩
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep, AbsProj.projLoansSlotData?, List.filterMap_cons, List.filterMap_nil]
      | projLoans σ' τ' R =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | sum τ₀' τ₁' =>
            simp only [expandSumProjStep, beq_self_eq_true, ↓reduceIte]
            cases hcR : Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') with
            | false => simp
            | true =>
              simp only [↓reduceIte, List.filterMap_cons, List.filterMap_nil]
              cases (AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R).projLoansSlotData? <;> simp
          | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | pair _ _ | adt _ =>
            simp only [expandSumProjStep, List.filterMap_cons, List.filterMap_nil]
            cases (AbsProj.projLoans σ _ R).projLoansSlotData? <;> simp
        · cases τ' <;> simp only [expandSumProjStep, beq_false_of_ne hσ, Bool.false_eq_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil] <;>
            cases (AbsProj.projLoans σ' _ R).projLoansSlotData? <;> simp
    · intro x hx y hy heq; subst heq
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep, AbsProj.projLoansSlotData?, List.filterMap_cons, List.filterMap_nil] at hx
      | projLoans σ' τ' R =>
        by_cases hσ : σ' = σ
        · subst σ'
          cases τ' with
          | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | pair _ _ | adt _ =>
            dsimp only [expandSumProjStep] at hx
            simp only [List.filterMap_cons, List.filterMap_nil] at hx
            split at hx
            · simp at hx
            · simp only [List.mem_singleton] at hx; subst hx
              rename_i sx hsd
              rcases hmem_char hf_new' hy with ⟨hy_orig, _⟩ | ⟨_, _, _, hy_c, _, _⟩
              · simp only [List.filterMap_cons, hsd, List.nodup_cons] at hnd_slot
                exact hnd_slot.1 hy_orig
              · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
                obtain ⟨_, _, heq_x⟩ := hsd
                rw [← heq_x] at hy_c; cases hy_c
                exact hf_new _ (.head _) rfl rfl
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hx
            simp only [beq_self_eq_true, ↓reduceIte] at hx
            cases hcR : Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') with
            | false => simp [hcR] at hx
            | true =>
              simp only [hcR, ↓reduceIte, List.filterMap_cons, List.filterMap_nil] at hx
              cases hsd : (AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R).projLoansSlotData? with
              | none => simp [hsd] at hx
              | some x' =>
                simp only [hsd, List.mem_singleton] at hx; subst hx
                simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
                obtain ⟨_, _, hkeq⟩ := hsd
                rcases hmem_char hf_new' hy with ⟨_, hno⟩ | ⟨R', _, _, hy_c, hmem', hR'⟩
                · exact hno R (by rw [← hkeq])
                · rw [← hkeq] at hy_c; cases hy_c
                  have hreg_head : R ++ ((ps'.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) =
                      ((AbsProj.projLoans σ (.sum τ₀' τ₁') R :: ps').filter fun q =>
                        q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions := by
                    simp [AbsProj.isProjLoans, AbsProj.symId, AbsProj.regions]
                  rw [← hreg_head, List.nodup_append] at hnd_reg
                  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hR'
                  exact hnd_reg.2.2 r hr r (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr
                    ⟨hmem', by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hr⟩) rfl
        · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
          have hmem_x : x ∈ (AbsProj.projLoans σ' τ' R).projLoansSlotData?.toList := by
            cases τ' <;> simp only [expandSumProjStep, hfalse, Bool.false_eq_true, ↓reduceIte,
              List.filterMap_cons, List.filterMap_nil] at hx <;> split at hx <;> simp_all
          simp only [Option.mem_toList] at hmem_x
          rcases hmem_char hf_new' hy with ⟨hy_orig, _⟩ | ⟨_, _, _, hy_c, _, _⟩
          · simp only [List.filterMap_cons, hmem_x, List.nodup_cons] at hnd_slot
            exact hnd_slot.1 hy_orig
          · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hmem_x
            obtain ⟨_, _, heq_x⟩ := hmem_x
            rw [← heq_x] at hy_c; cases hy_c
            exact hf_new _ (.head _) rfl rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem filter_regions_sublist_expandSumProjStep {isLeft : Bool} {σ σ_new : SymId}
    (hne_σ : σ_new ≠ σ) (ps : List AbsProj)
    (hsums : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ τ₀' τ₁', τ' = .sum τ₀' τ₁')
    (hf_new : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ_new) :
    (∀ s, (((ps.flatMap (expandSumProjStep isLeft σ σ_new)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
      (if s == σ then []
       else if s == σ_new then
         ((ps.filter fun p => p.isProjLoans && (p.symId == σ) && match p with | .projLoans _ (.sum _ _) _ => true | _ => false).flatMap AbsProj.regions)
       else ((ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions))) := by
  intro s
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hsums' : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → ∃ τ₀' τ₁', τ' = .sum τ₀' τ₁' :=
      fun τ' R hm => hsums τ' R (.tail _ hm)
    have hf_new' : ∀ q ∈ ps, q.isProjLoans = Bool.true → q.symId ≠ σ_new := fun q hq => hf_new q (.tail _ hq)
    have ih' := ih hsums' hf_new'
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_append]
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [expandSumProjStep, List.filter_cons, List.filter_nil, AbsProj.isProjLoans,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
      by_cases hs : s = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
      · by_cases hs_n : s = σ_new
        · simp only [hs_n, beq_self_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
        · simp only [beq_false_of_ne hs, beq_false_of_ne hs_n, Bool.false_eq_true, ↓reduceIte] at ih' ⊢; exact ih'
    | projLoans σ' τ' R =>
      by_cases hσ : σ' = σ
      · subst σ'
        cases τ' with
        | sum τ₀' τ₁' =>
          have hexp : expandSumProjStep isLeft σ σ_new (.projLoans σ (.sum τ₀' τ₁') R) =
              (if Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') = true then
                [AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R] else []) := by
            simp [expandSumProjStep]
          rw [hexp]
          by_cases hs : s = σ
          · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
            have h0 : ((if Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') = true then
                [AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R] else []).filter fun p =>
                  p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] := by
              cases Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') <;>
                simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne_σ]
            rw [h0, List.nil_append]; exact ih'
          · by_cases hs_n : s = σ_new
            · simp only [hs_n, beq_false_of_ne hne_σ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
              rw [List.filter_cons]
              simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.flatMap_cons]
              refine List.Sublist.append ?_ ih'
              cases Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') <;> simp [AbsProj.regions]
            · simp only [beq_false_of_ne hs, beq_false_of_ne hs_n, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
              have h0 : ((if Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') = true then
                  [AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R] else []).filter fun p =>
                    p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions = [] := by
                cases Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') <;>
                  simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs_n)]
              rw [h0, List.nil_append, List.filter_cons]
              simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ih'
        | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | pair _ _ | adt _ =>
          exfalso; obtain ⟨_, _, hcon⟩ := hsums _ _ (.head _); cases hcon
      · have hfalse : (σ' == σ) = Bool.false := beq_false_of_ne hσ
        have hne_n' : σ' ≠ σ_new := hf_new _ (.head _) rfl
        have hexp : expandSumProjStep isLeft σ σ_new (.projLoans σ' τ' R) = [.projLoans σ' τ' R] := by
          cases τ' <;> simp [expandSumProjStep, hfalse]
        rw [hexp, List.filter_cons, List.filter_nil]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at ih' ⊢
          simp only [AbsProj.isProjLoans, AbsProj.symId, hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
        · by_cases hs_n : s = σ_new
          · simp only [hs_n, beq_false_of_ne hne_σ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
            rw [List.filter_cons]
            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne_n', hfalse, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs_n, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
            rw [List.filter_cons]
            by_cases hcond : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = true
            · simp only [hcond, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact List.Sublist.append (List.Sublist.refl _) ih'
            · have hcond_f : ((AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s)) = false := by
                cases h : (AbsProj.projLoans σ' τ' R).isProjLoans && ((AbsProj.projLoans σ' τ' R).symId == s) with
                | false => rfl | true => exact absurd h hcond
              simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]; exact ih'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem StateProjWF.preserves_expandSymSum_branch {isLeft : Bool}
    {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
      else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    StateProjWF { Ω₁ with abs := Ω₁.abs.map fun A =>
        { A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) } } := by
  let w : LLBCSharp.Val := if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
    else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀
  let sub_ty := if isLeft then τ₀ else τ₁
  let Ω' : LLBCSharp.State := { Ω₁ with abs := Ω₁.abs.map fun A =>
    { A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) } }
  have hne_σ : σ_new ≠ σ := fun he => by
    subst he
    exact hfresh (stateContainsSym_of_stateContainsAnySymWithTy (τ := .sum τ₀ τ₁)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hw_σ : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false := fun τ => by
    have ha : valContainsAnySymWithTy (LLBCSharp.Val.mkSym σ_new sub_ty) σ τ = Bool.false := by
      cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valContainsAnySymWithTy, beq_false_of_ne hne_σ]
    cases isLeft <;> simpa [w, sub_ty, valContainsAnySymWithTy] using ha
  have hno_any_σ := not_stateSymBType_of_replace_symB hall hu hlook hupd huniq hw_σ
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold LLBCSharp.State.AllUniqueAbs; rw [LLBCSharp.State.abs_map_absId_update hupd]; exact hall
  have hno_new : ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new := by
    intro A hA p hp hp_pl heq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨p, hpeq ▸ hp, ?_⟩
    cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hact_lm_w : w.activeLoansMutData = [] := by
    have hm : (LLBCSharp.Val.mkSym σ_new sub_ty).activeLoansMutData = [] := by
      cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.activeLoansMutData]
    cases isLeft <;> simpa [w, sub_ty, LLBCSharp.Val.activeLoansMutData] using hm
  have hty_w : w.ty = .sum τ₀ τ₁ := by
    have hm₀ : (LLBCSharp.Val.mkSym σ_new τ₀).ty = τ₀ := by
      cases hb : τ₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.ty]
    have hm₁ : (LLBCSharp.Val.mkSym σ_new τ₁).ty = τ₁ := by
      cases hb : τ₁.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.ty]
    cases isLeft <;> simp [w, LLBCSharp.Val.ty, hm₀, hm₁]
  have hact_bm_w : w.activeBorrowsMutData = [] := by
    have hm : (LLBCSharp.Val.mkSym σ_new sub_ty).activeBorrowsMutData = [] := by
      cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.activeBorrowsMutData]
    cases isLeft <;> simpa [w, sub_ty, LLBCSharp.Val.activeBorrowsMutData] using hm
  have hin_nd₁ : ∀ A ∈ Ω₁.abs, A.inSlotData.Nodup :=
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simpa [w, LLBCSharp.Val.activeLoansMutData] using hact_lm_w) hproj.inSlotNodup
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hin_nd₁ A hA
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.nodup_append] at hA_nd ⊢
    refine ⟨hA_nd.1, ?_, ?_⟩
    · apply list_filterMap_expandSumProjStep_nodup hne_σ hA_nd.2.1
      · have hreg := hproj.projLoanRegionsNodup σ
        have hprojs₁ := state_abs_map_projs_update hupd
        obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
        rw [← hpeq]
        clear hin_nd₁ hA_nd hno_new hall₁ hno_any_σ
        generalize hAbs : Ω.abs = As at hreg hA₀
        clear hAbs
        induction As with
        | nil => cases hA₀
        | cons C Cs ih =>
          simp only [List.flatMap_cons, List.nodup_append] at hreg
          rcases List.mem_cons.mp hA₀ with rfl | hA₀'
          · exact hreg.1
          · exact ih hreg.2.1 hA₀'
      · exact hno_new A hA
    · intro a ha b hb heq
      rw [List.mem_map] at ha; obtain ⟨lm, _, rfl⟩ := ha
      rw [List.mem_filterMap] at hb; obtain ⟨p', _, hsd⟩ := hb
      cases p' with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.projLoansSlotData?] at hsd
      | projLoans _ _ _ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
        obtain ⟨_, _, hkeq⟩ := hsd; rw [← hkeq] at heq; cases heq
  have hout_nd₁ : ∀ A ∈ Ω₁.abs, A.outSlotData.Nodup :=
    RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (congrArg eraseTyData hty_w)
      (by simpa [w, LLBCSharp.Val.activeBorrowsMutData] using hact_bm_w) hproj.outSlotNodup
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    intro A' hA'
    simp only [Ω', List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hA_nd := hout_nd₁ A hA
    have hpbd : ({ A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).projBorrowsData =
        A.projBorrowsData := by
      simp only [RegionAbs.projBorrowsData]
      clear hA_nd hout_nd₁ hA
      induction A.projs with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | projBorrows s t R =>
          rw [List.flatMap_cons]; dsimp only [expandSumProjStep]
          rw [List.singleton_append, List.filterMap_cons, List.filterMap_cons]
          cases AbsProj.projBorrowsSlotData? (.projBorrows s t R) with
          | none => exact ih
          | some _ => exact congrArg _ ih
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [List.flatMap_cons, expandSumProjStep, List.singleton_append,
            List.filterMap_cons, AbsProj.projBorrowsSlotData?]
          exact ih
        | projLoans σ' τ' R =>
          rw [List.flatMap_cons, List.filterMap_append, List.filterMap_cons]
          simp only [AbsProj.projBorrowsSlotData?]
          have hnil : (expandSumProjStep isLeft σ σ_new (.projLoans σ' τ' R)).filterMap
              AbsProj.projBorrowsSlotData? = [] := by
            have hgo : ∀ l : List AbsProj, (∀ q ∈ l, ∃ s t R', q = .projLoans s t R') →
                l.filterMap AbsProj.projBorrowsSlotData? = [] := fun l hl => by
              induction l with
              | nil => rfl
              | cons q qs ihq =>
                obtain ⟨_, _, _, rfl⟩ := hl q (.head _)
                simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?]
                exact ihq (fun z hz => hl z (.tail _ hz))
            apply hgo
            intro q hq
            by_cases hs : σ' = σ
            · subst hs; cases τ' with
              | sum τ₀' τ₁' =>
                dsimp only [expandSumProjStep] at hq
                simp only [beq_self_eq_true, ↓reduceIte] at hq
                cases hcR : Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') with
                | false => simp [hcR] at hq
                | true => simp only [hcR, ↓reduceIte, List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩
              | _ =>
                dsimp only [expandSumProjStep] at hq
                simp only [List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩
            · cases τ' <;> dsimp only [expandSumProjStep] at hq <;>
                (simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte,
                  List.mem_singleton] at hq; exact ⟨_, _, _, hq⟩)
          rw [hnil, List.nil_append]; exact ih
    have hout_eq : ({ A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).outSlotData =
        A.outSlotData := by
      dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData]; rw [hpbd]
    rw [hout_eq]; exact hA_nd
  have hst_char : ∀ s t, StateSymBType Ω' s t →
      (s = σ_new ∧ t = sub_ty ∧ sub_ty.hasBorrows = Bool.true) ∨
      (s ≠ σ ∧ s ≠ σ_new ∧ StateSymBType Ω s t) := by
    intro s t hsb
    have hsb₁ : stateContainsSymBWithTy Ω₁ s t := by
      rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · simp only [Ω', List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymBWithTy_of_update hall hupd hsb₁ with h₀ | hw
    · have hs_ne_σ : s ≠ σ := fun he => by
        subst he
        exact hno_any_σ t (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hsb₁)
      have hs_ne : s ≠ σ_new := fun he => by
        subst he
        exact hfresh (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
          (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
      exact .inr ⟨hs_ne_σ, hs_ne, h₀⟩
    · have hw_sub : valContainsSymBWithTy (LLBCSharp.Val.mkSym σ_new sub_ty) s t = Bool.true := by
        cases isLeft <;> simpa [w, sub_ty, valContainsSymBWithTy] using hw
      cases hb : sub_ty.hasBorrows with
      | false => simp [LLBCSharp.Val.mkSym, hb, valContainsSymBWithTy] at hw_sub
      | true =>
        simp [LLBCSharp.Val.mkSym, hb, valContainsSymBWithTy] at hw_sub
        exact .inl ⟨hw_sub.1.symm, hw_sub.2.symm, rfl⟩
  refine ⟨hin_nd', hout_nd', ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' s t R hpb hm
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [List.mem_flatMap] at hpb
    obtain ⟨p, hp, hpb_mem⟩ := hpb
    have hp_eq : p = .projBorrows s t R := by
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep] at hpb_mem
      | projBorrows _ _ _ => simp only [expandSumProjStep, List.mem_singleton] at hpb_mem; exact hpb_mem.symm
      | projLoans σ' τ' R' =>
        by_cases hs : σ' = σ
        · subst hs; cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hpb_mem
            simp only [beq_self_eq_true, ↓reduceIte] at hpb_mem
            cases hcR : Ty.containsAnyRegion R' (if isLeft then τ₀' else τ₁') <;> simp [hcR] at hpb_mem
          | _ => simp [expandSumProjStep] at hpb_mem
        · cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hs] at hpb_mem
    subst hp_eq
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have hpb₀ : AbsProj.projBorrows s t R ∈ A₀.projs := hpeq ▸ hp
    have hs_ne : s ≠ σ_new := fun he => hfresh (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hm₁ : s ∈ stateValSymBs Ω₁ := by
      rcases List.mem_append.mp hm with h_e | hm_abs
      · exact List.mem_append.mpr (.inl h_e)
      · rw [List.mem_flatMap] at hm_abs
        obtain ⟨B', hB', hmB⟩ := hm_abs
        simp only [List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B, hB, hmB⟩))
    rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
    · exact hproj.noProjBorrowsInValSymBs A₀ hA₀ s t R hpb₀ h₀
    · have hw_sub : s ∈ valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) := by
        cases isLeft <;> simpa [w, sub_ty, valAllSymBs] using hw
      cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valAllSymBs] at hw_sub
      exact hs_ne hw_sub
  · intro A' hA' s t hst t' R hpl
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    simp only [List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hpeq ▸ hp
    rcases hst_char s t hst with ⟨hs_eq, ht_eq, _⟩ | ⟨hsσ, hs_new, hst₀⟩
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hpl_mem
            simp only [beq_self_eq_true, ↓reduceIte] at hpl_mem
            cases hcR : Ty.containsAnyRegion R' (if isLeft then τ₀' else τ₁') with
            | false => simp [hcR] at hpl_mem
            | true =>
              simp only [hcR, ↓reduceIte, List.mem_singleton] at hpl_mem
              rcases hpl_mem with ⟨_, rfl, rfl⟩
              have heq_sum := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.sum τ₀ τ₁)
                (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
                (.sum τ₀' τ₁') R hp₀
              cases heq_sum with | sum h0 h1 =>
              cases isLeft <;> simpa [sub_ty] using (by first | exact h0 | exact h1)
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne_σ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_new A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hpl_mem
            simp only [beq_self_eq_true, ↓reduceIte] at hpl_mem
            cases hcR : Ty.containsAnyRegion R' (if isLeft then τ₀' else τ₁') with
            | false => simp [hcR] at hpl_mem
            | true =>
              simp only [hcR, ↓reduceIte, List.mem_singleton] at hpl_mem
              cases hpl_mem; exact absurd rfl hs_new
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd hpl_mem.1 hsσ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansEqUpToRegions A₀ hA₀ s t hst₀ t' R hp₀
  · intro A' hA' s t hst t' R hpl
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    simp only [List.mem_flatMap] at hpl
    obtain ⟨p, hp, hpl_mem⟩ := hpl
    have hp₀ : p ∈ A₀.projs := hpeq ▸ hp
    rcases hst_char s t hst with ⟨hs_eq, ht_eq, _⟩ | ⟨hsσ, hs_new, hst₀⟩
    · rw [ht_eq]
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hpl_mem
            simp only [beq_self_eq_true, ↓reduceIte] at hpl_mem
            cases hcR : Ty.containsAnyRegion R' (if isLeft then τ₀' else τ₁') with
            | false => simp [hcR] at hpl_mem
            | true =>
              simp only [hcR, ↓reduceIte, List.mem_singleton] at hpl_mem
              rcases hpl_mem with ⟨_, rfl, rfl⟩
              have hm_sum := hproj.projLoansRefRegionMatch A₀ hA₀ σ (.sum τ₀ τ₁)
                (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
                (.sum τ₀' τ₁') R hp₀
              cases isLeft <;> simpa [sub_ty] using (by first | exact hm_sum.1 | exact hm_sum.2)
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne_σ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_new A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSumProjStep] at hpl_mem
      | projLoans σ' τ' R' =>
        by_cases hσ : σ' = σ
        · subst σ'; cases τ' with
          | sum τ₀' τ₁' =>
            dsimp only [expandSumProjStep] at hpl_mem
            simp only [beq_self_eq_true, ↓reduceIte] at hpl_mem
            cases hcR : Ty.containsAnyRegion R' (if isLeft then τ₀' else τ₁') with
            | false => simp [hcR] at hpl_mem
            | true =>
              simp only [hcR, ↓reduceIte, List.mem_singleton] at hpl_mem
              cases hpl_mem; exact absurd rfl hs_new
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd hpl_mem.1 hsσ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rcases hp_eq with ⟨rfl, rfl, rfl⟩
          exact hproj.projLoansRefRegionMatch A₀ hA₀ s t hst₀ t' R hp₀
  · intro s t hst
    rcases hst_char s t hst with ⟨_, ht_eq, _⟩ | ⟨_, _, hst₀⟩
    · rw [ht_eq]
      have hnr := hproj.noRefInRef σ (.sum τ₀ τ₁) (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
      simp only [tyNoRefInRef, Bool.and_eq_true] at hnr
      cases isLeft <;> simpa [sub_ty] using (by first | exact hnr.1 | exact hnr.2)
    · exact hproj.noRefInRef s t hst₀
  · intro s
    have hprojs₁ := state_abs_map_projs_update hupd
    have hsums : ∀ A ∈ Ω₁.abs, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ τ₀' τ₁', τ' = .sum τ₀' τ₁' := by
      intro A hA τ' R hp
      obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
      have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.sum τ₀ τ₁)
        (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
        τ' R (hpeq ▸ hp)
      cases heq; exact ⟨_, _, rfl⟩
    have hsub_all : ∀ {As : List RegionAbs},
        (∀ A ∈ As, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ τ₀' τ₁', τ' = .sum τ₀' τ₁') →
        (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new) →
        ((As.map fun A => { A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) }).flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
          (if s == σ then []
           else if s == σ_new then
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
           else
             (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)) := by
      intro As hps ha_new
      have hflt : ∀ (qs : List AbsProj) (P₁ P₂ : AbsProj → Bool), (∀ p, P₁ p = true → P₂ p = true) →
          ((qs.filter P₁).flatMap AbsProj.regions).Sublist ((qs.filter P₂).flatMap AbsProj.regions) := fun qs P₁ P₂ hP => by
        induction qs with
        | nil => simp
        | cons q qs ihq =>
          rw [List.filter_cons, List.filter_cons]
          cases h1' : P₁ q with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h2' : P₂ q <;> simp only [↓reduceIte, Bool.false_eq_true, List.flatMap_cons]
            · exact ihq
            · exact ihq.trans (List.sublist_append_right _ _)
          | true =>
            have h2' := hP q h1'
            simp only [h2', ↓reduceIte, List.flatMap_cons]
            exact List.Sublist.append (List.Sublist.refl _) ihq
      induction As with
      | nil => simp
      | cons A As' ih =>
        have h1 := filter_regions_sublist_expandSumProjStep (isLeft := isLeft) hne_σ A.projs
          (hps A (.head _)) (ha_new A (.head _)) s
        have ih' := ih (fun B hB => hps B (.tail _ hB)) (fun B hB => ha_new B (.tail _ hB))
        simp only [List.map_cons, List.flatMap_cons]
        by_cases hs : s = σ
        · simp only [hs, beq_self_eq_true, ↓reduceIte] at h1 ih' ⊢
          exact (List.Sublist.append h1 ih').trans (by simp)
        · by_cases hs_n : s = σ_new
          · simp only [hs_n, beq_false_of_ne hne_σ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h1 ih' ⊢
            exact List.Sublist.append (h1.trans (hflt _ _ (fun p => p.isProjLoans && (p.symId == σ)) fun p hp => by simp only [Bool.and_eq_true] at hp ⊢; exact hp.1)) ih'
          · simp only [beq_false_of_ne hs, beq_false_of_ne hs_n, Bool.false_eq_true, ↓reduceIte] at h1 ih' ⊢
            exact List.Sublist.append h1 ih'
    have hsub := hsub_all hsums hno_new
    have heq_orig : ∀ t, (Ω₁.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun t => by
      have : ∀ (As : List RegionAbs),
          (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) =
          ((As.map RegionAbs.projs).flatMap fun ps =>
            (ps.filter fun p => p.isProjLoans && (p.symId == t)).flatMap AbsProj.regions) := fun As => by
        induction As with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
      rw [this Ω₁.abs, this Ω.abs, hprojs₁]
    change ((Ω₁.abs.map _).flatMap _).Nodup
    refine hsub.nodup ?_
    by_cases hs : s = σ
    · subst hs; simp
    · by_cases hs_n : s = σ_new
      · subst hs_n; simp only [beq_false_of_ne hne_σ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [heq_orig]; exact hproj.projLoanRegionsNodup σ
      · simp only [beq_false_of_ne hs, beq_false_of_ne hs_n, Bool.false_eq_true, ↓reduceIte]
        rw [heq_orig]; exact hproj.projLoanRegionsNodup s

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem StateProjWF.preserves_expandSymSumLeft {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    StateProjWF (Ω₁.expandSymSumLeftProjs σ σ₀ τ₀) := by
  have hp := StateProjWF.preserves_expandSymSum_branch (isLeft := Bool.true)
    hall hu hproj hlook hfresh hupd huniq
  have h_eq : { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with projs := A.projs.flatMap (expandSumProjStep Bool.true σ σ₀) } } =
      Ω₁.expandSymSumLeftProjs σ σ₀ τ₀ := by
    dsimp only [LLBCSharp.State.expandSymSumLeftProjs]; congr 1
  rwa [← h_eq]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem StateProjWF.preserves_expandSymSumRight {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    StateProjWF (Ω₁.expandSymSumRightProjs σ σ₁ τ₁) := by
  have hp := StateProjWF.preserves_expandSymSum_branch (isLeft := Bool.false)
    hall hu hproj hlook hfresh hupd huniq
  have h_eq : { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with projs := A.projs.flatMap (expandSumProjStep Bool.false σ σ₁) } } =
      Ω₁.expandSymSumRightProjs σ σ₁ τ₁ := by
    dsimp only [LLBCSharp.State.expandSymSumRightProjs]; congr 1
  rwa [← h_eq]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ValMatchesLLBCShr.expandSymSum_left {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym S_sym' : SymCtx} {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv₀ : DataVal} {shrOrig : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.inl hv₀))
    (hS_old : S_sym σ = some (.shared (.left v₀ τ₁_llbc) shrOrig))
    (hmatch₀ : SymTyMatchesShr τ₀ v₀ hv₀)
    (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀))
    (hρ₀ : ρ.lookup? (.sym σ₀) = some hv₀)
    (hS₀ : S_sym' σ₀ = some (.shared v₀ shrOrig))
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L S ρ (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) u_llbc hu S_sym' := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', hρ', hsym', _, _, _⟩
  rw [hρ_old] at hρ'; cases hρ'
  rw [hS_old] at hsym'; cases hsym'
  refine ⟨v₀, τ₁_llbc, hv₀, rfl, hsz₁, rfl, ?_⟩
  cases hhb₀ : τ₀.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₀, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hρ₀, hmatch₀.to_shrPlainValTy hhb₀, hmatch₀.sizeof_eq⟩
  · exact ⟨_, hρ₀, hS₀, hmatch₀, htok, hmatch₀.sizeof_eq⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ValMatchesLLBCShr.expandSymSum_right {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym S_sym' : SymCtx} {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv₁ : DataVal} {shrOrig : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.inr hv₁))
    (hS_old : S_sym σ = some (.shared (.right v₁ τ₀_llbc) shrOrig))
    (hmatch₁ : SymTyMatchesShr τ₁ v₁ hv₁)
    (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁))
    (hρ₁ : ρ.lookup? (.sym σ₁) = some hv₁)
    (hS₁ : S_sym' σ₁ = some (.shared v₁ shrOrig))
    {u_llbc : LLBC.Val} {hu : DataVal}
    (hvm : ValMatchesLLBCShr L S ρ (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym) :
    ValMatchesLLBCShr L S ρ (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) u_llbc hu S_sym' := by
  dsimp only [ValMatchesLLBCShr] at hvm
  rcases hvm with ⟨shr', hρ', hsym', _, _, _⟩
  rw [hρ_old] at hρ'; cases hρ'
  rw [hS_old] at hsym'; cases hsym'
  refine ⟨v₁, τ₀_llbc, hv₁, rfl, hsz₀, rfl, ?_⟩
  cases hhb₁ : τ₁.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₁, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hρ₁, hmatch₁.to_shrPlainValTy hhb₁, hmatch₁.sizeof_eq⟩
  · exact ⟨_, hρ₁, hS₁, hmatch₁, htok, hmatch₁.sizeof_eq⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnShrPayload.expandSymSum_left {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {v₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {hv₀ : DataVal} {shrOrig : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.inl hv₀))
    (hS_old : S_sym σ = some (.shared (.left v₀ τ₁_llbc) shrOrig))
    (hmatch₀ : SymTyMatchesShr τ₀ v₀ hv₀) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀))
    (hρ₀ : ρ'.lookup? (.sym σ₀) = some hv₀)
    (hS₀ : S_sym' σ₀ = some (.shared v₀ shrOrig)) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L S ρ' q_amb a FracMap.empty FracMap.empty
        (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨%shr', ⟨%hρ', %hS', _, _, _, %hfb, %hfl⟩, Hcells⟩
  rw [hρ_old] at hρ'; injection hρ' with heq_hv; subst heq_hv
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .left v₀ τ₁_llbc := (SymReal.shared.inj heq_sr).1.symm
  subst heq_u
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  dsimp only [shrValCellsN]
  icases Hcells with ⟨Htag, Hc₀, Hpad⟩
  iexists v₀, τ₁_llbc, hv₀
  isplitl []; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
  have hpos : 0 < q_amb.val.here.val := q_amb.here.2
  have hqp : (⟨q_amb.val.here.val, hpos⟩ : Qp) = q_amb.here := Subtype.ext rfl
  irevert Htag Hpad
  dsimp only [pointsToCellQnn, pointsToSizedSliceQnn]
  simp only [dite_eq_left_of_eq_true (eq_true hpos), hqp]
  iintro Htag Hpad
  iframe Htag Hpad
  have hst₀ : q_amb.val.step .left = (q_amb.step .left).val := rfl
  cases hhb₀ : τ₀.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₀, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [OwnShrPayload]
    isplitl []; · ipureintro; exact ⟨hρ₀, hmatch₀.to_shrPlainValTy hhb₀, hmatch₀.sizeof_eq, rfl, rfl⟩
    · rw [← hst₀]; iexact Hc₀
  · dsimp only [OwnShrPayload]; iexists _
    isplitl []; · ipureintro; exact ⟨hρ₀, hS₀, hmatch₀, htok, hmatch₀.sizeof_eq, rfl, rfl⟩
    · rw [← hst₀]; iexact Hc₀

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnShrPayload.expandSymSum_right {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_b f_l : FracMap}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
    {v₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {hv₁ : DataVal} {shrOrig : ShrList}
    (hρ_old : ρ.lookup? (.sym σ) = some (.inr hv₁))
    (hS_old : S_sym σ = some (.shared (.right v₁ τ₀_llbc) shrOrig))
    (hmatch₁ : SymTyMatchesShr τ₁ v₁ hv₁) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁))
    (hρ₁ : ρ'.lookup? (.sym σ₁) = some hv₁)
    (hS₁ : S_sym' σ₁ = some (.shared v₁ shrOrig)) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_b f_l (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym ⊢
      ⌜f_b = FracMap.empty ∧ f_l = FracMap.empty⌝ ∗
      OwnShrPayload γt L S ρ' q_amb a FracMap.empty FracMap.empty
        (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) u_llbc hu S_sym' := by
  dsimp only [OwnShrPayload]
  iintro ⟨%shr', ⟨%hρ', %hS', _, _, _, %hfb, %hfl⟩, Hcells⟩
  rw [hρ_old] at hρ'; injection hρ' with heq_hv; subst heq_hv
  rw [hS_old] at hS'; injection hS' with heq_sr
  have heq_u : u_llbc = .right v₁ τ₀_llbc := (SymReal.shared.inj heq_sr).1.symm
  subst heq_u
  isplitl []; · ipureintro; exact ⟨hfb, hfl⟩
  dsimp only [shrValCellsN]
  icases Hcells with ⟨Htag, Hc₁, Hpad⟩
  iexists v₁, τ₀_llbc, hv₁
  isplitl []; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
  have hpos : 0 < q_amb.val.here.val := q_amb.here.2
  have hqp : (⟨q_amb.val.here.val, hpos⟩ : Qp) = q_amb.here := Subtype.ext rfl
  irevert Htag Hpad
  dsimp only [pointsToCellQnn, pointsToSizedSliceQnn]
  simp only [dite_eq_left_of_eq_true (eq_true hpos), hqp]
  iintro Htag Hpad
  iframe Htag Hpad
  have hst₁ : q_amb.val.step .right = (q_amb.step .right).val := rfl
  cases hhb₁ : τ₁.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hhb₁, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [OwnShrPayload]
    isplitl []; · ipureintro; exact ⟨hρ₁, hmatch₁.to_shrPlainValTy hhb₁, hmatch₁.sizeof_eq, rfl, rfl⟩
    · rw [← hst₁]; iexact Hc₁
  · dsimp only [OwnShrPayload]; iexists _
    isplitl []; · ipureintro; exact ⟨hρ₁, hS₁, hmatch₁, htok, hmatch₁.sizeof_eq, rfl, rfl⟩
    · rw [← hst₁]; iexact Hc₁

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem applyExpandSymSumITree_inl {E : LeanDev.ITree.Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal} {dv₀ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = LeanDev.ITree.ITree.ret (.inl dv₀))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₀) dv₀) = some ρ₂) :
    applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ = k₀ ρ₂ := by
  simp [applyExpandSymSumITree, hf, hfρ, hwrap]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem applyExpandSymSumITree_inr {E : LeanDev.ITree.Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (k₀ k₁ : ContITree E R) (ρ : SemEnv E)
    {f_h : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal} {dv₁ : DataVal} {ρ₂ : SemEnv E}
    (hf : holeToITreeState Ω h = some f_h) (hfρ : f_h ρ = LeanDev.ITree.ITree.ret (.inr dv₁))
    (hwrap : applyAbsBackWrap? σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs
      (ρ.setVar (.sym σ₁) dv₁) = some ρ₂) :
    applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ = k₁ ρ₂ := by
  simp [applyExpandSymSumITree, hf, hfρ, hwrap]

end ExpandSymSumSound

section CallSymbolicProjHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem llbcMutProjSlotsAt_eq_nil_of_hasMutBorrows_false {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.hasMutBorrows = Bool.false) :
    llbcMutProjSlotsAt r τ v_llbc = [] := by
  have hproj := Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false r h
  induction τ generalizing v_llbc with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp only [Ty.projMutDataTysAt, List.append_eq_nil_iff] at hproj
    cases v_llbc <;> simp [llbcMutProjSlotsAt, ih₀ h.1 hproj.1, ih₁ h.2 hproj.2]
  | sum τ₀ τ₁ _ _ =>
    dsimp only [Ty.projMutDataTysAt] at hproj
    cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none => simp [llbcMutProjSlotsAt, hgb]
    | some _ => rw [hgb] at hproj; cases hproj
  | adt s =>
    dsimp only [Ty.projMutDataTysAt] at hproj
    cases hgb : giveBackDataTy? [r] (.adt s) with
    | none => simp [llbcMutProjSlotsAt, hgb]
    | some _ => rw [hgb] at hproj; cases hproj
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | refMut _ _ =>
    cases v_llbc <;> rfl

theorem llbcMutProjSlotsAt_eq_nil_of_containsRegion_false {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.containsRegion r = Bool.false) :
    llbcMutProjSlotsAt r τ v_llbc = [] := by
  have hproj := Ty.projMutDataTysAt_eq_nil_of_containsRegion_false h
  induction τ generalizing v_llbc with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp only [Ty.projMutDataTysAt, List.append_eq_nil_iff] at hproj
    cases v_llbc <;> simp [llbcMutProjSlotsAt, ih₀ h.1 hproj.1, ih₁ h.2 hproj.2]
  | sum τ₀ τ₁ _ _ =>
    dsimp only [Ty.projMutDataTysAt] at hproj
    cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none => simp [llbcMutProjSlotsAt, hgb]
    | some _ => rw [hgb] at hproj; cases hproj
  | adt s =>
    dsimp only [Ty.projMutDataTysAt] at hproj
    cases hgb : giveBackDataTy? [r] (.adt s) with
    | none => simp [llbcMutProjSlotsAt, hgb]
    | some _ => rw [hgb] at hproj; cases hproj
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | refMut _ _ =>
    cases v_llbc <;> rfl

theorem adtShrSlotsAt_eq_nil_of_containsRegion_false {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.containsRegion r = Bool.false) :
    adtShrSlotsAt r τ v_llbc = [] := by
  induction τ generalizing v_llbc with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    cases v_llbc <;> simp [adtShrSlotsAt, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    cases v_llbc with
    | left v₀ _ => exact ih₀ h.1
    | right v₁ _ => exact ih₁ h.2
    | _ => rfl
  | adt s =>
    have hcr : s.containsRegion r = Bool.false := h
    simp only [adtShrSlotsAt]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [hc.2] at hcr; cases hcr
    · rfl
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | refMut _ _ =>
    cases v_llbc <;> rfl

theorem symShrLeaves_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    ∀ {v_llbc : LLBC.Val} {hv : DataVal}, symShrLeaves τ v_llbc hv = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    intro v_llbc hv; cases v_llbc <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    intro v_llbc hv; cases v_llbc <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro v_llbc hv; cases v_llbc <;> cases hv <;> rfl

private theorem true_sep_iff_sp (P : IProp GF) : P ⊣⊢ iprop(True ∗ P) := by
  constructor
  · iintro H
    isplitr [H]
    · ipureintro; trivial
    · iexact H
  · iintro ⟨_, H⟩; iexact H

private theorem sep_true_iff_sp (P : IProp GF) : P ⊣⊢ iprop(P ∗ True) := by
  constructor
  · iintro H
    isplitl [H]
    · iexact H
    · ipureintro; trivial
  · iintro ⟨H, _⟩; iexact H

theorem concreteProjShr_append {γt : LLBC.ThreadId} {r : RegionVar}
    (ps₀ ps₁ : List (Ty × LLBC.Val)) :
    concreteProjShr (GF := GF) γt r (ps₀ ++ ps₁) ⊣⊢
      concreteProjShr (GF := GF) γt r ps₀ ∗ concreteProjShr (GF := GF) γt r ps₁ := by
  induction ps₀ with
  | nil => simp only [List.nil_append]; dsimp only [concreteProjShr]; exact true_sep_iff_sp _
  | cons p ps₀ ih =>
    dsimp only [List.cons_append, concreteProjShr]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

theorem concreteProjMut_append {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ (ps₀ ps₁ : List (Ty × LLBC.Val)) (hvs : List DataVal),
      concreteProjMut (GF := GF) γt r (ps₀ ++ ps₁) hvs ⊣⊢
        concreteProjMut (GF := GF) γt r ps₀ (hvs.take ps₀.length) ∗
        concreteProjMut (GF := GF) γt r ps₁ (hvs.drop ps₀.length)
  | [], ps₁, hvs => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, concreteProjMut]
    exact true_sep_iff_sp _
  | p :: ps₀, ps₁, [] => by
    dsimp only [List.cons_append, concreteProjMut]
    simp only [List.take_nil, List.drop_nil]
    dsimp only [concreteProjMut]
    exact ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexfalso; iexact H⟩
  | p :: ps₀, ps₁, hv :: hvs => by
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      concreteProjMut]
    exact (BI.sep_congr_right (concreteProjMut_append ps₀ ps₁ hvs)).trans BI.sep_assoc.symm

theorem TyMatchesLLBC.to_symTyMatchesOwn_of_shrTokMatch {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv) (hflat : τ.flatMut = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) :
    SymTyMatchesOwn τ v_llbc hv := by
  induction htm generalizing xs with
  | plain _ hp => exact SymTyMatchesOwn.of_ownPlainValTy hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hflat.1 hsm₀) (ih₁ hflat.2 hsm₁)
  | «mut» hnb hp =>
    exact .refMut hp.to_ownPlainVal.isLLBC hp.to_ownPlainVal.hasOuterLoan_false
      hp.to_ownPlainVal.hasNoLoanShr hp.sizeof_eq hp.valHasType (fun _ => hp)
  | shr hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases hsm
    rename_i hx hnil
    cases hnil
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hx
    exact .ref hx.2.2.1.valHasType
  | left _ hsz ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact .left (ih hflat.1 hsm) hsz
  | right _ hsz ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact .right (ih hflat.2 hsm) hsz
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    exact .adt heq hmv hlen (fun hnb => by rw [hnb] at hbor; cases hbor)
  | mutProj hbor _ _ =>
    simp [Ty.flatMut, hbor] at hflat
  | shrProj _ _ ht => exact .ref ht

theorem ShrTokMatch.to_symShrTokMatch {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hflat : τ.flatMut = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) :
    SymShrTokMatch (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) (symShrLeaves τ v_llbc hv) := by
  induction τ generalizing v_llbc hv xs with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair hv₀ hv₁ =>
        dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
        obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
        rw [List.map_append]
        exact .append (ih₀ hflat.1 hs₀) (ih₁ hflat.2 hs₁)
      | _ => cases hsm; exact .nil
    | _ => cases hsm; exact .nil
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    cases v_llbc with
    | left v₀ _ =>
      cases hv with
      | inl hv₀ => exact ih₀ hflat.1 hsm
      | _ => cases hsm; exact .nil
    | right v₁ _ =>
      cases hv with
      | inr hv₁ => exact ih₁ hflat.2 hsm
      | _ => cases hsm; exact .nil
    | _ => cases hsm; exact .nil
  | ref ρ₀ τ₀ =>
    cases v_llbc with
    | borrowShr ℓ_pl =>
      dsimp only [llbcShrLeaves, symShrLeaves] at hsm ⊢
      cases hsm
      rename_i hx hnil
      cases hnil
      dsimp only [List.map, SymShrTokMatch]
      refine .cons ⟨hx.2.1, ?_, hx.2.2.2⟩ .nil
      cases hnb : τ₀.hasBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hx
        exact SymTyMatchesShr.of_shrPlainValTy hx.2.2.1
      · simp only [hnb, ↓reduceIte] at hx
        exact hx.2.2.1.1
    | _ => cases hsm; exact .nil
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | refMut _ _ =>
    cases hsm; exact .nil

theorem projResShr_iff_rawShrTokBag_concreteProjShr {γt : LLBC.ThreadId} {r : RegionVar}
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv) (hflat : τ.flatMut = Bool.true)
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) :
    ProjResShr (GF := GF) γt [r] (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) τ v_llbc ⊣⊢
      rawShrTokBag γt (shrTokAt r xs) ∗ concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) := by
  induction htm generalizing xs with
  | @plain τ₀ v₀ hv₀ hnb hp =>
    rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hsm
    cases hsm
    have hm := SymTyMatchesOwn.of_ownPlainValTy hp
    have hadt : adtShrSlotsAt r τ₀ v₀ = [] :=
      adtShrSlotsAt_eq_nil_of_hasProjTy_false v₀ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)
    have hshr_emp : ProjResShr (GF := GF) γt [r] [] τ₀ v₀ ⊣⊢ emp := by
      clear hadt hp hflat
      induction hm with
      | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ => exact .rfl
      | ref _ | refMut _ _ _ _ _ _ => simp [Ty.hasBorrows] at hnb
      | @adt s s_llbc mv ownAux vs heq _ _ _ =>
        have hreg : s.regionArgs = [] := by
          change s.hasBorrows = Bool.false at hnb
          rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
          exact hnb.1
        have hempty : (adtShrBackIdxs [r] s).isEmpty = Bool.true := by simp [adtShrBackIdxs, hreg]
        dsimp only [ProjResShr]; simp only [hempty, ↓reduceIte]; exact .rfl
      | @pair τa τb va vb hva hvb hma hmb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        dsimp only [ProjResShr]
        have hzero : symShrLeafCount τa va = 0 := by
          rw [← symShrLeaves_length_of_own hma, symShrLeaves_eq_nil_of_hasBorrows_false hnb.1]; rfl
        rw [hzero]; exact (BI.sep_congr (iha hnb.1) (ihb hnb.2)).trans BI.emp_sep
      | left _ _ ih =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        dsimp only [ProjResShr]; exact ih hnb.1
      | right _ _ ih =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        dsimp only [ProjResShr]; exact ih hnb.2
    rw [hadt]
    dsimp only [List.map, shrTokAt, List.filter, rawShrTokBag, concreteProjShr]
    exact hshr_emp.trans (sep_true_iff_sp _)
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    dsimp only [llbcShrLeaves, adtShrSlotsAt] at hsm ⊢
    obtain ⟨xs₀, xs₁, rfl, hsm₀, hsm₁⟩ := hsm.split_append
    have hown₀ := hm₀.to_symTyMatchesOwn_of_shrTokMatch hflat.1 hsm₀
    have hcnt : symShrLeafCount τ₀ v₀ = xs₀.length := by
      rw [← symShrLeaves_length_of_own hown₀]
      have hs0 := ShrTokMatch.to_symShrTokMatch hflat.1 hsm₀
      simpa using hs0.length_eq.symm
    dsimp only [ProjResShr]
    rw [hcnt, List.map_append, List.take_left' (by simp [List.length_map]),
      List.drop_left' (by simp [List.length_map])]
    have ih_sep := BI.sep_congr (ih₀ hflat.1 hsm₀) (ih₁ hflat.2 hsm₁)
    have hshr_app : shrTokAt r (xs₀ ++ xs₁) = shrTokAt r xs₀ ++ shrTokAt r xs₁ := by
      simp [shrTokAt]
    rw [hshr_app]
    have hraw := @rawShrTokBag_append hlc GF (by infer_instance) γt (shrTokAt r xs₀) (shrTokAt r xs₁)
    have hproj := concreteProjShr_append (GF := GF) (γt := γt) (r := r) (adtShrSlotsAt r τ₀ v₀) (adtShrSlotsAt r τ₁ v₁)
    refine ih_sep.trans ⟨?_, ?_⟩
    · iintro ⟨⟨Hr₀, Hp₀⟩, ⟨Hr₁, Hp₁⟩⟩
      isplitl [Hr₀ Hr₁]
      · iapply hraw.mpr; iframe Hr₀ Hr₁
      · iapply hproj.mpr; iframe Hp₀ Hp₁
    · iintro ⟨Hr, Hp⟩
      icases hraw.mp $$ Hr with ⟨Hr₀, Hr₁⟩
      icases hproj.mp $$ Hp with ⟨Hp₀, Hp₁⟩
      iframe Hr₀ Hp₀ Hr₁ Hp₁
  | left hm₀ hsz ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih hflat.1 hsm
  | right hm₁ hsz ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih hflat.2 hsm
  | «mut» hnb _ | mutProj _ _ _ =>
    cases hsm
    dsimp only [ProjResShr, List.map, shrTokAt, List.filter, rawShrTokBag, adtShrSlotsAt, concreteProjShr]
    exact sep_true_iff_sp _
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    cases hsm
    dsimp only [adtShrSlotsAt, List.map, shrTokAt, List.filter, rawShrTokBag]
    by_cases hcr : s.containsRegion r = Bool.true
    · simp only [hbor, hcr, Bool.and_self, ↓reduceIte, concreteProjShr]
      exact (BI.emp_sep).symm.trans (BI.sep_congr_right (sep_true_iff_sp _))
    · have hcr_f : s.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      have hempty : (adtShrBackIdxs [r] s).isEmpty = Bool.true := by
        rw [List.isEmpty_iff, adtShrBackIdxs, List.filter_eq_nil_iff]
        intro idx _
        cases hreg : s.regionArgs[idx]?
        · simp
        · rename_i r'
          cases hbm : s.regionBackModels[idx]?
          · simp
          · rename_i bm; cases bm
            · simp only [List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq]
              intro heqr; subst heqr
              have hc' : s.containsRegion r' = Bool.true := by
                rw [LLBC.AdtSpec.containsRegion_eq, Bool.or_eq_true]
                exact Or.inl (List.contains_iff_mem.mpr (List.mem_of_getElem? hreg))
              rw [hcr_f] at hc'; cases hc'
            · simp
      dsimp only [ProjResShr]
      simp only [hempty, ↓reduceIte, hcr_f, Bool.and_false]
      exact sep_true_iff_sp _
  | @shr ρ₀ τ₀ ℓ_pl hv₀ hnb =>
    dsimp only [llbcShrLeaves] at hsm
    cases hsm
    rename_i x xs' hx hnil
    cases hnil
    dsimp only [ProjResShr, adtShrSlotsAt, concreteProjShr, List.map, shrTokAt, List.filter]
    obtain ⟨h1, h2, _⟩ := hx
    dsimp only at h1 h2; subst h1 h2
    by_cases hr : (x.1 == r) = Bool.true
    · have hcr : ([r] : List RegionVar).contains x.1 = Bool.true := by
        simp [beq_iff_eq.mp hr]
      simp only [hcr, hr, ↓reduceIte, List.map, rawShrTokBag, rawShrTok, symRawShrTok]
      exact (((true_sep_iff_sp _).symm).trans (BI.sep_emp).symm).trans (sep_true_iff_sp _)
    · have hcr : ([r] : List RegionVar).contains x.1 = Bool.false := by
        simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_singleton]
        exact fun he => hr (beq_iff_eq.mpr he)
      simp only [hcr, Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff.mpr hr, List.map, rawShrTokBag]
      exact sep_true_iff_sp _
  | @shrProj ρ₀ τ₀ ℓ_pl hv₀ hbor hflat' ht =>
    dsimp only [llbcShrLeaves] at hsm
    cases hsm
    rename_i x xs' hx hnil
    cases hnil
    dsimp only [ProjResShr, adtShrSlotsAt, concreteProjShr, List.map, shrTokAt, List.filter]
    obtain ⟨h1, h2, _⟩ := hx
    dsimp only at h1 h2; subst h1 h2
    by_cases hr : (x.1 == r) = Bool.true
    · have hcr : ([r] : List RegionVar).contains x.1 = Bool.true := by
        simp [beq_iff_eq.mp hr]
      simp only [hcr, hr, ↓reduceIte, List.map, rawShrTokBag, rawShrTok, symRawShrTok]
      exact (((true_sep_iff_sp _).symm).trans (BI.sep_emp).symm).trans (sep_true_iff_sp _)
    · have hcr : ([r] : List RegionVar).contains x.1 = Bool.false := by
        simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_singleton]
        exact fun he => hr (beq_iff_eq.mpr he)
      simp only [hcr, Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff.mpr hr, List.map, rawShrTokBag]
      exact sep_true_iff_sp _

private theorem eqUpToRegions_sizeof_eq_sp {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : τ₁.sizeof = τ₂.sizeof := by
  induction h with
  | bool | int | unit | rawPtr _ | ref _ _ _ | refMut _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | unsafeCell _ ih => simp [Ty.sizeof, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem eqUpToRegions_eraseTyData_sp {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih | unsafeCell _ ih => simp [eraseTyData, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem llbc_eq_of_eqUpToRegions_hasNoRegions_sp :
    ∀ τ₁ : LLBC.Ty, llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcListHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hem _ h => by
      cases h with | cons hhd htl =>
      simp only [llbcListHasNoRegions, Bool.and_eq_true] at hem
      rw [ihhd hem.1 _ hhd, ihtl hem.2 _ htl])
    (fun n args szm1 m f rs bms iha hem _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hem
      rcases hem with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ ih hem _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbcHasNoRegions] at hem
      rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbcHasNoRegions] at hem
      rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | adt ha =>
      simp only [llbcHasNoRegions] at hem
      rw [ih hem _ ha])

private theorem sharp_eq_of_eqUpToRegions_hasNoRegions_sp :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasNoRegions = Bool.true →
      EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hem, .pair h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem.1 h₀,
      sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem.2 h₁]
  | .sum _ _, .sum _ _, hem, .sum h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem.1 h₀,
      sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem.2 h₁]
  | .ref _ _, _, hem, _ | .refMut _ _, _, hem, _ => by simp [Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ => by
    simp only [Ty.hasNoRegions] at hem
    rw [sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem h₀]
  | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [Ty.hasNoRegions] at hem
    rw [sharp_eq_of_eqUpToRegions_hasNoRegions_sp hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [Ty.hasNoRegions] at hem
    have := llbc_eq_of_eqUpToRegions_hasNoRegions_sp (.adt _) hem (.adt _) (.adt ha)
    cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_hasBorrows_false_sp :
    ∀ s₁ : LLBC.AdtSpec, s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ := by
  have hrec : ∀ τ₁ : LLBC.Ty, τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
    @LLBC.Ty.rec
      (motive_1 := fun τs₁ => τs₁.hasBorrows = Bool.false → llbcTyListNoRawPtrRegions τs₁ = Bool.true →
        ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
      (motive_2 := fun s₁ => s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
        ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
      (motive_3 := fun τ₁ => τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
        ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ihhd ihtl hnb hnr _ h => by
        cases h with | cons hhd htl =>
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ihhd hnb.1 hnr.1 _ hhd, ihtl hnb.2 hnr.2 _ htl])
      (fun n args szm1 m f rs bms iha hnb hnr _ h => by
        cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
        simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
          Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
        simp only [adtSpecNoRawPtrRegions] at hnr
        rcases hnb with ⟨rfl, ha⟩
        have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst hrs₂
        rw [iha ha hnr _ hargs])
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | pair h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | sum h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnr _ h => by
        cases h with | rawPtr h₀ =>
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [llbc_eq_of_eqUpToRegions_hasNoRegions_sp _ hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | unsafeCell h₀ =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | adt ha =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ ha])
  intro s₁ hnb hnr s₂ ha
  have := hrec (.adt s₁) hnb hnr (.adt s₂) (.adt ha)
  cases this; rfl

theorem sharp_eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasBorrows = Bool.false → τ₁.noRawPtrRegions = Bool.true →
      EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ | .int, .int, _, _, _ | .unit, .unit, _, _, _ => rfl
  | .pair _ _, .pair _ _, hnb, hnr, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .sum _ _, .sum _ _, hnb, hnr, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ | .refMut _ _, _, hnb, _, _ => by simp [Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by
    simp only [Ty.noRawPtrRegions] at hnr
    rw [sharp_eq_of_eqUpToRegions_hasNoRegions_sp hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀]
  | .adt s₁, .adt s₂, hnb, hnr, .adt ha => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [llbc_adt_eq_of_eqUpToRegions_hasBorrows_false_sp s₁ hnb hnr s₂ ha]

theorem SymTyMatchesShr.of_eqUpToRegions_noRawPtr {τ₀ τ₁ : Ty} {u : LLBC.Val} {hv : DataVal}
    (heq : EqUpToRegions τ₀ τ₁) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesShr τ₀ u hv) : SymTyMatchesShr τ₁ u hv := by
  induction hm generalizing τ₁ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | @rawPtr bi off τ =>
    cases heq with | rawPtr h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    cases sharp_eq_of_eqUpToRegions_hasNoRegions_sp hnr h₀.symm
    exact .rawPtr bi off _
  | @unsafeCell τ τ_llbc cid γ_sh hsz fnb =>
    cases heq with | unsafeCell h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    refine .unsafeCell (hsz.trans (eqUpToRegions_sizeof_eq_sp h₀)) (fun hnb => ?_)
    have heq_t := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀.symm
    subst heq_t; exact fnb hnb
  | @adt s s_llbc mv shrAux heq_l hmv fnb =>
    cases heq with | @adt _ s' ha =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hn : s.name = s'.name := by cases ha; rfl
    rw [hn]
    refine .adt (heq_l.trans ha) hmv (fun hnb => ?_)
    have hs := llbc_adt_eq_of_eqUpToRegions_hasBorrows_false_sp _ hnb hnr _ ha.symm
    exact (fnb (hs ▸ hnb)).trans hs.symm
  | @ref ρ τ ℓ hv ht =>
    cases heq with | ref _ _ h₀ =>
    exact .ref (eqUpToRegions_eraseTyData_sp h₀ ▸ ht)
  | @refMut ρ τ ℓ u_in hv his houter hnoshr hsz ht fplain =>
    cases heq with | refMut _ _ h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    refine .refMut his houter hnoshr (hsz.trans (eqUpToRegions_sizeof_eq_sp h₀))
      (eqUpToRegions_eraseTyData_sp h₀ ▸ ht) (fun hnb => ?_)
    have heq_t := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀.symm
    subst heq_t; exact fplain hnb
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ h₀ hnr.1) (ih₁ h₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih h₀ hnr.1) (hsz₁.trans (eqUpToRegions_sizeof_eq_sp h₁))
  | right _ hsz₀ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih h₁ hnr.2) (hsz₀.trans (eqUpToRegions_sizeof_eq_sp h₀))

theorem SymTyMatchesOwn.of_eqUpToRegions_noRawPtr {τ₀ τ₁ : Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : EqUpToRegions τ₀ τ₁) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hm : SymTyMatchesOwn τ₀ v hv) : SymTyMatchesOwn τ₁ v hv := by
  induction hm generalizing τ₁ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | @rawPtr bi off τ =>
    cases heq with | rawPtr h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    cases sharp_eq_of_eqUpToRegions_hasNoRegions_sp hnr h₀.symm
    exact .rawPtr bi off _
  | @unsafeCell τ τ_llbc cid vs hsz hlen fnb =>
    cases heq with | unsafeCell h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    refine .unsafeCell (hsz.trans (eqUpToRegions_sizeof_eq_sp h₀))
      (hlen.trans (eqUpToRegions_sizeof_eq_sp h₀)) (fun hnb => ?_)
    have heq_t := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀.symm
    subst heq_t; exact fnb hnb
  | @adt s s_llbc mv ownAux vs heq_l hmv hlen fnb =>
    cases heq with | @adt _ s' ha =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hn : s.name = s'.name := by cases ha; rfl
    rw [hn]
    refine .adt (heq_l.trans ha) hmv hlen (fun hnb => ?_)
    have hs := llbc_adt_eq_of_eqUpToRegions_hasBorrows_false_sp _ hnb hnr _ ha.symm
    exact (fnb (hs ▸ hnb)).trans hs.symm
  | @ref ρ τ ℓ hv ht =>
    cases heq with | ref _ _ h₀ =>
    exact .ref (eqUpToRegions_eraseTyData_sp h₀ ▸ ht)
  | @refMut ρ τ ℓ v_in hv his houter hnoshr hsz ht fplain =>
    cases heq with | refMut _ _ h₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    refine .refMut his houter hnoshr (hsz.trans (eqUpToRegions_sizeof_eq_sp h₀))
      (eqUpToRegions_eraseTyData_sp h₀ ▸ ht) (fun hnb => ?_)
    have heq_t := sharp_eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀.symm
    subst heq_t; exact fplain hnb
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ h₀ hnr.1) (ih₁ h₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih h₀ hnr.1) (hsz₁.trans (eqUpToRegions_sizeof_eq_sp h₁))
  | right _ hsz₀ ih =>
    cases heq with | sum h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih h₁ hnr.2) (hsz₀.trans (eqUpToRegions_sizeof_eq_sp h₀))

theorem SymTyMatchesOwn.to_tyMatchesLLBC_of_flatMut {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    (hflat : τ.flatMut = Bool.true) (hm : SymTyMatchesOwn τ v hv) : TyMatchesLLBC τ v hv := by
  induction hm with
  | bool b => exact .plain rfl (.bool b)
  | int n => exact .plain rfl (.int n)
  | unit => exact .plain rfl .unit
  | rawPtr bi off τ => exact .plain rfl (.rawPtr bi off τ)
  | @unsafeCell τ₀ _ cid vs hsz hlen fnb =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    rw [fnb hflat]; exact .plain (by simp [Ty.hasBorrows, hflat]) (.unsafeCell hlen)
  | @adt s s_llbc mv ownAux vs heq hmv hlen fnb =>
    cases hb : s.hasBorrows
    · have hs := fnb hb; subst hs; exact .plain hb (.adt hmv hlen)
    · exact .adt hb heq hmv hlen
  | @ref ρ τ₀ ℓ hv ht =>
    cases hb : τ₀.hasBorrows
    · exact .shr hb
    · exact .shrProj hb hflat ht
  | @refMut ρ τ₀ ℓ v_in hv _ _ _ _ _ fplain =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    exact .mut hflat (fplain hflat)
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact .pair (ih₀ hflat.1) (ih₁ hflat.2)
  | left _ hsz₁ ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact .left (ih hflat.1) hsz₁
  | right _ hsz₀ ih =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact .right (ih hflat.2) hsz₀

theorem symShrLeaves_eq_nil_of_hasTopRef_false {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : τ.hasTopRef = Bool.false) : symShrLeaves τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at h
    cases v_llbc <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ => simp [Ty.hasTopRef] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | refMut _ _ =>
    cases v_llbc <;> cases hv <;> rfl

private theorem list_forall₂_split_append {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys₀ ys₁ : List β}, List.Forall₂ R xs (ys₀ ++ ys₁) →
      ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧ List.Forall₂ R xs₀ ys₀ ∧ List.Forall₂ R xs₁ ys₁
  | xs, [], ys₁, h => ⟨[], xs, rfl, .nil, h⟩
  | [], _ :: _, _, h => by cases h
  | x :: xs, y :: ys₀, ys₁, .cons hr hrest => by
    obtain ⟨xs₀, xs₁, rfl, h₀, h₁⟩ := list_forall₂_split_append hrest
    exact ⟨x :: xs₀, xs₁, rfl, .cons hr h₀, h₁⟩

theorem symShrLeaves_to_shrTokMatch_of_eqUpToRegions {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shr : ShrList}
    (heq : EqUpToRegions τ₀ τ₁) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (hflat : τ₁.flatMut = Bool.true) (hm : SymTyMatchesOwn τ₀ v_llbc hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ₀ v_llbc hv)) :
    ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
      ShrTokMatch xs (llbcShrLeaves τ₁ v_llbc hv) ∧
      (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr ∧
      ∀ x ∈ xs, τ₁.containsRegion x.1 = Bool.true := by
  induction hm generalizing τ₁ shr with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ | refMut _ _ _ _ _ _ =>
    dsimp only [symShrLeaves] at hsm; cases hsm
    cases heq <;> exact ⟨[], .nil, rfl, fun _ h => by cases h⟩
  | @ref ρ τ ℓ hv ht =>
    cases heq with | @ref _ ρ₁ _ τ₁' h₀ =>
    dsimp only [symShrLeaves] at hsm
    cases hsm with | @cons x _ _ _ hx hnil =>
    cases hnil
    dsimp only at hx
    rcases hx with ⟨rfl, hshr_eq, hsz⟩
    refine ⟨[(ρ₁, x.1, x.2.1, x.2.2)], .cons ⟨rfl, rfl, ?_, hsz.trans (eqUpToRegions_sizeof_eq_sp h₀)⟩ .nil,
      rfl, fun z hz => ?_⟩
    · dsimp only
      split
      · rename_i hbor
        dsimp only [Ty.flatMut] at hflat
        dsimp only [Ty.noRawPtrRegions] at hnr
        exact ⟨hshr_eq.of_eqUpToRegions_noRawPtr h₀ hnr, hflat⟩
      · rename_i hnb
        have hnb₁ : τ₁'.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hnb
        dsimp only [Ty.noRawPtrRegions] at hnr
        exact (hshr_eq.of_eqUpToRegions_noRawPtr h₀ hnr).to_shrPlainValTy hnb₁
    · simp only [List.mem_singleton] at hz; subst hz
      simp [Ty.containsRegion]
  | pair hm₀ hm₁ ih₀ ih₁ =>
    cases heq with | pair h₀ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := list_forall₂_split_append hsm
    obtain ⟨xs₀, hxs₀, hm₀', hreg₀⟩ := ih₀ h₀ hnr.1 hflat.1 hs₀
    obtain ⟨xs₁, hxs₁, hm₁', hreg₁⟩ := ih₁ h₁ hnr.2 hflat.2 hs₁
    refine ⟨xs₀ ++ xs₁, List.Forall₂.append hxs₀ hxs₁, by simp [hm₀', hm₁'], fun x hx => ?_⟩
    simp only [Ty.containsRegion, Bool.or_eq_true]
    exact (List.mem_append.mp hx).elim (fun h => .inl (hreg₀ x h)) (fun h => .inr (hreg₁ x h))
  | left hm₀ _ ih =>
    cases heq with | sum h₀ _ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    obtain ⟨xs, hxs, hm', hreg⟩ := ih h₀ hnr.1 hflat.1 hsm
    exact ⟨xs, hxs, hm', fun x hx => by simp [Ty.containsRegion, hreg x hx]⟩
  | right hm₁ _ ih =>
    cases heq with | sum _ h₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    obtain ⟨xs, hxs, hm', hreg⟩ := ih h₁ hnr.2 hflat.2 hsm
    exact ⟨xs, hxs, hm', fun x hx => by simp [Ty.containsRegion, hreg x hx]⟩

theorem symRawShrTokBag_iff_rawShrTokBag {γt : LLBC.ThreadId} (xs : ShrList) :
    symRawShrTokBag (GF := GF) γt xs ⊣⊢
      rawShrTokBag (GF := GF) γt (xs.map fun y => (y.1, y.2.1.toShrFrac, y.2.2)) := by
  induction xs with
  | nil => exact .rfl
  | cons y ys ih =>
    dsimp only [List.map_cons, symRawShrTokBag, rawShrTokBag, symRawShrTok, rawShrTok]
    exact BI.sep_congr_right ih

theorem rawShrTokBag_perm {γt : LLBC.ThreadId} {xs ys : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hp : xs.Perm ys) :
    rawShrTokBag (GF := GF) γt xs ⊣⊢ rawShrTokBag (GF := GF) γt ys := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih => dsimp only [rawShrTokBag]; exact BI.sep_congr_right ih
  | swap _ _ _ =>
    dsimp only [rawShrTokBag]
    exact (BI.sep_assoc.symm.trans (BI.sep_congr_left BI.sep_comm)).trans BI.sep_assoc
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem concreteProjMut_append_ent_absProjMutOutputs {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {ps₀ ps₁ : List AbsProj} {s₀ s₁ : List (Ty × LLBC.Val)}
    (hlen₀ : (ps₀.filterMap AbsProj.projBorrowsSlotData?).length = s₀.length)
    (h₀ : ∀ hvs, hvs.length = s₀.length →
      concreteProjMut (GF := GF) γt r s₀ hvs ⊢ absProjMutOutputs γt S_sym ps₀ hvs)
    (h₁ : ∀ hvs, hvs.length = s₁.length →
      concreteProjMut (GF := GF) γt r s₁ hvs ⊢ absProjMutOutputs γt S_sym ps₁ hvs) :
    ∀ hvs, hvs.length = (s₀ ++ s₁).length →
      concreteProjMut (GF := GF) γt r (s₀ ++ s₁) hvs ⊢ absProjMutOutputs γt S_sym (ps₀ ++ ps₁) hvs := by
  intro hvs hlen
  have hle : s₀.length ≤ hvs.length := by rw [hlen, List.length_append]; omega
  have ht : (hvs.take s₀.length).length = s₀.length := List.length_take_of_le hle
  have hd : (hvs.drop s₀.length).length = s₁.length := by
    rw [List.length_drop, hlen, List.length_append]; omega
  refine (concreteProjMut_append s₀ s₁ hvs).mp.trans ?_
  refine (BI.sep_mono (h₀ _ ht) (h₁ _ hd)).trans ?_
  have hsplit : hvs = hvs.take s₀.length ++ hvs.drop s₀.length := (List.take_append_drop s₀.length hvs).symm
  have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
    (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs.take s₀.length) (hvs₁ := hvs.drop s₀.length)
    (ht.trans hlen₀.symm)
  rw [← hsplit] at happ
  exact happ.mpr

theorem absProjMutInputs_append_ent_concreteProjMut {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    {ps₀ ps₁ : List AbsProj} {s₀ s₁ : List (Ty × LLBC.Val)}
    (hlen₀ : (ps₀.filterMap AbsProj.projLoansSlotData?).length = s₀.length)
    (h₀ : ∀ hvs, hvs.length = s₀.length →
      absProjMutInputs (GF := GF) γt S_sym ps₀ hvs ⊢ concreteProjMut γt r s₀ hvs)
    (h₁ : ∀ hvs, hvs.length = s₁.length →
      absProjMutInputs (GF := GF) γt S_sym ps₁ hvs ⊢ concreteProjMut γt r s₁ hvs) :
    ∀ hvs, hvs.length = (s₀ ++ s₁).length →
      absProjMutInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) hvs ⊢ concreteProjMut γt r (s₀ ++ s₁) hvs := by
  intro hvs hlen
  have hle : s₀.length ≤ hvs.length := by rw [hlen, List.length_append]; omega
  have ht : (hvs.take s₀.length).length = s₀.length := List.length_take_of_le hle
  have hd : (hvs.drop s₀.length).length = s₁.length := by
    rw [List.length_drop, hlen, List.length_append]; omega
  have hsplit : hvs = hvs.take s₀.length ++ hvs.drop s₀.length := (List.take_append_drop s₀.length hvs).symm
  have happ := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
    (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := hvs.take s₀.length) (hvs₁ := hvs.drop s₀.length)
    (ht.trans hlen₀.symm)
  rw [← hsplit] at happ
  refine happ.mp.trans ((BI.sep_mono (h₀ _ ht) (h₁ _ hd)).trans ?_)
  exact (concreteProjMut_append s₀ s₁ hvs).mpr

theorem absProjMutInputs_of_noProjLoans {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {ps : List AbsProj} (hn : ∀ p ∈ ps, p.isProjLoans = Bool.false) :
    (ps.filterMap AbsProj.projLoansSlotData?) = [] ∧
      (absProjMutInputs (GF := GF) γt S_sym ps [] ⊣⊢ (emp : IProp GF)) := by
  induction ps with
  | nil => exact ⟨rfl, .rfl⟩
  | cons p ps ih =>
    have ⟨hf, hi⟩ := ih (fun q hq => hn q (.tail _ hq))
    cases p with
    | projLoans _ _ _ => have := hn _ (.head _); simp [AbsProj.isProjLoans] at this
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ⟨by simpa [AbsProj.projLoansSlotData?] using hf, hi⟩

theorem concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {r : RegionVar} {ps : List AbsProj} (hn : ∀ p ∈ ps, p.isProjBorrows = Bool.false) :
    (ps.filterMap AbsProj.projBorrowsSlotData?) = [] ∧
      (concreteProjMut (GF := GF) γt r [] [] ⊢ absProjMutOutputs γt S_sym ps []) := by
  induction ps with
  | nil => exact ⟨rfl, BI.Affine.affine⟩
  | cons p ps ih =>
    have ⟨hf, hi⟩ := ih (fun q hq => hn q (.tail _ hq))
    cases p with
    | projBorrows _ _ _ => have := hn _ (.head _); simp [AbsProj.isProjBorrows] at this
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ⟨by simpa [AbsProj.projBorrowsSlotData?] using hf, hi⟩

theorem concreteAbsMutOutputs_ent_absMutBorrowOutputs {γt : LLBC.ThreadId}
    {L' : Loan → LLBC.Loan} :
    ∀ {borrowsOut : List (LLBC.Loan × Ty)}
      {slots : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut slots →
      concreteAbsMutOutputs (GF := GF) γt borrowsOut hvs ⊢
        absMutBorrowOutputs γt L' slots hvs
  | [], [], [], .nil => .rfl
  | [], [], _ :: _, .nil => .rfl
  | (_, _) :: _, _ :: _, [], .cons _ _ => .rfl
  | (ℓ_pl, τ) :: kps, (ℓ, τ') :: sls, hv :: hvs, .cons hf hrest => by
    obtain ⟨h1, h2⟩ := hf
    dsimp only at h1 h2; subst h1 h2
    dsimp only [concreteAbsMutOutputs, absMutBorrowOutputs]
    exact BI.sep_mono .rfl (concreteAbsMutOutputs_ent_absMutBorrowOutputs hrest)

theorem concreteAbsInterpProjG_to_ownAbsEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {A : RegionAbs} {r : RegionVar} {v_back : BackClosure Eff}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut : List (Ty × LLBC.Val)} {projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {q_req f_out : FracMap}
    (hρ_back : ρ_abs.getBack A.absId = some v_back)
    (hq_dom : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hf_dom : ∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hmut_in : ∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
      absMutLoanInputs (GF := GF) γt id loansIn hvs)
    (hmut_len : loansIn.length = A.numLoansMut)
    (hbor_len : A.numBorrowsMut = borrowsOut.length)
    (hproj_mut_in_len : (A.projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hproj_mut_out_len : (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hmut_out : ∀ hvs, hvs.length = A.numBorrowsMut →
      concreteAbsMutOutputs (GF := GF) γt borrowsOut hvs ⊢
        absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs)
    (hproj_mut_in : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hproj_mut_out : ∀ hvs, hvs.length = projMutOut.length →
      concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym A.projs hvs)
    (hshr_in : ∀ ls_in,
      iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
        shrTokBag (GF := GF) γt L' S' q_req ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
        iprop(rawShrTokBag γt shrIn ∗ concreteProjShr γt r projShrIn))
    (hshr_out :
      iprop(rawShrTokBag (GF := GF) γt shrOut ∗ concreteProjShr γt r projShrOut) ⊢
        iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
          shrTokBag γt L' S' f_out ls_out ∗ absProjShrOutputs γt S_sym A.projs))
    (hnn : ∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)
    {calleePureShr : Bool}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → calleePureShr = Bool.true) :
    ConcreteAbsInterpProjG (GF := GF) γt E r loansIn projMutIn projShrIn
        borrowsOut projMutOut projShrOut shrIn shrOut v_back calleePureShr ⊢
      OwnAbsEntry γt E L' S' S_sym ρ_abs q_req f_out A := by
  dsimp only [OwnAbsEntry, InterpAbs, ConcreteAbsInterpProjG]
  iintro Hconc_both
  isplitl []; · iapply (TriplesAddrAgree.of_noNested hnn)
  iexists v_back, [], iprop(emp), iprop(emp)
  isplitl []; · ipureintro; exact ⟨hρ_back, hq_dom⟩
  isplitl []; · (dsimp only [rawShrTokBag]; ipureintro; trivial)
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; exact hf_dom
  isplit
  · icases BI.and_elim_l $$ Hconc_both with Hrel
    iintro %hp %ls_in %hcov_in Hshr _ _ Hpsi
    ihave Hsi := hshr_in ls_in $$ [Hshr Hpsi]
    · isplitl []; · ipureintro; exact hcov_in
      · iframe Hshr Hpsi
    imod Hrel $$ %(hpure hp) Hsi with Hso
    imodintro
    iapply hshr_out $$ Hso
  icases BI.and_elim_r $$ Hconc_both with Hconc
  iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen_l, %hnd_in, %hcov_in⟩ Hwp Hmut Hpmut _ Hshr _ _ Hpsi
  have hlen_in : loanHVs.length = loansIn.length + projMutIn.length := by
    rw [hlen_l, RegionAbs.numInSlots_eq, hmut_len, hproj_mut_in_len]
  ihave Hmut_take : absMutLoanInputs (GF := GF) γt id loansIn (loanHVs.take loansIn.length) $$ [Hmut]
  · rw [hmut_len]; iapply hmut_in; iexact Hmut
  ihave Hpmut_drop : concreteProjMut (GF := GF) γt r projMutIn (loanHVs.drop loansIn.length) $$ [Hpmut]
  · rw [hmut_len]
    iapply (hproj_mut_in (loanHVs.drop A.numLoansMut) (by
      rw [List.length_drop, hlen_l, RegionAbs.numInSlots_eq, hproj_mut_in_len]; omega))
    iexact Hpmut
  ihave Hsi := hshr_in ls_in $$ [Hshr Hpsi]
  · isplitl []; · ipureintro; exact ⟨hnd_in, hcov_in⟩
    · iframe Hshr Hpsi
  ihave Hin : iprop(absMutLoanInputs (GF := GF) γt id loansIn (loanHVs.take loansIn.length) ∗
      concreteProjMut (GF := GF) γt r projMutIn (loanHVs.drop loansIn.length) ∗
      rawShrTokBag (GF := GF) γt shrIn ∗ concreteProjShr (GF := GF) γt r projShrIn) $$ [Hmut_take Hpmut_drop Hsi]
  · iframe Hmut_take Hpmut_drop Hsi
  imod Hconc $$ %loanHVs %Φ_panic %Ψ %hlen_in Hwp Hin with
    ⟨%retHVs, %hlen_ret, HΨ, Hbor_out, Hpmut_out, Hso⟩
  have hlen_out : retHVs.length = A.numOutSlots := by
    rw [hlen_ret, RegionAbs.numOutSlots_eq, hbor_len, hproj_mut_out_len]
  have htake_len : (retHVs.take A.numBorrowsMut).length = A.numBorrowsMut := by
    rw [List.length_take_of_le (by rw [hlen_out, RegionAbs.numOutSlots_eq]; omega)]
  have hdrop_len : (retHVs.drop borrowsOut.length).length = projMutOut.length := by
    rw [List.length_drop, hlen_ret]; omega
  ihave Hbor_out' : absMutBorrowOutputs (GF := GF) γt L' (regionAbsBorrowMutTys A)
      (retHVs.take A.numBorrowsMut) $$ [Hbor_out]
  · iapply (hmut_out (retHVs.take A.numBorrowsMut) htake_len)
    rw [hbor_len]; iexact Hbor_out
  ihave Hpmut_abs : absProjMutOutputs (GF := GF) γt S_sym A.projs (retHVs.drop A.numBorrowsMut) $$ [Hpmut_out]
  · rw [hbor_len]
    iapply (hproj_mut_out (retHVs.drop borrowsOut.length) hdrop_len)
    iexact Hpmut_out
  ihave Hso' := hshr_out $$ Hso
  icases Hso' with ⟨%ls_out, %hcov_out, Hshr_out, Hpso⟩
  imodintro
  iexists retHVs, ls_out
  isplitl []
  · ipureintro; exact ⟨hlen_out, hcov_out⟩
  · iframe HΨ Hbor_out' Hpmut_abs Hshr_out Hpso

theorem concreteAbsInterpProjG_list_to_ownAbsList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {fracsReq' fracsOut' : AbsId → FracMap}
    {loansInFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutInFn : RegionVar → List (Ty × LLBC.Val)}
    {projShrInFn : RegionVar → List (Ty × LLBC.Val)}
    {borrowsOutFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutOutFn : RegionVar → List (Ty × LLBC.Val)}
    {projShrOutFn : RegionVar → List (Ty × LLBC.Val)}
    {shrInFn shrOutFn : RegionVar → List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {absMk : RegionVar → RegionAbs} {calleePureShr : Bool}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → calleePureShr = Bool.true) :
    ∀ {absIds : List AbsId} {regions : List RegionVar} {backHVs : List (BackClosure Eff)},
      absIds.length = regions.length → backHVs.length = regions.length →
      (∀ q ∈ absIds.zip (regions.zip backHVs),
        let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
        let r : RegionVar := q.2.1
        ρ_abs.getBack q.1 = some q.2.2 ∧
        (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
        (∀ ℓ, (fracsOut' q.1 ℓ).isSome = A.containsBorrowShrRes ℓ) ∧
        (∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
          absMutLoanInputs (GF := GF) γt id (loansInFn r) hvs) ∧
        (loansInFn r).length = A.numLoansMut ∧
        A.numBorrowsMut = (borrowsOutFn r).length ∧
        (A.projs.filterMap AbsProj.projLoansSlotData?).length = (projMutInFn r).length ∧
        (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = (projMutOutFn r).length ∧
        (∀ hvs, hvs.length = A.numBorrowsMut →
          concreteAbsMutOutputs (GF := GF) γt (borrowsOutFn r) hvs ⊢
            absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs) ∧
        (∀ hvs, hvs.length = (projMutInFn r).length →
          absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r (projMutInFn r) hvs) ∧
        (∀ hvs, hvs.length = (projMutOutFn r).length →
          concreteProjMut (GF := GF) γt r (projMutOutFn r) hvs ⊢ absProjMutOutputs γt S_sym A.projs hvs) ∧
        (∀ ls_in,
          iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
            shrTokBag (GF := GF) γt L' S' (fracsReq' q.1) ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
            iprop(rawShrTokBag γt (shrInFn r) ∗ concreteProjShr γt r (projShrInFn r))) ∧
        (iprop(rawShrTokBag (GF := GF) γt (shrOutFn r) ∗ concreteProjShr γt r (projShrOutFn r)) ⊢
          iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L' S' (fracsOut' q.1) ls_out ∗ absProjShrOutputs γt S_sym A.projs)) ∧
        (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)) →
      ([∗list] p ∈ regions.zip backHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1 (loansInFn p.1) (projMutInFn p.1) (projShrInFn p.1)
          (borrowsOutFn p.1) (projMutOutFn p.1) (projShrOutFn p.1)
          (shrInFn p.1) (shrOutFn p.1) p.2 calleePureShr) ⊢
        OwnAbsList γt E L' S' S_sym ρ_abs fracsReq' fracsOut'
          ((absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 })
  | [], [], [], _, _, _ => by simp [OwnAbsList]
  | a :: ids, r :: rs, b :: bs, hlen_a, hlen_b, hq => by
    have h1 := hq (a, r, b) (.head _)
    dsimp only at h1
    rcases h1 with ⟨hρ, hqd, hfd, hmi, hml, hbl, hpil, hpol, hmkp, hpmi, hpmo, hsi, hso, hnn⟩
    have ih := concreteAbsInterpProjG_list_to_ownAbsList (E := E) hpure
      (Nat.succ.inj hlen_a) (Nat.succ.inj hlen_b) (fun q hqm => hq q (.tail _ hqm))
    iintro H
    irevert H; dsimp only [List.zip_cons_cons]; iintro H
    icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Hrest⟩
    dsimp only [List.zip_cons_cons, OwnAbsList]
    rw [List.map_cons]
    iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ A =>
      OwnAbsEntry γt E L' S' S_sym ρ_abs (fracsReq' A.absId) (fracsOut' A.absId) A)).mpr
    isplitl [H1]
    · iapply (concreteAbsInterpProjG_to_ownAbsEntry hρ hqd hfd hmi hml hbl hpil hpol hmkp hpmi hpmo
        hsi hso hnn hpure) $$ H1
    · dsimp only [OwnAbsList] at ih; iapply ih $$ Hrest

end CallSymbolicProjHelpers

end LeanDev.LLBCSharp.IrisWP

