import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound

/-!
# Stage 1a Symbolic Projectors, Call-Boundary Contract, & `expandSymSum` (`StmtSoundProj`)

Companion helper module for `StmtSound.lean`:
1. Generalized `TyMatchesLLBC`, `llbcShrLeaves`, `shrTokAt`, `ShrTokMatch`, `llbcProjSlotsAt`,
   `adtShrSlotsAt`, and backward-compatible `Send`/`Sync` lemmas.
2. `ConcreteAbsInterpG` (preserved verbatim for borrow-only signatures), `ConcreteAbsInterpProjG`
   (Stage 1a symbolic projectors + `paramKeyPreserving`), `FunDecl.hasProjSig`, and the exact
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

theorem TyMatchesLLBC.inv_mut_any {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC (.refMut ρ τ) v_llbc hv) :
    ∃ ℓ_pl v_in, v_llbc = .borrowMut ℓ_pl v_in ∧ τ.flatMut = Bool.true ∧ SymTyMatchesOwn τ v_in hv := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | «mut» hnb hp =>
    exact ⟨_, _, rfl, Ty.flatMut_of_hasBorrows_false hnb, SymTyMatchesOwn.of_ownPlainValTy hp⟩
  | mutProj _ hflat hown => exact ⟨_, _, rfl, hflat, hown⟩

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

theorem absMutLoanInputs_send {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt γt' : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, p.2.isSend = Bool.true) →
      absMutLoanInputs (GF := GF) γt L slots hvs ⊢ absMutLoanInputs γt' L slots hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, hsend => by
    dsimp only [absMutLoanInputs]
    iintro ⟨⟨%v_in, Hmut, %hp⟩, Hrest⟩
    isplitl [Hmut]
    · iexists v_in
      isplitl [Hmut]
      · iapply OwnPlainValTy.mutLoanTok_send (hsend (ℓ, τ) (.head _)) hp $$ Hmut
      · ipureintro; exact hp
    · iapply absMutLoanInputs_send (fun p hp' => hsend p (.tail _ hp')) $$ Hrest
  | _ :: _, [], _ | [], _ :: _, _ => .rfl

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

/-- Concrete mutable-borrow outputs at `EndAbstraction`, upgrading any `keyPres` slot carrying
    `some (v_in_llbc, shr_in)` to return `symRawShrTokBag γt shr_new` and `KeyPresMatch`. -/
def concreteAbsMutOutputsKP (γt : LLBC.ThreadId) :
    List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × ShrList)) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ_pl, τ, none) :: rest, hv :: hvs =>
      iprop((∃ (v_out_llbc : LLBC.Val),
        (ℓ_pl ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
        concreteAbsMutOutputsKP γt rest hvs)
  | (ℓ_pl, τ, some (v_in_llbc, shr_in)) :: rest, hv :: hvs =>
      iprop((∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
        (ℓ_pl ↦mut[γt] v_out_llbc) ∗
        symRawShrTokBag γt shr_new ∗
        ⌜SymTyMatchesOwn τ v_out_llbc hv ∧
          SymShrTokMatch shr_new (symShrLeaves τ v_out_llbc hv) ∧
          KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
            τ v_in_llbc shr_in v_out_llbc shr_new⌝) ∗
        concreteAbsMutOutputsKP γt rest hvs)
  | _, _ => iprop(False)

/-- Stage 1a concrete interpretation of a callee region abstraction matching `OwnState.InterpAbs`
    1-to-1 for symbolic projectors (`ProjResShr`, `ProjResMut`) and `paramKeyPreserving`
    (`KeyPresMatch`). Equivalent to `ConcreteAbsInterpG` whenever projector lists are empty and
    every `borrowsOutKP` entry is `none`. -/
def ConcreteAbsInterpProjG (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (projMutIn : List (LLBCSharp.Ty × LLBC.Val))
    (projShrIn : List (LLBCSharp.Ty × LLBC.Val))
    (borrowsOutKP : List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × ShrList)))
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
          ⌜retHVs.length = borrowsOutKP.length + projMutOut.length⌝ ∗
          Ψ retHVs ∗
          concreteAbsMutOutputsKP γt borrowsOutKP (retHVs.take borrowsOutKP.length) ∗
          concreteProjMut γt r projMutOut (retHVs.drop borrowsOutKP.length) ∗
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
    signatures (`paramKeyPreserving = []` and no `hasProjTy` in `params` or `retTy`). -/
def _root_.LeanDev.LLBCSharp.FunDecl.hasProjSig (fd : FunDecl) : Bool :=
  !fd.paramKeyPreserving.isEmpty ||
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

/-- Extract mutable-borrow output slots at region `r` for parameter `(idx, τ, v_llbc)` together
    with optional `keyPres` metadata `(v_in_llbc, [])`. -/
def llbcBorrowsOutKPAt (r : RegionVar) (paramKP : List (Nat × List RegionVar)) (idx : Nat) :
    LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × ShrList))
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
      llbcBorrowsOutKPAt r paramKP idx τ₀ v₀ ++ llbcBorrowsOutKPAt r paramKP idx τ₁ v₁
  | .refMut ρ' τ, .borrowMut ℓ_pl v_in_llbc =>
      if ρ' == r then
        let kpOpt :=
          if !(keyPresRegionsFor paramKP idx).isEmpty && τ.hasBorrows then
            some (v_in_llbc, [])
          else none
        [(ℓ_pl, τ, kpOpt)]
      else []
  | _, _ => []

/-- List variant of `llbcBorrowsOutKPAt` across indexed parameter `(τ, v_llbc)` pairs. -/
def llbcBorrowsOutKPListAt (r : RegionVar) (paramKP : List (Nat × List RegionVar)) :
    Nat → List (Var × LLBCSharp.Ty) → List LLBC.Val →
      List (LLBC.Loan × LLBCSharp.Ty × Option (LLBC.Val × ShrList))
  | idx, (_, τ) :: ps, v :: vs =>
      llbcBorrowsOutKPAt r paramKP idx τ v ++ llbcBorrowsOutKPListAt r paramKP (idx + 1) ps vs
  | _, _, _ => []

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

theorem llbcBorrowsOutKPAt_eq_none_of_paramKP_nil :
    ∀ {r : RegionVar} {idx : Nat} {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val},
      llbcBorrowsOutKPAt r [] idx τ v_llbc =
        (llbcLoansAt r τ v_llbc).map (fun p => (p.1, p.2, none))
  | r, idx, .pair τ₀ τ₁, .pair v₀ v₁ => by
    simp [llbcBorrowsOutKPAt, llbcLoansAt, List.map_append,
      llbcBorrowsOutKPAt_eq_none_of_paramKP_nil (r := r) (idx := idx) (τ := τ₀) (v_llbc := v₀),
      llbcBorrowsOutKPAt_eq_none_of_paramKP_nil (r := r) (idx := idx) (τ := τ₁) (v_llbc := v₁)]
  | r, idx, .refMut ρ' τ, .borrowMut ℓ_pl v_in_llbc => by
    by_cases hr : ρ' == r <;> simp [llbcBorrowsOutKPAt, llbcLoansAt, hr, keyPresRegionsFor]
  | _, _, .bool, _ | _, _, .int, _ | _, _, .unit, _ | _, _, .rawPtr _, _
  | _, _, .ref _ _, _ | _, _, .unsafeCell _, _ | _, _, .adt _, _ | _, _, .sum _ _, _ => by
    cases ‹LLBC.Val› <;> rfl
  | _, _, .pair _ _, .lit _ | _, _, .pair _ _, .rawPtr _ _ | _, _, .pair _ _, .bot _
  | _, _, .pair _ _, .left _ _ | _, _, .pair _ _, .right _ _
  | _, _, .pair _ _, .loanMut _ _ | _, _, .pair _ _, .borrowMut _ _
  | _, _, .pair _ _, .loanShr _ _ | _, _, .pair _ _, .borrowShr _
  | _, _, .pair _ _, .borrowRes _ | _, _, .pair _ _, .loc _ _ | _, _, .pair _ _, .ptr _
  | _, _, .pair _ _, .unsafeCell _ _ _ | _, _, .pair _ _, .unsafeCellShr _ _ _
  | _, _, .pair _ _, .adt _ _ _ _ | _, _, .pair _ _, .adtShr _ _ _ => rfl
  | _, _, .refMut _ _, .lit _ | _, _, .refMut _ _, .rawPtr _ _ | _, _, .refMut _ _, .bot _
  | _, _, .refMut _ _, .pair _ _ | _, _, .refMut _ _, .left _ _ | _, _, .refMut _ _, .right _ _
  | _, _, .refMut _ _, .loanMut _ _ | _, _, .refMut _ _, .loanShr _ _
  | _, _, .refMut _ _, .borrowShr _ | _, _, .refMut _ _, .borrowRes _
  | _, _, .refMut _ _, .loc _ _ | _, _, .refMut _ _, .ptr _
  | _, _, .refMut _ _, .unsafeCell _ _ _ | _, _, .refMut _ _, .unsafeCellShr _ _ _
  | _, _, .refMut _ _, .adt _ _ _ _ | _, _, .refMut _ _, .adtShr _ _ _ => rfl

theorem llbcBorrowsOutKPListAt_eq_map_none (r : RegionVar) :
    ∀ {idx : Nat} {ps : List (Var × LLBCSharp.Ty)} {vs : List LLBC.Val},
      ps.length = vs.length →
      llbcBorrowsOutKPListAt r [] idx ps vs =
        ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map (fun p => (p.1, p.2, none))
  | _, [], [], _ => rfl
  | idx, (_, τ) :: ps, v :: vs, hlen => by
    simp only [llbcBorrowsOutKPListAt, List.zip_cons_cons, List.flatMap_cons, List.map_append]
    rw [llbcBorrowsOutKPAt_eq_none_of_paramKP_nil,
      llbcBorrowsOutKPListAt_eq_map_none r (Nat.succ.inj hlen)]
  | _, _ :: _, [], hlen | _, [], _ :: _, hlen => by simp at hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem concreteAbsMutOutputsKP_eq_map_none {γt : LLBC.ThreadId} :
    ∀ {slots : List (LLBC.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      concreteAbsMutOutputsKP (GF := GF) γt (slots.map fun p => (p.1, p.2, none)) hvs =
        absMutBorrowOutputs γt id slots hvs
  | [], [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    rw [List.map_cons]
    dsimp only [concreteAbsMutOutputsKP, absMutBorrowOutputs, id_eq]
    rw [concreteAbsMutOutputsKP_eq_map_none (γt := γt) (slots := rest) (hvs := hvs)]
  | [], _ :: _ | _ :: _, [] => rfl

theorem concreteAbsInterpG_iff_projG (γt : LLBC.ThreadId) (E : CoPset) (r : RegionVar)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : BackClosure Eff)
    (pureShr : Bool := Bool.true) :
    ConcreteAbsInterpG (GF := GF) γt E loansIn borrowsOut shrIn shrOut v_back pureShr ⊣⊢
      ConcreteAbsInterpProjG γt E r loansIn [] [] (borrowsOut.map fun p => (p.1, p.2, none))
        [] [] shrIn shrOut v_back pureShr := by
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
      have hret_len' : retHVs.length =
          (borrowsOut.map fun p => (p.1, p.2, (none : Option (LLBC.Val × ShrList)))).length := by
        simpa using hret_len
      isplitl []
      · ipureintro; simpa using hret_len
      iframe HΨ Hso
      isplitl [Hbor]
      · rw [List.take_of_length_le (by omega), concreteAbsMutOutputsKP_eq_map_none]
        iexact Hbor
      · have hdrop : retHVs.drop (borrowsOut.map fun p => (p.1, p.2, (none : Option (LLBC.Val × ShrList)))).length = [] :=
          List.drop_eq_nil_of_le (by omega)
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
      rw [List.take_of_length_le (by omega), concreteAbsMutOutputsKP_eq_map_none]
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
private theorem state_abs_map_id_projs_update {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {w : LLBCSharp.Val} (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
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
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    {σ : SymId} (hlook : Ω.lookup h = some (.symB σ τ₀)) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    (∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ) ∧
    (∀ A ∈ Ω.abs, ∀ ℓ τ, AbsProj.keyPres ℓ σ τ ∉ A.projs) := by
  have hno_any := state_not_containsAnySym_after_replace hall hu hlook hupd huniq
    (by simp [LLBCSharp.Val.containsSym]) hw_sym
  have hno_kp : ∀ A ∈ Ω.abs, ∀ ℓ τ, AbsProj.keyPres ℓ σ τ ∉ A.projs := fun A hA ℓ τ hkp =>
    hproj.noKeyPresInValSyms A hA ℓ σ τ hkp
      ⟨τ₀, stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])⟩
  exact ⟨hno_any, hno_kp⟩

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
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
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
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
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

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
private theorem wrapBackExpandSumLeft_congr_inSlotData
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A₁ back =
      wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A₂ back := by
  funext remVals
  have hin_exp : (A₁.expandSymSumLeft σ σ₀ τ₀).inSlotData =
      (A₂.expandSymSumLeft σ σ₀ τ₀).inSlotData := by
    have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) =
        A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
      dsimp only [RegionAbs.inSlotData] at hin
      rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
      exact List.append_cancel_right hin
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymSumLeft, RegionAbs.loansMutData,
      RegionAbs.projLoansData, hpr]
    dsimp only [RegionAbs.loansMutData] at hmap
    exact congrArg (· ++ _) hmap
  dsimp only [wrapBackExpandSumLeft]
  rw [hin, hpr, hin_exp]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
private theorem wrapBackExpandSumRight_congr_inSlotData
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A₁ back =
      wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A₂ back := by
  funext remVals
  have hin_exp : (A₁.expandSymSumRight σ σ₁ τ₁).inSlotData =
      (A₂.expandSymSumRight σ σ₁ τ₁).inSlotData := by
    have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) =
        A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
      dsimp only [RegionAbs.inSlotData] at hin
      rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
      exact List.append_cancel_right hin
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymSumRight, RegionAbs.loansMutData,
      RegionAbs.projLoansData, hpr]
    dsimp only [RegionAbs.loansMutData] at hmap
    exact congrArg (· ++ _) hmap
  dsimp only [wrapBackExpandSumRight]
  rw [hin, hpr, hin_exp]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def expandSumProjStep (isLeft : Bool) (σ σ_new : SymId) : AbsProj → List AbsProj
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    let sub := if isLeft then τ₀' else τ₁'
    if σ' == σ then
      if Ty.containsAnyRegion R sub then [.projLoans σ_new sub R] else []
    else [.projLoans σ' (.sum τ₀' τ₁') R]
  | p => [p]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSumProjStep_true {σ σ₀ : SymId} {τ₀ : Ty} :
    expandSumProjStep Bool.true σ σ₀ = AbsProj.expandSymSumLeft σ σ₀ τ₀ := by
  funext p; cases p with
  | projLoans σ' τ' R => cases τ' <;> rfl
  | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSumProjStep_false {σ σ₁ : SymId} {τ₁ : Ty} :
    expandSumProjStep Bool.false σ σ₁ = AbsProj.expandSymSumRight σ σ₁ τ₁ := by
  funext p; cases p with
  | projLoans σ' τ' R => cases τ' <;> rfl
  | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl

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
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
  obtain ⟨hno_any_σ, hno_kp_σ⟩ := not_stateSymBType_of_replace_symB hall hu hproj hlook hupd huniq hw_σ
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
        clear hin_nd₁ hA_nd hno_new hall₁ hno_any_σ hno_kp_σ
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
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
        | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
  have get_kp : ∀ {A : RegionAbs} {ℓ s t},
      AbsProj.keyPres ℓ s t ∈ A.projs.flatMap (expandSumProjStep isLeft σ σ_new) →
      AbsProj.keyPres ℓ s t ∈ A.projs := fun {A} {ℓ} {s} {t} hm => by
    simp only [List.mem_flatMap] at hm
    obtain ⟨p, hp, hpm⟩ := hm
    cases p with
    | keyPres _ _ _ => simp only [expandSumProjStep, List.mem_singleton] at hpm; exact hpm ▸ hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [expandSumProjStep] at hpm
    | projLoans σ' τ' R =>
      by_cases hs : σ' = σ
      · subst hs; cases τ' with
        | sum τ₀' τ₁' =>
          simp only [expandSumProjStep] at hpm
          cases hcR : Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') <;> simp [hcR] at hpm
        | _ => simp [expandSumProjStep] at hpm
      · cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hs] at hpm
  have hno_kp' : ∀ A' ∈ Ω'.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ A'.projs →
      s ∉ stateValSymBs Ω' ∧ (¬ ∃ t', stateContainsAnySymWithTy Ω' s t') := by
    intro A' hA' ℓ s t hkp
    simp only [Ω', List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have hkp₀ : AbsProj.keyPres ℓ s t ∈ A₀.projs := hpeq ▸ get_kp hkp
    have hs_ne : s ≠ σ_new := fun he => hfresh (.inr ⟨A₀, hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    constructor
    · intro hm
      have hm₁ : s ∈ stateValSymBs Ω₁ := by
        simpa [Ω', stateValSymBs, List.flatMap_map, Function.comp_def] using hm
      rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
      · exact hproj.noKeyPresInValSymBs A₀ hA₀ ℓ s t hkp₀ h₀
      · have hm_sub : s ∈ valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) := by
          cases isLeft <;> simpa [w, sub_ty, valAllSymBs] using hw
        cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valAllSymBs] at hm_sub
        exact hs_ne hm_sub
    · rintro ⟨t', hc⟩
      have hc₁ : stateContainsAnySymWithTy Ω₁ s t' := by
        rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
        · exact .inl ⟨id, v, hg, hcv⟩
        · simp only [Ω', List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          exact .inr ⟨B, hB, v, hv, hcv⟩
      rcases stateContainsAnySymWithTy_of_update hall hupd hc₁ with h₀ | hw
      · exact hproj.noKeyPresInValSyms A₀ hA₀ ℓ s t hkp₀ ⟨t', h₀⟩
      · have hw_sub : valContainsAnySymWithTy (LLBCSharp.Val.mkSym σ_new sub_ty) s t' = Bool.true := by
          cases isLeft <;> simpa [w, sub_ty, valContainsAnySymWithTy] using hw
        cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valContainsAnySymWithTy] at hw_sub <;>
          exact hs_ne hw_sub.1.symm
  have hst_char : ∀ s t, StateSymBType Ω' s t →
      (s = σ_new ∧ t = sub_ty ∧ sub_ty.hasBorrows = Bool.true) ∨
      (s ≠ σ ∧ s ≠ σ_new ∧ StateSymBType Ω s t) := by
    intro s t hst
    rcases hst with hsb | ⟨B', hB', ℓ, hkp⟩
    · have hsb₁ : stateContainsSymBWithTy Ω₁ s t := by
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
        exact .inr ⟨hs_ne_σ, hs_ne, .inl h₀⟩
      · have hw_sub : valContainsSymBWithTy (LLBCSharp.Val.mkSym σ_new sub_ty) s t = Bool.true := by
          cases isLeft <;> simpa [w, sub_ty, valContainsSymBWithTy] using hw
        cases hb : sub_ty.hasBorrows with
        | false => simp [LLBCSharp.Val.mkSym, hb, valContainsSymBWithTy] at hw_sub
        | true =>
          simp [LLBCSharp.Val.mkSym, hb, valContainsSymBWithTy] at hw_sub
          exact .inl ⟨hw_sub.1.symm, hw_sub.2.symm, rfl⟩
    · have hprojs₁ := state_abs_map_projs_update hupd
      simp only [Ω', List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
      have hkp₀ : AbsProj.keyPres ℓ s t ∈ B₀.projs := hpeq ▸ get_kp hkp
      have hs_ne_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ t (he ▸ hkp₀)
      have hs_ne : s ≠ σ_new := fun he => hfresh (.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
      exact .inr ⟨hs_ne_σ, hs_ne, .inr ⟨B₀, hB₀, ℓ, hkp₀⟩⟩
  refine ⟨hin_nd', hout_nd', fun A' hA' ℓ s t hkp => (hno_kp' A' hA' ℓ s t hkp).1,
    fun A' hA' ℓ s t hkp => (hno_kp' A' hA' ℓ s t hkp).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    simp only [List.mem_map] at hA₁' hA₂'
    obtain ⟨A₁, hA₁, rfl⟩ := hA₁'; obtain ⟨A₂, hA₂, rfl⟩ := hA₂'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₁)
    obtain ⟨B₂, hB₂, hpeq₂⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₂)
    exact hproj.keyPresUnique B₁ hB₁ ℓ₁ s t₁ (hpeq₁ ▸ get_kp hkp₁) B₂ hB₂ ℓ₂ t₂ (hpeq₂ ▸ get_kp hkp₂)
  · intro A₁' hA₁' ℓ₁ s t₁ hkp₁ A₂' hA₂' ℓ₂ t₂ hkp₂
    simp only [List.mem_map] at hA₁' hA₂'
    obtain ⟨A₁, hA₁, rfl⟩ := hA₁'; obtain ⟨A₂, hA₂, rfl⟩ := hA₂'
    have hprojs₁ := state_abs_map_id_projs_update hupd
    obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₁)
    obtain ⟨B₂, hB₂, hpeq₂⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA₂)
    have hp₁ := Prod.mk.inj hpeq₁; have hp₂ := Prod.mk.inj hpeq₂
    change A₁.absId = A₂.absId; rw [← hp₁.1, ← hp₂.1]
    exact hproj.keyPresUniqueAbs B₁ hB₁ ℓ₁ s t₁ (hp₁.2 ▸ get_kp hkp₁) B₂ hB₂ ℓ₂ t₂ (hp₂.2 ▸ get_kp hkp₂)
  · intro A' hA' ℓ s t hkp ℓ' t' hkp'
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B, hB, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    exact hproj.keyPresUniqueLoan B hB ℓ s t (hpeq ▸ get_kp hkp) ℓ' t' (hpeq ▸ get_kp hkp')
  · intro A' hA' ℓ s t hkp
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hprojs₁ := state_abs_map_projs_update hupd
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    have hkp₀ : AbsProj.keyPres ℓ s t ∈ B₀.projs := hpeq ▸ get_kp hkp
    have hs_σ : s ≠ σ := fun he => hno_kp_σ B₀ hB₀ ℓ t (he ▸ hkp₀)
    have hs_new : s ≠ σ_new := fun he => hfresh (.inr ⟨B₀, hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym, he]⟩⟩)
    have hpb_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum := by
      have hsub : ∀ ps : List AbsProj,
          ((ps.flatMap (expandSumProjStep isLeft σ σ_new)).countP fun p => p.isProjBorrows && (p.symId == s)) =
          ps.countP fun p => p.isProjBorrows && (p.symId == s) := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
          simp only [Nat.add_right_cancel_iff]
          cases p with
          | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simp [expandSumProjStep, AbsProj.isProjBorrows]
          | projLoans σ' τ' R =>
            by_cases hs' : σ' = σ
            · subst σ'; cases τ' <;> simp [expandSumProjStep, AbsProj.isProjBorrows]
            · cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hs', AbsProj.isProjBorrows]
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp only [Ω', List.map_map, Function.comp_def]; exact List.map_congr_left fun B _ => hsub B.projs
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjBorrows && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    have hpl_eq : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
        (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum := by
      have hsub : ∀ ps : List AbsProj,
          ((ps.flatMap (expandSumProjStep isLeft σ σ_new)).countP fun p => p.isProjLoans && (p.symId == s)) =
          ps.countP fun p => p.isProjLoans && (p.symId == s) := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, List.countP_append, List.countP_cons, ih, Nat.add_comm (ps.countP _)]
          simp only [Nat.add_right_cancel_iff]
          cases p with
          | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simp [expandSumProjStep, AbsProj.isProjLoans]
          | projLoans σ' τ' R =>
            by_cases hs' : σ' = σ
            · subst σ'; cases τ' with
              | sum τ₀' τ₁' =>
                dsimp only [expandSumProjStep]
                simp only [beq_self_eq_true, ↓reduceIte]
                have h0 : (if Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') = true then
                    [AbsProj.projLoans σ_new (if isLeft then τ₀' else τ₁') R] else []).countP
                      (fun p => p.isProjLoans && (p.symId == s)) = 0 := by
                  cases Ty.containsAnyRegion R (if isLeft then τ₀' else τ₁') <;>
                    simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_new.symm]
                rw [h0]; simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
              | _ => simp [expandSumProjStep, AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs_σ.symm]
            · cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hs', AbsProj.isProjLoans, AbsProj.symId]
      have h1 : (Ω'.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω₁.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp only [Ω', List.map_map, Function.comp_def]; exact List.map_congr_left fun B _ => hsub B.projs
      have h2 : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
          (Ω.abs.map RegionAbs.projs).map fun ps => ps.countP fun p => p.isProjLoans && (p.symId == s) := by
        simp [List.map_map, Function.comp_def]
      rw [h1, hprojs₁, ← h2]
    rw [hpb_eq, hpl_eq]; exact hproj.keyPresHasMoreProjLoans B₀ hB₀ ℓ s t hkp₀
  · intro A' hA' s t R hpb hm
    simp only [List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [List.mem_flatMap] at hpb
    obtain ⟨p, hp, hpb_mem⟩ := hpb
    have hp_eq : p = .projBorrows s t R := by
      cases p with
      | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
                (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
                (.sum τ₀' τ₁') R hp₀
              cases heq_sum with | sum h0 h1 =>
              cases isLeft <;> simpa [sub_ty] using (by first | exact h0 | exact h1)
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne_σ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_new A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
                (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
                (.sum τ₀' τ₁') R hp₀
              cases isLeft <;> simpa [sub_ty] using (by first | exact hm_sum.1 | exact hm_sum.2)
          | _ => simp [expandSumProjStep] at hpl_mem; exact absurd (hs_eq.symm.trans hpl_mem.1) hne_σ
        · have hp_eq : s = σ' ∧ t' = τ' ∧ R = R' := by
            cases τ' <;> simp [expandSumProjStep, beq_false_of_ne hσ] at hpl_mem <;> exact hpl_mem
          rw [hs_eq] at hp_eq
          exact absurd hp_eq.1.symm (hno_new A hA (.projLoans σ' τ' R') hp rfl)
    · cases p with
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      have hnr := hproj.noRefInRef σ (.sum τ₀ τ₁) (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
      simp only [tyNoRefInRef, Bool.and_eq_true] at hnr
      cases isLeft <;> simpa [sub_ty] using (by first | exact hnr.1 | exact hnr.2)
    · exact hproj.noRefInRef s t hst₀
  · intro s
    have hprojs₁ := state_abs_map_projs_update hupd
    have hsums : ∀ A ∈ Ω₁.abs, ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → ∃ τ₀' τ₁', τ' = .sum τ₀' τ₁' := by
      intro A hA τ' R hp
      obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
      have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.sum τ₀ τ₁)
        (.inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])))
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
private theorem val_contains_or_of_lookup_update {v u w v' : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hlk : v.lookup vh = some u) (hup : v.update vh w = some v') :
    (∀ ℓ, u.containsBorrowShrRes ℓ = Bool.false →
      v'.containsBorrowShrRes ℓ = (v.containsBorrowShrRes ℓ || w.containsBorrowShrRes ℓ)) ∧
    (∀ ℓ, u.containsLoanShr ℓ = Bool.false →
      v'.containsLoanShr ℓ = (v.containsLoanShr ℓ || w.containsLoanShr ℓ)) ∧
    (∀ ℓ, u.containsLoanMut ℓ = Bool.false →
      v'.containsLoanMut ℓ = (v.containsLoanMut ℓ || w.containsLoanMut ℓ)) ∧
    (∀ ℓ, u.containsLoan ℓ = Bool.false →
      v'.containsLoan ℓ = (v.containsLoan ℓ || w.containsLoan ℓ)) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; rw [LLBCSharp.Val.update_prepend] at hup
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk hup <;> try contradiction
      · cases ha : a.update vh' w with
        | none => simp [ha] at hup
        | some a' =>
          simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := iha hlk ha
          exact ⟨fun ℓ h => by simp [LLBCSharp.Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc, Bool.or_comm]⟩
      · cases hb : b.update vh' w with
        | none => simp [hb] at hup
        | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := ihb hlk hb
          exact ⟨fun ℓ h => by simp [LLBCSharp.Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [LLBCSharp.Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩
  | left a τ iha | right a τ iha | borrowMut _ a iha | loanShr _ a iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; rw [LLBCSharp.Val.update_prepend] at hup
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk hup <;> try contradiction
      cases ha : a.update vh' w with
      | none => simp [ha] at hup
      | some a' =>
        simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
        have ih := iha hlk ha
        exact ⟨fun ℓ h => by simp [LLBCSharp.Val.containsBorrowShrRes, ih.1 ℓ h],
          fun ℓ h => by simp [LLBCSharp.Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
          fun ℓ h => by simp [LLBCSharp.Val.containsLoanMut, ih.2.2.1 ℓ h],
          fun ℓ h => by simp [LLBCSharp.Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
private theorem ReorgWF.preserves_expandSymSum_branch {isLeft : Bool}
    {Ω Ω₁ : LLBCSharp.State} {ρ ρ_out : SemEnv Eff}
    {h : LLBCSharp.Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
      else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ_new : ∃ hv, ρ_out.getVar (.sym σ_new) = some hv ∧
      DataValHasTy hv (eraseTyData (if isLeft then τ₀ else τ₁))) :
    ReorgWF (if isLeft then Ω₁.expandSymSumLeftProjs σ σ_new τ₀
      else Ω₁.expandSymSumRightProjs σ σ_new τ₁) ρ_out := by
  let sub_ty := if isLeft then τ₀ else τ₁
  let w : LLBCSharp.Val := if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
    else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀
  let Ω' := if isLeft then Ω₁.expandSymSumLeftProjs σ σ_new τ₀
    else Ω₁.expandSymSumRightProjs σ σ_new τ₁
  have hΩ := hwf.wf
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold LLBCSharp.State.AllUniqueAbs; rw [LLBCSharp.State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [LLBCSharp.State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases LLBCSharp.State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · have hs_w : w.treeSum (fLoanShr ℓ') = 0 := by
          have hs0 : (LLBCSharp.Val.mkSym σ_new sub_ty).treeSum (fLoanShr ℓ') = 0 := by
            simp [Val.mkSym_treeSum_fLoanShr]
          cases isLeft <;> simp [w, LLBCSharp.Val.treeSum] <;> exact hs0
        rw [hs_w] at hpos; cases hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [LLBCSharp.State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases LLBCSharp.State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · have hm_w : w.treeSum (fLoanMut ℓ') = 0 := by
          have hm0 : (LLBCSharp.Val.mkSym σ_new sub_ty).treeSum (fLoanMut ℓ') = 0 := by
            simp [Val.mkSym_treeSum_fLoanMut]
          cases isLeft <;> simp [w, LLBCSharp.Val.treeSum] <;> exact hm0
        rw [hm_w] at hpos; cases hpos
    · rw [LLBCSharp.State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases LLBCSharp.State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · have hb_w : w.treeSum (fBorMut ℓ') = 0 := by
          have hb0 : (LLBCSharp.Val.mkSym σ_new sub_ty).treeSum (fBorMut ℓ') = 0 := by
            simp [Val.mkSym_treeSum_fBorMut]
          cases isLeft <;> simp [w, LLBCSharp.Val.treeSum] <;> exact hb0
        rw [hb_w] at hpos; cases hpos
  have h_sym : Ω₁.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ_new
    · refine AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh) hlook hupd huniq ?_
      cases isLeft <;> simp [LLBCSharp.Val.countSym, Val.mkSym_countSym, h0]
    · refine ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq ?_
      cases isLeft <;> simp [LLBCSharp.Val.countSym, Val.mkSym_countSym, beq_false_of_ne h0]
  have hcnt_lm : ∀ ℓ', w.countLoanMut ℓ' = 0 := fun ℓ' => by
    cases isLeft <;> simp [w, LLBCSharp.Val.countLoanMut, Val.mkSym_countLoanMut]
  have hcnt_bm : ∀ ℓ', w.countBorrowMut ℓ' = 0 := fun ℓ' => by
    cases isLeft <;> simp [w, LLBCSharp.Val.countBorrowMut, Val.mkSym_countBorrowMut]
  have hcnt_ls : ∀ ℓ', w.countLoanShr ℓ' = 0 := fun ℓ' => by
    cases isLeft <;> simp [w, LLBCSharp.Val.countLoanShr, Val.mkSym_countLoanShr]
  have hns_w : w.noStackedLoanShr = Bool.true := by
    have h0 : (LLBCSharp.Val.mkSym σ_new sub_ty).noStackedLoanShr = Bool.true := by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.noStackedLoanShr] <;> exact h0
  have hout_w : w.outerLoanShr?.isNone = Bool.true := by
    cases isLeft <;> rfl
  have henv_w : w.isEnvVal = Bool.true := by
    have h0 : (LLBCSharp.Val.mkSym σ_new sub_ty).isEnvVal = Bool.true := by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.isEnvVal] <;> exact h0
  have hty_w : w.ty = .sum τ₀ τ₁ := by
    have hm₀ : (LLBCSharp.Val.mkSym σ_new τ₀).ty = τ₀ := by
      cases hb : τ₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.ty]
    have hm₁ : (LLBCSharp.Val.mkSym σ_new τ₁).ty = τ₁ := by
      cases hb : τ₁.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.ty]
    cases isLeft <;> simp [w, LLBCSharp.Val.ty, hm₀, hm₁]
  have hbls_w : ∀ ℓ' τ_r, w.badLoanShrTy ℓ' τ_r = 0 := fun ℓ' τ_r => by
    cases isLeft <;> simp [w, LLBCSharp.Val.badLoanShrTy, Val.mkSym_badLoanShrTy]
  have hbbr_w : ∀ ℓ' τ_r, w.badBorrowShrResTy ℓ' τ_r = 0 := fun ℓ' τ_r => by
    cases isLeft <;> simp [w, LLBCSharp.Val.badBorrowShrResTy, Val.mkSym_badBorrowShrResTy]
  have hΩ₁ : PartialStateWF Ω₁ := ⟨hall₁, h_noMixed, h_sym,
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by rw [hcnt_lm]; exact Nat.zero_le _)),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by rw [hcnt_bm]; exact Nat.zero_le _)),
    hΩ.noStackedLoanShr.of_update hupd hns_w (Or.inl hout_w),
    hΩ.envIsEnvVal.of_update hupd (fun _ => henv_w),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (by rw [hty_w]; exact EqUpToRegions.refl _)) (by rw [hbls_w]; exact Nat.zero_le _),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq
          (by rw [hbbr_w]; exact Nat.zero_le _)⟩⟩
  have hclean_w : w.badLoanShrClean = 0 := by
    have h0 : (LLBCSharp.Val.mkSym σ_new sub_ty).badLoanShrClean = 0 := by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.badLoanShrClean] <;> exact h0
  have hbadshr_w : w.badInShared = 0 := by
    have h0 : (LLBCSharp.Val.mkSym σ_new sub_ty).badInShared = 0 := by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.badInShared] <;> exact h0
  have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
    (hwf.uniqueLoanShr ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
      (by rw [hcnt_ls ℓ']; exact Nat.le_refl 0)
  have hz₁ : Ω₁.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hwf.loanShrClean hlook hupd huniq (Or.inr (Nat.le_of_eq hbadshr_w))
      (by rw [hclean_w]; exact Nat.le_refl 0)
  have hbr_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    have h0 : ∀ t, (LLBCSharp.Val.mkSym σ_new t).containsBorrowShrRes ℓ' = Bool.false := fun t => by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.containsBorrowShrRes, h0]
  have hts_ls_w : ∀ ℓ', w.treeSum (fLoanShr ℓ') = 0 := fun ℓ' => by
    have h0 : (LLBCSharp.Val.mkSym σ_new sub_ty).treeSum (fLoanShr ℓ') = 0 := by
      simp [Val.mkSym_treeSum_fLoanShr]
    cases isLeft <;> simp [w, LLBCSharp.Val.treeSum] <;> exact h0
  have hno₁ : Ω₁.EnvBorrowsHaveLoan := fun id' v' ℓ' hg' hb' => by
    have hval_ls : ∀ {v_r v_r' : LLBCSharp.Val} {vh : LLBCSharp.ValHole},
        v_r.lookup vh = some (.symB σ (.sum τ₀ τ₁)) → v_r.update vh w = some v_r' →
        v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ' ∧
        v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ' := fun hvl hvu => by
      obtain ⟨h1, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      have hw_ls_f : w.containsLoanShr ℓ' = Bool.false := by
        cases hb : w.containsLoanShr ℓ'
        · rfl
        · exact False.elim (by have := LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hb; rw [hcnt_ls ℓ'] at this; omega)
      exact ⟨by simpa [hw_ls_f] using h2 ℓ' rfl, by simpa [hbr_w ℓ'] using h1 ℓ' rfl⟩
    have hΩ_ls : Ω.containsLoanShr ℓ' := by
      cases hia : h.insideAbs with
      | true =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁_eq⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁_eq] at hg'; exact hwf.envBorrowsHaveLoan id' v' ℓ' hg' hb'
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁_eq⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁_eq] at hg'
        by_cases he : id' = id₀
        · subst he
          have hv' : v' = v_r' := by
            have hg2 : (Ω.set id' v_r').get? id' = some v_r' := by
              show Iris.Std.get? (Iris.Std.insert Ω.env id' v_r') id' = some v_r'
              rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
            rw [hg'] at hg2; exact Option.some.inj hg2
          subst hv'
          exact hwf.envBorrowsHaveLoan id' v_r ℓ' hget ((hval_ls hvl hvu).2 ▸ hb')
        · have hg0 : Ω.get? id' = some v' := by
            have hg'' : Iris.Std.get? (Iris.Std.insert Ω.env id₀ v_r') id' = some v' := hg'
            rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm he)] at hg''
            exact hg''
          exact hwf.envBorrowsHaveLoan id' v' ℓ' hg0 hb'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁_eq⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁_eq]
      rcases hΩ_ls with ⟨id₁, u₁, hg₁, hc₁⟩ | ⟨A, hA, hcA⟩
      · by_cases he : id₁ = id₀
        · subst he; rw [hget] at hg₁; cases hg₁
          exact Or.inl ⟨id₁, v_r', by
            show Iris.Std.get? (Iris.Std.insert Ω.env id₁ v_r') id₁ = some v_r'
            rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp,
            (hval_ls hvl hvu).1 ▸ hc₁⟩
        · exact Or.inl ⟨id₁, u₁, by
            show Iris.Std.get? (Iris.Std.insert Ω.env id₀ v_r') id₁ = some u₁
            rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm he)]; exact hg₁, hc₁⟩
      · exact Or.inr ⟨A, hA, hcA⟩
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁_eq⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      rw [hΩ₁_eq]
      rcases hΩ_ls with ⟨id₁, u₁, hg₁, hc₁⟩ | ⟨A, hA, hcA⟩
      · exact Or.inl ⟨id₁, u₁, hg₁, hc₁⟩
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcA
        obtain ⟨u₁, hu₁, hc₁⟩ := hcA
        dsimp only [LLBCSharp.State.updateAbsVals]
        by_cases he : A.absId = absId
        · have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId :=
            beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
          have hEq := abs_eq_of_nodup_absId hΩ.allUniqueAbs hA hA_h (he.trans hAid_h.symm); subst A
          refine Or.inr ⟨{ A_h with vals := A_h.vals.set idx v_r' },
            List.mem_map.mpr ⟨A_h, hA_h, by simp [he]⟩, ?_⟩
          simp only [RegionAbs.containsLoanShr, List.any_eq_true]
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu₁
          by_cases hj : j = idx
          · subst hj; subst hj_eq
            have heqv : A_h.vals[j] = v_r := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hidx)
            rw [heqv] at hc₁
            exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
              (hval_ls hvl hvu).1 ▸ hc₁⟩
          · exact ⟨u₁, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hc₁⟩
        · exact Or.inr ⟨A, List.mem_map.mpr ⟨A, hA, by simp [beq_false_of_ne he]⟩,
            by simp only [RegionAbs.containsLoanShr, List.any_eq_true]; exact ⟨u₁, hu₁, hc₁⟩⟩
  have hbor_w : ∀ ℓ', w.hasBorInLoanShr ℓ' = Bool.false := fun ℓ' => by
    have h0 : ∀ t, (LLBCSharp.Val.mkSym σ_new t).hasBorInLoanShr ℓ' = Bool.false := fun t => by
      unfold LLBCSharp.Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, LLBCSharp.Val.hasBorInLoanShr, h0]
  have hshr₁ : Ω₁.SharedLoansBorrowsHaveLoan :=
    (LLBCSharp.State.allSharedLoansBorrowsHaveLoan_of_hole_update (hwf.sharedLoansBorrowsHaveLoan.to_all hwf.uniqueLoanShr)
      hlook hupd huniq (fun ℓ' hs => by
        rcases hs with hw_h | ⟨_, hw_b⟩
        · rw [hbor_w ℓ'] at hw_h; cases hw_h
        · rw [hbr_w ℓ'] at hw_b; cases hw_b)
      (fun ℓ' _ => Nat.zero_le _)).to_sharedLoansBorrowsHaveLoan
  have hget_mid : ∀ id', Ω'.get? id' = Ω₁.get? id' := fun id' => by
    show Iris.Std.get? Ω'.env id' = Iris.Std.get? Ω₁.env id'
    cases isLeft <;> rfl
  have hwf1 : PartialStateWF Ω' := by
    cases isLeft
    · exact ⟨LLBCSharp.State.expandSymSumRightProjs_preserves_allUniqueAbs _ _ _ _ hΩ₁.allUniqueAbs,
        LLBCSharp.State.expandSymSumRightProjs_preserves_noMixedLoans _ _ _ _ hΩ₁.noMixedLoans,
        LLBCSharp.State.expandSymSumRightProjs_preserves_uniqueSym _ _ _ _ hΩ₁.uniqueSym,
        LLBCSharp.State.expandSymSumRightProjs_preserves_uniqueLoanMut _ _ _ _ hΩ₁.uniqueLoanMut,
        LLBCSharp.State.expandSymSumRightProjs_preserves_uniqueBorrowMut _ _ _ _ hΩ₁.uniqueBorrowMut,
        LLBCSharp.State.expandSymSumRightProjs_preserves_noStackedLoanShr _ _ _ _ hΩ₁.noStackedLoanShr,
        LLBCSharp.State.expandSymSumRightProjs_preserves_envIsEnvVal _ _ _ _ hΩ₁.envIsEnvVal,
        LLBCSharp.State.expandSymSumRightProjs_preserves_sharedLoansTyped _ _ _ _ hΩ₁.sharedLoansTyped⟩
    · exact ⟨LLBCSharp.State.expandSymSumLeftProjs_preserves_allUniqueAbs _ _ _ _ hΩ₁.allUniqueAbs,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_noMixedLoans _ _ _ _ hΩ₁.noMixedLoans,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_uniqueSym _ _ _ _ hΩ₁.uniqueSym,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_uniqueLoanMut _ _ _ _ hΩ₁.uniqueLoanMut,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_uniqueBorrowMut _ _ _ _ hΩ₁.uniqueBorrowMut,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_noStackedLoanShr _ _ _ _ hΩ₁.noStackedLoanShr,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_envIsEnvVal _ _ _ _ hΩ₁.envIsEnvVal,
        LLBCSharp.State.expandSymSumLeftProjs_preserves_sharedLoansTyped _ _ _ _ hΩ₁.sharedLoansTyped⟩
  have hu' : Ω'.UniqueLoanShr := by
    cases isLeft
    · exact LLBCSharp.State.expandSymSumRightProjs_preserves_uniqueLoanShr _ _ _ _ hu₁
    · exact LLBCSharp.State.expandSymSumLeftProjs_preserves_uniqueLoanShr _ _ _ _ hu₁
  have hz' : Ω'.LoanShrClean := by
    cases isLeft
    · exact LLBCSharp.State.expandSymSumRightProjs_preserves_loanShrClean _ _ _ _ hz₁
    · exact LLBCSharp.State.expandSymSumLeftProjs_preserves_loanShrClean _ _ _ _ hz₁
  have hno' : Ω'.EnvBorrowsHaveLoan := by
    cases isLeft
    · exact LLBCSharp.State.expandSymSumRightProjs_preserves_envBorrowsHaveLoan _ _ _ _ hno₁
    · exact LLBCSharp.State.expandSymSumLeftProjs_preserves_envBorrowsHaveLoan _ _ _ _ hno₁
  have hshr' : Ω'.SharedLoansBorrowsHaveLoan := by
    cases isLeft
    · exact LLBCSharp.State.expandSymSumRightProjs_preserves_sharedLoansBorrowsHaveLoan _ _ _ _ hshr₁
    · exact LLBCSharp.State.expandSymSumLeftProjs_preserves_sharedLoansBorrowsHaveLoan _ _ _ _ hshr₁
  have hwt' : StateSymWT Ω' ρ_out := fun σ' τ' hc => by
    have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hget_mid id ▸ hg, hv⟩
      · have hB_m : ∃ B ∈ Ω₁.abs, B.vals = B'.vals := by
          dsimp only [Ω'] at hB'
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs] at hB'
            rw [List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'; exact ⟨B, hB, rfl⟩
          · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs] at hB'
            rw [List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'; exact ⟨B, hB, rfl⟩
        obtain ⟨B, hB, hv_eq⟩ := hB_m
        exact .inr ⟨B, hB, v, hv_eq ▸ hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hΩ.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · have hmk : ∀ (s₀ : SymId) (t₀ : Ty),
          valContainsSymWithTy (LLBCSharp.Val.mkSym s₀ t₀) σ' τ' = Bool.true → σ' = s₀ ∧ τ' = t₀ := by
        intro s₀ t₀ hcm
        cases hb : t₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valContainsSymWithTy] at hcm <;>
          exact ⟨hcm.1.symm, hcm.2.symm⟩
      have hsub_new : valContainsSymWithTy (LLBCSharp.Val.mkSym σ_new sub_ty) σ' τ' = Bool.true := by
        cases isLeft <;> simpa [w, sub_ty, valContainsSymWithTy] using hnew
      obtain ⟨rfl, rfl⟩ := hmk σ_new sub_ty hsub_new
      exact hρ_new
  have hnn' : StateNoNestedRef Ω' := by
    have hnn₁ : StateNoNestedRef Ω₁ := by
      refine hwf.noNestedRef.update hΩ.allUniqueAbs (fun _ => rfl) (fun _ => ⟨?_, ?_⟩) hupd
      · have hmk_nn : ∀ s₀ t₀, absValNoNestedRef (LLBCSharp.Val.mkSym s₀ t₀) = Bool.true := fun s₀ t₀ => by
          cases hb : t₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, absValNoNestedRef]
        cases isLeft <;> simp [absValNoNestedRef, hmk_nn]
      · intro u hu hok; rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok
    refine ⟨fun id v hg => hnn₁.1 id v (hget_mid id ▸ hg), fun A' hA' w' hw => ?_⟩
    have hA_m : ∃ A ∈ Ω₁.abs, A.vals = A'.vals := by
      dsimp only [Ω'] at hA'
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs] at hA'
        rw [List.mem_map] at hA'; obtain ⟨A, hA, rfl⟩ := hA'; exact ⟨A, hA, rfl⟩
      · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs] at hA'
        rw [List.mem_map] at hA'; obtain ⟨A, hA, rfl⟩ := hA'; exact ⟨A, hA, rfl⟩
    obtain ⟨A, hA, hv_eq⟩ := hA_m
    exact hnn₁.2 A hA w' (hv_eq ▸ hw)
  have hproj' : StateProjWF Ω' := by
    cases isLeft
    · exact StateProjWF.preserves_expandSymSumRight hΩ.allUniqueAbs hΩ.uniqueSym hwf.projWF
        hlook hfresh hupd huniq
    · exact StateProjWF.preserves_expandSymSumLeft hΩ.allUniqueAbs hΩ.uniqueSym hwf.projWF
        hlook hfresh hupd huniq
  have hnp' : ∀ A' ∈ Ω'.abs, ∀ p ∈ A'.projs, p.isPending = Bool.false := by
    intro A' hA' p hp
    have hnp₁ := ReorgWF.noPendingProjs_of_update hupd hwf.noPendingProjs
    dsimp only [Ω'] at hA'
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      dsimp only [RegionAbs.expandSymSumRight] at hp
      rw [List.mem_flatMap] at hp; obtain ⟨q, hq, hqp⟩ := hp
      have hnq := hnp₁ A hA q hq
      cases q with
      | projLoans σ' τ' R =>
        cases τ' with
        | sum τ₀' τ₁' =>
          simp only [AbsProj.expandSymSumRight] at hqp
          split at hqp
          · split at hqp
            · simp only [List.mem_singleton] at hqp; subst hqp; rfl
            · simp at hqp
          · simp only [List.mem_singleton] at hqp; subst hqp; rfl
        | _ => simp only [AbsProj.expandSymSumRight, List.mem_singleton] at hqp; subst hqp; rfl
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp only [AbsProj.expandSymSumRight, List.mem_singleton] at hqp; subst hqp; exact hnq
    · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      dsimp only [RegionAbs.expandSymSumLeft] at hp
      rw [List.mem_flatMap] at hp; obtain ⟨q, hq, hqp⟩ := hp
      have hnq := hnp₁ A hA q hq
      cases q with
      | projLoans σ' τ' R =>
        cases τ' with
        | sum τ₀' τ₁' =>
          simp only [AbsProj.expandSymSumLeft] at hqp
          split at hqp
          · split at hqp
            · simp only [List.mem_singleton] at hqp; subst hqp; rfl
            · simp at hqp
          · simp only [List.mem_singleton] at hqp; subst hqp; rfl
        | _ => simp only [AbsProj.expandSymSumLeft, List.mem_singleton] at hqp; subst hqp; rfl
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp only [AbsProj.expandSymSumLeft, List.mem_singleton] at hqp; subst hqp; exact hnq
  have hnw' : ∀ A' ∈ Ω'.abs, A'.waitsOn = [] := by
    intro A' hA'
    have hnw₁ := ReorgWF.noWaitsOn_of_update hupd hwf.noWaitsOn
    dsimp only [Ω'] at hA'
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'; exact hnw₁ A hA
    · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'; exact hnw₁ A hA
  exact ⟨hwf1, hu', hz', hno', hshr', hwt', hnn', hproj', hnp', hnw'⟩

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

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSumProjStep_containsLoan {isLeft : Bool} {σ σ_new : SymId}
    {p : AbsProj} {ℓ : Loan} :
    ((expandSumProjStep isLeft σ σ_new p).any fun q => q.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projBorrows _ _ _ => rfl
  | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSumProjStep]
  | projLoans σ' τ' R =>
    cases τ' with
    | sum τ₀' τ₁' =>
      dsimp only [expandSumProjStep, AbsProj.containsLoan]
      split
      · split <;> simp
      · rfl
    | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ | pair _ _ | adt _ =>
      rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem State.containsLoanShr_of_findSharedLoanVal?_self {Ω : LLBCSharp.State} {ℓ : Loan}
    {w : LLBCSharp.Val} (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) :
    Ω.containsLoanShr ℓ := by
  rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact .inl ⟨id, z, hg, LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr
      (LLBCSharp.Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz,
      LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (LLBCSharp.Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valAllSymBs_imp_containsSym {σ : SymId} :
    ∀ {w : LLBCSharp.Val}, σ ∈ valAllSymBs w → w.containsSym σ = Bool.true := by
  intro w
  induction w with
  | symB s _ =>
    simp only [valAllSymBs, List.mem_singleton, LLBCSharp.Val.containsSym, beq_iff_eq]
    intro h; subst h; rfl
  | pair a b iha ihb =>
    simp only [valAllSymBs, List.mem_append, LLBCSharp.Val.containsSym, Bool.or_eq_true]
    rintro (h | h); exact .inl (iha h); exact .inr (ihb h)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    simpa [valAllSymBs, LLBCSharp.Val.containsSym] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    simp [valAllSymBs]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem stateContainsSym_of_mem_stateValSymBs {Ω : LLBCSharp.State} {σ : SymId}
    (hm : σ ∈ stateValSymBs Ω) : Ω.containsSym σ := by
  dsimp only [stateValSymBs] at hm
  rcases List.mem_append.mp hm with he | ha
  · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
    exact .inl ⟨id', u', hg, valContainsSym_of_valContainsSymB hcs⟩
  · rw [List.mem_flatMap] at ha; obtain ⟨A, hA, ha'⟩ := ha
    rw [List.mem_flatMap] at ha'; obtain ⟨w, hw, hwa⟩ := ha'
    refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨w, hw, valAllSymBs_imp_containsSym hwa⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem State.findSharedLoanVal?_update_of_countZero {Ω Ω₁ : LLBCSharp.State} {h : LLBCSharp.Hole}
    {u w : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu₁ : Ω₁.UniqueLoanShr)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    (hu_no : ∀ ℓ', u.countLoanShr ℓ' = 0) (hw_no : ∀ ℓ', w.countLoanShr ℓ' = 0)
    {ℓ : Loan} {v_shr : LLBCSharp.Val} (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ∃ v_shr', Ω₁.findSharedLoanVal? ℓ = some v_shr' ∧
      (v_shr' = v_shr ∨ ∃ vh_v, v_shr.lookup vh_v = some u ∧ v_shr.update vh_v w = some v_shr') := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact State.findSharedLoanVal?_set_of_countZero hu hu₁ hget hvl hvu (hu_no ℓ) (hw_no ℓ) hf
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    exact State.findSharedLoanVal?_updateAbsVals_of_countZero hall hu hu₁ hfA hidx hvl hvu
      (hu_no ℓ) (hw_no ℓ) hf

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
private theorem ownStateWith_pure_expandSymSum_branch {isLeft : Bool}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsReq fracsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω Ω_mid : LLBCSharp.State} {ρ ρ₂ : SemEnv Eff}
    {h : LLBCSharp.Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {sub_hv : DataVal} {shrOrig : ShrList} {isOwn : Bool}
    (hwf : ReorgWF Ω ρ)
    (hwf' : ReorgWF (if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀
      else Ω_mid.expandSymSumRightProjs σ σ_new τ₁) ρ₂)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
      else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀) = some Ω_mid)
    (_huniq : h.UniqueAbsIn Ω)
    (hS_σ : S_sym σ = some (if isLeft then
        (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig
         else .shared (.left sub_llbc other_llbc_ty) shrOrig)
      else
        (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig
         else .shared (.right sub_llbc other_llbc_ty) shrOrig)))
    (hρ_σ : ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hS_new_def : S_sym' = S_sym.put σ_new (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig))
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ'))
    (hρ_new : ρ₂.vars.lookup? (.sym σ_new) = some sub_hv)
    (hshr_shared : h.insideSharedValue = Bool.true →
      isOwn = Bool.false ∧
      (if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv) ∧
      (if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof) ∧
      SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))
    (h_inv : (Ω.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω).Nodup ∧
      (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (S_sym p.symId).isSome = Bool.true) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ =
          foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsReq A.absId ℓ)
          ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ = some q) ∧
      (∀ ℓ, ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ).isSome = Bool.true →
        (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
      ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)) :
    let Ω' := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀
      else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
    let f_total' := FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut))
    (Ω'.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω').Nodup ∧
      (∀ σ ∈ stateValSymBs Ω', (S_sym' σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, (S_sym' p.symId).isSome = Bool.true) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω'.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsReq A.absId ℓ) (f_total' ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
      (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym') ∧
      ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω'.containsLoan ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) := by
  rcases h_inv with ⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res,
    hshr_env, hshr_abs, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
  let w_new : LLBCSharp.Val := if isLeft then .left (LLBCSharp.Val.mkSym σ_new τ₀) τ₁
    else .right (LLBCSharp.Val.mkSym σ_new τ₁) τ₀
  let sub_ty := if isLeft then τ₀ else τ₁
  let Ω' := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀
    else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne_σ : σ_new ≠ σ := fun he => by subst he; exact hfresh (stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have habs_map_eq : Ω'.abs = Ω_mid.abs.map fun A =>
      { A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) } := by
    cases isLeft
    · dsimp only [Ω', LLBCSharp.State.expandSymSumRightProjs]; congr 1
    · dsimp only [Ω', LLBCSharp.State.expandSymSumLeftProjs]; congr 1
  have henv_mid_eq : Ω'.env = Ω_mid.env := by
    cases isLeft <;> rfl
  have hfind_mid_eq : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω_mid.findSharedLoanVal? ℓ' := fun ℓ' => by
    cases isLeft
    · exact LLBCSharp.State.expandSymSumRightProjs_preserves_findSharedLoanVal? Ω_mid σ σ_new τ₁ ℓ'
    · exact LLBCSharp.State.expandSymSumLeftProjs_preserves_findSharedLoanVal? Ω_mid σ σ_new τ₀ ℓ'
  have hval_sb_eq : stateValSymBs Ω' = stateValSymBs Ω_mid := by
    cases isLeft
    · exact stateValSymBs_expandSymSumRightProjs Ω_mid σ σ_new τ₁
    · exact stateValSymBs_expandSymSumLeftProjs Ω_mid σ σ_new τ₀
  have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    rw [habs_map_eq, List.map_map]
    have hcomp : List.map (RegionAbs.absId ∘ fun A =>
        { A with projs := A.projs.flatMap (expandSumProjStep isLeft σ σ_new) }) Ω_mid.abs =
        Ω_mid.abs.map RegionAbs.absId := List.map_congr_left (fun B _ => rfl)
    rw [hcomp, LLBCSharp.State.abs_map_absId_update hupd]
  have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
    foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
  have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
      foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    cases hia : h.insideAbs with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      have henv_eq : Ω'.env = Ω.env := by rw [henv_mid_eq, hΩ₁]; rfl
      rw [henv_eq]; exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by rw [henv_mid_eq, hΩ₁]
      rw [henv_eq]
      have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
        funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
      have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
        funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
      constructor
      · dsimp only [LLBCSharp.State.set]
        have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
        rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
      · dsimp only [LLBCSharp.State.set]
        have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
        rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hw_nbr : ∀ ℓ, w_new.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (LLBCSharp.Val.mkSym s t).containsBorrowShrRes ℓ = Bool.false := fun s t => by
      dsimp only [LLBCSharp.Val.mkSym]; split <;> rfl
    cases isLeft <;> simp [w_new, LLBCSharp.Val.containsBorrowShrRes, hmk]
  have hw_nls : ∀ ℓ, w_new.containsLoanShr ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (LLBCSharp.Val.mkSym s t).containsLoanShr ℓ = Bool.false := fun s t => by
      dsimp only [LLBCSharp.Val.mkSym]; split <;> rfl
    cases isLeft <;> simp [w_new, LLBCSharp.Val.containsLoanShr, hmk]
  have hw_nlm : ∀ ℓ, w_new.containsLoanMut ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (LLBCSharp.Val.mkSym s t).containsLoanMut ℓ = Bool.false := fun s t => by
      dsimp only [LLBCSharp.Val.mkSym]; split <;> rfl
    cases isLeft <;> simp [w_new, LLBCSharp.Val.containsLoanMut, hmk]
  have hw_nln : ∀ ℓ, w_new.containsLoan ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (LLBCSharp.Val.mkSym s t).containsLoan ℓ = Bool.false := fun s t => by
      dsimp only [LLBCSharp.Val.mkSym]; split <;> rfl
    cases isLeft <;> simp [w_new, LLBCSharp.Val.containsLoan, hmk]
  have hval_eqs : ∀ {v_r v_r' : LLBCSharp.Val} {vh : LLBCSharp.ValHole},
      v_r.lookup vh = some (.symB σ (.sum τ₀ τ₁)) → v_r.update vh w_new = some v_r' →
      (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
      (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
      (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
      (∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ) := fun {v_r v_r' vh} hvl hvu => by
    obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
    exact ⟨fun ℓ => by simpa [LLBCSharp.Val.containsBorrowShrRes, hw_nbr ℓ] using h1 ℓ rfl,
      fun ℓ => by simpa [LLBCSharp.Val.containsLoanShr, hw_nls ℓ] using h2 ℓ rfl,
      fun ℓ => by simpa [LLBCSharp.Val.containsLoanMut, hw_nlm ℓ] using h3 ℓ rfl,
      fun ℓ => by simpa [LLBCSharp.Val.containsLoan, hw_nln ℓ] using h4 ℓ rfl⟩
  have hstate_props :
      (∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
      (∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) ∧
      (∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
      (∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
      (∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true)) ∧
      (∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true)) := by
    have hexp_kp : ∀ B : RegionAbs, ∀ ℓ,
        ({ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).containsKeyPresLoan ℓ =
          B.containsKeyPresLoan ℓ := fun B ℓ => by
      dsimp only [RegionAbs.containsKeyPresLoan]
      induction B.projs with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, List.any_append, absProj_expandSumProjStep_containsLoan, List.any_cons, ih]
    have hexp_ln : ∀ B : RegionAbs, ∀ ℓ,
        ({ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).containsLoan ℓ =
          B.containsLoan ℓ := fun B ℓ => by
      simp only [RegionAbs.containsLoan, hexp_kp]; rfl
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
      have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
        show Iris.Std.get? Ω'.env id' = Iris.Std.get? (Ω.set id₀ v_r').env id'
        rw [henv_mid_eq, hΩ₁]
      have habs_eq : Ω'.abs = Ω.abs.map fun B =>
          { B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) } := by
        rw [habs_map_eq, hΩ₁]; rfl
      have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
          (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by
        constructor
        · rintro ⟨id', u', hg', hcu'⟩; rw [henv_eq] at hg'
          by_cases he : id' = id₀
          · subst he; rw [LLBCSharp.State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hls ℓ]⟩
          · rw [LLBCSharp.State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hcu'⟩
        · rintro ⟨id', u', hg, hcu⟩
          by_cases he : id' = id₀
          · subst he; rw [hget] at hg; cases hg
            exact ⟨id', v_r', by rw [henv_eq, LLBCSharp.State.set_self], by rwa [hls ℓ]⟩
          · exact ⟨id', u', by rw [henv_eq, LLBCSharp.State.set_ne _ _ he]; exact hg, hcu⟩
      have h_abs_ls : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
          (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true) := fun ℓ => by
        constructor
        · rintro ⟨B', hB', hc'⟩; rw [habs_eq, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
          exact ⟨B, hB, hc'⟩
        · rintro ⟨B, hB, hc⟩
          exact ⟨{ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) },
            by rw [habs_eq]; exact List.mem_map_of_mem hB, hc⟩
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h_env_ls, h_abs_ls⟩
      · simp only [LLBCSharp.State.containsLoanShr]; constructor <;> rintro (h | h)
        · exact .inl ((h_env_ls ℓ).mp h)
        · exact .inr ((h_abs_ls ℓ).mp h)
        · exact .inl ((h_env_ls ℓ).mpr h)
        · exact .inr ((h_abs_ls ℓ).mpr h)
      · simp only [LLBCSharp.State.containsBorrowShrRes, habs_eq, List.mem_map]; constructor
        · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
          · rw [henv_eq] at hg'; by_cases he : id' = id₀
            · subst he; rw [LLBCSharp.State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hbr ℓ]⟩
            · rw [LLBCSharp.State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
          · exact .inr ⟨B, hB, hc'⟩
        · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
          · by_cases he : id' = id₀
            · subst he; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_r', by rw [henv_eq, LLBCSharp.State.set_self], by rwa [hbr ℓ]⟩
            · exact .inl ⟨id', u', by rw [henv_eq, LLBCSharp.State.set_ne _ _ he]; exact hg, hc⟩
          · exact .inr ⟨{ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) }, ⟨B, hB, rfl⟩, hc⟩
      · simp only [LLBCSharp.State.containsLoanMut, habs_eq, List.mem_map]; constructor
        · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
          · rw [henv_eq] at hg'; by_cases he : id' = id₀
            · subst he; rw [LLBCSharp.State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hlm ℓ]⟩
            · rw [LLBCSharp.State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
          · exact .inr ⟨B, hB, hc'⟩
        · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
          · by_cases he : id' = id₀
            · subst he; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_r', by rw [henv_eq, LLBCSharp.State.set_self], by rwa [hlm ℓ]⟩
            · exact .inl ⟨id', u', by rw [henv_eq, LLBCSharp.State.set_ne _ _ he]; exact hg, hc⟩
          · exact .inr ⟨{ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) }, ⟨B, hB, rfl⟩, hc⟩
      · simp only [LLBCSharp.State.containsLoan, habs_eq, List.mem_map]; constructor
        · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
          · rw [henv_eq] at hg'; by_cases he : id' = id₀
            · subst he; rw [LLBCSharp.State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hln ℓ]⟩
            · rw [LLBCSharp.State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
          · exact .inr ⟨B, hB, by rwa [hexp_ln] at hc'⟩
        · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
          · by_cases he : id' = id₀
            · subst he; rw [hget] at hg; cases hg
              exact .inl ⟨id', v_r', by rw [henv_eq, LLBCSharp.State.set_self], by rwa [hln ℓ]⟩
            · exact .inl ⟨id', u', by rw [henv_eq, LLBCSharp.State.set_ne _ _ he]; exact hg, hc⟩
          · exact .inr ⟨{ B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) }, ⟨B, hB, rfl⟩, by rwa [hexp_ln]⟩
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
      have hA_h := List.mem_of_find?_eq_some hfA
      have hAid_h : A_h.absId = absId :=
        beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
      have henv_eq : ∀ id', Ω'.get? id' = Ω.get? id' := fun id' => by
        show Iris.Std.get? Ω'.env id' = Iris.Std.get? Ω.env id'
        rw [henv_mid_eq, hΩ₁]; rfl
      have habs_eq : Ω'.abs = (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).abs.map
          fun B => { B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) } := by
        rw [habs_map_eq, hΩ₁]
      have hset_any : ∀ (P : LLBCSharp.Val → Bool), P v_r' = P v_r →
          (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
        · rintro ⟨z, hz, hpz⟩
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP] using hpz⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
        · rintro ⟨z, hz, hpz⟩
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; have : z = v_r := by
              have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
              rw [hidx] at hg; cases hg; rfl
            subst this
            exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
              by simpa [hP] using hpz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
              rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
      have h_abs_pred : ∀ (Pv : LLBCSharp.Val → Bool) (Pb : RegionAbs → Bool),
          (∀ B : RegionAbs, Pb B = B.vals.any Pv) →
          (∀ B : RegionAbs, Pb { B with projs := B.projs.flatMap (expandSumProjStep isLeft σ σ_new) } = Pb B) →
          Pv v_r' = Pv v_r →
          Iff (∃ B' ∈ Ω'.abs, Pb B' = Bool.true) (∃ B ∈ Ω.abs, Pb B = Bool.true) := fun Pv Pb hPb hPexp hPv => by
        rw [habs_eq]; dsimp only [LLBCSharp.State.updateAbsVals]
        simp only [List.mem_map]; constructor
        · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩
          rw [hPexp] at hc'
          by_cases he : B₀.absId = absId
          · simp only [he, beq_self_eq_true, ↓reduceIte] at hc'
            have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
            refine ⟨A_h, hA_h, ?_⟩; rw [hPb] at hc' ⊢; simpa [hset_any Pv hPv] using hc'
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
        · rintro ⟨B₀, hB₀, hc⟩
          by_cases he : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
            refine ⟨{ ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs) with
                projs := A_h.projs.flatMap (expandSumProjStep isLeft σ σ_new) },
              ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hA_h, by simp [he]⟩, rfl⟩, ?_⟩
            rw [hPexp, hPb]; rw [hPb] at hc; rwa [hset_any Pv hPv]
          · refine ⟨{ B₀ with projs := B₀.projs.flatMap (expandSumProjStep isLeft σ σ_new) },
              ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩
            rw [hPexp]; exact hc
      have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
          (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by
        simp only [henv_eq]
      have h_ls := fun ℓ => h_abs_pred (·.containsLoanShr ℓ) (·.containsLoanShr ℓ) (fun _ => rfl) (fun _ => rfl) (hls ℓ)
      have h_br := fun ℓ => h_abs_pred (·.containsBorrowShrRes ℓ) (·.containsBorrowShrRes ℓ) (fun _ => rfl) (fun _ => rfl) (hbr ℓ)
      have h_lm := fun ℓ => h_abs_pred (·.containsLoanMut ℓ) (·.containsLoanMut ℓ) (fun _ => rfl) (fun _ => rfl) (hlm ℓ)
      have h_ln : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ = Bool.true) ↔
          (∃ B ∈ Ω.abs, B.containsLoan ℓ = Bool.true) := fun ℓ => by
        have h_vln : (∃ B' ∈ Ω'.abs, B'.containsValsLoan ℓ = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsValsLoan ℓ = Bool.true) :=
          h_abs_pred (·.containsLoan ℓ) (·.containsValsLoan ℓ) (fun _ => rfl) (fun _ => rfl) (hln ℓ)
        have h_kpln : (∃ B' ∈ Ω'.abs, B'.containsKeyPresLoan ℓ = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsKeyPresLoan ℓ = Bool.true) := by
          rw [habs_eq]; dsimp only [LLBCSharp.State.updateAbsVals]
          simp only [List.mem_map]; constructor
          · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩
            by_cases he : B₀.absId = absId
            · have hbe : (B₀.absId == absId) = Bool.true := beq_iff_eq.mpr he
              simp only [hbe, ↓reduceIte] at hc'
              rw [show ({ ({ B₀ with vals := A_h.vals.set idx v_r' } : RegionAbs) with
                projs := ({ B₀ with vals := A_h.vals.set idx v_r' } : RegionAbs).projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).containsKeyPresLoan ℓ =
                  B₀.containsKeyPresLoan ℓ from hexp_kp B₀ ℓ] at hc'
              exact ⟨B₀, hB₀, hc'⟩
            · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'
              rw [hexp_kp] at hc'; exact ⟨B₀, hB₀, hc'⟩
          · rintro ⟨B₀, hB₀, hc⟩
            by_cases he : B₀.absId = absId
            · refine ⟨_, ⟨{ B₀ with vals := A_h.vals.set idx v_r' }, ⟨B₀, hB₀, by simp [he]⟩, rfl⟩, ?_⟩
              rw [show ({ ({ B₀ with vals := A_h.vals.set idx v_r' } : RegionAbs) with
                projs := ({ B₀ with vals := A_h.vals.set idx v_r' } : RegionAbs).projs.flatMap (expandSumProjStep isLeft σ σ_new) } : RegionAbs).containsKeyPresLoan ℓ =
                  B₀.containsKeyPresLoan ℓ from hexp_kp B₀ ℓ]
              exact hc
            · refine ⟨_, ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩
              rw [hexp_kp]; exact hc
        simp only [RegionAbs.containsLoan, Bool.or_eq_true]
        constructor
        · rintro ⟨B', hB', h1 | h2⟩
          · obtain ⟨B, hB, hBv⟩ := h_vln.mp ⟨B', hB', h1⟩; exact ⟨B, hB, .inl hBv⟩
          · obtain ⟨B, hB, hBk⟩ := h_kpln.mp ⟨B', hB', h2⟩; exact ⟨B, hB, .inr hBk⟩
        · rintro ⟨B, hB, h1 | h2⟩
          · obtain ⟨B', hB', hBv⟩ := h_vln.mpr ⟨B, hB, h1⟩; exact ⟨B', hB', .inl hBv⟩
          · obtain ⟨B', hB', hBk⟩ := h_kpln.mpr ⟨B, hB, h2⟩; exact ⟨B', hB', .inr hBk⟩
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h_env_ls, h_ls⟩
      · simp only [LLBCSharp.State.containsLoanShr, henv_eq, h_ls ℓ]
      · simp only [LLBCSharp.State.containsBorrowShrRes, henv_eq, h_br ℓ]
      · simp only [LLBCSharp.State.containsLoanMut, henv_eq, h_lm ℓ]
      · simp only [LLBCSharp.State.containsLoan, henv_eq, h_ln ℓ]
  have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
    rw [hval_sb_eq] at hm'
    have hor : σ' = σ_new ∨ σ' ∈ stateValSymBs Ω := by
      have hmk : ∀ x s₀ t₀, x ∈ valAllSymBs (LLBCSharp.Val.mkSym s₀ t₀) → x = s₀ := fun x s₀ t₀ hmem => by
        cases hb : t₀.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valAllSymBs] at hmem
        exact hmem
      have hm_w : ∀ x ∈ valAllSymBs w_new, x = σ_new := fun x hx => by
        have hx0 : x ∈ valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) := by
          cases isLeft <;> simpa [w_new, sub_ty, valAllSymBs] using hx
        exact hmk x σ_new sub_ty hx0
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hm'
        have h1 := (stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))
        rcases List.mem_append.mp h1 with hm_Ω | hm_w'
        · exact .inr hm_Ω
        · exact .inl (hm_w _ hm_w')
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hm'
        have h1 := (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu).mem_iff.mp
          (List.mem_append.mpr (.inl hm'))
        rcases List.mem_append.mp h1 with hm_Ω | hm_w'
        · exact .inr hm_Ω
        · exact .inl (hm_w _ hm_w')
    rcases hor with rfl | hm_Ω
    · simp [hS_new_def]
    · have hns : σ' ≠ σ_new := fun he => hfresh (he ▸ stateContainsSym_of_mem_stateValSymBs hm_Ω)
      simpa [hS_new_def, hns] using hsb_dom σ' hm_Ω
  have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, (S_sym' p.symId).isSome = Bool.true := by
    intro B' hB' p hp
    rw [habs_map_eq, List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
    have hB₀_projs : ∃ B₀ ∈ Ω.abs, B₁.projs = B₀.projs := by
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl⟩
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hB₁; dsimp only [LLBCSharp.State.updateAbsVals] at hB₁
        rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
        refine ⟨B₀, hB₀, by split <;> rfl⟩
    obtain ⟨B₀, hB₀, hpeq⟩ := hB₀_projs
    simp only [hpeq, List.mem_flatMap] at hp
    obtain ⟨p₀, hp₀, hp_in⟩ := hp
    have hp₀_ne : p₀.symId ≠ σ_new := fun he => hfresh (Or.inr ⟨B₀, hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨p₀, hp₀,
        (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B₀ hB₀ p₀ hp₀)).mpr he.symm⟩⟩)
    cases p₀ with
    | projLoans s t R_p =>
      cases t with
      | sum a b =>
        simp only [expandSumProjStep] at hp_in
        split at hp_in
        · cases hcR : Ty.containsAnyRegion R_p (if isLeft then a else b)
          · simp [hcR] at hp_in
          · simp only [hcR, ↓reduceIte, List.mem_singleton] at hp_in
            subst hp_in; simp [AbsProj.symId, hS_new_def]
        · simp only [List.mem_singleton] at hp_in; subst hp_in
          simp [hS_new_def, hp₀_ne]; exact hproj_dom B₀ hB₀ _ hp₀
      | _ =>
        simp only [expandSumProjStep, List.mem_singleton] at hp_in; subst hp_in
        simp [hS_new_def, hp₀_ne]; exact hproj_dom B₀ hB₀ _ hp₀
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [expandSumProjStep, List.mem_singleton] at hp_in; subst hp_in
      simp [hS_new_def, hp₀_ne]; exact hproj_dom B₀ hB₀ _ hp₀
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
    LLBCSharp.Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
  have huniq₁ : Ω_mid.UniqueLoanShr := fun ℓ' => by
    have h_u := hwf'.uniqueLoanShr ℓ'
    have h_get : ∀ id', Ω'.get? id' = Ω_mid.get? id' := fun id' => by
      show Iris.Std.get? Ω'.env id' = Iris.Std.get? Ω_mid.env id'
      rw [henv_mid_eq]
    have habs : absSumCnt (LLBCSharp.Val.countLoanShr ℓ') Ω'.abs =
        absSumCnt (LLBCSharp.Val.countLoanShr ℓ') Ω_mid.abs := by
      rw [habs_map_eq]; dsimp only [absSumCnt]; congr 1; simp [List.map_map]
    rcases h_u with ⟨h1, h2, h3, h4⟩
    exact ⟨fun id' v hg => h1 id' v (by rwa [h_get]),
      fun i1 i2 v1 v2 hne hg1 hg2 => h2 i1 i2 v1 v2 hne (by rwa [h_get]) (by rwa [h_get]),
      by rw [← habs]; exact h3,
      fun ⟨⟨id', v', hg', hc'⟩, ha⟩ => h4 ⟨⟨id', v', by rwa [h_get], hc'⟩, by rw [← habs] at ha; exact ha⟩⟩
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.sum τ₀ τ₁)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    rw [hfind_mid_eq]
    exact State.findSharedLoanVal?_update_of_countZero
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
    have hns : σ' ≠ σ_new := fun he => hnf (he.symm ▸ hfresh)
    simp [hS_new_def, hns]
  have hval' : ∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym' := by
    intro ℓ' v_shr hf'
    have hf₁ : Ω_mid.findSharedLoanVal? ℓ' = some v_shr := by rwa [← hfind_mid_eq]
    cases h_inShr' : h.insideSharedValue with
    | false =>
      have hf₀ : Ω.findSharedLoanVal? ℓ' = some v_shr := by
        rwa [← findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
          h_inShr' hlook hupd (fun _ => rfl) hw_nls ℓ']
      obtain ⟨u_pl, hv_s, hSℓ, hnls, hvm⟩ := hval ℓ' v_shr hf₀
      refine ⟨u_pl, hv_s, hSℓ, hnls, ?_⟩
      refine ValMatchesLLBCShr.congr_env
        (fun σ' hc => (hρ_old σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' hc)).symm)
        (ValMatchesLLBCShr.congr_symCtx
          (fun σ' hc => (hS_old_all σ'
            (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' (valContainsSym_of_valContainsSymB hc))).symm)
          hvm)
    | true =>
      obtain ⟨hisOwn_f, hm_sub, hsz_other, htok⟩ := hshr_shared h_inShr'
      have hc_Ω : Ω.containsLoanShr ℓ' := (hstate_props.1 ℓ').mp
        (State.containsLoanShr_of_findSharedLoanVal?_self hwf'.uniqueLoanShr hf')
      obtain ⟨w, hfw⟩ := LLBCSharp.State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
      obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero
        hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
      rw [hf₁] at hfw'; cases hfw'
      obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
      have hvm' : ValMatchesLLBCShr L S ρ₂.vars w u_pl hv_s S_sym' :=
        ValMatchesLLBCShr.congr_env
          (fun σ' hc => (hρ_old σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
          (ValMatchesLLBCShr.congr_symCtx
            (fun σ' hc => (hS_old_all σ'
              (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' (valContainsSym_of_valContainsSymB hc))).symm)
            hvm)
      rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
      · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
      · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
        have hS_new_sh : S_sym' σ_new = some (.shared sub_llbc shrOrig) := by
          simp [hS_new_def, hisOwn_f]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm_sub hsz_other htok hS_σ hρ_σ
          have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some (.inr sub_hv) :=
            (hρ_old σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem))).trans hρ_σ
          have hS_σ' : S_sym' σ = some (.shared (.right sub_llbc other_llbc_ty) shrOrig) := by
            rw [hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem)), hS_σ, hisOwn_f]; rfl
          exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
            ValMatchesLLBCShr.expandSymSum_right hρ_σ' hS_σ' hm_sub hsz_other htok hρ_new hS_new_sh hvm_u)
            hlk_w hup_w hvm'
        · simp only [↓reduceIte] at hm_sub hsz_other htok hS_σ hρ_σ
          have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some (.inl sub_hv) :=
            (hρ_old σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem))).trans hρ_σ
          have hS_σ' : S_sym' σ = some (.shared (.left sub_llbc other_llbc_ty) shrOrig) := by
            rw [hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs hσ_mem)), hS_σ, hisOwn_f]; rfl
          exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
            ValMatchesLLBCShr.expandSymSum_left hρ_σ' hS_σ' hm_sub hsz_other htok hρ_new hS_new_sh hvm_u)
            hlk_w hup_w hvm'
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some (if isLeft then .inl sub_hv else .inr sub_hv)) := by
    have hev_mk : ∀ s t hv, ρ₂.vars.lookup? (.sym s) = some hv →
        EvalValData Ω' ρ₂.vars (LLBCSharp.Val.mkSym s t) (some hv) := fun s t hv hlk => by
      cases hb : t.hasBorrows <;> dsimp only [LLBCSharp.Val.mkSym] <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
      · rw [← hlk]; exact .sym s t
      · rw [← hlk]; exact .symB s t
    cases isLeft
    · exact .right τ₀ (hev_mk σ_new τ₁ sub_hv hρ_new)
    · exact .left τ₁ (hev_mk σ_new τ₀ sub_hv hρ_new)
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
      (fun σ' hnf => hρ_old σ' hnf) hw_eval hfind_rel
  have hshr_abs' : ∀ ℓ B', B' ∈ Ω'.abs → B'.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsReq B'.absId ℓ)
        (f_pool.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsOut)) ℓ) := by
    intro ℓ B' hB' hc'
    rw [hfold_env.1, hfold_abs]
    have horig : ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.containsLoanShr ℓ = Bool.true := by
      rw [habs_map_eq, List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl, hc'⟩
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hls := (hval_eqs hvl hvu).2.1 ℓ
        rw [hΩ₁] at hB₁; dsimp only [LLBCSharp.State.updateAbsVals] at hB₁
        rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
        by_cases he : B₀.absId = absId
        · have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId :=
            beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
          have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
          simp only [he, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hc' ⊢
          obtain ⟨z, hz, hzc⟩ := hc'
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨A_h, hA_h, hAid_h, ⟨v_r, List.mem_of_getElem? hidx, hls ▸ hzc⟩⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨A_h, hA_h, hAid_h,
              ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
          exact ⟨B₀, hB₀, rfl, hc'⟩
    obtain ⟨B, hB, hBid, hc⟩ := horig
    rw [← hBid]
    exact hshr_abs ℓ B hB hc
  have hsb_nd' : (stateValSymBs Ω').Nodup := by
    have hperm_sb : (stateValSymBs Ω').Perm
        (valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) ++ (stateValSymBs Ω).erase σ) := by
      rw [hval_sb_eq]
      have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
        simpa using (List.perm_cons_erase hσ_mem)
      have h1 : (stateValSymBs Ω_mid).Perm (valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) ++ (stateValSymBs Ω).erase σ) := by
        have hw_c : valAllSymBs w_new = valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) := by
          cases isLeft <;> rfl
        rw [← hw_c]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          rw [hΩ₁]; have hperm := stateValSymBs_set_perm_diff hget hvl hvu
          rw [List.perm_iff_count]; intro s
          have hc1 := List.perm_iff_count.mp hperm s
          have hc3 := List.perm_iff_count.mp h3 s
          simp only [w_new, List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd
          rw [hΩ₁]; have hperm := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
          rw [List.perm_iff_count]; intro s
          have hc1 := List.perm_iff_count.mp hperm s
          have hc3 := List.perm_iff_count.mp h3 s
          simp only [w_new, List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
      exact h1
    rw [hperm_sb.nodup_iff]
    have hnd_er := hsb_nd.erase σ
    have hsub_l : valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) = [σ_new] ∨
        valAllSymBs (LLBCSharp.Val.mkSym σ_new sub_ty) = [] := by
      cases hb : sub_ty.hasBorrows <;> simp [LLBCSharp.Val.mkSym, hb, valAllSymBs]
    have hnotin : σ_new ∉ (stateValSymBs Ω).erase σ := fun hm =>
      hfresh (stateContainsSym_of_mem_stateValSymBs (List.mem_of_mem_erase hm))
    rcases hsub_l with h0 | h0 <;> simp [h0, hnd_er, hnotin]
  refine ⟨hmap_ids ▸ habs_nodup, hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
    fun ℓ hc => hpool_res ℓ ((hstate_props.1 ℓ).mp hc),
    fun ℓ h => by rw [hfold_env.1, hfold_env.2, hfold_abs]; exact hshr_env ℓ ((hstate_props.2.2.2.2.1 ℓ).mp h),
    hshr_abs',
    fun ℓ q hqf => ⟨(hstate_props.2.1 ℓ).mpr (hqt ℓ q hqf).1,
      fun hc => (hqt ℓ q hqf).2.1 ((hstate_props.1 ℓ).mp hc),
      by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ q hqf).2.2⟩,
    fun ℓ hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ hs,
    hval', hagree',
    fun ℓ ℓ_pl hLe =>
      ⟨(hstate_props.2.2.2.1 ℓ).mpr (hL_ext ℓ ℓ_pl hLe).1,
       fun hc => (hL_ext ℓ ℓ_pl hLe).2.1 ((hstate_props.1 ℓ).mp hc),
       fun hc => (hL_ext ℓ ℓ_pl hLe).2.2.1 ((hstate_props.2.2.1 ℓ).mp hc),
       (hL_ext ℓ ℓ_pl hLe).2.2.2⟩,
    hS_ext⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_isBot_false_of_lookup' {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (h : v.lookup vh = some u) (hne : u.isBot = Bool.false) : v.isBot = Bool.false := by
  cases v with
  | bot _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [LLBCSharp.Val.lookup] at h; subst h; simp [LLBCSharp.Val.isBot] at hne
    · rw [LLBCSharp.Val.lookup_prepend] at h; cases δ₀ <;> cases h
  | _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_isBot_false_of_update' {v w v' : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (h : v.update vh w = some v') (hne : w.isBot = Bool.false) : v'.isBot = Bool.false := by
  cases v with
  | bot _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [LLBCSharp.Val.update] at h; subst h; exact hne
    · rw [LLBCSharp.Val.update_prepend] at h; cases δ₀ <;> cases h
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | loanShr _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [LLBCSharp.Val.update] at h; subst h; exact hne
    · rw [LLBCSharp.Val.update_prepend] at h
      cases δ₀ <;> simp only at h <;> try contradiction
      all_goals (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; rfl)
  | lit _ | rawPtr _ _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [LLBCSharp.Val.update] at h; subst h; exact hne
    · rw [LLBCSharp.Val.update_prepend] at h; cases δ₀ <;> cases h

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_list_set_eq {α β : Type} {f : α → List β} {xs : List α} {idx : Nat}
    {x x' : α} (hidx : xs[idx]? = some x) (hf : f x' = f x) :
    (xs.set idx x').flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
      simp [List.set_cons_zero, hf]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hidx
      simp [List.set_cons_succ, ih hidx]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absBorrowMutPayloadOK_lookup_symB {σ : SymId} {τ : Ty} :
    ∀ {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole},
      absBorrowMutPayloadOK v = Bool.true → v.lookup vh = some (.symB σ τ) → False := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _
  | borrowRes _ _ | sym _ _ | ignored _ =>
    intro vh _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | symB _ _ | borrowMut _ _ _ =>
    intro vh hok _; simp [absBorrowMutPayloadOK] at hok
  | pair a b iha ihb =>
    intro vh hok hlk
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> try contradiction
      · exact iha hok.1 hlk
      · exact ihb hok.2 hlk
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> try contradiction
      exact iha hok hlk

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB {σ : SymId} {τ : Ty} :
    ∀ {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole},
      absValNoNestedRef v = Bool.true → v.lookup vh = some (.symB σ τ) →
      valHoleHasBorrowMut vh = Bool.false := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro vh _ hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · rfl
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro vh hok hlk
    simp only [absValNoNestedRef, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; rw [valHoleHasBorrowMut_prepend]
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> try contradiction
      · exact iha hok.1 hlk
      · exact ihb hok.2 hlk
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; rw [valHoleHasBorrowMut_prepend]
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> try contradiction
      exact iha hok hlk
  | borrowMut _ a _ =>
    intro vh hok hlk
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlk
    · rw [LLBCSharp.Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> try contradiction
      exact False.elim (absBorrowMutPayloadOK_lookup_symB hok hlk)

/-- Pure ghost-state + ITree step for `SymEvalStmtITree.expandSymSum`: splits on whether
    the symbolic sum at `h` concretizes to `.inl dv₀` or `.inr dv₁`, updates `OwnStateWith`
    and `ReorgWF`, and advances `applyExpandSymSumITree` to `k₀ ρ₂` or `k₁ ρ₂`. -/
theorem ownStateWith_expandSymSum {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsReq fracsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω Ω_mid₀ Ω_mid₁ : LLBCSharp.State} {ρ : SemEnv Eff}
    {h : LLBCSharp.Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {k₀ k₁ : ContITree Eff R} {Φ_panic : IProp GF} {Ψ : R → IProp GF}
    (hwf : ReorgWF Ω ρ)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd₀ : Ω.update h (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
    (hupd₁ : Ω.update h (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
    LeanDev.ITree.Iris.wpMWith M Φ_panic (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Ψ -∗
    ∃ (isLeft : Bool),
      if isLeft then
        ∃ (S_sym' : SymCtx) (ρ₂ : SemEnv Eff),
          ⌜ReorgWF (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) ρ₂ ∧
            (∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ')⌝ ∗
          OwnStateWith γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) ρ₂ ∗
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k₀ ρ₂) Ψ
      else
        ∃ (S_sym' : SymCtx) (ρ₂ : SemEnv Eff),
          ⌜ReorgWF (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂ ∧
            (∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ')⌝ ∗
          OwnStateWith γt M L S S_sym' uMap bMap fracsEnv loanFracsEnv fracsReq fracsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂ ∗
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k₁ ρ₂) Ψ := by
  have hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁) :=
    .inl (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he => by subst he; exact hfresh₀ (stateContainsSym_of_mem_stateValSymBs hσ_mem)
  have hne₁_σ : σ₁ ≠ σ := fun he => by subst he; exact hfresh₁ (stateContainsSym_of_mem_stateValSymBs hσ_mem)
  iintro Hst Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem,
    %hpool_res, %hshr_env, %hshr_abs, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  have h_inv_tup := And.intro habs_nodup (And.intro hsb_nd (And.intro hsb_dom (And.intro hproj_dom
    (And.intro hls_nodup (And.intro hpool_mem (And.intro hpool_res (And.intro hshr_env (And.intro hshr_abs
    (And.intro hqt (And.intro hS (And.intro hval (And.intro hagree (And.intro hL_ext hS_ext)))))))))))))
  icases OwnAbsList.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  ihave Hprep : iprop(∃ (isLeft : Bool) (sub_llbc : LLBC.Val) (other_llbc_ty : LLBC.Ty)
      (sub_hv : DataVal) (shrOrig : ShrList) (isOwn : Bool),
      ⌜S_sym σ = some (if isLeft then
          (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig
           else .shared (.left sub_llbc other_llbc_ty) shrOrig)
        else
          (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig
           else .shared (.right sub_llbc other_llbc_ty) shrOrig)) ∧
       ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv) ∧
       DataValHasTy sub_hv (eraseTyData (if isLeft then τ₀ else τ₁)) ∧
       (h.insideSharedValue = Bool.true →
         isOwn = Bool.false ∧
         (if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv) ∧
         (if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof) ∧
         SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))⌝ ∗
      let S_sym' := S_sym.put (if isLeft then σ₀ else σ₁)
        (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
      let Ω_out := if isLeft then Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀
        else Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁
      let ρ₁ := ρ.setVar (.sym (if isLeft then σ₀ else σ₁)) sub_hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (if isLeft
                  then wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB
                  else wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω_out.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsList γt M L S S_sym' ρ₂ fracsReq fracsOut Ω_out.abs ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω_out))) $$ [Henv Habs Hsb]
  · cases h_inShr : h.insideSharedValue with
    | false =>
      have hna : h.insideAbs = Bool.false := by
        cases hia : h.insideAbs
        · rfl
        · rw [habsShr hia] at h_inShr; cases h_inShr
      obtain ⟨id₀, v_r, v_r', hr₀, hget, hvl, hvu, hΩ₁_0⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd₀
      obtain ⟨id₁, _, v_r'₁, hr₁, hget₁, hvl₁, hvu₁, hΩ₁_1⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd₁
      have hid_eq : id₁ = id₀ := by rw [hr₀] at hr₁; cases hr₁; rfl
      subst id₁
      rw [hget] at hget₁; cases hget₁
      rw [hvl] at hvl₁; cases hvl₁
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      ihave Hsub_pure : iprop(⌜∃ shrOrig_e, ρ.vars.lookup? (.sym σ) = some hu ∧
          S_sym σ = some (.owned u_llbc shrOrig_e) ∧ SymTyMatchesOwn (Ty.sum τ₀ τ₁) u_llbc hu ∧
          SymShrTokMatch shrOrig_e (symShrLeaves (Ty.sum τ₀ τ₁) u_llbc hu) ∧
          u_llbc.sizeof = (Ty.sum τ₀ τ₁).sizeof ∧ fb_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ ∗
          OwnValLoanFrac γt L S ρ.vars fb_u fl_u (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym) $$ [Hsub]
      · dsimp only [OwnValLoanFrac]; icases Hsub with ⟨%shrOrig_e, %hp⟩
        isplitl []; · ipureintro; exact ⟨shrOrig_e, hp⟩
        · iexists shrOrig_e; ipureintro; exact hp
      icases Hsub_pure with ⟨⟨%shrOrig_e, %hρ_σ, %hS_σ_e, %hm_own, %htok_e, _, %hfb_u, %hfl_u⟩, Hsub⟩
      cases hm_own with
      | @left _ _ v₀ τ₁_llbc hv₀ hm₀ hsz₁ =>
        icases OwnValLoanFrac.expandSymSum_left (σ₀ := σ₀) $$ Hsub with
          ⟨%shrOrig, ⟨%hS_σ, _, _, _, _, _⟩, Hleft_vf⟩
        have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ
        icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
        ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]
        · istop; dsimp only [SymReal.shrOrig]; exact .rfl
        have hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
            τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig τ₀' v₀ := by
          intro τ₀' τ₁' R_p hm_p hnc
          rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
          have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.sum τ₀ τ₁) hsymB_τ (.sum τ₀' τ₁') R_p hp_in
          cases heq_p with | sum heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_own hm₀ heq₀ hnc shrOrig
        iexists Bool.true, v₀, τ₁_llbc, hv₀, shrOrig, Bool.true
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₀.valHasType, fun hc => by cases hc⟩
        iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
        let S_sym' : SymCtx := S_sym.put σ₀ (.owned v₀ shrOrig)
        have hS₀ : S_sym' σ₀ = some (.owned v₀ shrOrig) := by simp [S_sym']
        have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
          have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
          have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
          simp [S_sym', hns₀]
        have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
            ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
        have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          simp [S_sym', hne₀]
        have hρ_left_vars : ρ₂.vars = ρ.vars.set (.sym σ₀) hv₀ := by
          rw [hρ₂_vars]; rfl
        irevert Hleft_vf; rw [← hρ_left_vars]; iintro Hleft_vf
        icases Hclose_vf $$ %L %S %ρ₂.vars %S_sym' %(.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) %(.left v₀ τ₁_llbc) %(.inl hv₀)
            %FracMap.empty %FracMap.empty %v_r'
            %⟨hvu, (fun _ _ => rfl), (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hleft_vf with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
        have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
        subst hv'
        rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
        have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
        have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
        ihave Hvf'' : OwnValLoanFrac γt L S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym' $$ [Hvf']
        · rw [← hfb_id, ← hfl_id]; iexact Hvf'
        ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
        · iapply (OwnIdEntry_equiv id₀ v_r').mpr
          iexists v_llbc, hv_r
          isplitl []
          · ipureintro
            refine ⟨hloc ▸ hvar, fun hn => False.elim (by
              have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
              simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
            have hρ_id := hρ_r (val_isBot_false_of_lookup' hvl rfl)
            rw [hρ₂_vars]; cases id₀ <;>
              simp [identKey] at hρ_id ⊢ <;> simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_id]
          · isplitl [Hpt]
            · rw [hloc]; iexact Hpt
            · iexact Hvf''
        ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
            OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
        · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            by_cases hne_id : id' = id₀
            · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              have hg' : Ω id' = some w' := by
                show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [S_sym', hne₀]) $$ Hrest
        isplitl [Hid' Hrest']
        · simp only [↓reduceIte]; rw [hΩ₁_0]; dsimp only [LLBCSharp.State.expandSymSumLeftProjs, LLBCSharp.State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
          isplitl [Hid']; · iexact Hid'
          · iexact Hrest'
        isplitl [Habs]
        · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs]; rw [hΩ₁_0]; dsimp only [LLBCSharp.State.set]
          dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
            have hB := List.mem_of_getElem? hgetB
            have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
              hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
            have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
              hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
            have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
              have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp,
                  (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              simp [S_sym', hne₀]
            by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
            · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
              have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB) := by
                have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
              have hwf_p := StateProjWF.preserves_expandSymSumLeft hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                hwf.projWF hlook hfresh₀ hupd₀ huniq
              have hB' : B.expandSymSumLeft σ σ₀ τ₀ ∈ (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
                dsimp only [LLBCSharp.State.expandSymSumLeftProjs]; rw [List.mem_map]
                exact ⟨B, by rw [hΩ₁_0]; exact hB, rfl⟩
              exact OwnAbsEntry.expandSymSumLeft (shr₀ := shrOrig) (isOwn := Bool.true)
                hS_σ ⟨.owned v₀ shrOrig, hS₀, rfl, rfl⟩
                hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ
                (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                hbk hbk'
            · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                Bool.eq_false_iff.mpr hany
              rw [RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans B σ σ₀ τ₀ hany_f]
              have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
              refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
              simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
              obtain ⟨p, hp, hps⟩ := hc
              have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
              subst hps_id
              have hne_σ : p.symId ≠ σ := fun he => by
                cases p with
                | projLoans s t r' =>
                  simp only [AbsProj.symId] at he
                  have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                  simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [AbsProj.containsSym] at hps
              exact hS_other p hp hne_σ) $$ Habs
        · simp only [↓reduceIte]
          rw [stateValSymBs_expandSymSumLeftProjs, hΩ₁_0]
          have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
              (valAllSymBs (LLBCSharp.Val.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_set_perm_diff hget hvl hvu
            have h2 : valAllSymBs (.symB σ (.sum τ₀ τ₁)) = [σ] := rfl
            rw [h2] at h1
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
              simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
            omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          isplitl [Htok₀]
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
      | @right _ _ v₁ τ₀_llbc hv₁ hm₁ hsz₀ =>
        icases OwnValLoanFrac.expandSymSum_right (σ₁ := σ₁) $$ Hsub with
          ⟨%shrOrig, ⟨%hS_σ, _, _, _, _, _⟩, Hright_vf⟩
        have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ
        icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
        ihave Htok₁ : symRawShrTokBag γt shrOrig $$ [Htok_σ]
        · istop; dsimp only [SymReal.shrOrig]; exact .rfl
        have hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
            τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig τ₁' v₁ := by
          intro τ₀' τ₁' R_p hm_p hnc
          rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
          have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.sum τ₀ τ₁) hsymB_τ (.sum τ₀' τ₁') R_p hp_in
          cases heq_p with | sum _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_own hm₁ heq₁ hnc shrOrig
        iexists Bool.false, v₁, τ₀_llbc, hv₁, shrOrig, Bool.true
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₁.valHasType, fun hc => by cases hc⟩
        iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
        let S_sym' : SymCtx := S_sym.put σ₁ (.owned v₁ shrOrig)
        have hS₁ : S_sym' σ₁ = some (.owned v₁ shrOrig) := by simp [S_sym']
        have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
          have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
          have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
          simp [S_sym', hns₁]
        have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
            ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁]
        have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          simp [S_sym', hne₁]
        have hρ_right_vars : ρ₂.vars = ρ.vars.set (.sym σ₁) hv₁ := by
          rw [hρ₂_vars]; rfl
        irevert Hright_vf; rw [← hρ_right_vars]; iintro Hright_vf
        icases Hclose_vf $$ %L %S %ρ₂.vars %S_sym' %(.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) %(.right v₁ τ₀_llbc) %(.inr hv₁)
            %FracMap.empty %FracMap.empty %v_r'₁
            %⟨hvu₁, (fun _ _ => rfl), (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hright_vf with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
        have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
        subst hv'
        rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
        have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
        have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
        ihave Hvf'' : OwnValLoanFrac γt L S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r'₁ v_llbc hv_r S_sym' $$ [Hvf']
        · rw [← hfb_id, ← hfl_id]; iexact Hvf'
        ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r'₁ $$ [Hpt Hvf'']
        · iapply (OwnIdEntry_equiv id₀ v_r'₁).mpr
          iexists v_llbc, hv_r
          isplitl []
          · ipureintro
            refine ⟨hloc ▸ hvar, fun hn => False.elim (by
              have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
              simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
            have hρ_id := hρ_r (val_isBot_false_of_lookup' hvl rfl)
            rw [hρ₂_vars]; cases id₀ <;>
              simp [identKey] at hρ_id ⊢ <;> simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_id]
          · isplitl [Hpt]
            · rw [hloc]; iexact Hpt
            · iexact Hvf''
        ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
            OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
        · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            by_cases hne_id : id' = id₀
            · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              have hg' : Ω id' = some w' := by
                show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [S_sym', hne₁]) $$ Hrest
        isplitl [Hid' Hrest']
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hΩ₁_1]; dsimp only [LLBCSharp.State.expandSymSumRightProjs, LLBCSharp.State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r'₁)).2
          isplitl [Hid']; · iexact Hid'
          · iexact Hrest'
        isplitl [Habs]
        · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs]; rw [hΩ₁_1]; dsimp only [LLBCSharp.State.set]
          dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
            have hB := List.mem_of_getElem? hgetB
            have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
              hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
            have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
              hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
            have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
              have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp,
                  (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
              simp [S_sym', hne₁]
            by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
            · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
              have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB) := by
                have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
              have hwf_p := StateProjWF.preserves_expandSymSumRight hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                hwf.projWF hlook hfresh₁ hupd₁ huniq
              have hB' : B.expandSymSumRight σ σ₁ τ₁ ∈ (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁).abs := by
                dsimp only [LLBCSharp.State.expandSymSumRightProjs]; rw [List.mem_map]
                exact ⟨B, by rw [hΩ₁_1]; exact hB, rfl⟩
              exact OwnAbsEntry.expandSymSumRight (shr₁ := shrOrig) (isOwn := Bool.true)
                hS_σ ⟨.owned v₁ shrOrig, hS₁, rfl, rfl⟩
                hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₁_σ
                (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                hbk hbk'
            · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                Bool.eq_false_iff.mpr hany
              rw [RegionAbs.expandSymSumRight_eq_self_of_no_projLoans B σ σ₁ τ₁ hany_f]
              have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
              refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
              simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
              obtain ⟨p, hp, hps⟩ := hc
              have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
              subst hps_id
              have hne_σ : p.symId ≠ σ := fun he => by
                cases p with
                | projLoans s t r' =>
                  simp only [AbsProj.symId] at he
                  have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                  simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [AbsProj.containsSym] at hps
              exact hS_other p hp hne_σ) $$ Habs
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [stateValSymBs_expandSymSumRightProjs, hΩ₁_1]
          have hperm : (stateValSymBs (Ω.set id₀ v_r'₁)).Perm
              (valAllSymBs (LLBCSharp.Val.mkSym σ₁ τ₁) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_set_perm_diff hget hvl hvu₁
            have h2 : valAllSymBs (.symB σ (.sum τ₀ τ₁)) = [σ] := rfl
            rw [h2] at h1
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
              simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
            omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          isplitl [Htok₁]
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, v_shr, vh_sub, hfind, hvl_s⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, _, _, hvm⟩ := hval ℓ_shr v_shr hfind
      obtain ⟨u_llbc, hu_shr, _, _, hvm_u⟩ := ValMatchesLLBCShr.lookup hvl_s hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_shr, htok_shr, _⟩
      have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ
      icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]
      · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      cases hm_shr with
      | @left _ _ v₀ τ₁_llbc hv₀ hm₀ hsz₁ =>
        have htok₀ : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀) := by
          simpa [symShrLeaves] using htok_shr
        have hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
            τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig τ₀' v₀ := by
          intro τ₀' τ₁' R_p hm_p hnc
          rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
          have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.sum τ₀ τ₁) hsymB_τ (.sum τ₀' τ₁') R_p hp_in
          cases heq_p with | sum heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_shr hm₀ heq₀ hnc shrOrig
        iexists Bool.true, v₀, τ₁_llbc, hv₀, shrOrig, Bool.false
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₀.valHasType, fun _ => ⟨rfl, hm₀, hsz₁, htok₀⟩⟩
        iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
        let S_sym' : SymCtx := S_sym.put σ₀ (.shared v₀ shrOrig)
        have hS₀ : S_sym' σ₀ = some (.shared v₀ shrOrig) := by simp [S_sym']
        have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
          have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
          have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
          simp [S_sym', hns₀]
        have hρ₀_var : ρ₂.vars.lookup? (.sym σ₀) = some hv₀ := by
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁_0⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd₀
          have hvh_in : (holeToValHole h).insideSharedValue = Bool.true := by
            rw [holeToValHole_insideSharedValue]; exact h_inShr
          have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
          icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
            ⟨Hid, Hrest⟩
          have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
              ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
            have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
            rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
          have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
            have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
            simp [S_sym', hne₀]
          ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
          · have hfe_id : fracsEnv id₀ =
                (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
              simp [FracMap.empty_add]
            iapply (OwnIdEntry.congr_frac
              (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
              hfe_id rfl)
            iapply (OwnIdEntry.update_at_shared_hole (γt := γt) (L' := L) (S' := S)
              (uMap := uMap) (bMap := bMap) (fracs := fracsEnv) (loanFracs := loanFracsEnv) (id := id₀)
              (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
              hvl hvu hvh_in
              (by rw [val_isBot_false_of_update' hvu (by unfold LLBCSharp.Val.mkSym; split <;> rfl),
                      val_isBot_false_of_lookup' hvl rfl])
              (fun hno => False.elim (by
                have hnv := valHasNoBorrowMutAndLoans_of_lookup hno hvl
                simp [valHasNoBorrowMutAndLoans] at hnv))
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun _ _ => rfl) (fun _ _ => rfl) hρ_id_vars hS_id_sym
              (fun {q_amb a f_b f_l u_llbc hu} => by
                iintro ⟨Hsp, _⟩
                iapply (OwnShrPayload.expandSymSum_left hρ_σ hS_σ hm₀ hsz₁ htok₀ hρ₀_var hS₀) $$ Hsp))
            · isplitl [Hid]; · iexact Hid
              · ipureintro; trivial
          ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
              OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
          · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
              by_cases hne_id : id' = id₀
              · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
                have hg' : Ω id' = some w' := by
                  show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
                refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                  (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                  (fun σ' hc => by
                    have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
                exact OwnIdEntry.congr_symCtx fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  simp [S_sym', hne₀]) $$ Hrest
          isplitl [Hid' Hrest']
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hΩ₁_0]; dsimp only [LLBCSharp.State.expandSymSumLeftProjs, LLBCSharp.State.set]
            iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
            isplitl [Hid']; · iexact Hid'
            · iexact Hrest'
          isplitl [Habs]
          · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs]; rw [hΩ₁_0]; dsimp only [LLBCSharp.State.set]
            dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
            iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
                hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
              have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
                hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
              have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
                have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨p, hp,
                    (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
                simp [S_sym', hne₀]
              by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
              · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
                have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB) := by
                  have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
                have hwf_p := StateProjWF.preserves_expandSymSumLeft hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                  hwf.projWF hlook hfresh₀ hupd₀ huniq
                have hB' : B.expandSymSumLeft σ σ₀ τ₀ ∈ (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
                  dsimp only [LLBCSharp.State.expandSymSumLeftProjs]; rw [List.mem_map]
                  exact ⟨B, by rw [hΩ₁_0]; exact hB, rfl⟩
                exact OwnAbsEntry.expandSymSumLeft (shr₀ := shrOrig) (isOwn := Bool.false)
                  hS_σ ⟨.shared v₀ shrOrig, hS₀, rfl, rfl⟩
                  hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                  hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                  hbk hbk'
              · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                  Bool.eq_false_iff.mpr hany
                rw [RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans B σ σ₀ τ₀ hany_f]
                have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                  have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
                simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                obtain ⟨p, hp, hps⟩ := hc
                have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                subst hps_id
                have hne_σ : p.symId ≠ σ := fun he => by
                  cases p with
                  | projLoans s t r' =>
                    simp only [AbsProj.symId] at he
                    have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                    simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                  | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                  | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                    simp [AbsProj.containsSym] at hps
                exact hS_other p hp hne_σ) $$ Habs
          · simp only [↓reduceIte]
            rw [stateValSymBs_expandSymSumLeftProjs, hΩ₁_0]
            have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
                (valAllSymBs (LLBCSharp.Val.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
              have h1 := stateValSymBs_set_perm_diff hget hvl hvu
              have h2 : valAllSymBs (.symB σ (.sum τ₀ τ₁)) = [σ] := rfl
              rw [h2] at h1
              have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
                simpa using (List.perm_cons_erase hσ_mem)
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp h1 s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
              omega
            iapply (symRawShrBagOf_perm hperm.symm)
            iapply (symRawShrBagOf_append _ _).mpr
            simp only [Bool.false_eq_true, ↓reduceIte]
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁_0⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd₀
          have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId :=
            beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
          have hnb_path : valHoleHasBorrowMut (holeToValHole h) = Bool.false :=
            valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB
              (hwf.noNestedRef.2 A_h hA_h v_r (List.mem_of_getElem? hidx)) hvl
          have hw_nls : ∀ ℓ, (LLBCSharp.Val.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁).containsLoanShr ℓ = Bool.false := fun _ => by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_nbr : ∀ ℓ, (LLBCSharp.Val.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁).containsBorrowShrRes ℓ = Bool.false := fun _ => by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_lm : activeLoanMutTys (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_bm : activeBorrowMutTys (.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁) = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_lmd : (LLBCSharp.Val.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁).activeLoansMutData = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_bmd : (LLBCSharp.Val.left (LLBCSharp.Val.mkSym σ₀ τ₀) τ₁).activeBorrowsMutData = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v, hls_v, htr_v, hbr_v⟩ :=
            Val.update_insideSharedValue_props (fun _ => rfl) hw_nls (fun _ => rfl)
              rfl hw_lm rfl hw_bm rfl hw_lmd rfl hw_bmd hvl hvu hnb_path
          have hset_any_eq : ∀ (P : LLBCSharp.Val → Bool), (∀ _ : Unit, P v_r' = P v_r) →
              (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
                exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
                exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; have : z = v_r := by
                  have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
                  rw [hidx] at hg; cases hg; rfl
                subst this
                exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
                  by simpa [hP ()] using hpz⟩
              · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
                  rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
          have hbr_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ =
              A_h.containsBorrowShrRes ℓ := fun ℓ =>
            hset_any_eq (·.containsBorrowShrRes ℓ) (fun _ => (hbr_v ℓ).trans (by simp [hw_nbr ℓ]))
          have hls_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ =
              A_h.containsLoanShr ℓ := fun ℓ =>
            hset_any_eq (·.containsLoanShr ℓ) (fun _ => hls_v ℓ)
          have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
              regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h :=
            ⟨flatMap_list_set_eq hidx hlmd_v, flatMap_list_set_eq hidx hlm_v⟩
          have hbor_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).borrowsMutData = A_h.borrowsMutData ∧
              regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsBorrowMutTys A_h :=
            ⟨flatMap_list_set_eq hidx hbmd_v, flatMap_list_set_eq hidx hbm_v⟩
          have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
            intro ℓ_s p ℓ' ⟨z, hz, hzt⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
              exact ⟨v_r, List.mem_of_getElem? hidx, (htr_v ℓ_s p ℓ').mp hzt⟩
            · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
              exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
          have hin_A_eq : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).inSlotData = A_h.inSlotData := by
            simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_A.1]
          isplitl [Henv]
          · simp only [↓reduceIte]; rw [hΩ₁_0]; dsimp only [LLBCSharp.State.expandSymSumLeftProjs, LLBCSharp.State.updateAbsVals]
            iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
              have hg' : Ω id' = some w' := hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [hne₀]) $$ Henv
          isplitl [Habs]
          · simp only [↓reduceIte, LLBCSharp.State.expandSymSumLeftProjs]; rw [hΩ₁_0]
            dsimp only [LLBCSharp.State.updateAbsVals, OwnAbsList]
            rw [BI.BigSepL.bigSepL_map, BI.BigSepL.bigSepL_map]
            iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
                hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
              have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
                hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
              have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
                have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (Or.inr ⟨B, hB, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨p, hp,
                    (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
                simp [S_sym', hne₀]
              have hwf_p := StateProjWF.preserves_expandSymSumLeft hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                hwf.projWF hlook hfresh₀ hupd₀ huniq
              by_cases hBid : B.absId = absId
              · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (hBid.trans hAid_h.symm)
                subst B
                have hbeq : (A_h.absId == absId) = Bool.true := beq_iff_eq.mpr hBid
                simp only [hbeq, ↓reduceIte]
                let A_mid : RegionAbs := { A_h with vals := A_h.vals.set idx v_r' }
                have hstep1 : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A_h.absId) (fracsOut A_h.absId) A_h ⊢
                    OwnAbsEntry γt M L S S_sym ρ (fracsReq A_mid.absId) (fracsOut A_mid.absId) A_mid :=
                  OwnAbsEntry.update_insideSharedValue_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                    rfl hmut_A hbor_A hbr_A hls_A htrip_A
                have hB' : A_mid.expandSymSumLeft σ σ₀ τ₀ ∈ (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
                  dsimp only [LLBCSharp.State.expandSymSumLeftProjs]; rw [List.mem_map]; refine ⟨A_mid, ?_, rfl⟩
                  rw [hΩ₁_0]; exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hBid, A_mid]⟩
                by_cases hany : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
                · obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_h hA_h)
                  have hbk' : ρ₂.getBack A_mid.absId = some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ A_mid backA) := by
                    have hb2 := hρ₂_back A_h hA_h; simp only [hany, ↓reduceIte, hbk] at hb2
                    rwa [wrapBackExpandSumLeft_congr_inSlotData hin_A_eq rfl]
                  have hres := hstep1.trans (OwnAbsEntry.expandSymSumLeft (shr₀ := shrOrig) (isOwn := Bool.false)
                    hS_σ ⟨.shared v₀ shrOrig, hS₀, rfl, rfl⟩
                    hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions A_h hA_h σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                    hno_pb hno_kp (hin_A_eq ▸ hwf.projWF.inSlotNodup A_h hA_h) (hwf_p.inSlotNodup _ hB') hne₀_σ
                    (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨A_h, hA_h, hp⟩) hnc)
                    hbk hbk')
                  simpa [A_mid] using hres
                · have hany_f : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                    Bool.eq_false_iff.mpr hany
                  have hhexp : A_mid.expandSymSumLeft σ σ₀ τ₀ = A_mid :=
                    RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans A_mid σ σ₀ τ₀ hany_f
                  have hbk_eq : ρ₂.getBack A_mid.absId = ρ.getBack A_mid.absId := by
                    have hb2 := hρ₂_back A_h hA_h; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                  have hres := hstep1.trans ((OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
                    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                    obtain ⟨p, hp, hps⟩ := hc
                    have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                    subst hps_id
                    have hne_σ : p.symId ≠ σ := fun he => by
                      cases p with
                      | projLoans s t r' =>
                        simp only [AbsProj.symId] at he
                        have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                        simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                      | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                      | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                        simp [AbsProj.containsSym] at hps
                    exact hS_other p hp hne_σ))
                  simpa [A_mid, hhexp] using hres
              · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
                by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
                · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
                  have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB) := by
                    have hb2 := hρ₂_back B hB; simp only [hany, ↓reduceIte, hbk] at hb2; exact hb2
                  have hB' : B.expandSymSumLeft σ σ₀ τ₀ ∈ (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
                    dsimp only [LLBCSharp.State.expandSymSumLeftProjs]; rw [List.mem_map]; refine ⟨B, ?_, rfl⟩
                    rw [hΩ₁_0]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBid]⟩
                  exact OwnAbsEntry.expandSymSumLeft (shr₀ := shrOrig) (isOwn := Bool.false)
                    hS_σ ⟨.shared v₀ shrOrig, hS₀, rfl, rfl⟩
                    hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                    hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₀_σ
                    (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                    hbk hbk'
                · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                    Bool.eq_false_iff.mpr hany
                  rw [RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans B σ σ₀ τ₀ hany_f]
                  have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                    have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                  refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
                  simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                  obtain ⟨p, hp, hps⟩ := hc
                  have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                  subst hps_id
                  have hne_σ : p.symId ≠ σ := fun he => by
                    cases p with
                    | projLoans s t r' =>
                      simp only [AbsProj.symId] at he
                      have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                      simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                    | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                    | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                      simp [AbsProj.containsSym] at hps
                  exact hS_other p hp hne_σ) $$ Habs
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [stateValSymBs_expandSymSumLeftProjs, hΩ₁_0]
            have hperm : (stateValSymBs (Ω.updateAbsVals absId (A_h.vals.set idx v_r'))).Perm
                (valAllSymBs (LLBCSharp.Val.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
              have h1 := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
              have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
                simpa using (List.perm_cons_erase hσ_mem)
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp h1 s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
              omega
            iapply (symRawShrBagOf_perm hperm.symm)
            iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
      | @right _ _ v₁ τ₀_llbc hv₁ hm₁ hsz₀ =>
        have htok₁ : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁) := by
          simpa [symShrLeaves] using htok_shr
        have hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
            τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig τ₁' v₁ := by
          intro τ₀' τ₁' R_p hm_p hnc
          rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
          have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.sum τ₀ τ₁) hsymB_τ (.sum τ₀' τ₁') R_p hp_in
          cases heq_p with | sum _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_shr hm₁ heq₁ hnc shrOrig
        iexists Bool.false, v₁, τ₀_llbc, hv₁, shrOrig, Bool.false
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₁.valHasType, fun _ => ⟨rfl, hm₁, hsz₀, htok₁⟩⟩
        iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
        let S_sym' : SymCtx := S_sym.put σ₁ (.shared v₁ shrOrig)
        have hS₁ : S_sym' σ₁ = some (.shared v₁ shrOrig) := by simp [S_sym']
        have hS_old_erase : ∀ σ' ∈ (stateValSymBs Ω).erase σ, S_sym' σ' = S_sym σ' := fun σ' hm' => by
          have hmem_orig : σ' ∈ stateValSymBs Ω := List.mem_of_mem_erase hm'
          have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs hmem_orig)
          simp [S_sym', hns₁]
        have hρ₁_var : ρ₂.vars.lookup? (.sym σ₁) = some hv₁ := by
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁_1⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd₁
          have hvh_in : (holeToValHole h).insideSharedValue = Bool.true := by
            rw [holeToValHole_insideSharedValue]; exact h_inShr
          have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
          icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
            ⟨Hid, Hrest⟩
          have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
              ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
            have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
            rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁]
          have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
            have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
            simp [S_sym', hne₁]
          ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
          · have hfe_id : fracsEnv id₀ =
                (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
              simp [FracMap.empty_add]
            iapply (OwnIdEntry.congr_frac
              (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
              hfe_id rfl)
            iapply (OwnIdEntry.update_at_shared_hole (γt := γt) (L' := L) (S' := S)
              (uMap := uMap) (bMap := bMap) (fracs := fracsEnv) (loanFracs := loanFracsEnv) (id := id₀)
              (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
              hvl hvu hvh_in
              (by rw [val_isBot_false_of_update' hvu (by unfold LLBCSharp.Val.mkSym; split <;> rfl),
                      val_isBot_false_of_lookup' hvl rfl])
              (fun hno => False.elim (by
                have hnv := valHasNoBorrowMutAndLoans_of_lookup hno hvl
                simp [valHasNoBorrowMutAndLoans] at hnv))
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun _ _ => rfl) (fun _ _ => rfl) hρ_id_vars hS_id_sym
              (fun {q_amb a f_b f_l u_llbc hu} => by
                iintro ⟨Hsp, _⟩
                iapply (OwnShrPayload.expandSymSum_right hρ_σ hS_σ hm₁ hsz₀ htok₁ hρ₁_var hS₁) $$ Hsp))
            · isplitl [Hid]; · iexact Hid
              · ipureintro; trivial
          ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
              OwnIdEntry (GF := GF) γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
          · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
              by_cases hne_id : id' = id₀
              · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
                have hg' : Ω id' = some w' := by
                  show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
                refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                  (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                  (fun σ' hc => by
                    have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁])).trans ?_
                exact OwnIdEntry.congr_symCtx fun σ' hc => by
                  have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  simp [S_sym', hne₁]) $$ Hrest
          isplitl [Hid' Hrest']
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hΩ₁_1]; dsimp only [LLBCSharp.State.expandSymSumRightProjs, LLBCSharp.State.set]
            iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
            isplitl [Hid']; · iexact Hid'
            · iexact Hrest'
          isplitl [Habs]
          · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs]; rw [hΩ₁_1]; dsimp only [LLBCSharp.State.set]
            dsimp only [OwnAbsList]; rw [BI.BigSepL.bigSepL_map]
            iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
                hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
              have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
                hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
              have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
                have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨p, hp,
                  (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
                simp [S_sym', hne₁]
              by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
              · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
                have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB) := by
                  have hb2 := hρ₂_back B hB; simp only [hany, Bool.false_eq_true, ↓reduceIte, hbk] at hb2; exact hb2
                have hwf_p := StateProjWF.preserves_expandSymSumRight hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                  hwf.projWF hlook hfresh₁ hupd₁ huniq
                have hB' : B.expandSymSumRight σ σ₁ τ₁ ∈ (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁).abs := by
                  dsimp only [LLBCSharp.State.expandSymSumRightProjs]; rw [List.mem_map]
                  exact ⟨B, by rw [hΩ₁_1]; exact hB, rfl⟩
                exact OwnAbsEntry.expandSymSumRight (shr₁ := shrOrig) (isOwn := Bool.false)
                  hS_σ ⟨.shared v₁ shrOrig, hS₁, rfl, rfl⟩
                  hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                  hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₁_σ
                  (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                  hbk hbk'
              · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                  Bool.eq_false_iff.mpr hany
                rw [RegionAbs.expandSymSumRight_eq_self_of_no_projLoans B σ σ₁ τ₁ hany_f]
                have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                  have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
                simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                obtain ⟨p, hp, hps⟩ := hc
                have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                subst hps_id
                have hne_σ : p.symId ≠ σ := fun he => by
                  cases p with
                  | projLoans s t r' =>
                    simp only [AbsProj.symId] at he
                    have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                    simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                  | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                  | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                    simp [AbsProj.containsSym] at hps
                exact hS_other p hp hne_σ) $$ Habs
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [stateValSymBs_expandSymSumRightProjs, hΩ₁_1]
            have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
                (valAllSymBs (LLBCSharp.Val.mkSym σ₁ τ₁) ++ (stateValSymBs Ω).erase σ) := by
              have h1 := stateValSymBs_set_perm_diff hget hvl hvu
              have h2 : valAllSymBs (.symB σ (.sum τ₀ τ₁)) = [σ] := rfl
              rw [h2] at h1
              have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
                simpa using (List.perm_cons_erase hσ_mem)
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp h1 s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
              omega
            iapply (symRawShrBagOf_perm hperm.symm)
            iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁_1⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd₁
          have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId :=
            beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
          have hnb_path : valHoleHasBorrowMut (holeToValHole h) = Bool.false :=
            valHoleHasBorrowMut_false_of_absValNoNestedRef_lookup_symB
              (hwf.noNestedRef.2 A_h hA_h v_r (List.mem_of_getElem? hidx)) hvl
          have hw_nls : ∀ ℓ, (LLBCSharp.Val.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀).containsLoanShr ℓ = Bool.false := fun _ => by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_nbr : ∀ ℓ, (LLBCSharp.Val.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀).containsBorrowShrRes ℓ = Bool.false := fun _ => by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_lm : activeLoanMutTys (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_bm : activeBorrowMutTys (.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀) = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_lmd : (LLBCSharp.Val.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀).activeLoansMutData = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          have hw_bmd : (LLBCSharp.Val.right (LLBCSharp.Val.mkSym σ₁ τ₁) τ₀).activeBorrowsMutData = [] := by
            unfold LLBCSharp.Val.mkSym; split <;> rfl
          obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v, hls_v, htr_v, hbr_v⟩ :=
            Val.update_insideSharedValue_props (fun _ => rfl) hw_nls (fun _ => rfl)
              rfl hw_lm rfl hw_bm rfl hw_lmd rfl hw_bmd hvl hvu hnb_path
          have hset_any_eq : ∀ (P : LLBCSharp.Val → Bool), (∀ _ : Unit, P v_r' = P v_r) →
              (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
                exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
                exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
            · rintro ⟨z, hz, hpz⟩
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; have : z = v_r := by
                  have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
                  rw [hidx] at hg; cases hg; rfl
                subst this
                exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
                  by simpa [hP ()] using hpz⟩
              · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by
                  rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
          have hbr_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ =
              A_h.containsBorrowShrRes ℓ := fun ℓ =>
            hset_any_eq (·.containsBorrowShrRes ℓ) (fun _ => (hbr_v ℓ).trans (by simp [hw_nbr ℓ]))
          have hls_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ =
              A_h.containsLoanShr ℓ := fun ℓ =>
            hset_any_eq (·.containsLoanShr ℓ) (fun _ => hls_v ℓ)
          have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
              regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h :=
            ⟨flatMap_list_set_eq hidx hlmd_v, flatMap_list_set_eq hidx hlm_v⟩
          have hbor_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).borrowsMutData = A_h.borrowsMutData ∧
              regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsBorrowMutTys A_h :=
            ⟨flatMap_list_set_eq hidx hbmd_v, flatMap_list_set_eq hidx hbm_v⟩
          have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
            intro ℓ_s p ℓ' ⟨z, hz, hzt⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
              exact ⟨v_r, List.mem_of_getElem? hidx, (htr_v ℓ_s p ℓ').mp hzt⟩
            · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
              exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
          have hin_A_eq : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).inSlotData = A_h.inSlotData := by
            simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_A.1]
          isplitl [Henv]
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hΩ₁_1]; dsimp only [LLBCSharp.State.expandSymSumRightProjs, LLBCSharp.State.updateAbsVals]
            iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
              have hg' : Ω id' = some w' := hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [hne₁]) $$ Henv
          isplitl [Habs]
          · simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.expandSymSumRightProjs]; rw [hΩ₁_1]
            dsimp only [LLBCSharp.State.updateAbsVals, OwnAbsList]
            rw [BI.BigSepL.bigSepL_map, BI.BigSepL.bigSepL_map]
            iapply (BI.BigSepL.bigSepL_mono fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
                hwf.projWF.noProjBorrowsInValSymBs B hB σ τ' R_p hp hσ_mem
              have hno_kp : ∀ ℓ' τ', AbsProj.keyPres ℓ' σ τ' ∈ B.projs → False := fun ℓ' τ' hp =>
                hwf.projWF.noKeyPresInValSymBs B hB ℓ' σ τ' hp hσ_mem
              have hS_other : ∀ p ∈ B.projs, p.symId ≠ σ → S_sym' p.symId = S_sym p.symId := fun p hp _ => by
                have hne₁ : p.symId ≠ σ₁ := fun he => hfresh₁ (Or.inr ⟨B, hB, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨p, hp,
                  (AbsProj.containsSym_iff_symId_of_not_pending (hwf.noPendingProjs B hB p hp)).mpr he.symm⟩⟩)
                simp [S_sym', hne₁]
              have hwf_p := StateProjWF.preserves_expandSymSumRight hwf.wf.allUniqueAbs hwf.wf.uniqueSym
                hwf.projWF hlook hfresh₁ hupd₁ huniq
              by_cases hBid : B.absId = absId
              · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (hBid.trans hAid_h.symm)
                subst B
                have hbeq : (A_h.absId == absId) = Bool.true := beq_iff_eq.mpr hBid
                simp only [hbeq, ↓reduceIte]
                let A_mid : RegionAbs := { A_h with vals := A_h.vals.set idx v_r' }
                have hstep1 : OwnAbsEntry (GF := GF) γt M L S S_sym ρ (fracsReq A_h.absId) (fracsOut A_h.absId) A_h ⊢
                    OwnAbsEntry γt M L S S_sym ρ (fracsReq A_mid.absId) (fracsOut A_mid.absId) A_mid :=
                  OwnAbsEntry.update_insideSharedValue_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                    rfl hmut_A hbor_A hbr_A hls_A htrip_A
                have hB' : A_mid.expandSymSumRight σ σ₁ τ₁ ∈ (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁).abs := by
                  dsimp only [LLBCSharp.State.expandSymSumRightProjs]; rw [List.mem_map]; refine ⟨A_mid, ?_, rfl⟩
                  rw [hΩ₁_1]; exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hBid, A_mid]⟩
                by_cases hany : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
                · obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks A_h hA_h)
                  have hbk' : ρ₂.getBack A_mid.absId = some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ A_mid backA) := by
                    have hb2 := hρ₂_back A_h hA_h; simp only [hany, Bool.false_eq_true, ↓reduceIte, hbk] at hb2
                    rwa [wrapBackExpandSumRight_congr_inSlotData hin_A_eq rfl]
                  have hres := hstep1.trans (OwnAbsEntry.expandSymSumRight (shr₁ := shrOrig) (isOwn := Bool.false)
                    hS_σ ⟨.shared v₁ shrOrig, hS₁, rfl, rfl⟩
                    hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions A_h hA_h σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                    hno_pb hno_kp (hin_A_eq ▸ hwf.projWF.inSlotNodup A_h hA_h) (hwf_p.inSlotNodup _ hB') hne₁_σ
                    (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨A_h, hA_h, hp⟩) hnc)
                    hbk hbk')
                  simpa [A_mid] using hres
                · have hany_f : A_h.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                    Bool.eq_false_iff.mpr hany
                  have hhexp : A_mid.expandSymSumRight σ σ₁ τ₁ = A_mid :=
                    RegionAbs.expandSymSumRight_eq_self_of_no_projLoans A_mid σ σ₁ τ₁ hany_f
                  have hbk_eq : ρ₂.getBack A_mid.absId = ρ.getBack A_mid.absId := by
                    have hb2 := hρ₂_back A_h hA_h; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                  have hres := hstep1.trans ((OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => by
                    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                    obtain ⟨p, hp, hps⟩ := hc
                    have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                    subst hps_id
                    have hne_σ : p.symId ≠ σ := fun he => by
                      cases p with
                      | projLoans s t r' =>
                        simp only [AbsProj.symId] at he
                        have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                        simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                      | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                      | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                        simp [AbsProj.containsSym] at hps
                    exact hS_other p hp hne_σ))
                  simpa [A_mid, hhexp] using hres
              · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
                by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
                · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
                  have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB) := by
                    have hb2 := hρ₂_back B hB; simp only [hany, Bool.false_eq_true, ↓reduceIte, hbk] at hb2; exact hb2
                  have hB' : B.expandSymSumRight σ σ₁ τ₁ ∈ (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁).abs := by
                    dsimp only [LLBCSharp.State.expandSymSumRightProjs]; rw [List.mem_map]; refine ⟨B, ?_, rfl⟩
                    rw [hΩ₁_1]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBid]⟩
                  exact OwnAbsEntry.expandSymSumRight (shr₁ := shrOrig) (isOwn := Bool.false)
                    hS_σ ⟨.shared v₁ shrOrig, hS₁, rfl, rfl⟩
                    hS_other (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B hB σ (.sum τ₀ τ₁) hsymB_τ τ' R_p hp)
                    hno_pb hno_kp (hwf.projWF.inSlotNodup B hB) (hwf_p.inSlotNodup _ hB') hne₁_σ
                    (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B, hB, hp⟩) hnc)
                    hbk hbk'
                · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
                    Bool.eq_false_iff.mpr hany
                  rw [RegionAbs.expandSymSumRight_eq_self_of_no_projLoans B σ σ₁ τ₁ hany_f]
                  have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
                    have hb2 := hρ₂_back B hB; simp only [hany_f, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
                  refine (OwnAbsEntry.congr_env hbk_eq).trans (OwnAbsEntry.congr_symCtx fun σ' hc => ?_)
                  simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
                  obtain ⟨p, hp, hps⟩ := hc
                  have hps_id : p.symId = σ' := (AbsProj.containsSym_imp_symId hps).symm
                  subst hps_id
                  have hne_σ : p.symId ≠ σ := fun he => by
                    cases p with
                    | projLoans s t r' =>
                      simp only [AbsProj.symId] at he
                      have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
                      simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
                    | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
                    | keyPres ℓ' s t => exact hno_kp ℓ' t (he ▸ hp)
                    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                      simp [AbsProj.containsSym] at hps
                  exact hS_other p hp hne_σ) $$ Habs
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [stateValSymBs_expandSymSumRightProjs, hΩ₁_1]
            have hperm : (stateValSymBs (Ω.updateAbsVals absId (A_h.vals.set idx v_r'))).Perm
                (valAllSymBs (LLBCSharp.Val.mkSym σ₁ τ₁) ++ (stateValSymBs Ω).erase σ) := by
              have h1 := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
              have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by
                simpa using (List.perm_cons_erase hσ_mem)
              rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp h1 s
              have hc3 := List.perm_iff_count.mp h3 s
              simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢
              omega
            iapply (symRawShrBagOf_perm hperm.symm)
            iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_congr_symCtx (γt := γt) hS_old_erase); iexact Hsb_rem
  icases Hprep with ⟨%isLeft, %sub_llbc, %other_llbc_ty, %sub_hv, %shrOrig, %isOwn,
      ⟨%hS_σ, %hρ_σ, %hwt_sub, %hshr_shared⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some (if isLeft then .inl sub_hv else .inr sub_hv) := by
    have hmap : (Ω.lookup h).map LLBCSharp.Val.stripLoans = some (.symB σ (.sum τ₀ τ₁)) := by
      simp [hlook, LLBCSharp.Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  cases isLeft with
  | true =>
    let S_sym' := S_sym.put σ₀ (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
    let ρ₁ := ρ.setVar (.sym σ₀) sub_hv
    obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
      (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) Ω.abs ρ₁ (fun B hB => hbacks B hB)
    have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
    have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
        if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
        then match ρ.getBack B.absId with
          | some backB => some (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB)
          | none => none
        else ρ.getBack B.absId := fun B hB => by
      by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
      · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
        have hbk1 : ρ₁.getBack B.absId = some backB := hbk
        simp only [hany, ↓reduceIte, hbk]
        exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
      · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
          Bool.eq_false_iff.mpr hany
        simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
        exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
          have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
    have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
      have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
      rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₀]
    have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
      hρ_old_sym σ' (fun hfr => hfr hc)
    have hρ₀_get : ρ₂.vars.lookup? (.sym σ₀) = some sub_hv := by
      rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
    have hwf' := ReorgWF.preserves_expandSymSum_branch (isLeft := Bool.true) hwf hlook hfresh₀ hupd₀ huniq
      hρ_old_cs ⟨sub_hv, hρ₀_get, hwt_sub⟩
    simp only [↓reduceIte] at hwf' hfρ hshr_shared hS_σ hρ_σ
    irevert Hcont; simp only [↓reduceIte]; iintro Hcont
    have hp_inv' := ownStateWith_pure_expandSymSum_branch (isLeft := Bool.true) hwf hwf' hlook hfresh₀ hupd₀ huniq
      hS_σ hρ_σ rfl hρ_old_sym hρ₀_get hshr_shared h_inv_tup
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [applyExpandSymSumITree_inl Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf_h hfρ hwrap]
    iintro Hwp
    icases Hcont $$ %ρ₂ %⟨hρ₂_vars, hρ₂_back⟩ with ⟨Henv', Habs', Hsb'⟩
    iexists Bool.true
    simp only [↓reduceIte]
    iexists S_sym', ρ₂
    isplitl []; · ipureintro; exact ⟨hwf', fun σ' hnf => SymCtx.put_ne S_sym (σ := σ₀) (σ' := σ') (fun he => hnf (he.symm ▸ hfresh₀)) _⟩
    isplitr [Hwp]
    · isplitl []; · ipureintro; exact hp_inv'
      · iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp
  | false =>
    let S_sym' := S_sym.put σ₁ (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
    let ρ₁ := ρ.setVar (.sym σ₁) sub_hv
    obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
      (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) Ω.abs ρ₁ (fun B hB => hbacks B hB)
    have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
    have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
        if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
        then match ρ.getBack B.absId with
          | some backB => some (wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB)
          | none => none
        else ρ.getBack B.absId := fun B hB => by
      by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
      · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
        have hbk1 : ρ₁.getBack B.absId = some backB := hbk
        simp only [hany, ↓reduceIte, hbk]
        exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
      · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
          Bool.eq_false_iff.mpr hany
        simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
        exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
          have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
    have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
      have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
      rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₁]
    have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
      hρ_old_sym σ' (fun hfr => hfr hc)
    have hρ₁_get : ρ₂.vars.lookup? (.sym σ₁) = some sub_hv := by
      rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
    have hwf' := ReorgWF.preserves_expandSymSum_branch (isLeft := Bool.false) hwf hlook hfresh₁ hupd₁ huniq
      hρ_old_cs ⟨sub_hv, hρ₁_get, hwt_sub⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hwf' hfρ hshr_shared hS_σ hρ_σ
    irevert Hcont; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hcont
    have hp_inv' := ownStateWith_pure_expandSymSum_branch (isLeft := Bool.false) hwf hwf' hlook hfresh₁ hupd₁ huniq
      hS_σ hρ_σ rfl hρ_old_sym hρ₁_get hshr_shared h_inv_tup
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [applyExpandSymSumITree_inr Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf_h hfρ hwrap]
    iintro Hwp
    icases Hcont $$ %ρ₂ %⟨hρ₂_vars, hρ₂_back⟩ with ⟨Henv', Habs', Hsb'⟩
    iexists Bool.false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists S_sym', ρ₂
    isplitl []; · ipureintro; exact ⟨hwf', fun σ' hnf => SymCtx.put_ne S_sym (σ := σ₁) (σ' := σ') (fun he => hnf (he.symm ▸ hfresh₁)) _⟩
    isplitr [Hwp]
    · isplitl []; · ipureintro; exact hp_inv'
      · iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp

end ExpandSymSumSound

section CallSymbolicProjHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem llbcBorrowsOutKPAt_eq_nil_of_hasMutBorrows_false {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.hasMutBorrows = Bool.false) :
    llbcBorrowsOutKPAt r paramKP idx τ v_llbc = [] := by
  induction τ generalizing v_llbc with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc <;> simp [llbcBorrowsOutKPAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ => simp [Ty.hasMutBorrows] at h
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v_llbc <;> rfl

theorem llbcBorrowsOutKPAt_eq_nil_of_containsRegion_false {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.containsRegion r = Bool.false) :
    llbcBorrowsOutKPAt r paramKP idx τ v_llbc = [] := by
  induction τ generalizing v_llbc with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    cases v_llbc <;> simp [llbcBorrowsOutKPAt, ih₀ h.1, ih₁ h.2]
  | refMut ρ' τ' =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    cases v_llbc <;> simp [llbcBorrowsOutKPAt, beq_false_of_ne h.1.symm]
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v_llbc <;> rfl

theorem llbcBorrowsOutKPAt_eq_nil_of_isSymProjHead {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} {τ : Ty} {v_llbc : LLBC.Val}
    (h : τ.isSymProjHead = Bool.true) :
    llbcBorrowsOutKPAt r paramKP idx τ v_llbc = [] := by
  cases τ <;> simp [Ty.isSymProjHead] at h <;> cases v_llbc <;> rfl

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

private theorem emp_iff_true_sp : (emp : IProp GF) ⊣⊢ iprop(True) :=
  ⟨BI.true_intro, (BI.true_intro.trans .rfl).trans (BI.Affine.affine)⟩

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

theorem concreteAbsMutOutputsKP_append {γt : LLBC.ThreadId} :
    ∀ (s₀ s₁ : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))) (hvs : List DataVal),
      concreteAbsMutOutputsKP (GF := GF) γt (s₀ ++ s₁) hvs ⊣⊢
        concreteAbsMutOutputsKP (GF := GF) γt s₀ (hvs.take s₀.length) ∗
        concreteAbsMutOutputsKP (GF := GF) γt s₁ (hvs.drop s₀.length)
  | [], s₁, hvs => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, concreteAbsMutOutputsKP]
    exact BI.emp_sep.symm
  | (_, _, none) :: s₀, s₁, [] => by
    dsimp only [List.cons_append, concreteAbsMutOutputsKP]
    simp only [List.take_nil, List.drop_nil]
    dsimp only [concreteAbsMutOutputsKP]
    exact ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexfalso; iexact H⟩
  | (_, _, some _) :: s₀, s₁, [] => by
    dsimp only [List.cons_append, concreteAbsMutOutputsKP]
    simp only [List.take_nil, List.drop_nil]
    dsimp only [concreteAbsMutOutputsKP]
    exact ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexfalso; iexact H⟩
  | (_, _, none) :: s₀, s₁, hv :: hvs => by
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      concreteAbsMutOutputsKP]
    exact (BI.sep_congr_right (concreteAbsMutOutputsKP_append s₀ s₁ hvs)).trans BI.sep_assoc.symm
  | (_, _, some _) :: s₀, s₁, hv :: hvs => by
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      concreteAbsMutOutputsKP]
    exact (BI.sep_congr_right (concreteAbsMutOutputsKP_append s₀ s₁ hvs)).trans BI.sep_assoc.symm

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

private theorem llbc_hasBorrows_eq_of_eqUpToRegions_sp :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.hasBorrows = τs₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows)
    (fun _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl _ h => by
      cases h with | cons hhd htl =>
      simp only [LLBC.TyList.hasBorrows]; rw [ihhd _ hhd, ihtl _ htl])
    (fun n args szm1 m f rs bms iha _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      have hre : rs.isEmpty = rs'.isEmpty := Bool.eq_iff_iff.mpr (by
        simp only [List.isEmpty_iff, ← List.length_eq_zero_iff, hlen])
      rw [hre, iha _ hargs])
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ h₀)
    (fun _ ih _ h => by
      cases h with | adt ha =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ ha)

private theorem eqUpToRegions_hasBorrows_sp :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_sp h₀, eqUpToRegions_hasBorrows_sp h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_sp h₀, eqUpToRegions_hasBorrows_sp h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows]; exact eqUpToRegions_hasBorrows_sp h₀
  | .adt _, .adt _, .adt ha => llbc_hasBorrows_eq_of_eqUpToRegions_sp (.adt ha)

private theorem eqUpToRegions_eraseTyData_sp {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih | unsafeCell _ ih => simp [eraseTyData, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem eqUpToRegions_hasTopRef_sp :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasTopRef = τ₂.hasTopRef
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .unsafeCell _, .unsafeCell _, _ | .adt _, .adt _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [Ty.hasTopRef]; rw [eqUpToRegions_hasTopRef_sp h₀, eqUpToRegions_hasTopRef_sp h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [Ty.hasTopRef]; rw [eqUpToRegions_hasTopRef_sp h₀, eqUpToRegions_hasTopRef_sp h₁]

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

private theorem rawShrTokBag_split_regions_cons {γt : LLBC.ThreadId}
    (x : RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    ∀ (regions : List RegionVar), regions.Nodup → x.1 ∈ regions →
      ([∗list] r ∈ regions, rawShrTokBag (GF := GF) γt (shrTokAt r (x :: xs))) ⊣⊢
        rawShrTok (GF := GF) γt x.2.1 x.2.2.1.toShrFrac x.2.2.2 ∗
        ([∗list] r ∈ regions, rawShrTokBag (GF := GF) γt (shrTokAt r xs))
  | [], _, hmem => by cases hmem
  | r :: rs, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrs
    · have hnot : ∀ r' ∈ rs, (x.1 == r') = Bool.false := fun r' hr' =>
        beq_false_of_ne (fun h => hnd.1 (h ▸ hr'))
      have hcongr_fn : ∀ rs' : List RegionVar, (∀ r' ∈ rs', (x.1 == r') = Bool.false) →
          ([∗list] r' ∈ rs', rawShrTokBag (GF := GF) γt (shrTokAt r' (x :: xs))) ⊣⊢
          ([∗list] r' ∈ rs', rawShrTokBag (GF := GF) γt (shrTokAt r' xs)) := by
        intro rs'; induction rs' with
        | nil => intro _; exact .rfl
        | cons r' rs'' ihr =>
          intro hn
          refine (BI.BigSepL.bigSepL_cons).trans
            ((BI.sep_congr ?_ (ihr fun z hz => hn z (.tail _ hz))).trans
              (BI.BigSepL.bigSepL_cons (Φ := fun _ r' => rawShrTokBag (GF := GF) γt (shrTokAt r' xs))).symm)
          simp [shrTokAt, hn r' (.head _)]
      have hcongr := hcongr_fn rs hnot
      have hhead : shrTokAt x.1 (x :: xs) = (x.2.1, x.2.2.1.toShrFrac, x.2.2.2) :: shrTokAt x.1 xs := by simp [shrTokAt]
      refine (BI.BigSepL.bigSepL_cons).trans ?_
      rw [hhead]
      dsimp only [rawShrTokBag]
      exact ((BI.sep_congr_right hcongr).trans BI.sep_assoc).trans
        (BI.sep_congr_right (BI.BigSepL.bigSepL_cons (Φ := fun _ r' => rawShrTokBag (GF := GF) γt (shrTokAt r' xs))).symm)
    · have hne : (x.1 == r) = Bool.false := beq_false_of_ne (fun h => hnd.1 (h ▸ hrs))
      have hhead : shrTokAt r (x :: xs) = shrTokAt r xs := by simp [shrTokAt, hne]
      have ih : ([∗list] r ∈ rs, rawShrTokBag (GF := GF) γt (shrTokAt r (x :: xs))) ⊣⊢
          rawShrTok (GF := GF) γt x.2.1 x.2.2.1.toShrFrac x.2.2.2 ∗
          ([∗list] r ∈ rs, rawShrTokBag (GF := GF) γt (shrTokAt r xs)) :=
        rawShrTokBag_split_regions_cons x xs rs hnd.2 hrs
      refine (BI.BigSepL.bigSepL_cons).trans ?_
      rw [hhead]
      refine ((BI.sep_congr_right ih).trans ?_).trans
        (BI.sep_congr_right (BI.BigSepL.bigSepL_cons (Φ := fun _ r' => rawShrTokBag (GF := GF) γt (shrTokAt r' xs))).symm)
      exact (BI.sep_assoc.symm.trans (BI.sep_congr_left BI.sep_comm)).trans BI.sep_assoc

theorem rawShrTokBag_split_regions {γt : LLBC.ThreadId}
    (regions : List RegionVar) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (hnd : regions.Nodup) (hcov : ∀ x ∈ xs, x.1 ∈ regions) :
    ([∗list] r ∈ regions, rawShrTokBag (GF := GF) γt (shrTokAt r xs)) ⊣⊢
      rawShrTokBag (GF := GF) γt (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  induction xs with
  | nil =>
    have hemp : ∀ (rs : List RegionVar),
        ([∗list] r ∈ rs, rawShrTokBag (GF := GF) γt (shrTokAt r [])) ⊣⊢ (emp : IProp GF) := fun rs => by
      induction rs with
      | nil => exact .rfl
      | cons r rs ihr =>
        refine (BI.BigSepL.bigSepL_cons).trans ?_
        simp only [shrTokAt, List.filter_nil, List.map_nil, rawShrTokBag]
        exact (BI.sep_congr_right ihr).trans BI.emp_sep
    exact hemp regions
  | cons x xs ih =>
    have hcons : ([∗list] r ∈ regions, rawShrTokBag (GF := GF) γt (shrTokAt r (x :: xs))) ⊣⊢
        rawShrTok (GF := GF) γt x.2.1 x.2.2.1.toShrFrac x.2.2.2 ∗
        ([∗list] r ∈ regions, rawShrTokBag (GF := GF) γt (shrTokAt r xs)) :=
      rawShrTokBag_split_regions_cons x xs regions hnd (hcov x (.head _))
    exact hcons.trans (BI.sep_congr_right (ih fun y hy => hcov y (.tail _ hy)))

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
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
    | projLoans _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact ⟨by simpa [AbsProj.projBorrowsSlotData?] using hf, hi⟩

theorem concreteAbsMutOutputsKP_ent_absMutBorrowOutputsWithKP {γt : LLBC.ThreadId}
    {L' : Loan → LLBC.Loan} {S_sym : SymCtx} {projs : List AbsProj} :
    ∀ {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
      {slots : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun kp sl =>
        kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 projs = none
        | some (v_in_llbc, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs = some (σ_old, sl.2) ∧
              S_sym σ_old = some r_old ∧ r_old.lv = v_in_llbc ∧ r_old.shrOrig = shr_in)
        borrowsOutKP slots →
      concreteAbsMutOutputsKP (GF := GF) γt borrowsOutKP hvs ⊢
        absMutBorrowOutputsWithKP γt L' S_sym projs slots hvs
  | [], [], [], .nil => .rfl
  | [], [], _ :: _, .nil => .rfl
  | (_, _, none) :: _, _ :: _, [], .cons _ _ => .rfl
  | (_, _, some _) :: _, _ :: _, [], .cons _ _ => .rfl
  | (ℓ_pl, τ, none) :: kps, (ℓ, τ') :: sls, hv :: hvs, .cons hf hrest => by
    obtain ⟨h1, h2, hkp⟩ := hf
    dsimp only at h1 h2 hkp; subst h1 h2
    dsimp only [concreteAbsMutOutputsKP, absMutBorrowOutputsWithKP]
    rw [hkp]
    exact BI.sep_mono .rfl (concreteAbsMutOutputsKP_ent_absMutBorrowOutputsWithKP hrest)
  | (ℓ_pl, τ, some (v_in_llbc, shr_in)) :: kps, (ℓ, τ') :: sls, hv :: hvs, .cons hf hrest => by
    obtain ⟨h1, h2, σ_old, r_old, hkp, hS, hlv, hshr⟩ := hf
    dsimp only at h1 h2 hkp; subst h1 h2
    dsimp only [concreteAbsMutOutputsKP, absMutBorrowOutputsWithKP]
    simp only [hkp, hS, hlv, hshr]
    exact BI.sep_mono .rfl (concreteAbsMutOutputsKP_ent_absMutBorrowOutputsWithKP hrest)

theorem concreteAbsInterpProjG_to_ownAbsEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {A : RegionAbs} {r : RegionVar} {v_back : BackClosure Eff}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {projShrIn : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut : List (Ty × LLBC.Val)} {projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {q_req f_out : FracMap}
    (hρ_back : ρ_abs.getBack A.absId = some v_back)
    (hq_dom : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hf_dom : ∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hmut_in : ∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
      absMutLoanInputs (GF := GF) γt id loansIn hvs)
    (hmut_len : loansIn.length = A.numLoansMut)
    (hbor_len : A.numBorrowsMut = borrowsOutKP.length)
    (hproj_mut_in_len : (A.projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hproj_mut_out_len : (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hmut_kp : ∀ hvs, hvs.length = A.numBorrowsMut →
      concreteAbsMutOutputsKP (GF := GF) γt borrowsOutKP hvs ⊢
        absMutBorrowOutputsWithKP γt L' S_sym A.projs (regionAbsBorrowMutTys A) hvs)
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
        borrowsOutKP projMutOut projShrOut shrIn shrOut v_back calleePureShr ⊢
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
    ⟨%retHVs, %hlen_ret, HΨ, Hbor_kp, Hpmut_out, Hso⟩
  have hlen_out : retHVs.length = A.numOutSlots := by
    rw [hlen_ret, RegionAbs.numOutSlots_eq, hbor_len, hproj_mut_out_len]
  have htake_len : (retHVs.take A.numBorrowsMut).length = A.numBorrowsMut := by
    rw [List.length_take_of_le (by rw [hlen_out, RegionAbs.numOutSlots_eq]; omega)]
  have hdrop_len : (retHVs.drop borrowsOutKP.length).length = projMutOut.length := by
    rw [List.length_drop, hlen_ret]; omega
  ihave Hbor_out : absMutBorrowOutputsWithKP (GF := GF) γt L' S_sym A.projs (regionAbsBorrowMutTys A)
      (retHVs.take A.numBorrowsMut) $$ [Hbor_kp]
  · iapply (hmut_kp (retHVs.take A.numBorrowsMut) htake_len)
    rw [hbor_len]; iexact Hbor_kp
  ihave Hpmut_abs : absProjMutOutputs (GF := GF) γt S_sym A.projs (retHVs.drop A.numBorrowsMut) $$ [Hpmut_out]
  · rw [hbor_len]
    iapply (hproj_mut_out (retHVs.drop borrowsOutKP.length) hdrop_len)
    iexact Hpmut_out
  ihave Hso' := hshr_out $$ Hso
  icases Hso' with ⟨%ls_out, %hcov_out, Hshr_out, Hpso⟩
  imodintro
  iexists retHVs, ls_out
  isplitl []
  · ipureintro; exact ⟨hlen_out, hcov_out⟩
  · iframe HΨ Hbor_out Hpmut_abs Hshr_out Hpso

theorem concreteAbsInterpProjG_list_to_ownAbsList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {fracsReq' fracsOut' : AbsId → FracMap}
    {loansInFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutInFn : RegionVar → List (Ty × LLBC.Val)}
    {projShrInFn : RegionVar → List (Ty × LLBC.Val)}
    {borrowsOutKPFn : RegionVar → List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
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
        A.numBorrowsMut = (borrowsOutKPFn r).length ∧
        (A.projs.filterMap AbsProj.projLoansSlotData?).length = (projMutInFn r).length ∧
        (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = (projMutOutFn r).length ∧
        (∀ hvs, hvs.length = A.numBorrowsMut →
          concreteAbsMutOutputsKP (GF := GF) γt (borrowsOutKPFn r) hvs ⊢
            absMutBorrowOutputsWithKP γt L' S_sym A.projs (regionAbsBorrowMutTys A) hvs) ∧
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
          (borrowsOutKPFn p.1) (projMutOutFn p.1) (projShrOutFn p.1)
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

