import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.UnsafeAutomationProj
import Iris.Algebra.Lib.DFracAgree

/-!
# `RefCell<T>` Ghost State, Open `SemAdtEnv`, Signatures, `PL` Decls, & `SpecE` (`Examples/Lib/RefCellSpecs.lean`)

Extracted reusable specification stack for `RefCell<T>` (`RefCellRcGpreS`, `RefCellRcS`,
`refCellSpec`, `refCellAdtEnv`, `refcell*SigOf`, `refcell*PLDeclOf`, `refcell*Core`/`FnOf`,
`refcell*ExternOf`, `refcellMagicSpec`, and `wp_refcell_*_trigger`), backed by
`GhostKit.NatMapF`, `GhostKit.ParkedFracGhost`, and `LeanDev.UnsafeAutomation` (`UnsafeAutomationProj`).
-/

namespace LeanDev.LLBC.RefCellLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.Examples.Lib.GhostKit
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Composable Ghost State (`RefCellRcGpreS`, `RefCellRcS`) -/

section GhostState

abbrev RefCellModelF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)))

abbrev RefCellReaderF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × LLBC.Val))) NatMapF)

abbrev RefCellParkF : _root_.Iris.COFE.OFunctorPre := ParkedFracF

class RefCellRcGpreS (GF : BundledGFunctors) where
  refCellModelElem : _root_.Iris.ElemG GF RefCellModelF
  refCellReaderElem : _root_.Iris.GhostMapG GF _root_.Iris.GName (_root_.Iris.Qp × LLBC.Val) NatMapF
  refCellParkElem : _root_.Iris.ElemG GF RefCellParkF

attribute [reducible, instance] RefCellRcGpreS.refCellModelElem
attribute [reducible, instance] RefCellRcGpreS.refCellReaderElem
attribute [reducible, instance] RefCellRcGpreS.refCellParkElem

/-- Canonical `BundledGFunctors` extending `LLBCS` (`0..12`) at indices `13..15`. -/
def RefCellRcS : BundledGFunctors :=
  extendLLBCS [⟨RefCellModelF⟩, ⟨RefCellReaderF⟩, ⟨RefCellParkF⟩]

instance instRefCellRcGpreS_RefCellRcS : RefCellRcGpreS RefCellRcS where
  refCellModelElem := ⟨13, rfl⟩
  refCellReaderElem := ⟨⟨14, rfl⟩⟩
  refCellParkElem := ⟨15, rfl⟩

instance instLLBCBaseGpreS_RefCellRcS : LLBC.Iris.LLBCBaseGpreS .hasLC RefCellRcS :=
  instLLBCBaseGpreS_extendLLBCS _

section GhostLemmas

variable {GF : BundledGFunctors} [R : RefCellRcGpreS GF]

/-! ### `RefCell` Ghost Lemmas (`refCellModel`, `refCellPark`, `refCellReader`) -/

def refCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal × Int) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.refCellModelElem) rcid
    (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q ⟨dv⟩ :
      RefCellModelF.ap (IProp GF))

instance instTimelessRefCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    BI.Timeless (PROP := IProp GF) (refCellModel rcid q dv) := by
  unfold refCellModel; infer_instance

instance instFractionalRefCellModel (rcid : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    Fractional (PROP := IProp GF) (fun q => refCellModel rcid q dv) where
  fractional p q := by
    unfold refCellModel
    refine .trans ?_ _root_.Iris.iOwn_op
    exact BIBase.BiEntails.of_eq (congrArg (_root_.Iris.iOwn (E := R.refCellModelElem) rcid)
      (_root_.Iris.DFracAgree.Frac.mk_op (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))))

instance instAsFractionalRefCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    AsFractional (PROP := IProp GF) (refCellModel rcid q dv) ioΦ
      (fun p => refCellModel rcid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => refCellModel rcid p dv) q

theorem refCellModel_alloc (dv : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} |==> ∃ rcid : _root_.Iris.GName,
      refCellModel rcid (1 : _root_.Iris.Qp).half dv ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half dv := by
  let a1 : RefCellModelF.ap (IProp GF) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (1 : _root_.Iris.Qp).half ⟨dv⟩
  have hv : ✓ (a1 • a1) := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
    exact ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.refCellModelElem) (a1 • a1) hv) with ⟨%rcid, Hown⟩
  imodintro
  iexists rcid
  icases (_root_.Iris.iOwn_op (E := R.refCellModelElem)).mp $$ Hown with ⟨H1, H2⟩
  unfold refCellModel
  iframe H1 H2

theorem refCellModel_valid {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold refCellModel
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refCellModelElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem refCellModel_agree {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases refCellModel_valid $$ H1 H2 with ⟨-, $⟩

theorem refCellModel_gt_one_false {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} (hgt : 1 < (q₁ + q₂).val) :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗ False := by
  iintro H1 H2
  icases refCellModel_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem refCellModel_combine {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗
      ⌜dv₁ = dv₂⌝ ∗ refCellModel rcid (q₁ + q₂) dv₁ := by
  iintro H1 H2
  icases refCellModel_agree $$ H1 H2 with %heq
  subst heq
  isplitl []; · ipureintro; rfl
  iapply (Fractional.fractional (Φ := fun q => refCellModel (GF := GF) rcid q dv₁) q₁ q₂).mpr
  iframe H1 H2

theorem refCellModel_update {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal × Int} (dv' : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ ==∗
      refCellModel rcid q₁ dv' ∗ refCellModel rcid q₂ dv' := by
  unfold refCellModel
  iintro H1 H2
  have hupd := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  imod (_root_.Iris.iOwn_update_op (E := R.refCellModelElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := R.refCellModelElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

def refCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) : IProp GF :=
  @ParkedFracGhost.park GF ⟨R.refCellParkElem⟩ γ_pk q_f q_p

instance instTimelessRefCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (refCellPark γ_pk q_f q_p) :=
  @ParkedFracGhost.instTimelessPark GF ⟨R.refCellParkElem⟩ γ_pk q_f q_p

theorem refCellPark_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pk : _root_.Iris.GName, refCellPark γ_pk 1 1 :=
  @ParkedFracGhost.alloc GF ⟨R.refCellParkElem⟩

theorem refCellPark_valid {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ :=
  @ParkedFracGhost.valid_2 GF ⟨R.refCellParkElem⟩ γ_pk q_f1 q_f2 q_p1 q_p2

theorem refCellPark_agree {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ ∗
        refCellPark γ_pk q_f1 q_p1 ∗ refCellPark γ_pk q_f2 q_p2 :=
  @ParkedFracGhost.agree GF ⟨R.refCellParkElem⟩ γ_pk q_f1 q_f2 q_p1 q_p2

theorem refCellPark_one_l {γ_pk : _root_.Iris.GName} {q_f q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_p1 -∗ refCellPark γ_pk q_f q_p2 -∗ False :=
  @ParkedFracGhost.one_l_false GF ⟨R.refCellParkElem⟩ γ_pk q_f q_p1 q_p2

theorem refCellPark_combine {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p : _root_.Iris.Qp} :
    refCellPark (GF := GF) γ_pk q_f1 q_p ∗ refCellPark γ_pk q_f2 q_p ⊢
      refCellPark γ_pk (q_f1 + q_f2) q_p :=
  @ParkedFracGhost.combine GF ⟨R.refCellParkElem⟩ γ_pk q_f1 q_f2 q_p

theorem refCellPark_update {γ_pk : _root_.Iris.GName} {q_old q_new : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_old ==∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new :=
  @ParkedFracGhost.update_split GF ⟨R.refCellParkElem⟩ γ_pk q_old q_new

end GhostLemmas

end GhostState

/-! ## Section 2: Part A — `RefCell<T>` Open `SemAdtEnv` -/

section RefCellOpenAdt

/-- `LLBC.AdtSpec` for `RefCell<τ>`: `!Freeze`, `isSend := τ.isSend`, `!Sync`,
    `sizeof = 1 + τ.sizeof`, logical model `.nat` carrying `rcid`. -/
def refCellSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "RefCell" (.cons τ .nil) τ.sizeof .nat
    { isFreeze := false, isSend := τ.isSend, isSync := false }

theorem refCellSpec_sizeof (τ : LLBC.Ty) : (refCellSpec τ).sizeof = 1 + τ.sizeof := by
  simp only [LLBC.AdtSpec.sizeof, refCellSpec]
  omega

/-- Pure list-sum helper for active `RefCell` shared guards (`qSumGuards qs = some s` when `qs ≠ []`). -/
def qSumGuards : List (_root_.Iris.GName × _root_.Iris.Qp) → Option _root_.Iris.Qp
  | [] => none
  | [(_, qg)] => some qg
  | (_, qg) :: rest => (qSumGuards rest).map fun sg => qg + sg

theorem qSumGuards_cons_ne {x : _root_.Iris.GName × _root_.Iris.Qp}
    {rest : List (_root_.Iris.GName × _root_.Iris.Qp)} {sg : _root_.Iris.Qp}
    (h : qSumGuards rest = some sg) :
    qSumGuards (x :: rest) = some (x.2 + sg) := by
  cases rest with
  | nil => simp [qSumGuards] at h
  | cons y ys => simp [qSumGuards, h]

theorem qSumGuards_some_of_ne_nil :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)),
      xs ≠ [] → ∃ sg, qSumGuards xs = some sg
  | [], h => absurd rfl h
  | [(_, qg)], _ => ⟨qg, rfl⟩
  | (_, qg) :: y :: ys, _ => by
    obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil (y :: ys) (by nofun)
    exact ⟨qg + s1, by simp [qSumGuards, hs]⟩

theorem filter_not_mem_fst :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)) (gid : _root_.Iris.GName),
      gid ∉ xs.map Prod.fst → xs.filter (fun p => p.1 != gid) = xs
  | [], _, _ => rfl
  | x :: xs, gid, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : x.1 ≠ gid := Ne.symm hnot.1
    simp [bne_iff_ne, hne, filter_not_mem_fst xs gid hnot.2]

theorem nodup_map_fst_filter :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)) (k : _root_.Iris.GName),
      (xs.map Prod.fst).Nodup → (List.map Prod.fst (xs.filter (fun p => p.1 != k))).Nodup
  | [], _, _ => by simp
  | x :: xs, k, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, nodup_map_fst_filter xs k hnd.2⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      rw [← hpeq]
      exact List.mem_map_of_mem (List.mem_filter.mp hp).1
    · exact nodup_map_fst_filter xs k hnd.2

theorem qSumGuards_erase {xs : List (_root_.Iris.GName × _root_.Iris.Qp)}
    {gid : _root_.Iris.GName} {qg sg : _root_.Iris.Qp}
    (hnd : (xs.map Prod.fst).Nodup)
    (hmem : (gid, qg) ∈ xs)
    (hsum : qSumGuards xs = some sg) :
    let xs' := xs.filter (fun p => p.1 != gid)
    (xs' = [] ∧ sg = qg) ∨
    (∃ sg', xs' ≠ [] ∧ qSumGuards xs' = some sg' ∧ sg = qg + sg') := by
  induction xs generalizing sg with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨g0, qg0⟩
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · have hflt : ((gid, qg) :: tl).filter (fun p => p.1 != gid) = tl := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact filter_not_mem_fst tl gid hnd.1
      rw [hflt]
      cases tl with
      | nil =>
        simp [qSumGuards] at hsum
        left; exact ⟨rfl, Subtype.ext hsum.symm⟩
      | cons z zs =>
        obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil (z :: zs) (by nofun)
        rw [qSumGuards_cons_ne hs] at hsum
        injection hsum with hsg
        right; exact ⟨s1, by nofun, hs, hsg.symm⟩
    · have hne : g0 ≠ gid := fun h => by
        subst h
        exact hnd.1 (List.mem_map.mpr ⟨_, htl, rfl⟩)
      have hflt_hd : ((g0, qg0) :: tl).filter (fun p => p.1 != gid) =
          (g0, qg0) :: tl.filter (fun p => p.1 != gid) := by
        simp [bne_iff_ne, hne]
      have htl_ne : tl ≠ [] := by intro h; subst h; cases htl
      obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil tl htl_ne
      have hcons : qSumGuards ((g0, qg0) :: tl) = some (qg0 + s1) :=
        qSumGuards_cons_ne hs
      rw [hcons] at hsum
      injection hsum with hsg
      rcases ih hnd.2 htl hs with ⟨h_nil, h1⟩ | ⟨sg', hne', hs', h1⟩
      · rw [hflt_hd, h_nil]
        right; exact ⟨qg0, by nofun, rfl,
          Subtype.ext (by rw [← hsg, ← h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩
      · rw [hflt_hd]
        right; exact ⟨qg0 + sg', by nofun, qSumGuards_cons_ne hs',
          Subtype.ext (by rw [← hsg, h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩

theorem qSumGuards_list_nonempty {xs : List (_root_.Iris.GName × _root_.Iris.Qp)}
    {sg : _root_.Iris.Qp} (h : qSumGuards xs = some sg) : xs ≠ [] := by
  intro hnil; subst hnil; cases h

/-- Map corresponding to a list of active guard entries `(gid, qg)`, pinning `u_shr`. -/
def guardsToMap (u_shr : LLBC.Val) :
    List (_root_.Iris.GName × _root_.Iris.Qp) → NatMapF (_root_.Iris.Qp × LLBC.Val)
  | [] => _root_.Iris.Std.PartialMap.empty
  | (g, qg) :: rest => _root_.Iris.Std.PartialMap.insert (guardsToMap u_shr rest) g (qg, u_shr)

theorem guardsToMap_get?_iff
    (u_shr : LLBC.Val) (xs : List (_root_.Iris.GName × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (g : _root_.Iris.GName) (p : _root_.Iris.Qp × LLBC.Val) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (guardsToMap u_shr xs) g = some p ↔
      (g, p.1) ∈ xs ∧ p.2 = u_shr := by
  induction xs with
  | nil =>
    simp only [guardsToMap]
    change _root_.Iris.Std.PartialMap.get? (M := NatMapF) ∅ g = some p ↔ (g, p.1) ∈ [] ∧ p.2 = u_shr
    rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨g0, qg0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [guardsToMap]
    by_cases heq : g0 = g
    · subst heq
      rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl]
      constructor
      · intro h; injection h with hp; rw [← hp]; exact ⟨List.Mem.head _, rfl⟩
      · intro ⟨hmem, hu⟩
        rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; rcases p with ⟨q, u⟩; subst hu; rfl
        · exact absurd (List.mem_map.mpr ⟨_, htl, rfl⟩) hnd.1
    · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) heq, ih hnd.2]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨List.Mem.tail _ h1, h2⟩
      · intro ⟨hmem, h2⟩; rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; exact absurd rfl heq
        · exact ⟨htl, h2⟩

theorem guardsToMap_delete_eq
    (u_shr : LLBC.Val) (xs : List (_root_.Iris.GName × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (gid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (guardsToMap u_shr xs) gid =
      guardsToMap u_shr (xs.filter (fun p => p.1 != gid)) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = gid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl]
    symm
    cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (guardsToMap u_shr (xs.filter (fun p => p.1 != k))) k with
    | none => rfl
    | some p =>
      exfalso
      have hnd_flt := nodup_map_fst_filter xs k hnd
      have hm := (guardsToMap_get?_iff u_shr _ hnd_flt k p).mp h
      have hflt := (List.mem_filter.mp hm.1).2
      simp at hflt
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    have hnd_flt := nodup_map_fst_filter xs gid hnd
    cases h1 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (guardsToMap u_shr xs) k <;>
    cases h2 : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (guardsToMap u_shr (xs.filter (fun p => p.1 != gid))) k
    · rfl
    · exfalso
      have hm := (guardsToMap_get?_iff u_shr _ hnd_flt k _).mp h2
      have hm1 := ((guardsToMap_get?_iff u_shr xs hnd k _).mpr ⟨(List.mem_filter.mp hm.1).1, hm.2⟩)
      rw [h1] at hm1; cases hm1
    · exfalso
      have hm := (guardsToMap_get?_iff u_shr xs hnd k _).mp h1
      have hm2 := ((guardsToMap_get?_iff u_shr _ hnd_flt k _).mpr
        ⟨List.mem_filter.mpr ⟨hm.1, by simp [bne_iff_ne, hk]⟩, hm.2⟩)
      rw [h2] at hm2; cases hm2
    · have hm1 := (guardsToMap_get?_iff u_shr xs hnd k _).mp h1
      have hm2 := (guardsToMap_get?_iff u_shr _ hnd_flt k _).mp h2
      have hm1' := (guardsToMap_get?_iff u_shr xs hnd k _).mpr ⟨(List.mem_filter.mp hm2.1).1, hm2.2⟩
      rw [h1] at hm1'; exact hm1'

def freshNatKey (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => max (x + 1) (freshNatKey rest)

theorem lt_freshNatKey : ∀ (xs : List Nat) (y : Nat), y ∈ xs → y < freshNatKey xs
  | [], _, hy => by cases hy
  | z :: zs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hzs
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_freshNatKey zs y hzs) (Nat.le_max_right _ _)

theorem freshNatKey_not_mem (xs : List Nat) : freshNatKey xs ∉ xs :=
  fun hm => Nat.lt_irrefl _ (lt_freshNatKey xs _ hm)

theorem unsyncN_rcid_sub_syncN (rcid : _root_.Iris.GName) :
    (↑(LLBC.Iris.unsyncN .@ rcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.unsyncN_sub_syncN

/-- Base-GS variant of `UnsafeCellPermSem` (`[LLBCBaseGS hlc GF]`). -/
def cellInnerPerm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (pcid : LLBC.CellId) (v : LLBC.Val) : IProp GF := iprop%
  ∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗ I_T.own γt v vs_p

/-- Body of `NaCInv` coupling `(cid_f, cid_v)` for `&RefCell<T>`.
    - Idle (`flag = 0`): holds `UnsafeCellPermSem I_T γt cid_v v`, `refCellModel rcid (1/2) hv`,
      `γ_rd ↪●MAP ∅`, `refCellPark γ_pk 1 q_idle`.
    - Mutably borrowed (`flag = -1`): holds `pcellFrag cid_v none` (physical slice checked out of `P_pcell`),
      `refCellModel rcid (1/2) hv`, `γ_rd ↪●MAP ∅`.
    - Immutably borrowed (`flag > 0`): holds `I_T.shr γt q_rem (a.shift 1) u_shr`,
      `γ_rd ↪●MAP (guardsToMap guards)`, `refCellModel rcid (1/2) hv`,
      `_root_.Iris.CancelableInvariant.own γ_sh_f q_fp`, `refCellPark γ_pk 1.half q_fp`,
      and `pcellFrag cid_v none ∗ pcellPark cid_v 1.half q_fp.half ∗ CancelableInvariant.own γ_sh_v q_fp.half`,
      where `q_rem + sg = 1` and `guards.length = flag`. -/
def P_refcell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (a : PL.Addr) (rcid γ_rd γ_pk γ_sh_f γ_sh_v : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId) :
    IProp GF := iprop%
  (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
      ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
      cellInnerPerm I_T γt cid_v v ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
      refCellPark γ_pk 1 q_idle) ∨
  (∃ (hv : LLBCSharp.DataVal),
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
      LLBC.Iris.pcellFrag cid_v none ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, -1) ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)))) ∨
  (∃ (guards : List (_root_.Iris.GName × _root_.Iris.Qp))
     (sg q_rem q_fp : _root_.Iris.Qp) (u_shr : LLBC.Val) (hv : LLBCSharp.DataVal),
      ⌜(guards.map Prod.fst).Nodup ∧ guards ≠ [] ∧
        qSumGuards guards = some sg ∧ q_rem + sg = 1 ∧
        LLBC.ShrPlainValTyLLBC τ u_shr hv⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int guards.length)]) ∗
      I_T.shr γt q_rem (a.shift 1) u_shr ∗
      (γ_rd ↪●MAP guardsToMap u_shr guards) ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, guards.length) ∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_fp ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_fp ∗
      LLBC.Iris.pcellFrag cid_v none ∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_fp.half ∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_fp.half)

/-- Semantic owned `RefCell<T>` invariant (unconditionally `[Timeless]` for all `T`). -/
def refCellAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (v : LLBC.Val) (hv : LLBCSharp.DataVal) (vs_f vs_v : PL.PLVal),
    ⌜mv = .nat rcid ∧
      ownAux = .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk))) ∧
      vs = vs_f ++ vs_v ∧ vs_f = [.lit (.int 0)] ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv ∧ (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    LLBC.Iris.pcellAuth cid_f (some vs_f) ∗
    (∃ q_if, LLBC.Iris.pcellPark cid_f 1 q_if) ∗
    LLBC.Iris.pcellFrag cid_f (some vs_f) ∗
    LLBC.Iris.pcellAuth cid_v (some vs_v) ∗
    (∃ q_iv, LLBC.Iris.pcellPark cid_v 1 q_iv) ∗
    cellInnerPerm I_T γt cid_v v ∗
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
    (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
    refCellPark γ_pk 1 1

/-- Semantic shared `&RefCell<T>` invariant: delegates `a` and `a.shift 1` to `P_pcell`,
    and couples `(cid_f, cid_v)` inside `NaCInv` (`unsyncN .@ rcid` on `γt.naPool`). -/
def refCellAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId),
    ⌜mv = .nat rcid ∧
      shrAux = .prod (.nat cid_f) (.prod (.nat cid_v)
        (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))) ∧
      (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
      (LLBC.Iris.P_pcell a .int cid_f γ_sh_f) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_f q ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
      (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_v q ∗
    LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
      (P_refcell τ I_T γt a rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) ∗
    LLBC.Iris.NaCInv.own γ_na q

/-- Reusable `SemAdtEntry` for `RefCell<T>`. -/
def refCellSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (refCellSpec τ) where
  adtOwn := refCellAdtOwn τ I_T
  adtShr := refCellAdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    haveI : ∀ g (m : NatMapF (_root_.Iris.Qp × LLBC.Val)),
        BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
    haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
      unfold cellInnerPerm; infer_instance
    unfold refCellAdtOwn
    repeat (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    repeat (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    all_goals infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold refCellAdtShr
      iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
        %hpure, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f r) p q).mp $$ Hof with ⟨Hof1, Hof2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v r) p q).mp $$ Hov with ⟨Hov1, Hov2⟩
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na r) p q).mp $$ Hona with ⟨Hona1, Hona2⟩
      isplitl [Hof1 Hov1 Hona1]
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hcf Hof1 Hcv Hov1 Hna Hona1
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hcf Hof2 Hcv Hov2 Hna Hona2
    · unfold refCellAdtShr
      iintro ⟨⟨%rcid1, %γ_rd1, %γ_pk1, %γ_sh_f1, %γ_sh_v1, %γ_na1, %cid_f1, %cid_v1,
                ⟨%hmv1, %hshr1, %hsend1⟩, #Hcf1, Hof1, #Hcv1, Hov1, #Hna1, Hona1⟩,
              ⟨%rcid2, %γ_rd2, %γ_pk2, %γ_sh_f2, %γ_sh_v2, %γ_na2, %cid_f2, %cid_v2,
                ⟨%hmv2, %hshr2, _⟩, _, Hof2, _, Hov2, _, Hona2⟩⟩
      rw [hmv1] at hmv2; injection hmv2 with hrcid; subst hrcid
      rw [hshr1] at hshr2
      injection hshr2 with hcf hrest; injection hcf with hcf; subst hcf
      injection hrest with hcv hrest; injection hcv with hcv; subst hcv
      injection hrest with hrd hrest; injection hrd with hrd; subst hrd
      injection hrest with hpk hrest; injection hpk with hpk; subst hpk
      injection hrest with hshf hrest; injection hshf with hshf; subst hshf
      injection hrest with hshv hna; injection hshv with hshv; injection hna with hna
      subst hshv hna
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f1 r) p q).mpr $$ [$Hof1 $Hof2] with Hof
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v1 r) p q).mpr $$ [$Hov1 $Hov2] with Hov
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na1 r) p q).mpr $$ [$Hona1 $Hona2] with Hona
      iexists rcid1, γ_rd1, γ_pk1, γ_sh_f1, γ_sh_v1, γ_na1, cid_f1, cid_v1
      isplitl []; · ipureintro; exact ⟨hmv1, hshr1, hsend1⟩
      iframe Hcf1 Hof Hcv1 Hov Hna1 Hona
  share {E γt a mv ownAux vs} hlen := by
    rw [refCellSpec_sizeof] at hlen
    unfold refCellAdtOwn
    iintro ⟨Hsl, %rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend⟩,
      Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, Hpk⟩
    subst hvs_app hvsf
    icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).mp $$ Hsl with ⟨Hslf, Hslv⟩
    imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hslf [] Haf Hpkf with
      ⟨%γ_sh_f, Hcf, Hof⟩
    · ipureintro; rfl
    imod (LLBC.Iris.pcell_share (E := E) (τ := τ)) $$ Hslv [] Hav Hpkv with
      ⟨%γ_sh_v, Hcv, Hov⟩
    · ipureintro; exact hlen_v
    imod (LLBC.Iris.NaCInv.alloc (p := γt.naPool) (E := E) (N := LLBC.Iris.unsyncN .@ rcid)
        (P := P_refcell τ I_T γt a rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v))
        $$ [Hff Hperm Hmauth Hrd Hpk] with ⟨%γ_na, Hna, Hona⟩
    · inext
      unfold P_refcell
      ileft
      iexists v, hv, (1 : _root_.Iris.Qp)
      isplitl []; · ipureintro; exact hplain
      iframe Hff Hperm Hmauth Hrd Hpk
    imodintro
    iexists (.prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    unfold refCellAdtShr
    iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend⟩
    iframe Hcf Hof Hcv Hov Hna Hona
  unshare {E γt a mv shrAux} hsub := by
    letI := I_T.timeless_own
    unfold refCellAdtShr
    iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
      ⟨%hmv, %hshr, %hsend⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
    imod (LLBC.Iris.NaCInv.cancel (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)) $$
      Hna Hona with Hlat
    irevert Hlat
    unfold P_refcell
    iintro Hlat
    icases Hlat with (Hidle | Hmut | Hread)
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hidle with ⟨%v, %hv, %q_idle, %hplain, Hff, Hperm, Hmauth, Hrd, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcf Hof with ⟨%vs_f, %hlen_f, Hslf, Haf, Hpkf⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, %hlen_v, Hslv, Hav, Hpkv⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with hvsf_eq
      subst hvsf_eq
      imod (refCellPark_update (q_new := 1)) $$ Hpk with ⟨Hpk1, Hpk2⟩
      ihave Hpk_full : refCellPark (GF := GF) γ_pk 1 1 $$ [Hpk1 Hpk2]
      · have hc := refCellPark_combine (GF := GF) (γ_pk := γ_pk)
          (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := 1)
        rw [_root_.Iris.Qp.half_add_half] at hc
        iapply hc; iframe Hpk1 Hpk2
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))),
        ([.lit (.int 0)] ++ vs_v)
      isplitl []
      · ipureintro; rw [refCellSpec_sizeof, List.length_append, hlen_v]; rfl
      isplitl [Hslf Hslv]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).to_eq]
        iframe Hslf Hslv
      unfold refCellAdtOwn
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, [.lit (.int 0)], vs_v
      isplitl []
      · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hlen_v, hplain, hsend⟩
      iframe Haf Hpkf Hff Hav Hpkv Hperm Hmauth Hrd Hpk_full
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (hv : LLBCSharp.DataVal),
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            LLBC.Iris.pcellFrag cid_v none ∗
            refCellModel rcid (1 : _root_.Iris.Qp).half (hv, -1) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))))) := by
        infer_instance
      imod Hmut with ⟨%hv, _, Hfv_none, _, _⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, _, _, Hav, _⟩
      iexfalso
      icases LLBC.Iris.pcellAuth_frag_agree $$ Hav Hfv_none with %hbad
      cases hbad
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
      letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
      icases Hread with ⟨%guards, Hread⟩
      icases Hread with ⟨%sg, Hread⟩
      icases Hread with ⟨%q_rem, Hread⟩
      icases Hread with ⟨%q_fp, Hread⟩
      icases Hread with ⟨%u_shr, Hread⟩
      icases Hread with ⟨%hv, _, _, _, _, _, >Hof_bad, _, _, _, _⟩
      iexfalso
      iapply _root_.Iris.CancelableInvariant.own_one_l $$ Hof Hof_bad
  hSend hsend_s mv aux vs γt γt' _ := by
    dsimp only [refCellSpec] at hsend_s
    unfold refCellAdtOwn
    iintro ⟨%rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend_I⟩,
      Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, Hpk⟩
    irevert Hperm
    unfold cellInnerPerm
    iintro ⟨%vs_p, Hfrag, Hown_T⟩
    have Hsend_T := hsend_I hsend_s hv v vs_p γt γt' hplain
    iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, vs_f, vs_v
    isplitl []; · ipureintro; exact ⟨hmv, haux, hvs_app, hvsf, hlen_v, hplain, hsend_I⟩
    iframe Haf Hpkf Hff Hav Hpkv Hmauth Hrd Hpk
    iexists vs_p
    iframe Hfrag
    iapply Hsend_T $$ Hown_T
  hSync hsync_s := by
    dsimp only [refCellSpec] at hsync_s
    cases hsync_s

/-- Standalone open `SemAdtEnv` handling `RefCell<T>`. -/
def refCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = refCellSpec τ ∧ τ' = τ then
      h.1 ▸ refCellSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

def HasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (refCellSpec τ) =
      refCellSemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)

theorem refCellAdtEnv_hasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    HasRefCellAdtEnv (refCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    refCellSpec, refCellAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem refCellAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refCellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries refCellAdtEnv

/-- Adapter lifting `refCellAdtEnv` to `∀ {hlc} {GF} [LLBCBaseGS hlc GF], SemAdtEnv hlc GF`. -/
noncomputable def refCellAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (RefCellRcGpreS GF) then
    letI : RefCellRcGpreS GF := Classical.choice h
    refCellAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem refCellAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold refCellAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h
    exact refCellAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem refCellAdtEnvOrEmpty_hasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (RefCellRcGpreS GF)) :
    letI : RefCellRcGpreS GF := Classical.choice h
    HasRefCellAdtEnv (refCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold refCellAdtEnvOrEmpty
  simp only [h, ↓reduceDIte]
  exact @refCellAdtEnv_hasRefCellAdtEnv hlc GF _ (Classical.choice h) τ

end RefCellOpenAdt

/-! ## Section 3: Part A — `RefCell<T>` Specs, `PL` Implementations, & `ExternFnBodySound` -/

section RefCellSignaturesAndSpecs

/-- Predicate checking whether region `r` occurs in a `LLBCSharp.Ty` (for `0 ∉ τ_env`). -/
def symTyHasRegion (r : LLBCSharp.RegionVar) : LLBCSharp.Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => symTyHasRegion r τ₀ || symTyHasRegion r τ₁
  | .ref ρ τ | .refMut ρ τ => (ρ == r) || symTyHasRegion r τ

theorem llbcShrLeaves_plain_nil {σ : LLBCSharp.Ty} (hnb : σ.hasBorrows = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (hp : OwnPlainValTy σ v hv) :
    llbcShrLeaves σ v hv = [] := by
  induction hp with
  | bool | int | unit | rawPtr | unsafeCell | adt => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [llbcShrLeaves, ih₀ hnb.1, ih₁ hnb.2]
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [llbcShrLeaves, ih hnb.1]
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [llbcShrLeaves, ih hnb.2]

theorem llbcShrLeaves_region_and_ty {r : LLBCSharp.RegionVar}
    {σ : LLBCSharp.Ty} (hr : symTyHasRegion r σ = Bool.false)
    (v : LLBC.Val) (hv : LLBCSharp.DataVal) :
    ∀ l ∈ llbcShrLeaves σ v hv, l.1 ≠ r ∧ symTyHasRegion r l.2.2.1 = Bool.false := by
  induction σ generalizing v hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff] at hr
    cases v <;> cases hv <;>
      simp only [llbcShrLeaves, List.mem_append, List.not_mem_nil, false_implies, implies_true]
    intro l hl
    rcases hl with hl₀ | hl₁
    · exact ih₀ hr.1 _ _ l hl₀
    · exact ih₁ hr.2 _ _ l hl₁
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff] at hr
    cases v <;> cases hv <;>
      simp only [llbcShrLeaves, List.not_mem_nil, false_implies, implies_true]
    · exact ih₀ hr.1 _ _
    · exact ih₁ hr.2 _ _
  | ref ρ τ _ =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr
    cases v <;>
      simp only [llbcShrLeaves, List.mem_singleton, List.not_mem_nil, false_implies, implies_true]
    intro l hl
    rcases hl with rfl
    exact hr
  | refMut ρ τ ih =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff] at hr
    cases v <;>
      simp only [llbcShrLeaves, List.not_mem_nil, false_implies, implies_true]
    intro l hl
    by_cases href : τ.hasRef = true
    · simp only [href, ↓reduceIte] at hl
      exact ih hr.2 _ _ l hl
    · simp only [href, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hl
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v <;> cases hv <;> simp [llbcShrLeaves]

theorem llbcShrLeaves_not_region_of_symTyHasRegion_false {r : LLBCSharp.RegionVar}
    {σ : LLBCSharp.Ty} (hr : symTyHasRegion r σ = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (_htm : TyMatchesLLBC σ v hv) :
    ∀ l ∈ llbcShrLeaves σ v hv, l.1 ≠ r :=
  fun l hl => (llbcShrLeaves_region_and_ty hr v hv l hl).1

theorem shrTokMatch_not_region_of_symTyHasRegion_false {r : LLBCSharp.RegionVar}
    {σ : LLBCSharp.Ty} (hr : symTyHasRegion r σ = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (_htm : TyMatchesLLBC σ v hv)
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hm : ShrTokMatch xs (llbcShrLeaves σ v hv)) :
    ∀ x ∈ xs, x.1 ≠ r := by
  have aux : ∀ (n : Nat)
      (xs' : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)),
      xs'.length ≤ n →
      ∀ (l : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal)),
        ShrTokMatch xs' l →
        (∀ y ∈ l, y.1 ≠ r ∧ symTyHasRegion r y.2.2.1 = Bool.false) →
        ∀ x ∈ xs', x.1 ≠ r := by
    intro n
    refine Nat.strongRecOn n (fun n ih xs' hlen l hm' hl x hx' => ?_)
    cases xs' with
    | nil => cases hx'
    | cons hd rest =>
      rcases hd with ⟨r_x, ℓ_pl, q, u_pl⟩
      cases l with
      | nil => simp at hm'
      | cons y leaves =>
        rcases y with ⟨r_l, ℓ_leaf, τ', hv'⟩
        simp only [ShrTokMatch_cons_cons] at hm'
        rcases hm' with ⟨hrx, _, _, _, htail⟩
        have hy := hl (r_l, ℓ_leaf, τ', hv') (List.Mem.head _)
        have hleaves : ∀ z ∈ leaves, z.1 ≠ r ∧ symTyHasRegion r z.2.2.1 = Bool.false :=
          fun z hz => hl z (List.Mem.tail _ hz)
        rcases List.mem_cons.mp hx' with rfl | hx_rest
        · rw [hrx]; exact hy.1
        · have hlt : rest.length < n := by simp at hlen; omega
          by_cases href : τ'.hasRef = true
          · simp only [href, ↓reduceIte] at htail
            cases hsp : splitCallShrFor τ' u_pl rest with
            | none => rw [hsp] at htail; cases htail
            | some p =>
              rcases p with ⟨xs_sub, xs_after⟩
              rw [hsp] at htail
              dsimp only at htail
              have happ := splitShrListFor_eq_some_append _ hsp
              rw [← happ.1, List.mem_append] at hx_rest
              rcases hx_rest with hsub | hafter
              · exact ih rest.length hlt xs_sub (by rw [← happ.1]; simp)
                  (llbcShrLeaves τ' u_pl hv') htail.1
                  (llbcShrLeaves_region_and_ty hy.2 u_pl hv') x hsub
              · exact ih rest.length hlt xs_after happ.2 leaves htail.2 hleaves x hafter
          · simp only [href, Bool.false_eq_true, ↓reduceIte] at htail
            exact ih rest.length hlt rest (Nat.le_refl _) leaves htail hleaves x hx_rest
  exact aux xs.length xs (Nat.le_refl _) (llbcShrLeaves σ v hv) hm
    (llbcShrLeaves_region_and_ty hr v hv)

/-! #### `LLBC.FunSig` Specifications -/

def refcellNewSigOf (τ : LLBC.Ty) (name : String := "refcell_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (refCellSpec τ) }

def refcellIntoInnerSigOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("r", .adt (refCellSpec τ))], retTy := τ }

def refcellBorrowCbSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (cbName : String) : LLBC.FunSig :=
  { name := cbName, regions := 0 :: rs_env, params := [("x", .ref 0 τ), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellWithBorrowSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String) : LLBC.FunSig :=
  { name, regions := 0 :: rs_env, params := [("r", .ref 0 (.adt (refCellSpec τ))), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellMutCbSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (cbName : String) : LLBC.FunSig :=
  { name := cbName, regions := 0 :: rs_env, params := [("x", .refMut 0 τ), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellWithBorrowMutSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String) : LLBC.FunSig :=
  { name, regions := 0 :: rs_env, params := [("r", .ref 0 (.adt (refCellSpec τ))), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

/-! #### `PL.FunDecl` Implementations -/

def refcellNewPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := 1 + τ.sizeof,
    body := .seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
      (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") τ.sizeof))) .ret) }

def refcellIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : PL.FunDecl :=
  { name, params := ["r"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) τ.sizeof))) .ret }

def refcellWithBorrowPLDeclOf (τ_env τ_ret : LLBC.Ty) (name cbName : String) : PL.FunDecl :=
  { name,
    params := ["r", "env"],
    locals := [("flag", 1), ("cond", 1), ("ptr_v", 1), ("nflag", 1)],
    retVar := "ret",
    retSz := τ_ret.sizeof,
    body := .seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
      (.seq (.assign (.var "cond") (.binop .le (.copy (.var "flag") 1) (.lit (.int (-1)))))
        (.ite (.copy (.var "cond") 1)
          .panic
          (.seq (.assign (.var "nflag") (.binop .add (.copy (.var "flag") 1) (.lit (.int 1))))
            (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag") 1)))
              (.seq (.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1)))
                (.seq (.call (.var "ret") cbName [.copy (.var "ptr_v") 1, .copy (.var "env") τ_env.sizeof] .abort)
                  (.seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
                    (.seq (.assign (.var "nflag") (.binop .sub (.copy (.var "flag") 1) (.lit (.int 1))))
                      (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag") 1)))
                        .ret))))))))) }

def refcellWithBorrowMutPLDeclOf (τ_env τ_ret : LLBC.Ty) (name cbName : String) : PL.FunDecl :=
  { name,
    params := ["r", "env"],
    locals := [("flag", 1), ("cond", 1), ("ptr_v", 1)],
    retVar := "ret",
    retSz := τ_ret.sizeof,
    body := .seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
      (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "flag") 1) (.lit (.int 0))))
        (.ite (.copy (.var "cond") 1)
          (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1)))))
            (.seq (.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1)))
              (.seq (.call (.var "ret") cbName [.copy (.var "ptr_v") 1, .copy (.var "env") τ_env.sizeof] .abort)
                (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0))))
                  .ret))))
          .panic)) }

/-! #### ITree Models (`SpecE`, `domain := "refcell"`) -/

def refcellNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Nat :=
  SpecE.call "refcell" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "RefCell" .nat)) (some (1, .bot τ))

def refcellNewFnOf (τ : LLBC.Ty) (name : String := "refcell_new") :
    FnLean SpecE (refcellNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcellNewCore τ x)

def refcellIntoInnerCore (τ : LLBC.Ty) (rcid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "refcell" "into_inner" [.adt "RefCell" (.nat rcid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def refcellIntoInnerFnOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    FnLean SpecE (refcellIntoInnerSigOf τ name).toSymbolicStub :=
  fun rcid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcellIntoInnerCore τ rcid)

theorem refCellSpec_hasBorrows_eq (τ : LLBC.Ty) :
    (LLBCSharp.Ty.adt (refCellSpec τ)).hasBorrows = (toSymbolicTy τ).hasBorrows := by
  simp [LLBCSharp.Ty.hasBorrows, refCellSpec, LLBC.AdtSpec.regionArgs,
    LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows]

theorem refcellWithBorrowSig_noMut (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false) :
    (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
  hasNonStaticMutSignature_false_of_hasMutSignature_false (by
    have hrc_mut : (refCellSpec τ).hasMutBorrowsIn (refCellSpec τ).allRegions = Bool.false :=
      LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false
        ((refCellSpec_hasBorrows_eq τ).trans hnb_τ)
    dsimp only [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows]
    rw [hrc_mut, hnb_env, hnb_ret]
    rfl)

theorem refcellWithBorrowMutSig_noMut (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false) :
    (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
  hasNonStaticMutSignature_false_of_hasMutSignature_false (by
    have hrc_mut : (refCellSpec τ).hasMutBorrowsIn (refCellSpec τ).allRegions = Bool.false :=
      LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false
        ((refCellSpec_hasBorrows_eq τ).trans hnb_τ)
    dsimp only [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows]
    rw [hrc_mut, hnb_env, hnb_ret]
    rfl)

def refcellWithBorrowCore (τ τ_env τ_ret : LLBC.Ty)
    (cbSem : LLBCSharp.FnSem SpecE) (rcid : Nat) (env : eraseTy (toSymbolicTy τ_env)) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ_ret)) :=
  ITree.bind
    (SpecE.call "refcell" "borrow_enter" [.adt "RefCell" (.nat rcid)]
      (.optData (.pair .int (eraseTyData (toSymbolicTy τ)))) (some (1, .bot τ)))
    fun opt_z =>
      match opt_z with
      | none => ITree.unwind
      | some (depth_i, z) =>
        ITree.bind (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z,
            toDataVal (toSymbolicTy τ_env) env])
          fun
          | .inr _ => ITree.abort
          | .inl (hv_ret, _) =>
            match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
            | none => ITree.ub
            | some r_ret =>
              ITree.bind
                (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int depth_i]
                  (.data .unit) (some (1, .bot τ)))
                fun _ => .ret r_ret

def refcellWithBorrowFnOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    FnLean SpecE (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [LLBCSharp.EraseReturn, refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
            simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (refcellWithBorrowCore τ τ_env τ_ret cbSem args.1 args.2)

def refcellWithBorrowMutCore (τ τ_env τ_ret : LLBC.Ty)
    (cbSem : LLBCSharp.FnSem SpecE) (rcid : Nat) (env : eraseTy (toSymbolicTy τ_env)) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ_ret)) :=
  ITree.bind
    (SpecE.call "refcell" "mut_enter" [.adt "RefCell" (.nat rcid)]
      (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun opt_z =>
      match opt_z with
      | none => ITree.unwind
      | some z =>
        ITree.bind (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z,
            toDataVal (toSymbolicTy τ_env) env])
          fun
          | .inr _ => ITree.abort
          | .inl (hv_ret, backClosures) =>
            match backClosures with
            | back0 :: _ =>
              ITree.bind (back0 []) fun loan_dvs =>
                match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
                | [hv_new], some r_ret =>
                  ITree.bind
                    (SpecE.call "refcell" "mut_exit"
                      [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                    fun _ => .ret r_ret
                | _, _ => ITree.ub
            | [] => ITree.ub

def refcellWithBorrowMutFnOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    FnLean SpecE (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [LLBCSharp.EraseReturn, refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
            simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (refcellWithBorrowMutCore τ τ_env τ_ret cbSem args.1 args.2)

/-! #### `ExternFun` Packagers -/

abbrev refcellNewExternOf (τ : LLBC.Ty) (name : String := "refcell_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (refcellNewSigOf τ name) (refcellNewPLDeclOf τ name) (refcellNewFnOf τ name)

abbrev refcellIntoInnerExternOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (refcellIntoInnerSigOf τ name) (refcellIntoInnerPLDeclOf τ name)
    (refcellIntoInnerFnOf τ name)

abbrev refcellWithBorrowExternOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) : ExternFun SpecE :=
  ExternFun.ofFnLean
    (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name)
    (refcellWithBorrowPLDeclOf τ_env τ_ret name cbName)
    (refcellWithBorrowFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name hnb_τ)

abbrev refcellWithBorrowMutExternOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) : ExternFun SpecE :=
  ExternFun.ofFnLean
    (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name)
    (refcellWithBorrowMutPLDeclOf τ_env τ_ret name cbName)
    (refcellWithBorrowMutFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name hnb_τ)

/-! #### `HoareMagicSpec` for `domain := "refcell"` -/

def refcellMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"refcell", "new", [hv_x], some (_, .bot τ), .data (.adt "RefCell" .nat)⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun hv res => iprop(∃ rcid : _root_.Iris.GName,
          ⌜res = rcid⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)) }
  | ⟨"refcell", "into_inner", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝) }
  | ⟨"refcell", "borrow_enter", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .optData (.pair .int dt)⟩ =>
    some
      { Idx := Nat × LLBCSharp.DataVal
        Pre := fun ⟨depth, hv⟩ => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth))
        Post := fun ⟨depth, hv⟩ res =>
          match res with
          | none => iprop(False)
          | some p => iprop(⌜p.1 = (depth : Int) ∧ toDataValD dt p.2 = hv⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth + 1)) }
  | ⟨"refcell", "borrow_exit", [.adt "RefCell" (.nat rcid), .int depth_i], some (_, .bot _τ), .data .unit⟩ =>
    some
      { Idx := Nat × LLBCSharp.DataVal
        Pre := fun ⟨depth_after, hv⟩ => iprop(⌜(depth_after : Int) = depth_i⌝ ∗
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after + 1))
        Post := fun ⟨depth_after, hv⟩ _ =>
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after) }
  | ⟨"refcell", "mut_enter", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .optData dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
        Post := fun hv res =>
          match res with
          | none => iprop(False)
          | some z => iprop(⌜toDataValD dt z = hv⌝) }
  | ⟨"refcell", "mut_exit", [.adt "RefCell" (.nat rcid), hv_new], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := Unit
        Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun _ _ => iprop(refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0)) }
  | _ => none

def refcellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare (refcellMagicSpec γt)

def HasRefcellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "refcell" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (refcellMagicSpecs γt).run c M Ψ

theorem hasRefcellMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF] :
    HasRefcellMagicSpecs (refcellMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

theorem hasRefcellMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (hrefcell : ∀ γt, specs γt "refcell" = refcellMagicSpecs γt) :
    HasRefcellMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrefcell γt]
  exact fupd_intro

def RefcellMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (_γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "refcell" →
    (refcellMagicSpecs _γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem refcellMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) :
    RefcellMagicSpecsIn γt (refcellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem refcellMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) (specs : String → MagicSpecs GF SpecE)
    (hrefcell : specs "refcell" = refcellMagicSpecs γt) :
    RefcellMagicSpecsIn γt (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrefcell]

theorem wpWith_refcell_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : Nat → IProp GF)
    (hval : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ))) :
    (∀ (rcid : _root_.Iris.GName),
      refCellModel rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x, 0) ={M}=∗ Φ rcid) -∗
    wpWith MSpec M Φ_panic (refcellNewCore τ x) Φ := by
  iintro Hk
  dsimp only [refcellNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hval⟩
  · iintro %res ⟨%rcid, %hres, Hmod⟩
    subst hres
    iapply Hk $$ Hmod

theorem wpWith_refcell_into_inner {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (refcellIntoInnerCore τ rcid) Φ := by
  iintro Hmod Hk
  dsimp only [refcellIntoInnerCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %z %hz
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

theorem wpWith_refcell_with_borrow {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ τ_env τ_ret : LLBC.Ty) (cbSem : LLBCSharp.FnSem SpecE)
    (rcid : Nat) (depth : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (env : eraseTy (toSymbolicTy τ_env))
    (Φ : eraseTy (toSymbolicTy τ_ret) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ -∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) -∗
      wpWithFail MSpec M Φ_fail (cbSem [toDataVal (toSymbolicTy τ) x, toDataVal (toSymbolicTy τ_env) env])
        (fun
          | .inr _ => iprop(|={M}=> Φ_fail.onAbort)
          | .inl (hv_ret, _) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret)),
              ⌜LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) ∗
              (refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) ={M}=∗ Φ r_ret)))) -∗
    wpWithFail MSpec M Φ_fail (refcellWithBorrowCore τ τ_env τ_ret cbSem rcid env) Φ := by
  iintro Hmod Hk
  dsimp only [refcellWithBorrowCore, SpecE.call]
  rw [wpWithFail_bind_eq, wpWithFail_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (depth, hv)
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %opt_z Hpost
    cases opt_z with
    | none =>
      iexfalso; iexact Hpost
    | some p =>
      rcases p with ⟨depth_i, z⟩
      dsimp only
      icases Hpost with ⟨⟨%hdep, %hz⟩, Hmod'⟩
      have harg_eq : toDataValD (eraseTyData (toSymbolicTy τ)) z =
          toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) := by
        rw [toDataVal_dataToEraseTy]
      rw [harg_eq, wpWithFail_bind_eq]
      iapply (wpWithFail_wand (Φ₁ := fun
          | .inr _ => iprop(|={M}=> Φ_fail.onAbort)
          | .inl (hv_ret, _) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret)),
              ⌜LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) ∗
              (refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) ={M}=∗ Φ r_ret))))
      · iintro %res_cb
        cases res_cb with
        | inr _ =>
          dsimp only
          rw [wpWithFail_abort]
          iintro $
        | inl p_ret =>
          rcases p_ret with ⟨hv_ret, _backs⟩
          dsimp only
          iintro ⟨%r_ret, %hof, Hmod_back, HΦ⟩
          rw [hof, wpWithFail_bind_eq, wpWithFail_trigger_inr (E := SpecE)]
          iapply (hin _ M _ rfl)
          simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
          imodintro
          iexists (depth, hv)
          isplitl [Hmod_back]
          · isplitl []; · ipureintro; exact hdep.symm
            · iexact Hmod_back
          iintro %_ Hmod_final
          rw [wpWithFail_ret]
          iapply HΦ $$ Hmod_final
      · iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) [] Hmod'
        ipureintro
        rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
        exact hz

theorem wpWith_refcell_with_borrow_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ τ_env τ_ret : LLBC.Ty) (cbSem : LLBCSharp.FnSem SpecE)
    (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (env : eraseTy (toSymbolicTy τ_env))
    (Φ : eraseTy (toSymbolicTy τ_ret) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ -∗
      wpWithFail MSpec M Φ_fail (cbSem [toDataVal (toSymbolicTy τ) x, toDataVal (toSymbolicTy τ_env) env])
        (fun
          | .inr _ => iprop(|={M}=> Φ_fail.onAbort)
          | .inl (hv_ret, backClosures) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret))
              (back0 : LLBCSharp.BackClosure SpecE) (backs : List (LLBCSharp.BackClosure SpecE)),
              ⌜backClosures = back0 :: backs ∧ LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
              wpWithFail MSpec M Φ_fail (back0 []) (fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
                ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
                (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret)))))) -∗
    wpWithFail MSpec M Φ_fail (refcellWithBorrowMutCore τ τ_env τ_ret cbSem rcid env) Φ := by
  iintro Hmod Hk
  dsimp only [refcellWithBorrowMutCore, SpecE.call]
  rw [wpWithFail_bind_eq, wpWithFail_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %opt_z Hpost
    cases opt_z with
    | none =>
      iexfalso; iexact Hpost
    | some z =>
      dsimp only
      icases Hpost with %hz
      have harg_eq : toDataValD (eraseTyData (toSymbolicTy τ)) z =
          toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) := by
        rw [toDataVal_dataToEraseTy]
      rw [harg_eq, wpWithFail_bind_eq]
      iapply (wpWithFail_wand (Φ₁ := fun
          | .inr _ => iprop(|={M}=> Φ_fail.onAbort)
          | .inl (hv_ret, backClosures) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret))
              (back0 : LLBCSharp.BackClosure SpecE) (backs : List (LLBCSharp.BackClosure SpecE)),
              ⌜backClosures = back0 :: backs ∧ LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
              wpWithFail MSpec M Φ_fail (back0 []) (fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
                ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
                (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret))))))
      · iintro %res_cb
        cases res_cb with
        | inr _ =>
          dsimp only
          rw [wpWithFail_abort]
          iintro $
        | inl p_ret =>
          rcases p_ret with ⟨hv_ret, backClosures⟩
          dsimp only
          iintro ⟨%r_ret, %back0, %backs, ⟨%hb_eq, %hof⟩, Hback⟩
          subst hb_eq
          rw [wpWithFail_bind_eq]
          iapply (wpWithFail_wand (Φ₁ := fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
              ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
              (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret))))
          · iintro %loan_dvs
            iintro ⟨%hv_new, ⟨%hl_eq, %hval_new⟩, HΦ⟩
            subst hl_eq
            rw [hof, wpWithFail_bind_eq, wpWithFail_trigger_inr (E := SpecE)]
            iapply (hin _ M _ rfl)
            simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
            imodintro
            iexists ()
            isplitl []; · ipureintro; exact hval_new
            · iintro %_ Hmod_new
              rw [wpWithFail_ret]
              iapply HΦ $$ Hmod_new
          · iexact Hback
      · iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
        ipureintro
        rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
        exact hz

/-! ### Trigger-Level Direct-Style `ITree` WPs for `RefCell<T>` (for `wp_apply`) -/

theorem wp_refcell_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "new", args := [toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data (.adt "RefCell" .nat) })
        (fun rcid => refCellModel rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x, 0)) := by
  have h := wpWith_refcell_new (GF := GF) hin (M := M) (Φ_panic := Φ_panic) τ x
    (fun rcid => refCellModel rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x, 0))
    (toDataVal_hasTy (toSymbolicTy τ) x)
  dsimp only [refcellNewCore, SpecE.call] at h
  iapply h
  iintro %rcid Hmod
  imodintro
  iexact Hmod

theorem wp_refcell_into_inner_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (rcid : Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "into_inner",
            args := [.adt "RefCell" (.nat rcid)],
            extra := some (1, .bot τ), ret := .data dt })
        (fun z => iprop(⌜z = LLBCSharp.fromDataValD dt hv⌝)) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []
    · ipureintro; refine ⟨hdt, ?_⟩; subst hdt hx; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %z %hz
    imodintro
    ipureintro
    subst hz
    exact (LLBCSharp.fromDataValD_toDataValD dt z).symm

theorem wp_refcell_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (rcid : Nat) {hv : LLBCSharp.DataVal}
    (x : eraseTy (toSymbolicTy τ))
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "mut_enter",
            args := [.adt "RefCell" (.nat rcid)],
            extra := some (1, .bot τ), ret := .optData dt })
        (fun opt => iprop(⌜opt = some (LLBCSharp.fromDataValD dt hv)⌝)) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []
    · ipureintro; refine ⟨hdt, ?_⟩; subst hdt hx; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %opt Hpost
    cases opt with
    | none => iexfalso; iexact Hpost
    | some z =>
      icases Hpost with %hz
      imodintro
      ipureintro
      subst hz
      exact congrArg some (LLBCSharp.fromDataValD_toDataValD dt z).symm

theorem wp_refcell_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (rcid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "mut_exit",
            args := [.adt "RefCell" (.nat rcid), toDataVal (toSymbolicTy τ) x],
            extra := some (1, .bot τ), ret := .data .unit })
        (fun _ => refCellModel rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x, 0)) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists ()
  isplitl []
  · ipureintro; exact toDataVal_hasTy (toSymbolicTy τ) x
  · iintro %_ Hmod
    imodintro
    iexact Hmod

theorem wp_refcell_borrow_enter_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) (rcid : Nat) (depth depth' : Nat)
    {hv : LLBCSharp.DataVal} (x : eraseTy (toSymbolicTy τ))
    (hdep : depth' = depth + 1 := by rfl)
    (hdt : dt = eraseTyData (toSymbolicTy τ) := by rfl)
    (hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "borrow_enter",
            args := [.adt "RefCell" (.nat rcid)],
            extra := some (1, .bot τ), ret := .optData (.pair .int dt) })
        (fun opt => iprop(⌜opt = some ((depth : Int), LLBCSharp.fromDataValD dt hv)⌝ ∗
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth' : Int)))) := by
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (depth, hv)
  isplitl [Hmod]
  · isplitl []
    · ipureintro; refine ⟨hdt, ?_⟩; subst hdt hx; exact toDataVal_hasTy _ _
    · iexact Hmod
  · iintro %opt Hpost
    cases opt with
    | none => iexfalso; iexact Hpost
    | some p =>
      rcases p with ⟨d, z⟩
      icases Hpost with ⟨⟨%hd, %hz⟩, Hmod'⟩
      have hcast : ((depth : Nat) : Int) + 1 = ((depth' : Nat) : Int) := by subst hdep; omega
      irevert Hmod'
      rw [hcast]
      iintro Hmod'
      imodintro
      isplitl []
      · ipureintro
        subst hz
        exact congrArg some (Prod.ext hd (LLBCSharp.fromDataValD_toDataValD dt z).symm)
      · iexact Hmod'

theorem wp_refcell_borrow_exit_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (rcid : Nat) (depth depth' : Nat)
    {hv : LLBCSharp.DataVal} (x : eraseTy (toSymbolicTy τ))
    (hdep : depth' = depth + 1 := by rfl)
    (_hx : toDataVal (toSymbolicTy τ) x = hv := by rfl) :
    ⊢@{IProp GF}
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth' : Int)) -∗
      wpWith MSpec M Φ_panic
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "refcell", op := "borrow_exit",
            args := [.adt "RefCell" (.nat rcid), .int (depth : Int)],
            extra := some (1, .bot τ), ret := .data .unit })
        (fun _ => refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int))) := by
  have hcast : ((depth' : Nat) : Int) = ((depth : Nat) : Int) + 1 := by subst hdep; omega
  iintro Hmod
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (depth, hv)
  isplitl [Hmod]
  · isplitl []; · ipureintro; rfl
    · irevert Hmod; rw [hcast]; iintro Hmod; iexact Hmod
  · iintro %_ Hmod'
    imodintro
    iexact Hmod'

end RefCellSignaturesAndSpecs


end LeanDev.LLBC.RefCellLib
