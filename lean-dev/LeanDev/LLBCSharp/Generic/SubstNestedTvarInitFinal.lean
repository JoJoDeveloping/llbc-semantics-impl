import LeanDev.LLBCSharp.Generic.SubstNestedTvarRegions

/-!
# 2-Tier Nested `&mut` in `T` — `InitSymGen` & `FinalSymGen` Lowering (`Generic/SubstNestedTvarInitFinal.lean`)

`nested2_absIds_nodup`, `buildGenAbsList_substNested2`, `initSymGen_substNested2`,
`finalSymGen_substNested2`, and `finalSymGenPanic_substNested2`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

section Nested2InitFinal

theorem nested2AbsIds_length {gfd : GFunDecl} {θ : TySubst}
    {absIds mainImpIds : List LLBCSharp.AbsId}
    (hwf : FunDeclNested2SubstWF gfd θ)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length) :
    (nested2AbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
  have hval := hwf.1; have hnd := hwf.2.1
  have hreg_eq : (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => tpNested2Regions θ p.1) := by
    change instRegions gfd.tyParams gfd.regions θ = _
    rw [instRegions_eq_nested2 hval hnd, flatMap_tpNested2Regions_eq_implicit hwf]
  rw [hreg_eq, nested2AbsIds, List.length_append, List.length_append, List.length_map, hlenAbs]
  congr 1
  have haux : ∀ (ids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = imps.length → (∀ p ∈ imps, p.1 ∈ gfd.tyParams) →
      ((ids.zip imps).flatMap fun (_, (tp, _)) =>
        if tpIsNested2 θ tp then [0, 0] else ([] : List LLBCSharp.AbsId)).length =
      (imps.flatMap (fun p => tpNested2Regions θ p.1)).length := by
    intro ids imps hlen hmem
    induction ids generalizing imps with
    | nil => cases imps <;> simp_all
    | cons id rest ih =>
      cases imps with
      | nil => cases hlen
      | cons p prest =>
        simp only [List.length_cons] at hlen
        have h1 : p.1 ∈ gfd.tyParams := hmem p List.mem_cons_self
        have hrest := ih prest (Nat.succ.inj hlen) (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
        simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append]
        rw [hrest]; congr 1
        rcases tpNested2Regions_eq_of_valid hval h1 with ⟨hb, hreg, _⟩ |
            ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, _, _, _, _, hreg, _⟩
        · have hnf : tpIsNested2 θ p.1 = false := by
            cases hτs : LLBCSharp.toSymbolicTy (θ p.1.id) <;>
              simp_all [tpIsNested2, LLBCSharp.Ty.hasBorrows]
          simp [hnf, hreg]
        · have hnt : tpIsNested2 θ p.1 = true := by simp [tpIsNested2, hτs, hbor]
          simp [hnt, hreg]
  have hf := haux mainImpIds gfd.implicitRegions hlenImp (fun p hp => by
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
    obtain ⟨tp, htp, heq⟩ := hp
    split at heq <;> simp at heq; obtain ⟨_, _, rfl⟩ := heq; exact htp)
  have hlen_eq : (fun (x : LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar)) =>
      (if tpIsNested2 θ x.2.1 then [nestedTvarAbsId x.1 0, nestedTvarAbsId x.1 2] else []).length) =
    (fun (x : LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar)) =>
      (if tpIsNested2 θ x.2.1 then [0, 0] else ([] : List LLBCSharp.AbsId)).length) := by
    funext x; split <;> rfl
  simpa [List.length_flatMap, hlen_eq] using hf

theorem nested2PipeIds_length {gfd : GFunDecl} {θ : TySubst} {mainImpIds : List LLBCSharp.AbsId}
    (hwf : FunDeclNested2SubstWF gfd θ) (hlenImp : mainImpIds.length = gfd.implicitRegions.length) :
    (nested2PipeIds gfd θ mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions.length := by
  have hval := hwf.1
  rw [fd_nestedInnerRegions_eq_nested2 hwf, flatMap_tpNested2InnerRegions_eq_implicit hwf]
  have haux : ∀ (ids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = imps.length → (∀ p ∈ imps, p.1 ∈ gfd.tyParams) →
      ((ids.zip imps).flatMap fun (id, (tp, _)) =>
        if tpIsNested2 θ tp then [nestedTvarAbsId id 1] else []).length =
      (imps.flatMap (fun p => tpNested2InnerRegions θ p.1)).length := by
    intro ids imps hlen hmem
    induction ids generalizing imps with
    | nil => cases imps <;> simp_all
    | cons id rest ih =>
      cases imps with
      | nil => cases hlen
      | cons p prest =>
        simp only [List.length_cons] at hlen
        have h1 : p.1 ∈ gfd.tyParams := hmem p List.mem_cons_self
        have hrest := ih prest (Nat.succ.inj hlen) (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
        simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append]
        rw [hrest]; congr 1
        rcases tpNested2Regions_eq_of_valid hval h1 with ⟨hb, _, hin⟩ |
            ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, _, _, _, _, _, hin⟩
        · have hnf : tpIsNested2 θ p.1 = false := by
            cases hτs : LLBCSharp.toSymbolicTy (θ p.1.id) <;>
              simp_all [tpIsNested2, LLBCSharp.Ty.hasBorrows]
          simp [hnf, hin]
        · have hnt : tpIsNested2 θ p.1 = true := by simp [tpIsNested2, hτs, hbor]
          simp [hnt, hin]
  exact haux mainImpIds gfd.implicitRegions hlenImp (fun p hp => by
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
    obtain ⟨tp, htp, heq⟩ := hp
    split at heq <;> simp at heq; obtain ⟨_, _, rfl⟩ := heq; exact htp)

private theorem nodup_map_fst_zip_left {α β : Type _} :
    ∀ (xs : List α) (ys : List β), xs.Nodup → ((xs.zip ys).map Prod.fst).Nodup
  | [], _, _ => by simp
  | _, [], _ => by simp
  | x :: xs, _ :: ys, h => by
    rw [List.nodup_cons] at h
    rw [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => h.1 ?_, nodup_map_fst_zip_left xs ys h.2⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
    dsimp only at hpeq; rw [← hpeq]; exact (List.of_mem_zip hp).1

theorem nested2_absIds_nodup (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hnd : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (nested2AbsIds gfd θ absIds mainImpIds ++ nested2PipeIds gfd θ mainImpIds).Nodup := by
  have hnd_a : absIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hnd_m : mainImpIds.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj_am : ∀ x ∈ absIds, x ∉ mainImpIds := fun x hx hm =>
    (List.nodup_append.mp hnd).2.2 x (List.mem_append_left _ hx) x hm rfl
  let tag (aid : LLBCSharp.AbsId) (k : Nat) := nestedTvarAbsId aid k
  have htag_inj : ∀ {a b k₁ k₂}, k₁ < 3 → k₂ < 3 → tag a k₁ = tag b k₂ → a = b ∧ k₁ = k₂ :=
    fun hk₁ hk₂ h => nestedTvarAbsId_inj hk₁ hk₂ h
  have hnd_map : (absIds.map (tag · 0)).Nodup := by
    have haux : ∀ l : List LLBCSharp.AbsId, l.Nodup → (l.map (tag · 0)).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.nodup_cons]
        rw [List.nodup_cons] at hl
        refine ⟨fun hm => ?_, ih hl.2⟩
        obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
        exact hl.1 ((htag_inj (by omega) (by omega) hbeq).1 ▸ hb)
    exact haux absIds hnd_a
  have hnd_imp : ∀ (l : List (LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar))),
      (l.map Prod.fst).Nodup →
      ((l.flatMap fun (id, (tp, _)) => if tpIsNested2 θ tp then [tag id 0, tag id 2] else []) ++
       (l.flatMap fun (id, (tp, _)) => if tpIsNested2 θ tp then [tag id 1] else [])).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      have ih' := ih hl.2
      simp only [List.flatMap_cons]
      by_cases hn : tpIsNested2 θ x.2.1 = true
      · simp only [hn, ↓reduceIte]
        have hnot : ∀ k < 3, tag x.1 k ∉
            ((xs.flatMap fun (id, (tp, _)) => if tpIsNested2 θ tp then [tag id 0, tag id 2] else []) ++
             (xs.flatMap fun (id, (tp, _)) => if tpIsNested2 θ tp then [tag id 1] else [])) := by
          intro k hk hmem
          rw [List.mem_append] at hmem
          rcases hmem with hm | hm <;> rw [List.mem_flatMap] at hm
          · obtain ⟨y, hy, hmy⟩ := hm
            by_cases hcn : tpIsNested2 θ y.2.1 = true <;> simp [hcn] at hmy
            rcases hmy with h0 | h2
            · have := (htag_inj hk (by omega) h0).1; exact hl.1 (this ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
            · have := (htag_inj hk (by omega) h2).1; exact hl.1 (this ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
          · obtain ⟨y, hy, hmy⟩ := hm
            by_cases hcn : tpIsNested2 θ y.2.1 = true <;> simp [hcn] at hmy
            have := (htag_inj hk (by omega) hmy).1; exact hl.1 (this ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
        have h02 : tag x.1 0 ≠ tag x.1 2 := fun h => by have := (htag_inj (by omega) (by omega) h).2; omega
        have h01 : tag x.1 0 ≠ tag x.1 1 := fun h => by have := (htag_inj (by omega) (by omega) h).2; omega
        have h21 : tag x.1 2 ≠ tag x.1 1 := fun h => by have := (htag_inj (by omega) (by omega) h).2; omega
        have h1_not_l := fun hm => hnot 1 (by omega) (List.mem_append_left _ hm)
        have h1_not_r := fun hm => hnot 1 (by omega) (List.mem_append_right _ hm)
        have hih_parts := List.nodup_append.mp ih'
        simp only [List.cons_append]
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
        · intro hm
          rcases List.mem_cons.mp hm with h02' | hm1
          · exact h02 h02'
          · rcases List.mem_append.mp hm1 with hL1 | hm2
            · exact hnot 0 (by omega) (List.mem_append_left _ hL1)
            · rcases List.mem_cons.mp hm2 with h01' | hL2
              · exact h01 h01'
              · exact hnot 0 (by omega) (List.mem_append_right _ hL2)
        · intro hm
          rcases List.mem_append.mp hm with hL1 | hm2
          · exact hnot 2 (by omega) (List.mem_append_left _ hL1)
          · rcases List.mem_cons.mp hm2 with h21' | hL2
            · exact h21 h21'
            · exact hnot 2 (by omega) (List.mem_append_right _ hL2)
        · exact List.nodup_append.mpr ⟨hih_parts.1, List.nodup_cons.mpr ⟨h1_not_r, hih_parts.2.1⟩,
            fun b hb c hc hbc => by
              rcases List.mem_cons.mp hc with rfl | hcr
              · exact h1_not_l (hbc ▸ hb)
              · exact hih_parts.2.2 b hb c hcr hbc⟩
      · have hnf : tpIsNested2 θ x.2.1 = false := Bool.eq_false_iff.mpr hn
        simpa [hnf] using ih'
  have hnd_zip := hnd_imp (mainImpIds.zip gfd.implicitRegions)
    (nodup_map_fst_zip_left mainImpIds gfd.implicitRegions hnd_m)
  dsimp only [nested2AbsIds, nested2PipeIds]
  rw [List.append_assoc, List.nodup_append]
  refine ⟨hnd_map, hnd_zip, ?_⟩
  intro y hy b hb
  rw [List.mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy
  rw [List.mem_append] at hb
  rcases hb with hm | hm <;> rw [List.mem_flatMap] at hm
  · obtain ⟨p, hp, hmp⟩ := hm
    split at hmp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
      rcases hmp with h0 | h2
      · intro h; exact hdisj_am a ha ((htag_inj (by omega) (by omega) (h.trans h0)).1 ▸ (List.of_mem_zip hp).1)
      · intro h; have := (htag_inj (by omega) (by omega) (h.trans h2)).2; omega
    · cases hmp
  · obtain ⟨p, hp, hmp⟩ := hm
    split at hmp
    · simp only [List.mem_singleton] at hmp
      intro h; have := (htag_inj (by omega) (by omega) (h.trans hmp)).2; omega
    · cases hmp

private theorem lookupRegionAbsId?_mem_fst_eq {pairs : List (LLBCSharp.AbsId × LLBC.RegionVar)}
    {id : LLBCSharp.AbsId} {r : LLBC.RegionVar}
    (hnd : (pairs.map Prod.snd).Nodup) (hmem : (id, r) ∈ pairs) :
    LLBCSharp.lookupRegionAbsId? pairs r = some id := by
  induction pairs with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [LLBCSharp.lookupRegionAbsId?, List.findSome?]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : (p.2 == r) = false := beq_false_of_ne fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨(id, r), htail, rfl⟩)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htail

private theorem map_snd_zip_eq_self_n2 {α β : Type _} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1; exact map_snd_zip_eq_self_n2 (Nat.succ.inj (by simpa using h))

private theorem find?_snd_zip_mem {α β : Type _} [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} {a : α} {b : β}
    (hnd : ys.Nodup) (hmem : (a, b) ∈ xs.zip ys) :
    (xs.zip ys).find? (fun p => p.2 == b) = some (a, b) := by
  induction xs generalizing ys with
  | nil => cases hmem
  | cons x xs ih =>
    cases ys with
    | nil => cases hmem
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      rw [List.zip_cons_cons] at hmem ⊢
      simp only [List.find?]
      rcases List.mem_cons.mp hmem with h | htail
      · cases h; simp
      · by_cases heq : y = b
        · subst heq; exact absurd (List.of_mem_zip htail).2 hnd.1
        · have hne : (y == b) = false := by cases h : y == b <;> simp_all
          simp only [hne]
          exact ih hnd.2 htail

private theorem list_filter_eq_singleton_of_nodup {α : Type _} {p : α → Bool} {l : List α}
    (hnd : l.Nodup) {x : α} (hx : x ∈ l) (hpx : p x = true)
    (huniq : ∀ y ∈ l, p y = true → y = x) :
    l.filter p = [x] := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · simp only [hpx, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy hpy
      have heq := huniq y (List.mem_cons_of_mem _ hy) hpy
      exact hnd.1 (heq ▸ hy)
    · have ha : p a = false := Bool.eq_false_iff.mpr fun hpa => by
        have heq := huniq a List.mem_cons_self hpa
        exact hnd.1 (heq ▸ htail)
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htail (fun y hy => huniq y (List.mem_cons_of_mem _ hy))

private theorem zip_nested2Main_mem {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ (ids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = imps.length → (∀ p ∈ imps, p.1 ∈ tps) →
      ((ids.zip imps).flatMap fun (id, (tp, _)) =>
        if tpIsNested2 θ tp then [nestedTvarAbsId id 0, nestedTvarAbsId id 2] else []).zip
        (imps.flatMap fun p => tpNested2Regions θ p.1) =
      (ids.zip imps).flatMap fun (id, (tp, _)) =>
        match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut ρ_out τ_in =>
          if τ_in.hasBorrows then
            match τ_in.allRegions.eraseDups with
            | [ρ_in] => [(nestedTvarAbsId id 0, ρ_out), (nestedTvarAbsId id 2, ρ_in)]
            | _ => []
          else []
        | _ => []
  | [], [], _, _ => rfl
  | id :: ids, p :: imps, hlen, hmem => by
    simp only [List.length_cons] at hlen
    have hp := hmem p List.mem_cons_self
    have hrest := zip_nested2Main_mem hval ids imps (Nat.succ.inj hlen)
      (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rcases tpNested2Regions_eq_of_valid hval hp with ⟨hb, hreg, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, _, hed, _, _, hreg, _⟩
    · have hnf : tpIsNested2 θ p.1 = false := by
        cases hτ : LLBCSharp.toSymbolicTy (θ p.1.id) <;>
          simp_all [tpIsNested2, LLBCSharp.Ty.hasBorrows]
      have hmn : (match LLBCSharp.toSymbolicTy (θ p.1.id) with
          | .refMut ρ_out τ_in => if τ_in.hasBorrows then match τ_in.allRegions.eraseDups with
              | [ρ_in] => [(nestedTvarAbsId id 0, ρ_out), (nestedTvarAbsId id 2, ρ_in)] | _ => [] else []
          | _ => []) = [] := by
        cases hτ : LLBCSharp.toSymbolicTy (θ p.1.id) <;> simp_all [LLBCSharp.Ty.hasBorrows]
      simpa [hnf, hreg, hmn] using hrest
    · have hnt : tpIsNested2 θ p.1 = true := by simp [tpIsNested2, hτs, hbor]
      simp only [hnt, ↓reduceIte, hreg, hτs, hbor, hed, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.cons.injEq, true_and]
      exact hrest

private theorem zip_nested2Pipe_mem {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ (ids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = imps.length → (∀ p ∈ imps, p.1 ∈ tps) →
      ((ids.zip imps).flatMap fun (id, (tp, _)) =>
        if tpIsNested2 θ tp then [nestedTvarAbsId id 1] else []).zip
        (imps.flatMap fun p => tpNested2InnerRegions θ p.1) =
      (ids.zip imps).flatMap fun (id, (tp, _)) =>
        match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_in =>
          if τ_in.hasBorrows then
            match τ_in.allRegions.eraseDups with
            | [ρ_in] => [(nestedTvarAbsId id 1, ρ_in)]
            | _ => []
          else []
        | _ => []
  | [], [], _, _ => rfl
  | id :: ids, p :: imps, hlen, hmem => by
    simp only [List.length_cons] at hlen
    have hp := hmem p List.mem_cons_self
    have hrest := zip_nested2Pipe_mem hval ids imps (Nat.succ.inj hlen)
      (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rcases tpNested2Regions_eq_of_valid hval hp with ⟨hb, _, hin⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, _, hed, _, _, _, hin⟩
    · have hnf : tpIsNested2 θ p.1 = false := by
        cases hτ : LLBCSharp.toSymbolicTy (θ p.1.id) <;>
          simp_all [tpIsNested2, LLBCSharp.Ty.hasBorrows]
      have hmn : (match LLBCSharp.toSymbolicTy (θ p.1.id) with
          | .refMut _ τ_in => if τ_in.hasBorrows then match τ_in.allRegions.eraseDups with
              | [ρ_in] => [(nestedTvarAbsId id 1, ρ_in)] | _ => [] else []
          | _ => []) = [] := by
        cases hτ : LLBCSharp.toSymbolicTy (θ p.1.id) <;> simp_all [LLBCSharp.Ty.hasBorrows]
      simpa [hnf, hin, hmn] using hrest
    · have hnt : tpIsNested2 θ p.1 = true := by simp [tpIsNested2, hτs, hbor]
      simp only [hnt, ↓reduceIte, hin, hτs, hbor, hed, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.cons.injEq, true_and]
      exact hrest

private theorem nestedInnerRegionsOf_eq_funDecl (fd : LLBCSharp.FunDecl) :
    LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy =
      fd.nestedInnerRegions := by
  simp only [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.FunDecl.nestedInnerRegions,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, List.flatMap_map]

private theorem hasSelfNestedMutTys_eq_funDecl (fd : LLBCSharp.FunDecl) :
    LLBCSharp.hasSelfNestedMutTys (fd.params.map Prod.snd) fd.retTy =
      LLBCSharp.hasSelfNestedMut fd.params fd.retTy := by
  simp [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, List.any_map, Function.comp_def]

theorem buildGenAbsList_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst) (hwf : FunDeclNested2SubstWF gfd θ)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj)
    (P₀ P₁ : LLBC.RegionVar → List GAbsProj) :
    ((buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
        (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r)).flatMap
      (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
      (fun A => { A with noPureShr := true }) =
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
      (nested2AbsIds gfd θ absIds mainImpIds) (nested2PipeIds gfd θ mainImpIds)
      fd.outerRegionsOfInner
      (fun _ => [])
      (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2)
      (fun _ => []) (fun _ _ => []) true := by
  have hval := hwf.1; have hnd_id := hwf.2.1; have himp := hwf.2.2.1
  have himp_uniq := hwf.2.2.2.2.2.1
  have hout_imp := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hreg_eq : fd.regions = gfd.regions ++ gfd.implicitRegions.flatMap (fun p => tpNested2Regions θ p.1) := by
    change instRegions gfd.tyParams gfd.regions θ = _
    rw [instRegions_eq_nested2 hval hnd_id, flatMap_tpNested2Regions_eq_implicit hwf]
  have hni_eq : fd.nestedInnerRegions = gfd.implicitRegions.flatMap (fun p => tpNested2InnerRegions θ p.1) := by
    rw [fd_nestedInnerRegions_eq_nested2 hwf, flatMap_tpNested2InnerRegions_eq_implicit hwf]
  have hout_fn := fd_outerRegionsOfInner_eq_nested2 hwf
  have hnd_imps : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  have himp_tp_mem : ∀ {tp r_tp}, (tp, r_tp) ∈ gfd.implicitRegions →
      tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
    intro tp r_tp hm
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hm
    obtain ⟨tp', htp', heq⟩ := hm
    cases hnb : tp'.noBorrows with
    | true => simp [hnb] at heq
    | false =>
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at heq
      obtain ⟨r, hr, heq'⟩ := heq; cases heq'; exact ⟨htp', hnb, hr⟩
  have hnd_r : fd.regions.Nodup :=
    LLBCSharp.wellShapedNested2Sig_nodup (paramTys := fd.params.map Prod.snd) (retTy := fd.retTy)
      (by rw [nestedInnerRegionsOf_eq_funDecl]; exact fd_nestedInnerRegions_ne_substGFunDecl hwf)
      (fd_wellShapedNested2_substGFunDecl hwf)
  have hnd_ni : fd.nestedInnerRegions.Nodup := hnd_r.filter _
  let expFn := fun (aid : LLBCSharp.AbsId) (ρ : LLBC.RegionVar) =>
    ({ absId := nestedTvarAbsId aid 0, regions := [ρ],
       vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
               (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
       projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
       waitsOn := [], edgeOutTys := [], noPureShr := true : LLBCSharp.RegionAbs })
  let impFn := fun (id_m : LLBCSharp.AbsId) (p : TyParamDecl × LLBC.RegionVar) =>
    match LLBCSharp.toSymbolicTy (θ p.1.id) with
    | .refMut ρ_out τ_in =>
      if τ_in.hasBorrows then
        match τ_in.allRegions.eraseDups with
        | [ρ_in] =>
          ([ { absId := nestedTvarAbsId id_m 0, regions := [ρ_out],
               vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_out).1 ++
                       (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_out).1,
               projs := [], waitsOn := [],
               edgeOutTys := [(nestedTvarAbsId id_m 1, [])], noPureShr := true },
             { absId := nestedTvarAbsId id_m 1, regions := [ρ_in],
               vals := [],
               projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ_in ++
                        lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ_in,
               waitsOn := [nestedTvarAbsId id_m 0],
               edgeOutTys := [(nestedTvarAbsId id_m 2, [])], noPureShr := true },
             { absId := nestedTvarAbsId id_m 2, regions := [ρ_in],
               vals := [],
               projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_in).2 ++
                        (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_in).2,
               waitsOn := [nestedTvarAbsId id_m 1],
               edgeOutTys := [], noPureShr := true } ] : List LLBCSharp.RegionAbs)
        | _ => []
      else []
    | _ => []
  have himp_find_unique : ∀ {tp r_tp}, (tp, r_tp) ∈ gfd.implicitRegions →
      gfd.tyParams.find? (fun tp' => !tp'.noBorrows && tp'.implicitRegion == some r_tp) = some tp := by
    intro tp r_tp hp
    obtain ⟨htp, hnb, hreg⟩ := himp_tp_mem hp
    have haux : ∀ sub : List TyParamDecl, (∀ x ∈ sub, x ∈ gfd.tyParams) → tp ∈ sub →
        sub.find? (fun tp' => !tp'.noBorrows && tp'.implicitRegion == some r_tp) = some tp := by
      intro sub hsub hm
      induction sub with
      | nil => cases hm
      | cons x xs ih =>
        simp only [List.find?]
        by_cases hxp : (!x.noBorrows && x.implicitRegion == some r_tp) = true
        · rw [hxp]; congr 1
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hxp
          have hx := hsub x List.mem_cons_self
          by_cases heq : x.id = tp.id
          · have h1 := find?_id_eq_some_of_nodup hnd_id hx
            have h2 := find?_id_eq_some_of_nodup hnd_id htp
            rw [heq] at h1; rw [h1] at h2; cases h2; rfl
          · exfalso
            exact himp_uniq tp htp x hx heq (by simp [hreg]) (hxp.2.trans hreg.symm)
        · have hxpf : (!x.noBorrows && x.implicitRegion == some r_tp) = false := Bool.eq_false_iff.mpr hxp
          rw [hxpf]
          rcases List.mem_cons.mp hm with rfl | htail
          · simp [hnb, hreg] at hxp
          · exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) htail
    exact haux gfd.tyParams (fun _ h => h) htp
  have hLHS : ((buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
        (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r)).flatMap
      (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map (fun A => { A with noPureShr := true }) =
      (absIds.zip gfd.regions).map (fun p => expFn p.1 p.2) ++
      (mainImpIds.zip gfd.implicitRegions).flatMap (fun p => impFn p.1 p.2) := by
    simp only [buildGenAbsList, List.flatMap_append, List.map_append]
    congr 1
    · have hf : ∀ (l : List (LLBCSharp.AbsId × LLBC.RegionVar)),
          (∀ p ∈ l, p.2 ∈ gfd.regions) →
          ((l.map (fun (aid, ρ) =>
            { absId := aid, regions := [ρ],
              vals := (A₀ ρ).1 ++ (A₁ ρ).1, projs := (A₀ ρ).2 ++ (A₁ ρ).2,
              waitsOn := [],
              edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
                  ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst,
              isImplicit := false, isPipe := false : GRegionAbs })).flatMap
            (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map (fun A => { A with noPureShr := true }) =
          l.map (fun p => expFn p.1 p.2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.flatMap_cons]
          have hfilter : (gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
              (gfd.outerRegionsOfImplicit r_in).contains x.2) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r_in hr_in
            simp only [List.mem_map] at hr_in
            obtain ⟨p, hp, rfl⟩ := hr_in
            rw [hout_imp p hp]; simp
          simp only [hfilter, List.filterMap_nil, substGRegionAbsListNested2, Bool.false_eq_true,
            ↓reduceIte, List.map_nil, List.singleton_append, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))⟩
          dsimp only [expFn, lowerNested2MainMap]
          simp only [(nested2_find?_none_of_mem_fnRegs hval (hl x List.mem_cons_self)).1,
            List.map_append, List.filterMap_append]
      exact hf (absIds.zip gfd.regions) (fun p hp => (List.of_mem_zip hp).2)
    · have himps_zip_eq : (gfd.implicitRegions.map Prod.snd) =
          ((mainImpIds.zip gfd.implicitRegions).map (fun p => p.2.2)) := by
        have h1 := map_snd_zip_eq_self_n2 hlenImp
        calc gfd.implicitRegions.map Prod.snd
            = ((mainImpIds.zip gfd.implicitRegions).map Prod.snd).map Prod.snd := by rw [h1]
          _ = (mainImpIds.zip gfd.implicitRegions).map (fun p => p.2.2) := List.map_map
      let impsSnd := gfd.implicitRegions.map Prod.snd
      let mkImpRaw : LLBC.RegionVar → List GRegionAbs := fun r_tp =>
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
          ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst
        let id_main := (((mainImpIds.zip impsSnd).find?
          (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [{ absId := id_main, regions := [r_tp], vals := [], projs := M₀ r_tp ++ M₁ r_tp,
             waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs }]
        else
          let id_pipe := (((pipeIds.zip impsSnd).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [{ absId := id_pipe, regions := [r_tp], vals := [], projs := P₀ r_tp ++ P₁ r_tp,
             waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
           { absId := id_main, regions := [r_tp], vals := [], projs := M₀ r_tp ++ M₁ r_tp,
             waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]
      have hzip_imp : ∀ (l : List (LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar))),
          (∀ x ∈ l, x ∈ mainImpIds.zip gfd.implicitRegions) →
          (((l.map (fun x => x.2.2)).flatMap mkImpRaw).flatMap
              (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
              (fun A => { A with noPureShr := true }) =
          l.flatMap (fun p => impFn p.1 p.2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          have hp_mem : x.2 ∈ gfd.implicitRegions := (List.of_mem_zip hx).2
          have hmem_pair : (x.1, x.2.2) ∈ mainImpIds.zip impsSnd := by
            have hm : (fun p : LLBCSharp.AbsId × TyParamDecl × LLBC.RegionVar => (p.1, p.2.2)) x ∈
                (mainImpIds.zip gfd.implicitRegions).map (fun p => (p.1, p.2.2)) :=
              List.mem_map.mpr ⟨x, hx, rfl⟩
            simpa [impsSnd, List.zip_map_right] using hm
          have hid_eq : (((mainImpIds.zip impsSnd).find?
              (fun q => q.2 == x.2.2)).map Prod.fst).getD 0 = x.1 := by
            rw [find?_snd_zip_mem hnd_imps hmem_pair]; rfl
          have hout_empty : (gfd.outerRegionsOfImplicit x.2.2).filterMap (fun ρ =>
              ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst) = [] := by
            rw [hout_imp x.2 hp_mem]; rfl
          rw [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append, List.flatMap_cons,
            ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
          congr 1
          dsimp only [mkImpRaw]; rw [hout_empty, hid_eq]
          simp only [List.isEmpty_nil, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            substGRegionAbsListNested2, ↓reduceIte, himp_find_unique hp_mem]
          obtain ⟨htp, hnb, hreg⟩ := himp_tp_mem hp_mem
          rcases tpNested2Regions_eq_of_valid hval htp with ⟨hb, _⟩ |
              ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, hself, hed, _, _, _⟩
          · dsimp only [impFn]
            cases hτ : LLBCSharp.toSymbolicTy (θ x.2.1.id) <;> try simp
            rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
          · dsimp only [impFn]
            rw [hτs]; dsimp only
            rw [hbor, hed]; simp only [↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq]
            have hne_ro_ri : ρ_out ≠ ρ_in := by
              intro h; subst h
              exact absurd ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ_out)).mpr rfl)
                (by rw [hself]; decide)
            have hnd_r_out := nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inl rfl)
            have hnd_r_in := nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inr rfl)
            have hnd_pipe := nested2_find?_pipe_eq_some_of_mem hval hnd_id htp hτs hbor hed
            have hm_out : (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_out).1 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_out).1 =
                (M₀ x.2.2 ++ M₁ x.2.2).flatMap (nested2OuterVal outerLoanOf τ_in) := by
              dsimp only [lowerNested2MainMap]
              rw [hnd_r_out]; simp [hreg, hτs, List.flatMap_append]
            have hp_in : lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ_in ++
                lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ_in =
                (M₀ x.2.2 ++ M₁ x.2.2).flatMap (nested2PipeProj outerLoanOf τ_in ρ_in) := by
              dsimp only [lowerNested2PipeMap]
              rw [hnd_pipe]; simp [hreg, hτs, List.flatMap_append]
            have hm_in : (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_in).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_in).2 =
                (M₀ x.2.2 ++ M₁ x.2.2).flatMap (nested2MainProj τ_in ρ_in) := by
              dsimp only [lowerNested2MainMap]
              rw [hnd_r_in]; simp [hreg, hτs, beq_false_of_ne hne_ro_ri.symm, List.flatMap_append]
            simp [hm_out, hp_in, hm_in]
      have h_flat : impsSnd.flatMap mkImpRaw =
          ((mainImpIds.zip gfd.implicitRegions).map (fun p => p.2.2)).flatMap mkImpRaw :=
        congrArg (·.flatMap mkImpRaw) himps_zip_eq
      simp only [List.flatMap_nil, List.append_nil]
      change ((impsSnd.flatMap mkImpRaw).flatMap _).map _ = _
      rw [h_flat]
      exact hzip_imp (mainImpIds.zip gfd.implicitRegions) (fun _ h => h)
  have hRHS : LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
        (nested2AbsIds gfd θ absIds mainImpIds) (nested2PipeIds gfd θ mainImpIds)
        fd.outerRegionsOfInner (fun _ => [])
        (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                  lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2)
        (fun _ => []) (fun _ _ => []) true =
      (absIds.zip gfd.regions).map (fun p => expFn p.1 p.2) ++
      (mainImpIds.zip gfd.implicitRegions).flatMap (fun p => impFn p.1 p.2) := by
    let mainPairs := (nested2AbsIds gfd θ absIds mainImpIds).zip fd.regions
    let pipePairs := (nested2PipeIds gfd θ mainImpIds).zip fd.nestedInnerRegions
    have hnd_main : (mainPairs.map Prod.snd).Nodup := by
      rw [map_snd_zip_eq_self_n2 (nested2AbsIds_length hwf hlenAbs hlenImp)]; exact hnd_r
    have hnd_pipe : (pipePairs.map Prod.snd).Nodup := by
      rw [map_snd_zip_eq_self_n2 (nested2PipeIds_length hwf hlenImp)]; exact hnd_ni
    have hmain_split : mainPairs =
        (absIds.map (nestedTvarAbsId · 0)).zip gfd.regions ++
        (mainImpIds.zip gfd.implicitRegions).flatMap (fun (id, (tp, _)) =>
          match LLBCSharp.toSymbolicTy (θ tp.id) with
          | .refMut ρ_out τ_in => if τ_in.hasBorrows then match τ_in.allRegions.eraseDups with
              | [ρ_in] => [(nestedTvarAbsId id 0, ρ_out), (nestedTvarAbsId id 2, ρ_in)] | _ => [] else []
          | _ => []) := by
      dsimp only [mainPairs, nested2AbsIds]
      rw [hreg_eq, List.zip_append (by simp [hlenAbs]),
        zip_nested2Main_mem hval mainImpIds gfd.implicitRegions hlenImp (fun p hp => (himp_tp_mem hp).1)]
    have hpipe_split : pipePairs =
        (mainImpIds.zip gfd.implicitRegions).flatMap (fun (id, (tp, _)) =>
          match LLBCSharp.toSymbolicTy (θ tp.id) with
          | .refMut _ τ_in => if τ_in.hasBorrows then match τ_in.allRegions.eraseDups with
              | [ρ_in] => [(nestedTvarAbsId id 1, ρ_in)] | _ => [] else []
          | _ => []) := by
      dsimp only [pipePairs, nested2PipeIds]
      rw [hni_eq,
        zip_nested2Pipe_mem hval mainImpIds gfd.implicitRegions hlenImp (fun p hp => (himp_tp_mem hp).1)]
    have hsplit_rhs : LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
          (nested2AbsIds gfd θ absIds mainImpIds) (nested2PipeIds gfd θ mainImpIds)
          fd.outerRegionsOfInner (fun _ => [])
          (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                    lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ)
          (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                    (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1)
          (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                    (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2)
          (fun _ => []) (fun _ _ => []) true =
        (gfd.regions ++ gfd.implicitRegions.flatMap (fun p => tpNested2Regions θ p.1)).flatMap (fun ρ =>
          let id_main := (LLBCSharp.lookupRegionAbsId? mainPairs ρ).getD 0
          if fd.nestedInnerRegions.contains ρ then
            [{ absId := (LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0, regions := [ρ],
               vals := [],
               projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                        lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ,
               waitsOn := (fd.outerRegionsOfInner ρ).filterMap (LLBCSharp.lookupRegionAbsId? mainPairs),
               edgeOutTys := [(id_main, [])], noPureShr := true },
             { absId := id_main, regions := [ρ],
               vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                       (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
               projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                        (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
               waitsOn := [(LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0],
               edgeOutTys := [], noPureShr := true }]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in =>
                (fd.outerRegionsOfInner r_in).contains ρ)).filterMap fun r_in =>
              (LLBCSharp.lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
            [{ absId := id_main, regions := [ρ],
               vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                       (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
               projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                        (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
               waitsOn := [], edgeOutTys := outEdges, noPureShr := true }]) := by
      dsimp only [LLBCSharp.buildNestedAbsList]
      exact hreg_eq ▸ rfl
    rw [hsplit_rhs, List.flatMap_append]; congr 1
    · -- explicit regions `gfd.regions`
      have hfn_sub : ∀ (l : List (LLBCSharp.AbsId × LLBC.RegionVar)),
          (∀ p ∈ l, (nestedTvarAbsId p.1 0, p.2) ∈ mainPairs ∧ p.2 ∈ gfd.regions) →
          (l.map Prod.snd).flatMap (fun ρ =>
            let id_main := (LLBCSharp.lookupRegionAbsId? mainPairs ρ).getD 0
            if fd.nestedInnerRegions.contains ρ then
              [{ absId := (LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0, regions := [ρ],
                 vals := [],
                 projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                          lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ,
                 waitsOn := (fd.outerRegionsOfInner ρ).filterMap (LLBCSharp.lookupRegionAbsId? mainPairs),
                 edgeOutTys := [(id_main, [])], noPureShr := true },
               { absId := id_main, regions := [ρ],
                 vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                         (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
                 projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                          (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
                 waitsOn := [(LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0],
                 edgeOutTys := [], noPureShr := true }]
            else
              let outEdges := (fd.nestedInnerRegions.filter (fun r_in =>
                  (fd.outerRegionsOfInner r_in).contains ρ)).filterMap fun r_in =>
                (LLBCSharp.lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
              [{ absId := id_main, regions := [ρ],
                 vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                         (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
                 projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                          (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
                 waitsOn := [], edgeOutTys := outEdges, noPureShr := true }]) =
          l.map (fun p => expFn p.1 p.2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.flatMap_cons, List.map_cons,
            ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
          have ⟨hmp, hfn⟩ := hl x List.mem_cons_self
          have hid := lookupRegionAbsId?_mem_fst_eq hnd_main hmp
          have hnot_ni : fd.nestedInnerRegions.contains x.2 = false := by
            rw [Bool.eq_false_iff]; intro hc
            rw [List.contains_iff_mem, hni_eq, List.mem_flatMap] at hc
            rcases hc with ⟨p, hp, hpm⟩
            rcases tpNested2Regions_eq_of_valid hval (himp_tp_mem hp).1 with ⟨_, _, hin⟩ |
                ⟨ρ_out, τ_in, ρ_in, hτs, _, _, _, _, _, _, hed, _, _, _, hin⟩
            · rw [hin] at hpm; cases hpm
            · rw [hin, List.mem_singleton] at hpm; subst hpm
              have hm : x.2 ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions := by
                rw [hτs, LLBCSharp.Ty.allRegions]
                exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := x.2)).mpr rfl)
              exact ValidTySubstNested2.disjoint_fnRegions hval (himp_tp_mem hp).1 hm hfn
          have hflt_ni : fd.nestedInnerRegions.filter (fun r_in =>
              (fd.outerRegionsOfInner r_in).contains x.2) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r_in _ hc
            rw [hout_fn] at hc
            cases hf : gfd.tyParams.find? _ with
            | none => rw [hf] at hc; cases hc
            | some tp =>
              rw [hf] at hc; dsimp only at hc
              have htp := List.mem_of_find?_eq_some hf
              cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
              | refMut ρ_o τ_i =>
                rw [hτs] at hc; simp only [List.contains_iff_mem, List.mem_singleton] at hc; subst hc
                exact ValidTySubstNested2.disjoint_fnRegions hval htp
                  (by rw [hτs, LLBCSharp.Ty.allRegions]; exact List.mem_cons_self) hfn
              | _ => rw [hτs] at hc; cases hc
          simp only [hid, Option.getD_some, hnot_ni, Bool.false_eq_true, ↓reduceIte,
            hflt_ni, List.filterMap_nil, List.singleton_append]
          rfl
      have hzm : ∀ (xs : List LLBCSharp.AbsId) (ys : List LLBC.RegionVar) (p : LLBCSharp.AbsId × LLBC.RegionVar),
          p ∈ xs.zip ys → (nestedTvarAbsId p.1 0, p.2) ∈ (xs.map (nestedTvarAbsId · 0)).zip ys := by
        intro xs; induction xs with
        | nil => intro ys p h; cases h
        | cons a tl ih =>
          intro ys p h; cases ys with
          | nil => cases h
          | cons b tl' =>
            rcases List.mem_cons.mp h with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih tl' p ht)
      have hfn_l := hfn_sub (absIds.zip gfd.regions) (fun p hp =>
        ⟨hmain_split ▸ List.mem_append_left _ (hzm absIds gfd.regions p hp), (List.of_mem_zip hp).2⟩)
      rw [map_snd_zip_eq_self_n2 hlenAbs] at hfn_l
      exact hfn_l
    · -- implicit regions `gfd.implicitRegions.flatMap ...`
      have himps_sub : ∀ (l : List (LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar))),
          (∀ x ∈ l, x ∈ mainImpIds.zip gfd.implicitRegions) →
          (l.flatMap (fun p => tpNested2Regions θ p.2.1)).flatMap (fun ρ =>
            let id_main := (LLBCSharp.lookupRegionAbsId? mainPairs ρ).getD 0
            if fd.nestedInnerRegions.contains ρ then
              [{ absId := (LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0, regions := [ρ],
                 vals := [],
                 projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₀ ρ ++
                          lowerNested2PipeMap outerLoanOf gfd.tyParams θ M₁ ρ,
                 waitsOn := (fd.outerRegionsOfInner ρ).filterMap (LLBCSharp.lookupRegionAbsId? mainPairs),
                 edgeOutTys := [(id_main, [])], noPureShr := true },
               { absId := id_main, regions := [ρ],
                 vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                         (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
                 projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                          (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
                 waitsOn := [(LLBCSharp.lookupRegionAbsId? pipePairs ρ).getD 0],
                 edgeOutTys := [], noPureShr := true }]
            else
              let outEdges := (fd.nestedInnerRegions.filter (fun r_in =>
                  (fd.outerRegionsOfInner r_in).contains ρ)).filterMap fun r_in =>
                (LLBCSharp.lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
              [{ absId := id_main, regions := [ρ],
                 vals := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).1 ++
                         (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).1,
                 projs := (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ).2 ++
                          (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ).2,
                 waitsOn := [], edgeOutTys := outEdges, noPureShr := true }]) =
          l.flatMap (fun p => impFn p.1 p.2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          have hp_mem := (List.of_mem_zip hx).2
          obtain ⟨htp, hnb, hreg⟩ := himp_tp_mem hp_mem
          rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
            ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
          congr 1
          rcases tpNested2Regions_eq_of_valid hval htp with ⟨hb, hreg_r, _⟩ |
              ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, hself, hed, _, _, hreg_r, hin_r⟩
          · rw [hreg_r]; dsimp only [impFn]
            cases hτs : LLBCSharp.toSymbolicTy (θ x.2.1.id) <;> try simp
            rw [hτs] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
          · rw [hreg_r]; dsimp only [impFn]
            rw [hτs]; dsimp only
            rw [hbor, hed]; simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            have hm_ro : (nestedTvarAbsId x.1 0, ρ_out) ∈ mainPairs := by
              rw [hmain_split]; refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ?_⟩)
              simp [hτs, hbor, hed]
            have hm_ri : (nestedTvarAbsId x.1 2, ρ_in) ∈ mainPairs := by
              rw [hmain_split]; refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, ?_⟩)
              simp [hτs, hbor, hed]
            have hp_ri : (nestedTvarAbsId x.1 1, ρ_in) ∈ pipePairs := by
              rw [hpipe_split]; refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
              simp [hτs, hbor, hed]
            have hid_ro := lookupRegionAbsId?_mem_fst_eq hnd_main hm_ro
            have hid_ri := lookupRegionAbsId?_mem_fst_eq hnd_main hm_ri
            have hid_pi := lookupRegionAbsId?_mem_fst_eq hnd_pipe hp_ri
            have hni_ro : fd.nestedInnerRegions.contains ρ_out = false := by
              rw [Bool.eq_false_iff]; intro hc
              rw [List.contains_iff_mem, hni_eq, List.mem_flatMap] at hc
              rcases hc with ⟨p, hp, hpm⟩
              rcases tpNested2Regions_eq_of_valid hval (himp_tp_mem hp).1 with ⟨_, _, hin'⟩ |
                  ⟨_, _, ρ_in', hτs', _, _, _, _, _, _, hed', _, _, _, hin'⟩
              · rw [hin'] at hpm; cases hpm
              · rw [hin', List.mem_singleton] at hpm
                by_cases heq : p.1.id = x.2.1.id
                · rw [heq, hτs] at hτs'; cases hτs'
                  rw [← hpm, hed, List.singleton_inj] at hed'
                  have hc := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ_in)).mpr rfl
                  rw [hed', hself] at hc; cases hc
                · exact ValidTySubstNested2.disjoint_params hval (himp_tp_mem hp).1 htp (fun h => heq h.symm)
                    (by rw [hτs', LLBCSharp.Ty.allRegions]
                        exact List.mem_cons_of_mem _ (hpm ▸ (ValidTySubstNested2.nested2_mem_eraseDups_iff hed' (r := ρ_in')).mpr rfl))
                    (by rw [hτs, LLBCSharp.Ty.allRegions]; exact List.mem_cons_self)
            have hni_ri : fd.nestedInnerRegions.contains ρ_in = true := by
              rw [List.contains_iff_mem, hni_eq, List.mem_flatMap]
              exact ⟨x.2, hp_mem, by rw [hin_r]; exact List.mem_cons_self⟩
            have hout_ri : fd.outerRegionsOfInner ρ_in = [ρ_out] := by
              rw [hout_fn, nested2_find?_pipe_eq_some_of_mem hval hnd_id htp hτs hbor hed]
              dsimp only; rw [hτs]
            have hflt_ro : fd.nestedInnerRegions.filter (fun r_in =>
                (fd.outerRegionsOfInner r_in).contains ρ_out) = [ρ_in] := by
              apply list_filter_eq_singleton_of_nodup hnd_ni
                (by rw [hni_eq, List.mem_flatMap]; exact ⟨x.2, hp_mem, by rw [hin_r]; exact List.mem_cons_self⟩)
                (by simp [hout_ri])
              intro y hy hcy
              rw [hout_fn] at hcy
              cases hf : gfd.tyParams.find? _ with
              | none => rw [hf] at hcy; cases hcy
              | some tp' =>
                rw [hf] at hcy; dsimp only at hcy
                have htp' := List.mem_of_find?_eq_some hf
                have hsat := List.find?_some (p := fun tp : TyParamDecl =>
                  match LLBCSharp.toSymbolicTy (θ tp.id) with
                  | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [y])
                  | _ => false) hf
                cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
                | refMut ρ_o' τ_i' =>
                  rw [hτs'] at hcy hsat; simp only [Bool.and_eq_true, beq_iff_eq,
                    List.contains_iff_mem, List.mem_singleton] at hcy hsat
                  subst hcy
                  by_cases heq : tp'.id = x.2.1.id
                  · rw [heq, hτs] at hτs'; cases hτs'; rw [hed, List.singleton_inj] at hsat; exact hsat.2.symm
                  · exfalso; exact ValidTySubstNested2.disjoint_params hval htp' htp (Ne.symm heq)
                      (by rw [hτs', LLBCSharp.Ty.allRegions]; exact List.mem_cons_self)
                      (by rw [hτs, LLBCSharp.Ty.allRegions]; exact List.mem_cons_self)
                | _ => rw [hτs'] at hcy; cases hcy
            have hprojs_ro : (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_out).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_out).2 = [] := by
              dsimp only [lowerNested2MainMap]
              rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inl rfl)]
              simp [hreg, hτs]
            have hvals_ri : (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₀ M₀ ρ_in).1 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A₁ M₁ ρ_in).1 = [] := by
              dsimp only [lowerNested2MainMap]
              rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inr rfl)]
              have hne : ρ_in ≠ ρ_out := fun h => by
                subst h; exact absurd ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ_in)).mpr rfl)
                  (by rw [hself]; decide)
              simp [hreg, hτs, beq_false_of_ne hne]
            simp only [hid_ro, hid_ri, hid_pi, Option.getD_some, hni_ro, hni_ri, hout_ri, hflt_ro,
              hprojs_ro, hvals_ri, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
              List.filterMap_nil, List.cons_append, List.nil_append]
            rfl
      have himp_l := himps_sub (mainImpIds.zip gfd.implicitRegions) (fun _ h => h)
      have h_flat_m := List.flatMap_map Prod.snd (fun p => tpNested2Regions θ p.1)
        (mainImpIds.zip gfd.implicitRegions)
      rw [map_snd_zip_eq_self_n2 hlenImp] at h_flat_m
      rw [← h_flat_m] at himp_l
      exact himp_l
  exact hLHS.trans hRHS.symm

private theorem initExternGen_shape_n2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGen tps Ω τ A P M)
    (htop : tvarTopOrPairOnly tps τ = true) (hexp : explicitRegsIn fnRegs τ = true) :
    (∀ r, P r = []) ∧
    (∀ r p, p ∈ (A r).2 → noBorrowTvarIn tps p.ty = true ∧ ∃ σ s, p = .projBorrows σ (.adt s) [r] ∧ r ∈ fnRegs) ∧
    (∀ r v, v ∈ (A r).1 → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r p, p ∈ M r → ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      r = r_tp ∧ ∃ σ, p = .projBorrows σ (.tvar tp.id) [r_tp]) := by
  induction hext with
  | symbolic _ =>
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [tvarTopOrPairOnly, explicitRegsIn, Bool.and_eq_true] at htop hexp
    obtain ⟨hp₀, ha₂₀, ha₁₀, hm₀⟩ := ih₀ htop.1 hexp.1
    obtain ⟨hp₁, ha₂₁, ha₁₁, hm₁⟩ := ih₁ htop.2 hexp.2
    refine ⟨fun r => by simp [hp₀ r, hp₁ r], ?_, ?_, ?_⟩
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact ha₂₀ r p h
      · exact ha₂₁ r p h
    · intro r v hv; rcases List.mem_append.mp hv with h | h
      · exact ha₁₀ r v h
      · exact ha₁₁ r v h
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact hm₀ r p h
      · exact hm₁ r p h
  | shared _ _ =>
    rename_i ρ _ _
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim, ?_,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    intro r _ hv; dsimp only at hv; split at hv <;> simp_all
  | mutPlain _ _ =>
    rename_i ρ _ _
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim, ?_,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    intro r _ hv; dsimp only at hv; split at hv <;> simp_all
  | mutNestedTvar htp hnb _ =>
    exfalso; simp only [tvarTopOrPairOnly, noBorrowTvarIn] at htop
    rw [find?_id_eq_some_of_nodup hnd htp] at htop; cases hnb.symm.trans htop
  | symProjTvar htp hnb hreg _ =>
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, ?_⟩
    intro r p hp; dsimp only at hp; split at hp
    · rename_i h; rw [List.mem_singleton] at hp; subst hp
      exact ⟨_, htp, _, hnb, hreg, (beq_iff_eq.mp h), _, rfl⟩
    · cases hp
  | symProjAdt =>
    rename_i s σ _ _ _
    have hnb : noBorrowTvarIn tps (.adt s) = true := by simpa [tvarTopOrPairOnly] using htop
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := fun r hr => by
      cases s; simp only [explicitRegsIn, explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem] at hexp; exact hexp.1 r hr
    refine ⟨fun _ => rfl, ?_, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    intro r p hp; dsimp only at hp; split at hp
    · rename_i hc; rw [List.mem_singleton] at hp; subst hp
      exact ⟨hnb, σ, s, rfl, hexp_rs r (List.contains_iff_mem.mp hc)⟩
    · cases hp

private theorem initExternGenList_shape_n2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGenList tps Ω τs A P M)
    (htop : ∀ τ ∈ τs, tvarTopOrPairOnly tps τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) :
    (∀ r, P r = []) ∧
    (∀ r p, p ∈ (A r).2 → noBorrowTvarIn tps p.ty = true ∧ ∃ σ s, p = .projBorrows σ (.adt s) [r] ∧ r ∈ fnRegs) ∧
    (∀ r v, v ∈ (A r).1 → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r p, p ∈ M r → ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      r = r_tp ∧ ∃ σ, p = .projBorrows σ (.tvar tp.id) [r_tp]) := by
  induction hext with
  | nil =>
    exact ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons hh _ _ _ ih =>
    obtain ⟨hp₀, ha₂₀, ha₁₀, hm₀⟩ := initExternGen_shape_n2 hnd hh (htop _ List.mem_cons_self) (hexp _ List.mem_cons_self)
    obtain ⟨hp₁, ha₂₁, ha₁₁, hm₁⟩ := ih (fun _ h => htop _ (List.mem_cons_of_mem _ h)) (fun _ h => hexp _ (List.mem_cons_of_mem _ h))
    refine ⟨fun r => by simp [hp₀ r, hp₁ r], ?_, ?_, ?_⟩
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact ha₂₀ r p h
      · exact ha₂₁ r p h
    · intro r v hv; rcases List.mem_append.mp hv with h | h
      · exact ha₁₀ r v h
      · exact ha₁₁ r v h
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact hm₀ r p h
      · exact hm₁ r p h

private theorem projOutputGen_shape_n2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGen tps Ω τ v A P M)
    (htop : tvarTopOrPairOnly tps τ = true) (hexp : explicitRegsIn fnRegs τ = true) :
    (∀ r, P r = []) ∧
    (∀ r p, p ∈ (A r).2 → noBorrowTvarIn tps p.ty = true ∧ ∃ σ s, p = .projLoans σ (.adt s) [r] ∧ r ∈ fnRegs) ∧
    (∀ r w, w ∈ (A r).1 → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r p, p ∈ M r → ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      r = r_tp ∧ ∃ σ, p = .projLoans σ (.tvar tp.id) [r_tp]) := by
  induction hproj with
  | symbolic _ _ =>
    exact ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [tvarTopOrPairOnly, explicitRegsIn, Bool.and_eq_true] at htop hexp
    obtain ⟨hp₀, ha₂₀, ha₁₀, hm₀⟩ := ih₀ htop.1 hexp.1
    obtain ⟨hp₁, ha₂₁, ha₁₁, hm₁⟩ := ih₁ htop.2 hexp.2
    refine ⟨fun r => by simp [hp₀ r, hp₁ r], ?_, ?_, ?_⟩
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact ha₂₀ r p h
      · exact ha₂₁ r p h
    · intro r w hw; rcases List.mem_append.mp hw with h | h
      · exact ha₁₀ r w h
      · exact ha₁₁ r w h
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact hm₀ r p h
      · exact hm₁ r p h
  | shared _ _ _ | mutPlain _ _ _ =>
    rename_i ρ _ _ _
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hexp
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim, ?_,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    intro r _ hv; dsimp only at hv; split at hv <;> simp_all
  | mutNestedTvar htp hnb _ =>
    exfalso; simp only [tvarTopOrPairOnly, noBorrowTvarIn] at htop
    rw [find?_id_eq_some_of_nodup hnd htp] at htop; cases hnb.symm.trans htop
  | symProjTvar htp hnb hreg _ =>
    refine ⟨fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, ?_⟩
    intro r p hp; dsimp only at hp; split at hp
    · rename_i h; rw [List.mem_singleton] at hp; subst hp
      exact ⟨_, htp, _, hnb, hreg, (beq_iff_eq.mp h), _, rfl⟩
    · cases hp
  | symProjAdt =>
    rename_i s σ _ _ _
    have hnb : noBorrowTvarIn tps (.adt s) = true := by simpa [tvarTopOrPairOnly] using htop
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := fun r hr => by
      cases s; simp only [explicitRegsIn, explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem] at hexp; exact hexp.1 r hr
    refine ⟨fun _ => rfl, ?_, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    intro r p hp; dsimp only at hp; split at hp
    · rename_i hc; rw [List.mem_singleton] at hp; subst hp
      exact ⟨hnb, σ, s, rfl, hexp_rs r (List.contains_iff_mem.mp hc)⟩
    · cases hp

private theorem projOutputGenList_shape_n2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (hnd : (tps.map TyParamDecl.id).Nodup)
    {Ω : GState} {τs : List GTy} {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGenList tps Ω τs vs A P M)
    (htop : ∀ τ ∈ τs, tvarTopOrPairOnly tps τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true) :
    vs.length = τs.length ∧
    (∀ r, P r = []) ∧
    (∀ r p, p ∈ (A r).2 → noBorrowTvarIn tps p.ty = true ∧ ∃ σ s, p = .projLoans σ (.adt s) [r] ∧ r ∈ fnRegs) ∧
    (∀ r w, w ∈ (A r).1 → r = LLBCSharp.staticRegion ∨ r ∈ fnRegs) ∧
    (∀ r p, p ∈ M r → ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      r = r_tp ∧ ∃ σ, p = .projLoans σ (.tvar tp.id) [r_tp]) := by
  induction hproj with
  | nil =>
    exact ⟨rfl, fun _ => rfl, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons hh _ _ ih =>
    obtain ⟨hp₀, ha₂₀, ha₁₀, hm₀⟩ := projOutputGen_shape_n2 hnd hh (htop _ List.mem_cons_self) (hexp _ List.mem_cons_self)
    obtain ⟨hlen, hp₁, ha₂₁, ha₁₁, hm₁⟩ := ih (fun _ h => htop _ (List.mem_cons_of_mem _ h)) (fun _ h => hexp _ (List.mem_cons_of_mem _ h))
    refine ⟨by simp [hlen], fun r => by simp [hp₀ r, hp₁ r], ?_, ?_, ?_⟩
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact ha₂₀ r p h
      · exact ha₂₁ r p h
    · intro r w hw; rcases List.mem_append.mp hw with h | h
      · exact ha₁₀ r w h
      · exact ha₁₁ r w h
    · intro r p hp; rcases List.mem_append.mp hp with h | h
      · exact hm₀ r p h
      · exact hm₁ r p h

private theorem gstate_bindVars_abs_n2 :
    ∀ (xs : List (LLBC.Var × GVal)) (Ω : GState), (Ω.bindVars xs).abs = Ω.abs
  | [], _ => rfl
  | x :: xs, Ω => by simp only [GState.bindVars, gstate_bindVars_abs_n2]; rfl

private theorem gstate_bindBotVars_abs_n2 :
    ∀ (xs : List (LLBC.Var × GTy)) (Ω : GState), (Ω.bindBotVars xs).abs = Ω.abs
  | [], _ => rfl
  | x :: xs, Ω => by simp only [GState.bindBotVars, gstate_bindBotVars_abs_n2]; rfl

theorem initSymGen_validAbsShapeNested2 {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ) :
    ValidAbsShapeNested2 gfd.tyParams Ω₀ := by
  have hnd_id := hwf.2.1; have himp_uniq := hwf.2.2.2.2.2.1
  have hparam_top := hwf.2.2.2.2.2.2.2.2.2.2.1
  have hparam_exp := hwf.2.2.2.2.2.2.2.2.1
  have hout_imp := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp _ _ hnodupRegs hext hparams _ _ hA_in hΩ _ _ _ _ _ =>
  obtain ⟨_, ha_ext, _, hm_ext⟩ := initExternGenList_shape_n2 hnd_id hext
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  obtain ⟨_, _, ha_out, _, hm_out⟩ := projOutputGenList_shape_n2 hnd_id hparams
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  refine ⟨hnd_id, ?_, ?_⟩
  · intro tp₁ h1 tp₂ h2 r hnb1 hreg1 hnb2 hreg2
    by_cases heq : tp₁.id = tp₂.id
    · have hf1 := find?_id_eq_some_of_nodup hnd_id h1
      have hf2 := find?_id_eq_some_of_nodup hnd_id h2
      rw [heq] at hf1; rw [hf1] at hf2; cases hf2; rfl
    · exact absurd (hreg2.trans hreg1.symm) (himp_uniq tp₁ h1 tp₂ h2 (Ne.symm heq) (by simp [hreg1]))
  · intro A hA
    have hΩabs : Ω₀.abs = A_in := by
      simp only [hΩ, GState.pushAbsList, GState.setIdent, gstate_bindBotVars_abs_n2, gstate_bindVars_abs_n2]
      rfl
    rw [hΩabs, hA_in] at hA
    rcases List.mem_append.mp hA with hA | hA_st
    · dsimp only [buildGenAbsList] at hA
      rw [List.mem_append] at hA
      rcases hA with hm_e | hm_i
      · rw [List.mem_map] at hm_e; obtain ⟨⟨aid, ρ⟩, _, rfl⟩ := hm_e
        have hflt : (gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
            (gfd.outerRegionsOfImplicit r_in).contains ρ) = [] := by
          rw [List.filter_eq_nil_iff]; intro r_in hr
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; rw [hout_imp p hp]; simp
        refine ⟨rfl, ?_, ?_⟩
        · rw [hflt]; rfl
        · intro p hp; rcases List.mem_append.mp hp with h | h
          · exact (ha_ext ρ p h).1
          · exact (ha_out ρ p h).1
      · rw [List.mem_flatMap] at hm_i; obtain ⟨r_tp, hr_tp, hm_r⟩ := hm_i
        split at hm_r
        · simp only [List.mem_singleton] at hm_r; subst hm_r
          simp only [List.mem_map] at hr_tp; obtain ⟨⟨tp, r⟩, hp, rfl⟩ := hr_tp
          have htp_m : tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r := by
            simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
            obtain ⟨tp', htp', heq⟩ := hp
            cases hnb : tp'.noBorrows
            · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
                Prod.mk.injEq] at heq
              obtain ⟨r', hr', heq1, heq2⟩ := heq; cases heq1; cases heq2; exact ⟨htp', hnb, hr'⟩
            · simp [hnb] at heq
          refine ⟨rfl, rfl, rfl, tp, htp_m.1, r, htp_m.2.1, htp_m.2.2, rfl, ?_⟩
          intro p hp
          simp only [List.flatMap_nil, List.append_nil] at hp
          rcases List.mem_append.mp hp with h | h
          · obtain ⟨tp', htp', r', hnb', hreg', rfl, σ, rfl⟩ := hm_ext r p h
            have heq : tp'.id = tp.id := Classical.byContradiction fun hne =>
              himp_uniq tp htp_m.1 tp' htp' hne (by simp [htp_m.2.2]) (hreg'.trans htp_m.2.2.symm)
            simp [GAbsProj.ty, GAbsProj.regions, heq]
          · obtain ⟨tp', htp', r', hnb', hreg', rfl, σ, rfl⟩ := hm_out r p h
            have heq : tp'.id = tp.id := Classical.byContradiction fun hne =>
              himp_uniq tp htp_m.1 tp' htp' hne (by simp [htp_m.2.2]) (hreg'.trans htp_m.2.2.symm)
            simp [GAbsProj.ty, GAbsProj.regions, heq]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_r
          rcases hm_r with rfl | rfl <;> exfalso <;>
            (simp only [List.mem_map] at hr_tp; obtain ⟨p, hp, rfl⟩ := hr_tp;
             rename_i hne; simp [hout_imp p hp] at hne)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA_st
      exact ⟨rfl, rfl, fun _ h => by cases h⟩

private theorem substGStateNested2_empty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    substGStateNested2 outerLoanOf tps θ (GState.mk [] [] 0 0 0) = LLBCSharp.State.empty := by
  apply LLBCSharp.State.ext
  · intro _; rw [substGStateNested2_lookupIdent?]; rfl
  · rfl

private theorem substGStateNested2_bindVars (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    ∀ xs : List (LLBC.Var × GVal),
      substGStateNested2 outerLoanOf tps θ (Ω.bindVars xs) =
        (substGStateNested2 outerLoanOf tps θ Ω).bindVars
          (xs.map fun (x, v) => (x, substGValNested2 outerLoanOf θ v))
  | [] => rfl
  | (x, v) :: xs => by
    simp only [GState.bindVars, LLBCSharp.State.bindVars, List.map_cons]
    rw [substGStateNested2_bindVars outerLoanOf tps θ (Ω.setIdent (.var x) v) xs,
      substGStateNested2_setIdent]

private theorem substGStateNested2_bindBotVars (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    ∀ xs : List (LLBC.Var × GTy),
      substGStateNested2 outerLoanOf tps θ (Ω.bindBotVars xs) =
        (substGStateNested2 outerLoanOf tps θ Ω).bindBotVars
          (xs.map fun (x, τ) => (x, substGTySym θ τ))
  | [] => rfl
  | (x, τ) :: xs => by
    simp only [GState.bindBotVars, LLBCSharp.State.bindBotVars, List.map_cons]
    rw [substGStateNested2_bindBotVars outerLoanOf tps θ (Ω.setIdent (.var x) (.bot τ)) xs,
      substGStateNested2_setIdent]
    rfl

private theorem map_zip_snd_n2 {α β γ : Type _} (f : β → γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.zip ys).map (fun (x, v) => (x, f v)) = xs.zip (ys.map f)
  | [], _ | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simp [map_zip_snd_n2 f xs ys]

theorem taintAllNoPureShr_projOutputNested {Ω : LLBCSharp.State} {τ : LLBCSharp.Ty} {v : LLBCSharp.Val}
    {A_main : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {A_pipe : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (h : LLBCSharp.ProjOutputNested Ω τ v A_main A_pipe) :
    LLBCSharp.ProjOutputNested (taintAllNoPureShr true Ω) τ v A_main A_pipe := by
  rw [← taintAbsIds_eq_taintAllNoPureShr_of_subset true (ids := Ω.abs.map LLBCSharp.RegionAbs.absId)
    (fun _ hA => List.mem_map.mpr ⟨_, hA, rfl⟩)]
  exact taintAbsIds_projOutputNested (Ω.abs.map LLBCSharp.RegionAbs.absId) true h

theorem assocSet_lookup_preserved {α β : Type _} [BEq α] [LawfulBEq α]
    {k k' : α} {v : β} {l : List (α × β)} (hne : k' ≠ k) :
    (assocSet k v l).lookup k' = l.lookup k' := by
  induction l with
  | nil => simp [assocSet, List.lookup, beq_false_of_ne hne]
  | cons p ps ih =>
    dsimp only [assocSet]
    by_cases hp : p.1 == k
    · have hk : p.1 = k := beq_iff_eq.mp hp
      simp [hk, List.lookup, beq_false_of_ne hne]
    · have hp_f : (p.1 == k) = false := Bool.eq_false_iff.mpr hp
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases k' == p.1
      · exact ih
      · rfl

private theorem bindBotVars_lookup_preserved {Ω : GState} {xs : List (LLBC.Var × GTy)}
    {y : LLBC.Var} (hnotin : y ∉ xs.map Prod.fst) :
    (Ω.bindBotVars xs).lookupIdent? (.var y) = Ω.lookupIdent? (.var y) := by
  induction xs generalizing Ω with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotin
    dsimp only [GState.bindBotVars]
    rw [ih hnotin.2]
    dsimp only [GState.lookupIdent?, GState.setIdent]
    exact assocSet_lookup_preserved (by intro h; cases h; exact hnotin.1 rfl)

private theorem bindVars_lookup_mem_of_nodup {Ω : GState} :
    ∀ {xs : List (LLBC.Var × GVal)}, (xs.map Prod.fst).Nodup →
      ∀ {y : LLBC.Var} {v : GVal}, (y, v) ∈ xs →
        (Ω.bindVars xs).lookupIdent? (.var y) = some v
  | [], _, _, _, h => by cases h
  | (x, w) :: xs, hnd, y, v, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [GState.bindVars]
    rcases List.mem_cons.mp hm with h | ht
    · cases h
      have h1 : ∀ (Ω' : GState), x ∉ xs.map Prod.fst →
          (Ω'.bindVars xs).lookupIdent? (.var x) = Ω'.lookupIdent? (.var x) := by
        clear hnd hm; induction xs with
        | nil => intro _ _; rfl
        | cons p ps ih =>
          intro Ω' hni
          simp only [List.map_cons, List.mem_cons, not_or] at hni
          rw [GState.bindVars, ih _ hni.2]
          exact assocSet_lookup_preserved (by intro h; cases h; exact hni.1 rfl)
      rw [h1 _ hnd.1]
      dsimp only [GState.lookupIdent?, GState.setIdent]
      simp [assocSet_lookup]
    · exact bindVars_lookup_mem_of_nodup hnd.2 ht

private theorem explicitLoansDisjoint_initSymGen_aux
    {outerLoanOf : LLBCSharp.SymId → LLBC.Loan} {gfd : GFunDecl} {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {A_ext A_out : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext P_out M_out : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {A_in : List GRegionAbs} {staticId : LLBCSharp.AbsId} {Ω₀ : GState}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hparam_top : ∀ p ∈ gfd.params, tvarTopOrPairOnly gfd.tyParams p.2 = true)
    (hparam_exp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (_hout_imp : ∀ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 = [])
    (hlenAbs : absIds.length = gfd.regions.length)
    (_hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupVars : (gfd.retVar :: (gfd.params.map Prod.fst ++ gfd.locals.map Prod.fst)).Nodup)
    (hext : InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hparams : ProjOutputGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) paramVals A_out P_out M_out)
    (hA_in : A_in = buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) ++
      mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1)
    (hΩ : Ω₀ = ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).pushAbsList A_in)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hfreshExtStatic : ∀ σ ℓ, ((A_ext LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true →
      outerLoanOf σ ≠ ℓ) :
    (∀ σ ℓ, GAbsMap.containsLoan A_ext P_ext M_ext ℓ → outerLoanOf σ ≠ ℓ) ∧
    (∀ σ ℓ, (paramVals.any (fun v => v.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) →
      outerLoanOf σ ≠ ℓ) := by
  obtain ⟨hp_ext, ha2_ext, ha1_ext, hm_ext⟩ := initExternGenList_shape_n2 hnd_id hext
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  obtain ⟨hlen_pv, hp_out, ha2_out, ha1_out, hm_out⟩ := projOutputGenList_shape_n2 hnd_id hparams
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  have hmem_abs : ∀ A ∈ A_in, A ∈ Ω₀.abs := fun A hA => by
    have hΩabs : Ω₀.abs = A_in := by
      simp only [hΩ, GState.pushAbsList, GState.setIdent, gstate_bindBotVars_abs_n2, gstate_bindVars_abs_n2]; rfl
    exact hΩabs ▸ hA
  have habs_loan : ∀ r ℓ,
      (((A_ext r).1 ++ (A_out r).1).any (GVal.containsLoan ℓ) = true ∨
       ((A_ext r).2 ++ (A_out r).2).any (GAbsProj.containsLoan ℓ) = true) →
      r ∈ gfd.regions → Ω₀.containsLoan ℓ = true := by
    intro r ℓ hlo hr
    have hr_zip : ∃ aid, (aid, r) ∈ absIds.zip gfd.regions := by
      have hm : r ∈ (absIds.zip gfd.regions).map Prod.snd := by rw [map_snd_zip_eq_self_n2 hlenAbs]; exact hr
      obtain ⟨⟨aid, r'⟩, hm', hreq⟩ := List.mem_map.mp hm
      dsimp only at hreq; subst hreq; exact ⟨aid, hm'⟩
    obtain ⟨aid, haid⟩ := hr_zip
    have hA_mem : ∃ A ∈ A_in, ((A_ext r).1 ++ (A_out r).1) = A.vals ∧
        ((A_ext r).2 ++ (A_out r).2) = A.projs := by
      rw [hA_in]; dsimp only [buildGenAbsList]
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(aid, r), haid, rfl⟩)), rfl, rfl⟩
    obtain ⟨A, hA, hv_eq, hp_eq⟩ := hA_mem
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    right; refine ⟨A, hmem_abs A hA, ?_⟩
    simp only [GRegionAbs.containsLoan, ← hv_eq, ← hp_eq, Bool.or_eq_true]
    exact hlo
  have hno_ext : ∀ σ ℓ, GAbsMap.containsLoan A_ext P_ext M_ext ℓ → outerLoanOf σ ≠ ℓ := by
    rintro σ ℓ ⟨r, hv | ha2 | hp | hm⟩
    · simp only [List.any_eq_true] at hv; obtain ⟨v, hv, hvl⟩ := hv
      rcases ha1_ext r v hv with rfl | hr_fn
      · exact hfreshExtStatic σ ℓ (List.any_eq_true.mpr ⟨v, hv, hvl⟩)
      · exact hdisj σ ℓ (habs_loan r ℓ (.inl (List.any_eq_true.mpr ⟨v, List.mem_append_left _ hv, hvl⟩)) hr_fn)
    · simp only [List.any_eq_true] at ha2; obtain ⟨p, hp, hpl⟩ := ha2
      obtain ⟨_, _, _, _, hr⟩ := ha2_ext r p hp
      exact hdisj σ ℓ (habs_loan r ℓ (.inr (List.any_eq_true.mpr ⟨p, List.mem_append_left _ hp, hpl⟩)) hr)
    · rw [hp_ext r] at hp; simp at hp
    · simp only [List.any_eq_true] at hm; obtain ⟨p, hp, hpl⟩ := hm
      obtain ⟨_, _, _, _, _, rfl, σ', rfl⟩ := hm_ext r p hp; simp [GAbsProj.containsLoan] at hpl
  have hmap_out : ∀ ℓ, GAbsMap.containsLoan A_out P_out M_out ℓ → Ω₀.containsLoan ℓ = true := by
    rintro ℓ ⟨r, hv | ha2 | hp | hm⟩
    · simp only [List.any_eq_true] at hv; obtain ⟨v, hv, hvl⟩ := hv
      rcases ha1_out r v hv with rfl | hr_fn
      · cases hst : (A_out LLBCSharp.staticRegion).1 with
        | nil => rw [hst] at hv; cases hv
        | cons v0 vs0 =>
          let Ast : GRegionAbs :=
            { absId := staticId, regions := [LLBCSharp.staticRegion], vals := v0 :: vs0,
              projs := [], isImplicit := false, isPipe := false, noPureShr := false }
          have hAst_mem : Ast ∈ A_in := by
            rw [hA_in]; exact List.mem_append_right _ (by simp [Ast, hst, mkStaticOutGAbs_cons])
          simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨Ast, hmem_abs Ast hAst_mem, by
            simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, by simpa [Ast, hst] using hv, hvl⟩⟩
      · exact habs_loan r ℓ (.inl (List.any_eq_true.mpr ⟨v, List.mem_append_right _ hv, hvl⟩)) hr_fn
    · simp only [List.any_eq_true] at ha2; obtain ⟨p, hp, hpl⟩ := ha2
      obtain ⟨_, _, _, _, hr⟩ := ha2_out r p hp
      exact habs_loan r ℓ (.inr (List.any_eq_true.mpr ⟨p, List.mem_append_right _ hp, hpl⟩)) hr
    · rw [hp_out r] at hp; simp at hp
    · simp only [List.any_eq_true] at hm; obtain ⟨p, hp, hpl⟩ := hm
      obtain ⟨_, _, _, _, _, rfl, σ, rfl⟩ := hm_out r p hp; simp [GAbsProj.containsLoan] at hpl
  have hzip_mem : ∀ (xs : List LLBC.Var) (ys : List GVal) {v : GVal},
      xs.length = ys.length → v ∈ ys → ∃ x, (x, v) ∈ xs.zip ys := by
    intro xs; induction xs with
    | nil =>
      intro ys v hlen hv
      cases ys with
      | nil => cases hv
      | cons _ _ => cases hlen
    | cons x xs ih =>
      intro ys v hlen hv
      cases ys with
      | nil => cases hlen
      | cons w ws =>
        rcases List.mem_cons.mp hv with rfl | htl
        · exact ⟨x, List.mem_cons_self⟩
        · obtain ⟨x', hx'⟩ := ih ws (Nat.succ.inj hlen) htl
          exact ⟨x', List.mem_cons_of_mem _ hx'⟩
  have hzip_nd : ∀ (xs : List LLBC.Var) (ys : List GVal),
      xs.Nodup → xs.length = ys.length → ((xs.zip ys).map Prod.fst).Nodup := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
      intro ys hnd hlen
      cases ys with
      | nil => cases hlen
      | cons b bl =>
        rw [List.nodup_cons] at hnd
        simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hnd.1 ?_, ih bl hnd.2 (Nat.succ.inj hlen)⟩
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        exact hqe ▸ (List.of_mem_zip hq).1
  have hval_in : ∀ v ∈ paramVals, ∃ x, Ω₀.lookupIdent? (.var x) = some v := by
    intro v hv
    obtain ⟨x, hx⟩ := hzip_mem (gfd.params.map Prod.fst) paramVals (by simp [hlen_pv]) hv
    refine ⟨x, ?_⟩
    rw [hΩ]
    dsimp only [GState.pushAbsList, GState.lookupIdent?]
    have hnd_all := hnodupVars
    rw [List.nodup_cons, List.mem_append] at hnd_all
    have hnd_app := List.nodup_append.mp hnd_all.2
    have hnd_p : (gfd.params.map Prod.fst).Nodup := hnd_app.1
    have hx_p : x ∈ gfd.params.map Prod.fst := (List.of_mem_zip hx).1
    have hne_ret : x ≠ gfd.retVar := fun h => hnd_all.1 (.inl (h ▸ hx_p))
    have hnot_loc : x ∉ gfd.locals.map Prod.fst := fun h => hnd_app.2.2 x hx_p x h rfl
    have hnd_zip := hzip_nd (gfd.params.map Prod.fst) paramVals hnd_p (by simp [hlen_pv])
    have hstep1 := bindVars_lookup_mem_of_nodup (Ω := GState.mk [] [] 0 0 0) hnd_zip hx
    have hstep2 := bindBotVars_lookup_preserved
      (Ω := (GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)) hnot_loc
    have hstep3 : (((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).lookupIdent? (.var x)) =
        (((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars gfd.locals).lookupIdent? (.var x) :=
      assocSet_lookup_preserved (by intro h; cases h; exact hne_ret rfl)
    exact hstep3.trans (hstep2.trans hstep1)
  have hmem_env : ∀ (xs : List (LLBCSharp.Ident × GVal)) (k : LLBCSharp.Ident) (v : GVal),
      xs.lookup k = some v → (k, v) ∈ xs := by
    intro xs k v; induction xs with
    | nil => simp [List.lookup]
    | cons p ps ih =>
      intro hl; simp only [List.lookup] at hl
      cases hpk : k == p.1 with
      | true =>
        rw [hpk] at hl; injection hl with heq
        have hkp := beq_iff_eq.mp hpk
        cases p; dsimp only at heq hkp; subst heq hkp; exact List.mem_cons_self
      | false =>
        rw [hpk] at hl; exact List.mem_cons_of_mem _ (ih hl)
  refine ⟨hno_ext, ?_⟩
  rintro σ ℓ (hpv | ho)
  · simp only [List.any_eq_true] at hpv
    obtain ⟨v, hv, hvl⟩ := hpv
    obtain ⟨x, hx⟩ := hval_in v hv
    exact hdisj σ ℓ (by
      simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
      left; exact ⟨(.var x, v), hmem_env _ _ _ hx, hvl⟩)
  · exact hdisj σ ℓ (hmap_out ℓ ho)

def initMainImpIds {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) : List LLBCSharp.AbsId :=
  match hinit with | .mk (mainImpIds := mainImpIds) .. => mainImpIds

def finMainImpIds {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁) : List LLBCSharp.AbsId :=
  match hfin with | .mk (mainImpIds := mainImpIds) .. => mainImpIds

def finPanicMainImpIds {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁) : List LLBCSharp.AbsId :=
  match hfin with | .mk (mainImpIds := mainImpIds) .. => mainImpIds

private theorem absMap_containsLoan_lower_iff (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (_hnd : (tps.map TyParamDecl.id).Nodup)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) (M : LLBC.RegionVar → List GAbsProj)
    (P : LLBC.RegionVar → List GAbsProj) (_hP : ∀ r, P r = [])
    (hM : ∀ r p, p ∈ M r → ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      r = r_tp ∧ (∃ σ, p = .projBorrows σ (.tvar tp.id) [r_tp] ∨ p = .projLoans σ (.tvar tp.id) [r_tp]))
    (ℓ : LLBC.Loan) :
    (LLBCSharp.AbsMap.containsLoan (lowerNested2MainMap outerLoanOf tps θ A M) ℓ ∨
     LLBCSharp.PipeProjMap.containsLoan (lowerNested2PipeMap outerLoanOf tps θ M) ℓ) →
    GAbsMap.containsLoan A P M ℓ ∨ ∃ σ, outerLoanOf σ = ℓ ∧ GAbsMap.containsSym A P M σ := by
  rintro (⟨r, hv | hp⟩ | ⟨r, hp⟩)
  · simp only [lowerNested2MainMap] at hv
    obtain ⟨vc, hvc, hlo⟩ := hv
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hvc; dsimp only at hvc
      rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
      rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hlo with h | ⟨σ, hvs, heq⟩
      · exact .inl ⟨r, .inl (List.any_eq_true.mpr ⟨v, hv, h⟩)⟩
      · exact .inr ⟨σ, heq, r, .inl (List.any_eq_true.mpr ⟨v, hv, hvs⟩)⟩
    | some tp =>
      rw [hf] at hvc; dsimp only at hvc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hvc; cases hvc
      | some r_tp =>
        rw [hreg] at hvc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hvc; dsimp only at hvc
          split at hvc
          · rw [List.mem_flatMap] at hvc; obtain ⟨p, hp, hpv⟩ := hvc
            rcases hM r_tp p hp with ⟨tp', _, r_tp', _, hreg', rfl, σ, rfl | rfl⟩
            · simp [nested2OuterVal] at hpv; subst hpv
              simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hlo
              exact .inr ⟨σ, hlo.symm, r_tp, .inr (.inr (.inr (List.any_eq_true.mpr
                ⟨.projBorrows σ (.tvar tp'.id) [r_tp], hp, by simp [GAbsProj.containsSym]⟩)))⟩
            · simp [nested2OuterVal] at hpv; subst hpv
              simp only [LLBCSharp.Val.containsLoan, beq_iff_eq] at hlo
              exact .inr ⟨σ, hlo.symm, r_tp, .inr (.inr (.inr (List.any_eq_true.mpr
                ⟨.projLoans σ (.tvar tp'.id) [r_tp], hp, by simp [GAbsProj.containsSym]⟩)))⟩
          · cases hvc
        | _ => rw [hτs] at hvc; cases hvc
  · simp only [lowerNested2MainMap] at hp
    obtain ⟨pc, hpc, hlo⟩ := hp
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hpc; dsimp only at hpc
      rw [List.mem_filterMap] at hpc; obtain ⟨p, hp, hpeq⟩ := hpc
      cases p with
      | projBorrows _ _ _ | projLoans _ _ _ =>
        simp [substGAbsProj?] at hpeq; rcases hpeq with ⟨_, rfl⟩
        simp [LLBCSharp.AbsProj.containsLoan] at hlo
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [substGAbsProj?] at hpeq; rcases hpeq with ⟨_, rfl⟩
        simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hlo
        subst hlo
        exact .inl ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsLoan]⟩))⟩
    | some tp =>
      rw [hf] at hpc; dsimp only at hpc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hpc; cases hpc
      | some r_tp =>
        rw [hreg] at hpc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hpc; dsimp only at hpc
          split at hpc
          · cases hpc
          · rw [List.mem_flatMap] at hpc; obtain ⟨p, hp, hpp⟩ := hpc
            cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
              simp [LLBCSharp.AbsProj.containsLoan] at hlo
        | _ => rw [hτs] at hpc; cases hpc
  · simp only [lowerNested2PipeMap] at hp
    obtain ⟨pc, hpc, hlo⟩ := hp
    cases hf : tps.find? _ with
    | none => rw [hf] at hpc; cases hpc
    | some tp =>
      rw [hf] at hpc; dsimp only at hpc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hpc; cases hpc
      | some r_tp =>
        rw [hreg] at hpc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hpc; dsimp only at hpc
          rw [List.mem_flatMap] at hpc; obtain ⟨p, hp, hpp⟩ := hpc
          cases p <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            · simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hlo
              exact .inr ⟨_, hlo.symm, r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩)))⟩
        | _ => rw [hτs] at hpc; cases hpc

private theorem absMap_containsSym_lower_iff (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) (M : LLBC.RegionVar → List GAbsProj)
    (P : LLBC.RegionVar → List GAbsProj) (σ : LLBCSharp.SymId) :
    (LLBCSharp.AbsMap.containsSym (lowerNested2MainMap outerLoanOf tps θ A M) σ ∨
     LLBCSharp.PipeProjMap.containsSym (lowerNested2PipeMap outerLoanOf tps θ M) σ) →
    GAbsMap.containsSym A P M σ := by
  rintro (⟨r, hv | hp⟩ | ⟨r, hp⟩)
  · simp only [lowerNested2MainMap] at hv
    obtain ⟨vc, hvc, hsym⟩ := hv
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hvc; dsimp only at hvc
      rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
      rw [substGValNested2_containsSym] at hsym
      exact ⟨r, .inl (List.any_eq_true.mpr ⟨v, hv, hsym⟩)⟩
    | some tp =>
      rw [hf] at hvc; dsimp only at hvc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hvc; cases hvc
      | some r_tp =>
        rw [hreg] at hvc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hvc; dsimp only at hvc
          split at hvc
          · rw [List.mem_flatMap] at hvc; obtain ⟨p, _, hpv⟩ := hvc
            cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;>
              simp [LLBCSharp.Val.containsSym] at hsym
          · cases hvc
        | _ => rw [hτs] at hvc; cases hvc
  · simp only [lowerNested2MainMap] at hp
    obtain ⟨pc, hpc, hsym⟩ := hp
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hpc; dsimp only at hpc
      rw [List.mem_filterMap] at hpc; obtain ⟨p, hp, hpeq⟩ := hpc
      cases p with
      | projBorrows _ _ _ | projLoans _ _ _ =>
        simp [substGAbsProj?] at hpeq; rcases hpeq with ⟨_, rfl⟩
        simp only [LLBCSharp.AbsProj.containsSym, beq_iff_eq] at hsym
        subst hsym
        exact ⟨r, .inr (.inl (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩))⟩
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [substGAbsProj?] at hpeq; rcases hpeq with ⟨_, rfl⟩
        simp [LLBCSharp.AbsProj.containsSym] at hsym
    | some tp =>
      rw [hf] at hpc; dsimp only at hpc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hpc; cases hpc
      | some r_tp =>
        rw [hreg] at hpc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hpc; dsimp only at hpc
          split at hpc
          · cases hpc
          · rw [List.mem_flatMap] at hpc; obtain ⟨p, hp, hpp⟩ := hpc
            cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
              · simp only [LLBCSharp.AbsProj.containsSym, beq_iff_eq] at hsym
                subst hsym
                exact ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩)))⟩
        | _ => rw [hτs] at hpc; cases hpc
  · simp only [lowerNested2PipeMap] at hp
    obtain ⟨pc, hpc, hsym⟩ := hp
    cases hf : tps.find? _ with
    | none => rw [hf] at hpc; cases hpc
    | some tp =>
      rw [hf] at hpc; dsimp only at hpc
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hpc; cases hpc
      | some r_tp =>
        rw [hreg] at hpc
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hpc; dsimp only at hpc
          rw [List.mem_flatMap] at hpc; obtain ⟨p, _, hpp⟩ := hpc
          cases p <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            simp [LLBCSharp.AbsProj.containsSym] at hsym
        | _ => rw [hτs] at hpc; cases hpc

private theorem nestedTvarAbsId_not_mem_nested2Ids {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    nestedTvarAbsId staticId 0 ∉
      nested2AbsIds gfd θ absIds mainImpIds ++ nested2PipeIds gfd θ mainImpIds := by
  dsimp only [nested2AbsIds, nested2PipeIds]
  rw [List.mem_append, List.mem_append]
  rintro ((h1 | h2) | h3)
  · obtain ⟨aid, haid, heq⟩ := List.mem_map.mp h1
    have := (nestedTvarAbsId_inj (by omega) (by omega) heq).1; subst this
    exact hdisj (List.mem_append_left _ (List.mem_append_left _ haid))
  · obtain ⟨⟨aid, tp, _⟩, hp, hmem⟩ := List.mem_flatMap.mp h2
    have haid : aid ∈ mainImpIds := (List.of_mem_zip hp).1
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with heq | heq
      · have := (nestedTvarAbsId_inj (by omega) (by omega) heq.symm).1; subst this
        exact hdisj (List.mem_append_right _ haid)
      · have := (nestedTvarAbsId_inj (by omega) (by omega) heq.symm).1; subst this
        exact hdisj (List.mem_append_right _ haid)
    · cases hmem
  · obtain ⟨⟨aid, tp, _⟩, hp, hmem⟩ := List.mem_flatMap.mp h3
    split at hmem
    · simp only [List.mem_singleton] at hmem
      have := (nestedTvarAbsId_inj (by omega) (by omega) hmem.symm).2
      omega
    · cases hmem

private theorem taintAllNoPureShr_mkStaticOutGAbs_nested2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (staticId : LLBCSharp.AbsId) (vs : List GVal) :
    ((mkStaticOutGAbs staticId vs).flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map
        (taintAbsNoPureShr true) =
      LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId 0)
        (vs.map (substGValNested2 outerLoanOf θ)) := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp [mkStaticOutGAbs_cons, LLBCSharp.mkStaticOutAbs_cons,
      substGRegionAbsListNested2, taintAbsNoPureShr]

private theorem taintAllNoPureShr_buildGenAbsList_nested2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstNested2 gfd.tyParams gfd.regions θ)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink) :
    let As := buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks
    ((As.flatMap (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map (taintAbsNoPureShr true)) =
      ((As.flatMap (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
        fun A => { A with noPureShr := true }) := by
  intro As
  apply List.map_congr_left
  intro Ac hAc
  obtain ⟨A, hA, hAc_mem⟩ := List.mem_flatMap.mp hAc
  have hAc_ns : Ac.regions.contains LLBCSharp.staticRegion = false := by
    dsimp only [As, buildGenAbsList] at hA
    rcases List.mem_append.mp hA with hexp | himp
    · obtain ⟨⟨aid, ρ⟩, hp, rfl⟩ := List.mem_map.mp hexp
      have hρ : ρ ∈ gfd.regions := (List.of_mem_zip hp).2
      simp only [substGRegionAbsListNested2, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hAc_mem
      subst hAc_mem
      dsimp only
      rw [Bool.eq_false_iff]; intro hm
      have hst : LLBCSharp.staticRegion = ρ := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
      rw [← hst] at hρ
      rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg; cases hnoStaticReg
    · dsimp only [substGRegionAbsListNested2] at hAc_mem
      split at hAc_mem
      · cases hregA : A.regions with
        | nil => rw [hregA] at hAc_mem; cases hAc_mem
        | cons r_tp rs =>
          cases rs with
          | cons _ _ => rw [hregA] at hAc_mem; cases hAc_mem
          | nil =>
            rw [hregA] at hAc_mem; dsimp only at hAc_mem
            cases hf : gfd.tyParams.find? (fun tp => !tp.noBorrows && (tp.implicitRegion == some r_tp)) with
            | none => rw [hf] at hAc_mem; cases hAc_mem
            | some tp =>
              have htp := List.mem_of_find?_eq_some hf
              have hns_tp := hval.not_containsStatic htp
              rw [hf] at hAc_mem; dsimp only at hAc_mem
              cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
              | refMut ρ_out τ_in =>
                rw [hτs] at hAc_mem hns_tp; dsimp only at hAc_mem
                simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns_tp
                split at hAc_mem
                · cases hed : τ_in.allRegions.eraseDups with
                  | nil => rw [hed] at hAc_mem; cases hAc_mem
                  | cons ρ_in rest =>
                    cases rest with
                    | cons _ _ => rw [hed] at hAc_mem; cases hAc_mem
                    | nil =>
                      rw [hed] at hAc_mem
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hAc_mem
                      rcases hAc_mem with rfl | rfl | rfl
                      · simp only [List.contains_cons, List.contains_nil, Bool.or_false]
                        exact hns_tp.1
                      · simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
                        intro heq
                        have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := LLBCSharp.staticRegion)).mpr heq
                        rw [hns_tp.2] at hcr; cases hcr
                      · simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
                        intro heq
                        have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := LLBCSharp.staticRegion)).mpr heq
                        rw [hns_tp.2] at hcr; cases hcr
                · cases hAc_mem
              | _ => rw [hτs] at hAc_mem; cases hAc_mem
      · next hnotImp =>
        obtain ⟨r_tp, _, hbody⟩ := List.mem_flatMap.mp himp
        split at hbody
        · rw [List.mem_singleton] at hbody; subst hbody; simp at hnotImp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbody
          rcases hbody with rfl | rfl <;> simp at hnotImp
  simp only [taintAbsNoPureShr, hAc_ns, Bool.not_false, Bool.and_true, Bool.or_true]

theorem initSymGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hfreshExtStatic : ∀ σ ℓ, ((A_ext LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true →
      outerLoanOf σ ≠ ℓ := by intro _ _ hc; cases hc) :
    LLBCSharp.InitSym ((substGFunDecl θ gfd).toSymbolicFunDecl)
      (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext)
      (paramVals.map (substGValNested2 outerLoanOf θ))
      (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀)) := by
  have hwf_cp := hwf
  have hst_wf := hwf_cp.regionsStaticWF
  rcases hwf with ⟨hval, hnd_id, himp, hnoBor_imp, _himp_disj_fn, himp_uniq, hparam_tv, _hret_tv,
    hparam_exp, _hret_exp, hparam_top, _hret_top, _hparam_nem, _hret_nem, hparam_adt, _hret_adt,
    _himp_used, houtlives, htp_out, hout_imp, _hrem_empty, _hfd_props,
    hnoStaticReg, _htpOutlStatic, _hnoImpRegsStatic, _hparamShape, _hlocalShape, _hretShape, _hbodyShape⟩
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp hnodupAll hnodupVars hnodupRegs
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hΩ
      hstaticDisj _ _ _ _ =>
  dsimp only [initMainImpIds]
  obtain ⟨hnoLoan_ext, hnoLoan_params⟩ := explicitLoansDisjoint_initSymGen_aux
    hnd_id hparam_top hparam_exp hout_imp hlenAbs hlenImp hnodupVars hext hparams hA_in hΩ hdisj hfreshExtStatic
  obtain ⟨hp_ext, _, _, hm_ext⟩ := initExternGenList_shape_n2 hnd_id hext
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  obtain ⟨_, hp_out, _, _, hm_out⟩ := projOutputGenList_shape_n2 hnd_id hparams
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
  have himp_uniq' : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id := by
    intro tp₁ h1 tp₂ h2 r hr1 hr2
    exact Classical.byContradiction fun hne => himp_uniq tp₁ h1 tp₂ h2 (Ne.symm hne) (by simp [hr1]) (hr2.trans hr1.symm)
  have himp_disj' : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hr
    have hnb : tp.noBorrows = false := by
      by_cases h : tp.noBorrows = false
      · exact h
      · simp only [Bool.not_eq_false] at h
        rw [hnoBor_imp tp htp h] at hreg; cases hreg
    have hmem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), by simp [GFunDecl.implicitRegions, List.mem_filterMap]; exact ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hr r_tp hmem rfl
  have hdisj_empty : ExplicitLoansDisjoint outerLoanOf ({ } : GState) := by
    intro σ ℓ h; simp [GState.containsLoan] at h
  have hext_c := initExternGenList_substNested2 outerLoanOf hinj hval hnd_id himp himp_uniq' himp_disj' hext
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_tv p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_adt p hp)
    hdisj_empty
    (fun σ ℓ h => hnoLoan_ext σ ℓ h)
  have hparams_c := projOutputGenList_substNested2 outerLoanOf hinj hval hnd_id himp_uniq' himp_disj' hparams
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_tv p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_top p hp)
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_adt p hp)
    hdisj_empty
    hnoLoan_params
  have hparams_eq : fd.params.map Prod.snd = (gfd.params.map Prod.snd).map (substGTySym θ) := by
    dsimp only [fd]; rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params]
    simp [List.map_map, Function.comp_def]
  rw [← hparams_eq] at hext_c hparams_c
  let A_in_c := ((A_in.flatMap (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
    (taintAbsNoPureShr true))
  have hne : fd.nestedInnerRegions ≠ [] := fd_nestedInnerRegions_ne_substGFunDecl hwf_cp
  have hA_in_c : A_in_c = LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
      (nested2AbsIds gfd θ absIds mainImpIds) (nested2PipeIds gfd θ mainImpIds)
      fd.outerRegionsOfInner (fun _ => [])
      (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext ρ ++
                lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out ρ)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out ρ).1)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId 0)
        ((lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1) := by
    have hmut : fd.hasNonStaticMutSignature = true :=
      fd_hasNonStaticMutSignature_true_of_nestedInner_ne hne hst_wf
    dsimp only [A_in_c]
    rw [hA_in, List.flatMap_append, List.map_append, hmut, Bool.true_or,
      taintAllNoPureShr_buildGenAbsList_nested2 outerLoanOf gfd θ hval hnoStaticReg,
      taintAllNoPureShr_mkStaticOutGAbs_nested2,
      lowerNested2MainMap_staticRegion outerLoanOf hval A_out M_out]
    congr 1
    exact buildGenAbsList_substNested2 outerLoanOf gfd θ hwf_cp hlenAbs hlenImp hnodupRegs
      A_ext A_out M_ext M_out P_ext P_out
  have hstate_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀) =
      fd.initSymState (paramVals.map (substGValNested2 outerLoanOf θ)) A_in_c := by
    rw [hΩ]
    simp only [taintAllNoPureShr_true, substGStateNested2_pushAbsList, substGStateNested2_setIdent,
      substGStateNested2_bindBotVars, substGStateNested2_bindVars, substGStateNested2_empty,
      LLBCSharp.FunDecl.initSymState, LLBCSharp.State.pushAbsList, LLBCSharp.State.set,
      LLBCSharp.State.abs_bindBotVars]
    have hbv : ∀ (xs : List (LLBC.Var × LLBCSharp.Val)) (Ω : LLBCSharp.State),
        (Ω.bindVars xs).abs = Ω.abs := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ _ => intro Ω; simp [LLBCSharp.State.bindVars]
    rw [List.map_append, hbv, hbv]
    simp only [LLBCSharp.State.empty, List.map_nil, List.nil_append]
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_locals,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retVar,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy]
    congr 1
    congr 1
    congr 1
    congr 1
    rw [map_zip_snd_n2]; simp [List.map_map, Function.comp_def]
  rw [hstate_eq]
  have hws2 := fd_wellShapedNested2_substGFunDecl hwf_cp
  have hnd_vars_c : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_locals,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retVar]
    simpa [List.map_map, Function.comp_def] using hnodupVars
  have hnd_regs_c : fd.regions.Nodup :=
    LLBCSharp.wellShapedNested2Sig_nodup
      (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  have hself_c : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutTys_eq_funDecl]
    exact LLBCSharp.wellShapedNested2Sig_noSelfNestedMut
      (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  have hfd_outlives : fd.outlives = [] := by
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_outlives, instOutlives, houtlives,
      List.nil_append, List.flatMap_eq_nil_iff]
    intro tp htp
    rw [hval.nonStaticRegions_eq_allRegions htp]
    by_cases hnb : tp.noBorrows = false
    · simp [htp_out tp htp hnb]
    · simp only [Bool.not_eq_false] at hnb
      have har := SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false
        (hval.hasBorrows_false_of_noBorrows htp hnb)
      simp [har]
  have hparamShape_c : (fd.params.map Prod.snd).all LLBCSharp.Ty.staticShapeOk = true := by
    rw [List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact fd.regionsStaticWF_params_staticShapeOk hst_wf p hp
  refine LLBCSharp.InitSym.mkNested (staticId := nestedTvarAbsId staticId 0) hne hself_c
    (nested2AbsIds_length hwf_cp hlenAbs hlenImp)
    (nested2PipeIds_length hwf_cp hlenImp)
    (nested2_absIds_nodup gfd θ hnodupAll)
    hext_c hparams_c ?_ ?_ hA_in_c hnd_vars_c hnd_regs_c hws2
    hfd_outlives
    (nestedTvarAbsId_not_mem_nested2Ids hstaticDisj)
    (fd.regionsStaticWF_not_contains_static hst_wf)
    hparamShape_c
  · intro ℓ hℓ
    rcases absMap_containsLoan_lower_iff outerLoanOf gfd.tyParams θ hnd_id A_ext M_ext P_ext hp_ext
        (fun r p hp => by obtain ⟨tp, h1, r_tp, h2, h3, h4, σ, h5⟩ := hm_ext r p hp; exact ⟨tp, h1, r_tp, h2, h3, h4, σ, .inl h5⟩)
        ℓ hℓ with hl_ext | ⟨σ, rfl, hsym_ext⟩
    · obtain ⟨hpv, ho⟩ := hdisjExtParams ℓ hl_ext
      refine ⟨?_, ?_, ?_⟩
      · rw [List.any_eq_false] at hpv ⊢
        intro vc hvc; rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
        intro hcl
        rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hcl with h | ⟨σ, _, heq⟩
        · exact absurd h (hpv v hv)
        · exact hnoLoan_ext σ ℓ hl_ext heq
      · intro hco
        rcases absMap_containsLoan_lower_iff outerLoanOf gfd.tyParams θ hnd_id A_out M_out P_out hp_out
            (fun r p hp => by obtain ⟨tp, h1, r_tp, h2, h3, h4, σ, h5⟩ := hm_out r p hp; exact ⟨tp, h1, r_tp, h2, h3, h4, σ, .inr h5⟩)
            ℓ (.inl hco) with h | ⟨σ, heq, _⟩
        · exact ho h
        · exact hnoLoan_ext σ ℓ hl_ext heq
      · intro hco
        rcases absMap_containsLoan_lower_iff outerLoanOf gfd.tyParams θ hnd_id A_out M_out P_out hp_out
            (fun r p hp => by obtain ⟨tp, h1, r_tp, h2, h3, h4, σ, h5⟩ := hm_out r p hp; exact ⟨tp, h1, r_tp, h2, h3, h4, σ, .inr h5⟩)
            ℓ (.inr hco) with h | ⟨σ, heq, _⟩
        · exact ho h
        · exact hnoLoan_ext σ ℓ hl_ext heq
    · obtain ⟨hpv, ho⟩ := hdisjExtParamsSym σ hsym_ext
      refine ⟨?_, ?_, ?_⟩
      · rw [List.any_eq_false] at hpv ⊢
        intro vc hvc; rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
        intro hcl
        rcases substGValNested2_containsLoan_iff outerLoanOf θ (outerLoanOf σ) v hcl with h | ⟨σ', hvs, heq⟩
        · exact hnoLoan_params σ (outerLoanOf σ) (.inl (List.any_eq_true.mpr ⟨v, hv, h⟩)) rfl
        · have heq' := hinj heq; subst heq'; exact absurd hvs (hpv v hv)
      · intro hco
        rcases absMap_containsLoan_lower_iff outerLoanOf gfd.tyParams θ hnd_id A_out M_out P_out hp_out
            (fun r p hp => by obtain ⟨tp, h1, r_tp, h2, h3, h4, σ, h5⟩ := hm_out r p hp; exact ⟨tp, h1, r_tp, h2, h3, h4, σ, .inr h5⟩)
            (outerLoanOf σ) (.inl hco) with h | ⟨σ', heq, hsym⟩
        · exact hnoLoan_params σ (outerLoanOf σ) (.inr h) rfl
        · have := hinj heq; subst this; exact ho hsym
      · intro hco
        rcases absMap_containsLoan_lower_iff outerLoanOf gfd.tyParams θ hnd_id A_out M_out P_out hp_out
            (fun r p hp => by obtain ⟨tp, h1, r_tp, h2, h3, h4, σ, h5⟩ := hm_out r p hp; exact ⟨tp, h1, r_tp, h2, h3, h4, σ, .inr h5⟩)
            (outerLoanOf σ) (.inr hco) with h | ⟨σ', heq, hsym⟩
        · exact hnoLoan_params σ (outerLoanOf σ) (.inr h) rfl
        · have := hinj heq; subst this; exact ho hsym
  · intro σ hσ
    have hsym_ext := absMap_containsSym_lower_iff outerLoanOf gfd.tyParams θ A_ext M_ext P_ext σ hσ
    obtain ⟨hpv, ho⟩ := hdisjExtParamsSym σ hsym_ext
    refine ⟨?_, ?_, ?_⟩
    · rw [List.any_eq_false] at hpv ⊢
      intro vc hvc; rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
      rw [substGValNested2_containsSym]; exact hpv v hv
    · intro hco; exact ho (absMap_containsSym_lower_iff outerLoanOf gfd.tyParams θ A_out M_out P_out σ (.inl hco))
    · intro hco; exact ho (absMap_containsSym_lower_iff outerLoanOf gfd.tyParams θ A_out M_out P_out σ (.inr hco))

theorem finalSymGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ)
    (hmimp_eq : finMainImpIds hfin = initMainImpIds hinit)
    (hdisj₀ : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hdisj' : ExplicitLoansDisjoint outerLoanOf Ω')
    (hnoLoan_ret : ∀ σ ℓ,
      let v_out := match hfin with | .mk (v_out := v_out) .. => v_out
      let A_out := match hfin with | .mk (A_out := A_out) .. => A_out
      let P_out := match hfin with | .mk (P_out := P_out) .. => P_out
      let M_out := match hfin with | .mk (M_out := M_out) .. => M_out
      (v_out.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → outerLoanOf σ ≠ ℓ) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let v_out := match hfin with | .mk (v_out := v_out) .. => v_out
    let A_out := match hfin with | .mk (A_out := A_out) .. => A_out
    let M_out := match hfin with | .mk (M_out := M_out) .. => M_out
    let staticId := match hfin with | .mk (staticId := staticId) .. => staticId
    let A_sig_c := LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
      (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (nested2PipeIds gfd θ (initMainImpIds hinit))
      fd.outerRegionsOfInner
      (fun _ => [])
      (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out ρ ++
                lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext ρ)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out ρ).1 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out ρ).2 ++
                (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId 0)
        ((lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1)
    taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁) =
      fd.finalSymState (substGValNested2 outerLoanOf θ v_out) A_sig_c ∧
    LLBCSharp.FinalSym fd (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext)
      (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
      (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
      (fd.finalSymState (substGValNested2 outerLoanOf θ v_out) A_sig_c) := by
  have hwf_cp := hwf
  have hst_wf := hwf_cp.regionsStaticWF
  rcases hwf with ⟨hval, hnd_id, _himp, hnoBor_imp, _himp_disj_fn, himp_uniq, _hparam_tv, hret_tv,
    hparam_exp, hret_exp, hparam_top, hret_top, _hparam_nem, _hret_nem, _hparam_adt, hret_adt,
    _himp_used, _houtlives, _htp_out, hout_imp, hrem_empty, _hfd_props,
    hnoStaticReg, _htpOutlStatic, _hnoImpRegsStatic, _hparamShape, _hlocalShape, _hretShape, _hbodyShape⟩
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  cases hinit with
  | @mk pipeIds₀ mainImpIds₀ A_out₀ P_out₀ M_out₀ A_in₀ staticId₀
      hlenAbs₀ _ hlenImp₀ _ hnodupVars₀ hnodupRegs₀
      hext₀ hparams₀ _ _ hA_in₀ hΩ₀ _ _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ mainImpIds₁ A_out₁ P_out₁ M_out₁ impLinks₁ v_out₁ A_sig₁ staticId₁
      hlenPipe₁ hlenImp₁ hnodupAll₁ hpipe₀ hret₀ hret' hlinksOrder houter_links hA_sig hΩ₁ hrel
      hstaticDisj₁ _ _ _ =>
  dsimp only [initMainImpIds, finMainImpIds] at hmimp_eq hnoLoan_ret ⊢
  subst hmimp_eq
  have himp_uniq' : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id := by
    intro tp₁ h1 tp₂ h2 r hr1 hr2
    exact Classical.byContradiction fun hne => himp_uniq tp₁ h1 tp₂ h2 (Ne.symm hne) (by simp [hr1]) (hr2.trans hr1.symm)
  have himp_disj' : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hr
    have hnb : tp.noBorrows = false := by
      by_cases h : tp.noBorrows = false
      · exact h
      · simp only [Bool.not_eq_false] at h
        rw [hnoBor_imp tp htp h] at hreg; cases hreg
    have hmem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), by simp [GFunDecl.implicitRegions, List.mem_filterMap]; exact ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs₀).2.2 r_tp hr r_tp hmem rfl
  have hlinks_nil : impLinks₁ = fun _ => [] := by
    funext r
    apply houter_links r
    by_cases he : ∃ p ∈ gfd.implicitRegions, p.2 = r
    · obtain ⟨p, hp, rfl⟩ := he; exact .inr (hout_imp p hp)
    · exact .inl fun p hp hpr => he ⟨p, hp, hpr⟩
  rw [hlinks_nil] at hA_sig
  have hret_ty_eq : fd.retTy = substGTySym θ gfd.retTy :=
    SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy θ gfd
  have hret₀_c := taintAllNoPureShr_projOutputNested (projOutputGen_substNested2 outerLoanOf hinj hval hnd_id himp_uniq' himp_disj'
    hret₀ hret_tv hret_exp hret_top hret_adt hdisj₀ hnoLoan_ret)
  have hret'_c := taintAllNoPureShr_projOutputNested (projOutputGen_substNested2 outerLoanOf hinj hval hnd_id himp_uniq' himp_disj'
    hret' hret_tv hret_exp hret_top hret_adt hdisj' hnoLoan_ret)
  rw [← hret_ty_eq] at hret₀_c hret'_c
  have hne : fd.nestedInnerRegions ≠ [] := fd_nestedInnerRegions_ne_substGFunDecl hwf_cp
  have hmut : fd.hasNonStaticMutSignature = true :=
    fd_hasNonStaticMutSignature_true_of_nestedInner_ne hne hst_wf
  let A_sig_c := LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
    (nested2AbsIds gfd θ absIds mainImpIds₁) (nested2PipeIds gfd θ mainImpIds₁)
    fd.outerRegionsOfInner (fun _ => [])
    (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₁ ρ ++
              lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext ρ)
    (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₁ M_out₁ ρ).1 ++
              (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1)
    (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₁ M_out₁ ρ).2 ++
              (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2)
    (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
    LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId₁ 0)
      ((lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₁ M_out₁ LLBCSharp.staticRegion).1)
  have hA_sig_eq : ((A_sig₁.flatMap (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
      (taintAbsNoPureShr true)) = A_sig_c := by
    dsimp only [A_sig_c]
    rw [hA_sig, List.flatMap_append, List.map_append, hmut, Bool.true_or,
      taintAllNoPureShr_buildGenAbsList_nested2 outerLoanOf gfd θ hval hnoStaticReg,
      taintAllNoPureShr_mkStaticOutGAbs_nested2,
      lowerNested2MainMap_staticRegion outerLoanOf hval A_out₁ M_out₁]
    congr 1
    exact buildGenAbsList_substNested2 outerLoanOf gfd θ hwf_cp hlenAbs₀ hlenImp₁ hnodupRegs₀
      A_out₁ A_ext M_out₁ M_ext P_out₁ P_ext
  have hstate_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁) =
      fd.finalSymState (substGValNested2 outerLoanOf θ v_out₁) A_sig_c := by
    rw [hΩ₁]
    simp only [taintAllNoPureShr_true, substGStateNested2_pushAbsList, substGStateNested2_setIdent,
      substGStateNested2_bindBotVars, substGStateNested2_empty, LLBCSharp.FunDecl.finalSymState,
      LLBCSharp.State.pushAbsList, LLBCSharp.State.set, LLBCSharp.State.abs_bindBotVars,
      List.map_append]
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_locals,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retVar]
    rw [hA_sig_eq]
    rfl
  refine ⟨hstate_eq, ?_⟩
  have hws2 := fd_wellShapedNested2_substGFunDecl hwf_cp
  have hself_c : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutTys_eq_funDecl]
    exact LLBCSharp.wellShapedNested2Sig_noSelfNestedMut
      (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  refine LLBCSharp.FinalSym.mkNested
    (A_ext_pipe := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext)
    (links := fun _ => []) (staticId := nestedTvarAbsId staticId₁ 0) hne hself_c
    (nested2PipeIds_length hwf_cp hlenImp₁)
    (nested2_absIds_nodup gfd θ hnodupAll₁)
    ?_ hret₀_c hret'_c (fun _ _ _ h => by cases h)
    (fun ρ _ => (LLBCSharp.FunDecl.remSlotTysFor_nil fd hrem_empty ρ).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp only [List.flatMap_nil, List.append_nil])
    (nestedTvarAbsId_not_mem_nested2Ids hstaticDisj₁)
    (fd.regionsStaticWF_not_contains_static hst_wf)
    (fd.regionsStaticWF_ret_staticShapeOk hst_wf)
  -- Prove `hpipe₀` from `Ω₀.abs`
  intro p hp
  have hnd_r : fd.regions.Nodup :=
    LLBCSharp.wellShapedNested2Sig_nodup (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  have hnd_ni : fd.nestedInnerRegions.Nodup := hnd_r.filter _
  obtain ⟨_, ha_ext, _, hm_ext⟩ := initExternGenList_shape_n2 hnd_id hext₀
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_top q hq)
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp q hq)
  obtain ⟨_, _, ha_out, _, hm_out⟩ := projOutputGenList_shape_n2 hnd_id hparams₀
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_top q hq)
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp q hq)
  have hΩ₀_abs : (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀)).abs =
      LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
        (nested2AbsIds gfd θ absIds mainImpIds₁) (nested2PipeIds gfd θ mainImpIds₁)
        fd.outerRegionsOfInner (fun _ => [])
        (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext ρ ++
                  lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ ρ)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₀ M_out₀ ρ).1)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₀ M_out₀ ρ).2)
        (fun _ => []) (fun _ _ => []) true ++
      LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId₀ 0)
        ((A_out₀ LLBCSharp.staticRegion).1.map (substGValNested2 outerLoanOf θ)) := by
    have hΩ₀_a : Ω₀.abs = A_in₀ := by
      simp only [hΩ₀, GState.pushAbsList, GState.setIdent, gstate_bindBotVars_abs_n2, gstate_bindVars_abs_n2]; rfl
    simp only [taintAllNoPureShr_true, substGStateNested2, hΩ₀_a, hA_in₀, List.flatMap_append, List.map_append]
    rw [taintAllNoPureShr_buildGenAbsList_nested2 outerLoanOf gfd θ hval hnoStaticReg,
      taintAllNoPureShr_mkStaticOutGAbs_nested2]
    congr 1
    exact buildGenAbsList_substNested2 outerLoanOf gfd θ hwf_cp hlenAbs₀ hlenImp₀ hnodupRegs₀
      A_ext A_out₀ M_ext M_out₀ P_ext P_out₀
  rw [hΩ₀_abs]
  have hp2_mem : p.2 ∈ fd.nestedInnerRegions := (List.of_mem_zip hp).2
  have hp2_reg : p.2 ∈ fd.regions := (List.mem_filter.mp hp2_mem).1
  have hpipe_len := nested2PipeIds_length hwf_cp hlenImp₁
  have hmain_len := nested2AbsIds_length hwf_cp hlenAbs₀ hlenImp₁
  have hnd_pipe_pairs : (((nested2PipeIds gfd θ mainImpIds₁).zip fd.nestedInnerRegions).map Prod.snd).Nodup := by
    rw [map_snd_zip_eq_self_n2 hpipe_len]; exact hnd_ni
  have hid_eq := lookupRegionAbsId?_mem_fst_eq hnd_pipe_pairs hp
  let mainPairs := (nested2AbsIds gfd θ absIds mainImpIds₁).zip fd.regions
  let id_m := (LLBCSharp.lookupRegionAbsId? mainPairs p.2).getD 0
  let A_pipe : LLBCSharp.RegionAbs :=
    { absId := p.1
      regions := [p.2]
      vals := []
      projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext p.2 ++
               lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ p.2
      waitsOn := (fd.outerRegionsOfInner p.2).filterMap (LLBCSharp.lookupRegionAbsId? mainPairs)
      edgeOutTys := [(id_m, [])]
      noPureShr := true }
  refine ⟨A_pipe, List.mem_append_left _ ?_, rfl, rfl, ?_⟩
  · dsimp only [LLBCSharp.buildNestedAbsList]
    rw [List.mem_flatMap]
    refine ⟨p.2, hp2_reg, ?_⟩
    have hc : fd.nestedInnerRegions.contains p.2 = true := List.contains_iff_mem.mpr hp2_mem
    rw [hc]; simp only [↓reduceIte, hid_eq, Option.getD_some, List.mem_cons]
    exact .inl rfl
  · rw [List.filter_append]
    have h_ext_all : ∀ pc ∈ lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext p.2,
        pc.isPendingProjLoans = true := by
      intro pc hpc
      dsimp only [lowerNested2PipeMap] at hpc
      cases hf : gfd.tyParams.find? _ with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc
          cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
          | refMut _ τ_in =>
            rw [hτs] at hpc; dsimp only at hpc
            rw [List.mem_flatMap] at hpc; obtain ⟨q, hq, hqq⟩ := hpc
            obtain ⟨_, _, _, _, _, _, σ, rfl⟩ := hm_ext r_tp q hq
            simp [nested2PipeProj] at hqq; subst hqq; rfl
          | _ => rw [hτs] at hpc; cases hpc
    have h_out_none : ∀ pc ∈ lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ p.2,
        pc.isPendingProjLoans = false := by
      intro pc hpc
      dsimp only [lowerNested2PipeMap] at hpc
      cases hf : gfd.tyParams.find? _ with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc
          cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
          | refMut _ τ_in =>
            rw [hτs] at hpc; dsimp only at hpc
            rw [List.mem_flatMap] at hpc; obtain ⟨q, hq, hqq⟩ := hpc
            obtain ⟨_, _, _, _, _, _, σ, rfl⟩ := hm_out r_tp q hq
            simp [nested2PipeProj] at hqq; subst hqq; rfl
          | _ => rw [hτs] at hpc; cases hpc
    rw [List.filter_eq_self.mpr h_ext_all,
      List.filter_eq_nil_iff.mpr (fun pc hpc => by simp [h_out_none pc hpc]),
      List.append_nil]

private theorem lowerNested2MainMap_empty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], [])) (fun _ => []) ρ = ([], []) := by
  dsimp only [lowerNested2MainMap]
  cases tps.find? _ with
  | none => rfl
  | some tp =>
    dsimp only
    cases tp.implicitRegion with
    | none => rfl
    | some _ =>
      cases LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out _ => dsimp only; by_cases h : (ρ == ρ_out) = true <;> simp [h]
      | _ => rfl

private theorem lowerNested2PipeMap_empty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    lowerNested2PipeMap outerLoanOf tps θ (fun _ => []) ρ = [] := by
  dsimp only [lowerNested2PipeMap]
  cases tps.find? _ with
  | none => rfl
  | some tp =>
    dsimp only
    cases tp.implicitRegion with
    | none => rfl
    | some _ =>
      cases LLBCSharp.toSymbolicTy (θ tp.id) <;> rfl

theorem finalSymGenPanic_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁_p : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ)
    (hmimp_eq : finPanicMainImpIds hfin = initMainImpIds hinit)
    (hrem_panic : ∀ ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor ρ = []) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let A_sig_c := LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
      (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (nested2PipeIds gfd θ (initMainImpIds hinit))
      fd.outerRegionsOfInner
      (fun _ => [])
      (lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1)
      (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
    taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁_p) =
      fd.finalSymState (.bot fd.retTy) A_sig_c ∧
    LLBCSharp.FinalSymPanic fd (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext)
      (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
      (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
      (fd.finalSymState (.bot fd.retTy) A_sig_c) := by
  have hwf_cp := hwf
  have hst_wf := hwf_cp.regionsStaticWF
  rcases hwf with ⟨hval, hnd_id, _himp, _hnoBor_imp, _himp_disj_fn, _himp_uniq, _hparam_tv, _hret_tv,
    hparam_exp, _hret_exp, hparam_top, _hret_top, _hparam_nem, _hret_nem, _hparam_adt, _hret_adt,
    _himp_used, _houtlives, _htp_out, hout_imp, _hrem_empty, _hfd_props,
    hnoStaticReg, _htpOutlStatic, _hnoImpRegsStatic, _hparamShape, _hlocalShape, _hretShape, _hbodyShape⟩
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  cases hinit with
  | @mk pipeIds₀ mainImpIds₀ A_out₀ P_out₀ M_out₀ A_in₀ staticId₀
      hlenAbs₀ _ hlenImp₀ _ _ hnodupRegs₀
      hext₀ hparams₀ _ _ hA_in₀ hΩ₀ _ _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ mainImpIds₁ impLinks₁ A_sig₁
      hlenPipe₁ hlenImp₁ hnodupAll₁ _hpipe₀ _hlinksOrder houter_links hA_sig hΩ₁ _hrel
      _ _ _ =>
  dsimp only [initMainImpIds, finPanicMainImpIds] at hmimp_eq ⊢
  subst hmimp_eq
  have hlinks_nil : impLinks₁ = fun _ => [] := by
    funext r
    apply houter_links r
    by_cases he : ∃ p ∈ gfd.implicitRegions, p.2 = r
    · obtain ⟨p, hp, rfl⟩ := he; exact .inr (hout_imp p hp)
    · exact .inl fun p hp hpr => he ⟨p, hp, hpr⟩
  rw [hlinks_nil] at hA_sig
  have hne : fd.nestedInnerRegions ≠ [] := fd_nestedInnerRegions_ne_substGFunDecl hwf_cp
  have hmut : fd.hasNonStaticMutSignature = true :=
    fd_hasNonStaticMutSignature_true_of_nestedInner_ne hne hst_wf
  let A_sig_c := LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
    (nested2AbsIds gfd θ absIds mainImpIds₁) (nested2PipeIds gfd θ mainImpIds₁)
    fd.outerRegionsOfInner (fun _ => [])
    (lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext)
    (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1)
    (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2)
    (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
  have hA_ext_eq : A_ext = fun r => ((([] : List GVal) ++ (A_ext r).1, ([] : List GAbsProj) ++ (A_ext r).2)) := by
    funext r; cases A_ext r; rfl
  have hA_sig_eq : ((A_sig₁.flatMap (substGRegionAbsListNested2 outerLoanOf gfd.tyParams θ)).map
      (taintAbsNoPureShr true)) = A_sig_c := by
    dsimp only [A_sig_c]
    rw [hA_sig, hmut, Bool.true_or,
      taintAllNoPureShr_buildGenAbsList_nested2 outerLoanOf gfd θ hval hnoStaticReg]
    have hbg := buildGenAbsList_substNested2 (pipeIds := pipeIds₁) outerLoanOf gfd θ hwf_cp
      hlenAbs₀ hlenImp₁ hnodupRegs₀
      (fun _ => ([], [])) A_ext (fun _ => []) M_ext (fun _ => []) P_ext
    rw [← hA_ext_eq] at hbg
    simpa only [List.nil_append, lowerNested2PipeMap_empty, lowerNested2MainMap_empty] using hbg
  have hstate_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁_p) =
      fd.finalSymState (.bot fd.retTy) A_sig_c := by
    rw [hΩ₁]
    simp only [taintAllNoPureShr_true, substGStateNested2_pushAbsList, substGStateNested2_setIdent,
      substGStateNested2_bindBotVars, substGStateNested2_empty, substGValNested2,
      LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList, LLBCSharp.State.set,
      LLBCSharp.State.abs_bindBotVars, List.map_append]
    dsimp only [fd]
    rw [SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_locals,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retVar,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy,
      hA_sig_eq]
    rfl
  refine ⟨hstate_eq, ?_⟩
  have hws2 := fd_wellShapedNested2_substGFunDecl hwf_cp
  have hself_c : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutTys_eq_funDecl]
    exact LLBCSharp.wellShapedNested2Sig_noSelfNestedMut
      (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  refine LLBCSharp.FinalSymPanic.mkNested
    (A_ext_pipe := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext)
    (links := fun _ => []) hne hself_c
    (nested2PipeIds_length hwf_cp hlenImp₁)
    (nested2_absIds_nodup gfd θ hnodupAll₁)
    ?_ (fun _ _ _ h => by cases h)
    (fun ρ hρ => (hrem_panic ρ hρ).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp only [List.flatMap_nil, List.append_nil])
    (fd.regionsStaticWF_not_contains_static hst_wf)
    (fd.regionsStaticWF_ret_staticShapeOk hst_wf)
  intro p hp
  have hnd_r : fd.regions.Nodup :=
    LLBCSharp.wellShapedNested2Sig_nodup (by rw [nestedInnerRegionsOf_eq_funDecl]; exact hne) hws2
  have hnd_ni : fd.nestedInnerRegions.Nodup := hnd_r.filter _
  obtain ⟨_, _, _, hm_ext⟩ := initExternGenList_shape_n2 hnd_id hext₀
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_top q hq)
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp q hq)
  obtain ⟨_, _, _, _, hm_out⟩ := projOutputGenList_shape_n2 hnd_id hparams₀
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_top q hq)
    (fun τ hτ => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hτ; exact hparam_exp q hq)
  have hΩ₀_abs : (taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀)).abs =
      LLBCSharp.buildNestedAbsList fd.regions fd.nestedInnerRegions
        (nested2AbsIds gfd θ absIds mainImpIds₁) (nested2PipeIds gfd θ mainImpIds₁)
        fd.outerRegionsOfInner (fun _ => [])
        (fun ρ => lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext ρ ++
                  lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ ρ)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).1 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₀ M_out₀ ρ).1)
        (fun ρ => (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext ρ).2 ++
                  (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_out₀ M_out₀ ρ).2)
        (fun _ => []) (fun _ _ => []) true ++
      LLBCSharp.mkStaticOutAbs (nestedTvarAbsId staticId₀ 0)
        ((A_out₀ LLBCSharp.staticRegion).1.map (substGValNested2 outerLoanOf θ)) := by
    have hΩ₀_a : Ω₀.abs = A_in₀ := by
      simp only [hΩ₀, GState.pushAbsList, GState.setIdent, gstate_bindBotVars_abs_n2, gstate_bindVars_abs_n2]; rfl
    simp only [taintAllNoPureShr_true, substGStateNested2, hΩ₀_a, hA_in₀, List.flatMap_append, List.map_append]
    rw [taintAllNoPureShr_buildGenAbsList_nested2 outerLoanOf gfd θ hval hnoStaticReg,
      taintAllNoPureShr_mkStaticOutGAbs_nested2]
    congr 1
    exact buildGenAbsList_substNested2 outerLoanOf gfd θ hwf_cp hlenAbs₀ hlenImp₀ hnodupRegs₀
      A_ext A_out₀ M_ext M_out₀ P_ext P_out₀
  rw [hΩ₀_abs]
  have hp2_mem : p.2 ∈ fd.nestedInnerRegions := (List.of_mem_zip hp).2
  have hp2_reg : p.2 ∈ fd.regions := (List.mem_filter.mp hp2_mem).1
  have hpipe_len := nested2PipeIds_length hwf_cp hlenImp₁
  have hnd_pipe_pairs : (((nested2PipeIds gfd θ mainImpIds₁).zip fd.nestedInnerRegions).map Prod.snd).Nodup := by
    rw [map_snd_zip_eq_self_n2 hpipe_len]; exact hnd_ni
  have hid_eq := lookupRegionAbsId?_mem_fst_eq hnd_pipe_pairs hp
  let mainPairs := (nested2AbsIds gfd θ absIds mainImpIds₁).zip fd.regions
  let id_m := (LLBCSharp.lookupRegionAbsId? mainPairs p.2).getD 0
  let A_pipe : LLBCSharp.RegionAbs :=
    { absId := p.1
      regions := [p.2]
      vals := []
      projs := lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext p.2 ++
               lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ p.2
      waitsOn := (fd.outerRegionsOfInner p.2).filterMap (LLBCSharp.lookupRegionAbsId? mainPairs)
      edgeOutTys := [(id_m, [])]
      noPureShr := true }
  refine ⟨A_pipe, List.mem_append_left _ ?_, rfl, rfl, ?_⟩
  · dsimp only [LLBCSharp.buildNestedAbsList]
    rw [List.mem_flatMap]
    refine ⟨p.2, hp2_reg, ?_⟩
    have hc : fd.nestedInnerRegions.contains p.2 = true := List.contains_iff_mem.mpr hp2_mem
    rw [hc]; simp only [↓reduceIte, hid_eq, Option.getD_some, List.mem_cons]
    exact .inl rfl
  · rw [List.filter_append]
    have h_ext_all : ∀ pc ∈ lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_ext p.2,
        pc.isPendingProjLoans = true := by
      intro pc hpc
      dsimp only [lowerNested2PipeMap] at hpc
      cases hf : gfd.tyParams.find? _ with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc
          cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
          | refMut _ τ_in =>
            rw [hτs] at hpc; dsimp only at hpc
            rw [List.mem_flatMap] at hpc; obtain ⟨q, hq, hqq⟩ := hpc
            obtain ⟨_, _, _, _, _, _, σ, rfl⟩ := hm_ext r_tp q hq
            simp [nested2PipeProj] at hqq; subst hqq; rfl
          | _ => rw [hτs] at hpc; cases hpc
    have h_out_none : ∀ pc ∈ lowerNested2PipeMap outerLoanOf gfd.tyParams θ M_out₀ p.2,
        pc.isPendingProjLoans = false := by
      intro pc hpc
      dsimp only [lowerNested2PipeMap] at hpc
      cases hf : gfd.tyParams.find? _ with
      | none => rw [hf] at hpc; cases hpc
      | some tp =>
        rw [hf] at hpc; dsimp only at hpc
        cases hreg : tp.implicitRegion with
        | none => rw [hreg] at hpc; cases hpc
        | some r_tp =>
          rw [hreg] at hpc
          cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
          | refMut _ τ_in =>
            rw [hτs] at hpc; dsimp only at hpc
            rw [List.mem_flatMap] at hpc; obtain ⟨q, hq, hqq⟩ := hpc
            obtain ⟨_, _, _, _, _, _, σ, rfl⟩ := hm_out r_tp q hq
            simp [nested2PipeProj] at hqq; subst hqq; rfl
          | _ => rw [hτs] at hpc; cases hpc
    rw [List.filter_eq_self.mpr h_ext_all,
      List.filter_eq_nil_iff.mpr (fun pc hpc => by simp [h_out_none pc hpc]),
      List.append_nil]

end Nested2InitFinal

end LeanDev.LLBCSharp.Generic
