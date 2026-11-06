import LeanDev.LLBCSharp.Reorg.EndAbstraction.StripLoans
import LeanDev.LLBCSharp.Reorg.EndSharedLoan

namespace LeanDev.LLBCSharp

/-! ## `IsEndAbsOrLoanSeq` and `IsEndAbsWithLoans` Commutation Helpers -/

/-- Sequence of commutable left-hand `Reorg .llbcPlus` steps produced when commuting
    `IsEndAbsWithLoans` across `MergeAbsSameTy`, `reborrowSharedBorrow`, and `reborrowSharedLoan`. -/
inductive IsEndAbsOrLoanSeq : State → State → Prop where
  | refl (Ω : State) : IsEndAbsOrLoanSeq Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State} :
      IsEndAbsOrLoanSeq Ω₀ Ω₁ → IsEndAbsOrLoanSeq Ω₁ Ω₂ → IsEndAbsOrLoanSeq Ω₀ Ω₂
  | endAbs {a : AbsId} {Ω Ω' : State} : IsEndAbsWithLoans a Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | shrResBor {Ω Ω' : State} : IsZeroOrOneEndSharedReservedBorrow Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | mutBor {Ω Ω' : State} : IsZeroOrOneEndMutBorrow Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'
  | shrLoanNotAbs {Ω Ω' : State} : IsZeroOrOneEndSharedLoanNotAbs Ω Ω' → IsEndAbsOrLoanSeq Ω Ω'

theorem IsEndAbsOrLoanSeq.toReorg {Ω Ω' : State}
    (h : IsEndAbsOrLoanSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl Ω => exact .none Ω
  | trans _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | endAbs h => exact h.toReorg
  | shrResBor h => exact h.toReorg
  | mutBor h => exact h.toReorg
  | shrLoanNotAbs h => exact h.toReorg

/-- Closure of `IsZeroOrOneEndSharedLoanNotAbs` (zero or more non-abstraction `endSharedLoan` steps,
    with no `endAbstraction` steps). -/
inductive IsEndLoanNotAbsSeq : State → State → Prop where
  | refl (Ω : State) : IsEndLoanNotAbsSeq Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} :
      IsZeroOrOneEndSharedLoanNotAbs Ω₀ Ω₁ → IsEndLoanNotAbsSeq Ω₁ Ω₂ → IsEndLoanNotAbsSeq Ω₀ Ω₂

theorem IsEndLoanNotAbsSeq.toReorg {Ω Ω' : State}
    (h : IsEndLoanNotAbsSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl Ω => exact .none Ω
  | step h₁ _ ih => exact .seq h₁.toReorg ih

theorem IsEndLoanNotAbsSeq.toEndAbsOrLoanSeq {Ω Ω' : State}
    (h : IsEndLoanNotAbsSeq Ω Ω') : IsEndAbsOrLoanSeq Ω Ω' := by
  induction h with
  | refl Ω => exact .refl Ω
  | step h₁ _ ih => exact .trans (.shrLoanNotAbs h₁) ih

theorem List.Perm.flatMap_perm {α β : Type _} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right (l.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def setShrCancelBor (Ω : State) (s : Unnamed × Loan × Ty) : State :=
  Ω.set (.unnamed s.1) (.borrowShr s.2.1 s.2.2)

theorem foldl_setShrCancelBor_abs (ss : List (Unnamed × Loan × Ty)) (Ω : State) :
    (ss.foldl setShrCancelBor Ω).abs = Ω.abs := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldl_setShrCancelBor_apply_not_mem (ss : List (Unnamed × Loan × Ty))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ss.map (·.1)) :
    (ss.foldl setShrCancelBor Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed s.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]
    exact State.set_ne Ω _ hne

theorem foldl_setShrCancelBor_set_not_mem (ss : List (Unnamed × Loan × Ty))
    (Ω : State) {u : Unnamed} (w : Val) (hnot : u ∉ ss.map (·.1)) :
    (ss.foldl setShrCancelBor Ω).set (.unnamed u) w =
      ss.foldl setShrCancelBor (Ω.set (.unnamed u) w) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed s.1 ≠ .unnamed u := fun e => hnot.1 (Ident.unnamed.inj e).symm
    simp only [List.foldl_cons, setShrCancelBor]
    rw [ih _ hnot.2, State.set_comm_of_ne Ω hne]

theorem ReleaseAbsVals.append_shrCancels {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) (Ω_fin : State) (scs : List (Loan × Ty)) :
    ∃ ss : List (Unnamed × Loan × Ty),
      ReleaseAbsVals Ω₀ (vs ++ scs.map (fun p => .borrowShr p.1 p.2)) (ss.foldl setShrCancelBor Ω₁) ∧
      ss.map (·.2) = scs ∧
      (ss.map (·.1)).Nodup ∧
      (∀ s ∈ ss, Ω₁ (.unnamed s.1) = Option.none ∧ Ω_fin (.unnamed s.1) = Option.none) := by
  induction scs generalizing vs Ω₁ with
  | nil =>
    exact ⟨[], by simpa using hrel, rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | cons p scs ih =>
    rcases p with ⟨ℓ, τ⟩
    obtain ⟨u, hfresh₁, hfresh_fin⟩ := State.exists_common_fresh_unnamed Ω₁ Ω_fin
    have hstep : ReleaseAbsVals Ω₀ (vs ++ [.borrowShr ℓ τ]) (setShrCancelBor Ω₁ (u, ℓ, τ)) :=
      hrel.snoc_sharedBorrow hfresh₁
    obtain ⟨ss, hrel', hmap, hnodup, hfresh_ss⟩ := ih hstep
    have hu_not_mem : u ∉ ss.map (·.1) := by
      intro hmem
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
      have hnone := (hfresh_ss s hs).1
      simp [setShrCancelBor] at hnone
    refine ⟨(u, ℓ, τ) :: ss, ?_, ?_, List.nodup_cons.mpr ⟨hu_not_mem, hnodup⟩, ?_⟩
    · simpa [List.append_assoc] using hrel'
    · simp [hmap]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hfresh₁, hfresh_fin⟩
      · obtain ⟨hf₁, hff⟩ := hfresh_ss s hs'
        have hne : Ident.unnamed s.1 ≠ .unnamed u := fun e =>
          hu_not_mem (Ident.unnamed.inj e ▸ List.mem_map_of_mem hs')
        rw [setShrCancelBor, State.set_ne Ω₁ _ hne] at hf₁
        exact ⟨hf₁, hff⟩

theorem State.FreshLoan.of_set_bot {Ω : State} {id : Ident} {τ : Ty} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : (Ω.set id (.bot τ)).FreshLoan ℓ := by
  rintro (⟨id', z, hg, hc⟩ | hB)
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hz; subst hz
      simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ heq] at hg
      exact hf (Or.inl ⟨id', z, hg, hc⟩)
  · exact hf (Or.inr hB)

theorem seq_endMutCancelBors {Ω_base Ω_rem_cur Ω_fin Ω'_r : State}
    {B₀ : RegionAbs} {rest : List Val} {ts : List (Unnamed × SymId × Loan × Ty)}
    (hnodup : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hrel₀ : ReleaseAbsVals Ω_rem_cur (rest.map Val.stripLoansShr) Ω_fin)
    (hnodup_loans : (rest.flatMap Val.allLoansShr).Nodup)
    (hfresh_loans : ∀ ℓ ∈ rest.flatMap Val.allLoansShr,
      Ω_rem_cur.FreshLoan ℓ ∧
      ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false)
    (hrel_fin : StateRelM 0 Ω_fin Ω'_r)
    (hfresh_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ Ω'_l, IsEndAbsOrLoanSeq (ts.foldl setMutCancelBor Ω_base) Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  induction ts generalizing Ω_base Ω_rem_cur Ω_fin B₀ rest with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hperm
    have hperm_strip := hperm.map Val.stripLoansShr
    have hperm_all := List.Perm.flatMap_perm Val.allLoansShr hperm
    have hrel_B₀ : ReleaseAbsVals (Ω_base.removeAbs B₀.absId) (B₀.vals.map Val.stripLoansShr) Ω_fin := by
      rw [hrem]; exact hrel₀.of_perm hperm_strip
    have hcan : CanEndAbsWithLoans B₀.absId Ω_base Ω_fin :=
      ⟨hB₀, huniq₀, hrel_B₀, hperm_all.nodup_iff.mpr hnodup_loans, fun ℓ hℓ =>
        let ⟨hf, hw⟩ := hfresh_loans ℓ (hperm_all.subset hℓ)
        ⟨hrem ▸ hf, fun w hwm => hw w (hperm_strip.subset hwm)⟩⟩
    exact ⟨Ω_fin, .endAbs hcan.to_isEndAbsWithLoans, hrel_fin⟩
  | cons t ts ih =>
    rcases t with ⟨u, σ, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨idx, hget, hperm_set⟩ := List.Perm.exists_getElem?_set (.sym σ τ) hperm
    let Ω_cur := ((u, σ, ℓ, τ) :: ts).foldl setMutCancelBor Ω_base
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setMutCancelBor_abs]; exact hB₀
    have hloan_cur : Ω_cur.lookup (.abs B₀.absId idx) = some (.loanMut ℓ τ) := by
      simp [State.lookup, hcur_abs, hget]
    have hbor_cur : Ω_cur.lookup (.id (.unnamed u)) = some (.borrowMut ℓ (.sym σ τ)) := by
      change Ω_cur (.unnamed u) = _
      simp only [Ω_cur, List.foldl_cons, foldl_setMutCancelBor_apply_not_mem ts _ hu_not,
        setMutCancelBor, State.set_self]
    let Ω₁_step := ts.foldl setMutCancelBor (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ)))
    have hupd₁ : Ω_cur.update (.id (.unnamed u)) (.bot (.refMut 0 (Val.sym σ τ).ty)) = some Ω₁_step := by
      simp only [State.update, Val.ty, Ω_cur, List.foldl_cons,
        foldl_setMutCancelBor_set_not_mem ts _ (.bot (.refMut 0 τ)) hu_not,
        setMutCancelBor, State.set_set_self, Ω₁_step]
    let vals' := B₀.vals.set idx (.sym σ τ)
    let Ω_base' := (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals'
    have hupd₂ : Ω₁_step.update (.abs B₀.absId idx) (.sym σ τ) =
        some (ts.foldl setMutCancelBor Ω_base') := by
      have h₁_abs : Ω₁_step.findAbs? B₀.absId = some B₀ := by
        simp only [State.findAbs?, Ω₁_step, foldl_setMutCancelBor_abs]; exact hB₀
      have hlt : idx < B₀.vals.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [State.update, h₁_abs, hlt, ↓reduceIte, Option.some.injEq, Ω₁_step]
      exact foldl_setMutCancelBor_updateAbsVals ts (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals'
    have huniq_cur : (Hole.abs B₀.absId idx).UniqueAbsIn Ω_cur := by
      simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt, Ω_cur, foldl_setMutCancelBor_abs]
      exact huniq₀
    have hstep_mut : IsZeroOrOneEndMutBorrow Ω_cur (ts.foldl setMutCancelBor Ω_base') :=
      Or.inr ⟨Ω₁_step, .abs B₀.absId idx, .id (.unnamed u), ℓ, τ, .sym σ τ,
        hloan_cur, hbor_cur, rfl, rfl, rfl, hupd₁, hupd₂, rfl,
        fun _ => by simp [Val.hasPlainTy], huniq_cur,
        eqUpToRegions_stateValTy_iff.mpr (.refl _)⟩
    let B₀' : RegionAbs := { B₀ with vals := vals' }
    have hB₀' : Ω_base'.findAbs? B₀'.absId = some B₀' :=
      State.findAbs?_updateAbsVals_self hB₀ vals'
    have huniq₀' : Ω_base'.UniqueAbsAt B₀'.absId :=
      (State.uniqueAbsAt_updateAbsVals (Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))) B₀.absId vals' B₀.absId).mpr huniq₀
    have hrem' : Ω_base'.removeAbs B₀'.absId = Ω_rem_cur.set (.unnamed u) (.bot (.refMut 0 τ)) := by
      change ((Ω_base.set (.unnamed u) (.bot (.refMut 0 τ))).updateAbsVals B₀.absId vals').removeAbs B₀.absId = _
      rw [State.removeAbs_updateAbsVals_self, State.removeAbs_set, hrem]
    have hperm' : B₀'.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ (rest ++ [Val.sym σ τ])) := by
      have hmid : (Val.sym σ τ :: (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest)).Perm
          ((ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest) ++ [Val.sym σ τ]) :=
        (List.perm_append_singleton _ _).symm
      simpa only [List.append_assoc] using hperm_set.trans hmid
    have hfu : Ω_fin (.unnamed u) = Option.none := hfresh_fin (u, σ, ℓ, τ) (.head ts)
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) (.bot (.refMut 0 τ)))
        ((rest ++ [Val.sym σ τ]).map Val.stripLoansShr) (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) := by
      simpa [Val.stripLoansShr] using
        (hrel₀.set_comm_of_target_none hfu (fun _ => rfl)).snoc_plain rfl
    have hnodup_loans' : ((rest ++ [Val.sym σ τ]).flatMap Val.allLoansShr).Nodup := by
      simpa [Val.allLoansShr] using hnodup_loans
    have hfresh_loans' : ∀ ℓ' ∈ (rest ++ [Val.sym σ τ]).flatMap Val.allLoansShr,
        (Ω_rem_cur.set (.unnamed u) (.bot (.refMut 0 τ))).FreshLoan ℓ' ∧
        ∀ w ∈ (rest ++ [Val.sym σ τ]).map Val.stripLoansShr, w.containsLoan ℓ' = Bool.false := by
      intro ℓ' hℓ'
      have hℓ'_rest : ℓ' ∈ rest.flatMap Val.allLoansShr := by simpa [Val.allLoansShr] using hℓ'
      obtain ⟨hf, hw⟩ := hfresh_loans ℓ' hℓ'_rest
      refine ⟨hf.of_set_bot, fun w hwm => ?_⟩
      have hwm_or : w ∈ rest.map Val.stripLoansShr ∨ w = Val.sym σ τ := by
        simpa [Val.stripLoansShr] using hwm
      rcases hwm_or with hwm' | rfl
      · exact hw w hwm'
      · rfl
    have hrel_fin' : StateRelM 0 (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) Ω'_r :=
      (StateRelM.of_set_bot hfu).trans₀ hrel_fin
    have hfresh_fin' : ∀ t' ∈ ts, (Ω_fin.set (.unnamed u) (.bot (.refMut 0 τ))) (.unnamed t'.1) = Option.none := by
      intro t' ht'
      have hne : Ident.unnamed t'.1 ≠ .unnamed u := fun e =>
        hu_not (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) ht')
      rw [State.set_ne Ω_fin _ hne]
      exact hfresh_fin t' (.tail _ ht')
    obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
      ih hnodup' hB₀' huniq₀' hrem' hperm' hrel₀' hnodup_loans' hfresh_loans' hrel_fin' hfresh_fin'
    exact ⟨Ω'_l, .trans (.mutBor hstep_mut) hseq_rest, hrel_final⟩

theorem not_mem_of_foldl_setMutCancelBor_none
    {ts : List (Unnamed × SymId × Loan × Ty)} {Ω : State} {u : Unnamed}
    (hnone : (ts.foldl setMutCancelBor Ω) (.unnamed u) = Option.none) :
    u ∉ ts.map (·.1) := by
  induction ts generalizing Ω with
  | nil => intro h; nomatch h
  | cons t ts ih =>
    simp only [List.foldl_cons] at hnone
    have hnot_tl : u ∉ ts.map (·.1) := ih hnone
    rw [foldl_setMutCancelBor_apply_not_mem ts _ hnot_tl] at hnone
    intro hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead; simp [setMutCancelBor] at hnone
    · exact hnot_tl htail

theorem seq_endShrCancelBors {Ω_base Ω_rem_cur Ω_fin Ω'_r : State}
    {B₀ : RegionAbs} {rest : List Val}
    {ts : List (Unnamed × SymId × Loan × Ty)} {ss : List (Unnamed × Loan × Ty)}
    (hnodup_ss : (ss.map (·.1)).Nodup)
    (hshr : ∀ s ∈ ss, ∃ v, .loanShr s.2.1 v ∈ B₀.vals)
    (hfresh_ss : ∀ s ∈ ss,
      (ts.foldl setMutCancelBor Ω_base) (.unnamed s.1) = Option.none ∧
      Ω_fin (.unnamed s.1) = Option.none)
    (hnodup_ts : (ts.map (·.1)).Nodup)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀)
    (huniq₀ : Ω_base.UniqueAbsAt B₀.absId)
    (hrem : Ω_base.removeAbs B₀.absId = Ω_rem_cur)
    (hperm : B₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ rest))
    (hrel₀ : ReleaseAbsVals Ω_rem_cur (rest.map Val.stripLoansShr) Ω_fin)
    (hnodup_loans : (rest.flatMap Val.allLoansShr).Nodup)
    (hfresh_loans : ∀ ℓ ∈ rest.flatMap Val.allLoansShr,
      Ω_rem_cur.FreshLoan ℓ ∧
      ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false)
    (hrel_fin : StateRelM 0 Ω_fin Ω'_r)
    (hfresh_ts_fin : ∀ t ∈ ts, Ω_fin (.unnamed t.1) = Option.none) :
    ∃ Ω'_l,
      IsEndAbsOrLoanSeq (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base)) Ω'_l ∧
      StateRelM 0 Ω'_l Ω'_r := by
  induction ss generalizing Ω_base Ω_rem_cur Ω_fin with
  | nil =>
    exact seq_endMutCancelBors hnodup_ts hB₀ huniq₀ hrem hperm hrel₀
      hnodup_loans hfresh_loans hrel_fin hfresh_ts_fin
  | cons s ss ih =>
    rcases s with ⟨u, ℓ, τ⟩
    obtain ⟨hu_not_ss, hnodup_ss'⟩ := List.nodup_cons.mp hnodup_ss
    obtain ⟨hf_ts, hfu⟩ := hfresh_ss (u, ℓ, τ) (.head ss)
    have hu_not_ts : u ∉ ts.map (·.1) := not_mem_of_foldl_setMutCancelBor_none hf_ts
    obtain ⟨v_s, hv_s⟩ := hshr (u, ℓ, τ) (.head ss)
    obtain ⟨pre_s, suf_s, hvals_s⟩ := List.append_of_mem hv_s
    let idx_s := pre_s.length
    have hget_s : B₀.vals[idx_s]? = some (.loanShr ℓ v_s) := by simp [hvals_s, idx_s]
    let Ω_cur := ((u, ℓ, τ) :: ss).foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base)
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setShrCancelBor_abs, foldl_setMutCancelBor_abs]
      exact hB₀
    have hloan_cur : Ω_cur.lookup (.abs B₀.absId idx_s) = some (.loanShr ℓ v_s) := by
      simp [State.lookup, hcur_abs, hget_s]
    have hbor_cur : Ω_cur.lookup (.id (.unnamed u)) = some (.borrowShr ℓ τ) := by
      change Ω_cur (.unnamed u) = _
      simp only [Ω_cur, List.foldl_cons, foldl_setShrCancelBor_apply_not_mem ss _ hu_not_ss,
        setShrCancelBor, State.set_self]
    let Ω_base' := Ω_base.set (.unnamed u) (.bot (.ref 0 τ))
    have hupd_cur : Ω_cur.update (.id (.unnamed u)) (.bot (Val.borrowShr ℓ τ).ty) =
        some (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base')) := by
      simp only [State.update, Val.ty, Ω_cur, List.foldl_cons,
        foldl_setShrCancelBor_set_not_mem ss _ (.bot (.ref 0 τ)) hu_not_ss, setShrCancelBor, State.set_set_self,
        foldl_setMutCancelBor_set_not_mem ts _ (.bot (.ref 0 τ)) hu_not_ts, Ω_base']
    have hstep_shr : IsZeroOrOneEndSharedReservedBorrow Ω_cur
        (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base')) :=
      Or.inr ⟨.id (.unnamed u), .abs B₀.absId idx_s, ℓ, .borrowShr ℓ τ, v_s,
        hbor_cur, ⟨τ, Or.inl rfl⟩, rfl, rfl, hloan_cur, hupd_cur⟩
    have hrem' : Ω_base'.removeAbs B₀.absId = Ω_rem_cur.set (.unnamed u) (.bot (.ref 0 τ)) := by
      rw [State.removeAbs_set, hrem]
    have hrel₀' : ReleaseAbsVals (Ω_rem_cur.set (.unnamed u) (.bot (.ref 0 τ)))
        (rest.map Val.stripLoansShr) (Ω_fin.set (.unnamed u) (.bot (.ref 0 τ))) :=
      hrel₀.set_comm_of_target_none hfu (fun _ => rfl)
    have hfresh_loans' : ∀ ℓ' ∈ rest.flatMap Val.allLoansShr,
        (Ω_rem_cur.set (.unnamed u) (.bot (.ref 0 τ))).FreshLoan ℓ' ∧
        ∀ w ∈ rest.map Val.stripLoansShr, w.containsLoan ℓ' = Bool.false :=
      fun ℓ' hℓ' => let ⟨hf, hw⟩ := hfresh_loans ℓ' hℓ'; ⟨hf.of_set_bot, hw⟩
    have hrel_fin' : StateRelM 0 (Ω_fin.set (.unnamed u) (.bot (.ref 0 τ))) Ω'_r :=
      (StateRelM.of_set_bot hfu).trans₀ hrel_fin
    have hfresh_ss' : ∀ s' ∈ ss,
        (ts.foldl setMutCancelBor Ω_base') (.unnamed s'.1) = Option.none ∧
        (Ω_fin.set (.unnamed u) (.bot (.ref 0 τ))) (.unnamed s'.1) = Option.none := by
      intro s' hs'
      have hne : Ident.unnamed s'.1 ≠ .unnamed u := fun e =>
        hu_not_ss (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) hs')
      rw [← foldl_setMutCancelBor_set_not_mem ts Ω_base (.bot (.ref 0 τ)) hu_not_ts,
          State.set_ne _ _ hne, State.set_ne Ω_fin _ hne]
      exact hfresh_ss s' (.tail _ hs')
    have hfresh_ts_fin' : ∀ t ∈ ts, (Ω_fin.set (.unnamed u) (.bot (.ref 0 τ))) (.unnamed t.1) = Option.none := by
      intro t ht
      have hne : Ident.unnamed t.1 ≠ .unnamed u := fun e =>
        hu_not_ts (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) ht)
      rw [State.set_ne Ω_fin _ hne]
      exact hfresh_ts_fin t ht
    obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
      ih hnodup_ss' (fun s' hs' => hshr s' (.tail _ hs')) hfresh_ss'
        hB₀ huniq₀ hrem' hrel₀' hfresh_loans' hrel_fin' hfresh_ts_fin'
    exact ⟨Ω'_l, .trans (.shrResBor hstep_shr) hseq_rest, hrel_final⟩

theorem nodup_append_parts {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  induction l₁ with
  | nil => exact ⟨List.nodup_nil, h, fun _ hx => nomatch hx⟩
  | cons a tl ih =>
    obtain ⟨ha_not, htl⟩ := List.nodup_cons.mp h
    obtain ⟨hn₁, hn₂, hdisj⟩ := ih htl
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ha_not (List.mem_append_left l₂ hm), hn₁⟩, hn₂, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact fun hm => ha_not (List.mem_append_right tl hm)
    · exact hdisj x hx'

theorem canEnd_A₁_invariants {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs}
    {v₀ v₁ : List Val} {scs mcs : List (Loan × Ty)}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (hm : A_m.vals = v₀ ++ v₁)
    (hp₀ : A₀.vals.Perm (v₀ ++ mcs.map (fun p => .loanMut p.1 p.2)))
    (hp₁ : A₁.vals.Perm (v₁ ++ scs.map (fun p => .borrowShr p.1 p.2) ++
      mcs.map (fun p => .borrowMut p.1 (.ignored p.2))))
    (hshr : ∀ p ∈ scs, ∃ v, .loanShr p.1 v ∈ v₀)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hrel_m : ReleaseAbsVals ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId)
      (A_m.vals.map Val.stripLoansShr) Ω'_r)
    (hnodup_m : (A_m.vals.flatMap Val.allLoansShr).Nodup)
    (hfresh_m : ∀ ℓ ∈ A_m.vals.flatMap Val.allLoansShr,
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧
      ∀ w ∈ A_m.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    (A₁.vals.flatMap Val.allLoansShr).Nodup ∧
    (∀ ℓ ∈ A₁.vals.flatMap Val.allLoansShr,
      (Ω_l.removeAbs A₁.absId).FreshLoan ℓ ∧
      ∀ w ∈ A₁.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) := by
  have hnil_scs : (scs.map (fun p : Loan × Ty => Val.borrowShr p.1 p.2)).flatMap Val.allLoansShr = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hnil_mcs : (mcs.map (fun p : Loan × Ty => Val.borrowMut p.1 (.ignored p.2))).flatMap Val.allLoansShr = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  have hperm_all₁ : (A₁.vals.flatMap Val.allLoansShr).Perm (v₁.flatMap Val.allLoansShr) := by
    have hp := List.Perm.flatMap_perm Val.allLoansShr hp₁
    simpa only [List.flatMap_append, hnil_scs, hnil_mcs, List.append_nil] using hp
  have hnodup_split : (v₀.flatMap Val.allLoansShr ++ v₁.flatMap Val.allLoansShr).Nodup := by
    simpa only [hm, List.flatMap_append] using hnodup_m
  obtain ⟨_, hnodup_v₁, hdisj_v₀_v₁⟩ := nodup_append_parts hnodup_split
  refine ⟨hperm_all₁.nodup_iff.mpr hnodup_v₁, fun ℓ hℓ_A₁ => ?_⟩
  have hℓ_v₁ : ℓ ∈ v₁.flatMap Val.allLoansShr := hperm_all₁.subset hℓ_A₁
  have hℓ_m : ℓ ∈ A_m.vals.flatMap Val.allLoansShr := by
    rw [hm, List.flatMap_append]; exact List.mem_append_right _ hℓ_v₁
  obtain ⟨hf_rem, hf_strip⟩ := hfresh_m ℓ hℓ_m
  have hne_mcs : ∀ p ∈ mcs, ℓ ≠ p.1 := by
    rintro ⟨ℓ_m, τ_m⟩ hp hEq; subst hEq
    have hmem_A₀ : Val.loanMut ℓ τ_m ∈ A₀.vals :=
      hp₀.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
    have hA₀_mut : A₀.containsLoanMut ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ τ_m, hmem_A₀, by simp [Val.containsLoanMut]⟩
    have hAm_mut : A_m.containsLoanMut ℓ = Bool.false := by
      cases hc : A_m.containsLoanMut ℓ with
      | false => rfl
      | true =>
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        rw [← Val.stripLoansShr_containsLoanMut] at hzc
        rw [hrel_m.containsLoanMut_false_of_mem (List.mem_map_of_mem hz) ℓ] at hzc
        cases hzc
    have hAm_false := (hnoDupMut ℓ hA₀_mut hAm_mut).2
    obtain ⟨z, hz, hzl⟩ := List.mem_flatMap.mp hℓ_m
    have hAm_true : A_m.containsLoan ℓ = Bool.true :=
      List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hzl)⟩
    rw [hAm_false] at hAm_true; cases hAm_true
  have hne_scs : ∀ p ∈ scs, ℓ ≠ p.1 := by
    rintro ⟨ℓ_s, τ_s⟩ hp hEq; subst hEq
    obtain ⟨v_s, hv_s⟩ := hshr (ℓ, τ_s) hp
    have hℓ_v₀ : ℓ ∈ v₀.flatMap Val.allLoansShr :=
      List.mem_flatMap.mpr ⟨.loanShr ℓ v_s, hv_s, .head _⟩
    exact hdisj_v₀_v₁ ℓ hℓ_v₀ hℓ_v₁
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact hf_rem (Or.inl h)
    · obtain ⟨hB_mem, hB_ne₁⟩ := List.mem_filter.mp hB
      by_cases hBeq₀ : B.absId = A₀.absId
      · have hB_eq := uniqueAbsAt_eq_of_findAbs huniq₀ hA₀ B hB_mem hBeq₀
        subst hB_eq
        obtain ⟨u, hu, huc⟩ := List.any_eq_true.mp hc
        rcases List.mem_append.mp (hp₀.subset hu) with hu₀ | hu_m
        · rw [Val.containsLoan_eq_or_stripLoansShr] at huc
          rcases (Bool.or_eq_true _ _).mp huc with hls | hst
          · exact hdisj_v₀_v₁ ℓ (List.mem_flatMap.mpr ⟨u, hu₀, Val.mem_allLoansShr_iff.mpr hls⟩) hℓ_v₁
          · have hst' := hf_strip u.stripLoansShr
              (by rw [hm]; exact List.mem_map_of_mem (List.mem_append_left v₁ hu₀))
            rw [hst'] at hst; cases hst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu_m
          simp only [Val.containsLoan, beq_iff_eq] at huc
          exact hne_mcs p hp huc
      · exact hf_rem (Or.inr ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hBeq₀⟩, hB_ne₁⟩, hc⟩)
  · intro w hw
    have hw_perm := (hp₁.map Val.stripLoansShr).subset hw
    simp only [List.map_append] at hw_perm
    rcases List.mem_append.mp hw_perm with hw_l | hw_m
    · rcases List.mem_append.mp hw_l with hw₁ | hw_s
      · exact hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_right _ hw₁)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw_s
        obtain ⟨p_s, hp_s, rfl⟩ := List.mem_map.mp hx
        simp only [Val.stripLoansShr, Val.containsLoan, beq_eq_false_iff_ne]
        exact hne_scs p_s hp_s
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw_m
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simp only [Val.stripLoansShr, Val.containsLoan, Bool.or_false, beq_eq_false_iff_ne]
      exact hne_mcs p hp

/-- `IsEndAbsWithLoans` commutes across `StateRel.mergeAbs` (with `MergeAbsSameTy`)
    when `a = A_m.absId`. -/
theorem endAbsWithLoans_comm_mergeAbs_same_ty {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs} {a : AbsId}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsSameTy A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : a = A_m.absId)
    (hstep : IsEndAbsWithLoans a (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) Ω'_r) :
    ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, hnodup_m, hfresh_m⟩
  rw [hEq_m, State.findAbs?_pushAbs_self hfreshAbs] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq : (Ω_rem.pushAbs A_m).removeAbs a = Ω_rem := by
    rw [hEq_m]; exact State.removeAbs_pushAbs_self hfreshAbs
  rw [hrem_eq] at hrel_vals hfresh_m
  obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := hmerge.decompose
  obtain ⟨hnodup_A₁, hfresh_A₁⟩ :=
    canEnd_A₁_invariants hA₀ huniq₀ hm hp₀ hp₁ hshr hnoDupMut hrel_vals hnodup_m hfresh_m
  have hrel_swapped : ReleaseAbsVals Ω_rem (v₁.map Val.stripLoansShr ++ v₀.map Val.stripLoansShr) Ω'_r := by
    rw [hm, List.map_append] at hrel_vals
    exact hrel_vals.of_perm List.perm_append_comm
  let bound := max (Ω_l.removeAbs A₁.absId).maxSym Ω_rem.maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_swapped bound
  obtain ⟨Ω_mid_min, hmin₁, hmin₀⟩ := ReleaseAbsValsMin.append_iff.mp hmin
  let Ω_mid_l : State := { Ω_mid_min with abs := (Ω_l.removeAbs A₁.absId).abs }
  have hmin₁_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A₁.absId) (v₁.map Val.stripLoansShr) Ω_mid_l :=
    hmin₁.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  obtain ⟨ts, hrel₁_mcs, hmap_ts, hnodup_ts, hfresh_ts⟩ :=
    hmin₁_l.to_releaseAbsVals.append_mutCancels Ω'_min mcs
  obtain ⟨ss, hrel₁_all, hmap_ss, hnodup_ss, hfresh_ss⟩ :=
    hrel₁_mcs.append_shrCancels Ω'_min scs
  have hp₁_strip : (A₁.vals.map Val.stripLoansShr).Perm
      (v₁.map Val.stripLoansShr ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) ++
        scs.map (fun p => .borrowShr p.1 p.2)) := by
    have hms : (scs.map (fun p : Loan × Ty => Val.borrowShr p.1 p.2)).map Val.stripLoansShr =
        scs.map (fun p => Val.borrowShr p.1 p.2) := by
      rw [List.map_map]; rfl
    have hmm : (mcs.map (fun p : Loan × Ty => Val.borrowMut p.1 (.ignored p.2))).map Val.stripLoansShr =
        mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) := by
      rw [List.map_map]; rfl
    have hp := hp₁.map Val.stripLoansShr
    simp only [List.map_append, hms, hmm, List.append_assoc] at hp ⊢
    exact hp.trans (List.Perm.append_left _ List.perm_append_comm)
  have hcan_A₁ : CanEndAbsWithLoans A₁.absId Ω_l
      (ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_mid_l)) :=
    ⟨hA₁, huniq₁, hrel₁_all.of_perm hp₁_strip, hnodup_A₁, hfresh_A₁⟩
  have hA₀_mid : Ω_mid_l.findAbs? A₀.absId = some A₀ := by
    change (Ω_l.removeAbs A₁.absId).findAbs? A₀.absId = some A₀
    rwa [State.findAbs?_removeAbs_ne Ω_l hne]
  have hrem_mid : Ω_mid_l.removeAbs A₀.absId = Ω_mid_min := by
    refine State.ext (fun _ => rfl) ?_
    change ((Ω_l.removeAbs A₁.absId).removeAbs A₀.absId).abs = Ω_mid_min.abs
    rw [State.removeAbs_comm]; exact hmin₁.abs_eq.symm
  have hp₀' : A₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ v₀) := by
    have hts_loans : ts.map (fun t => Val.loanMut t.2.2.1 t.2.2.2) =
        mcs.map (fun p => Val.loanMut p.1 p.2) := by rw [← hmap_ts, List.map_map]; rfl
    rw [hts_loans]; exact hp₀.trans List.perm_append_comm
  have hshr_ss : ∀ s ∈ ss, ∃ v, .loanShr s.2.1 v ∈ A₀.vals := by
    intro s hs
    have hs_mem : s.2 ∈ scs := hmap_ss ▸ List.mem_map_of_mem (f := (·.2)) hs
    obtain ⟨v, hv⟩ := hshr s.2 hs_mem
    exact ⟨v, hp₀.mem_iff.mpr (List.mem_append_left _ hv)⟩
  have hnodup_v₀ : (v₀.flatMap Val.allLoansShr).Nodup :=
    (nodup_append_parts (by simpa only [hm, List.flatMap_append] using hnodup_m)).1
  have hfresh_v₀ : ∀ ℓ ∈ v₀.flatMap Val.allLoansShr,
      Ω_mid_min.FreshLoan ℓ ∧ ∀ w ∈ v₀.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
    intro ℓ hℓ
    obtain ⟨hf_rem, hf_strip⟩ := hfresh_m ℓ (by rw [hm, List.flatMap_append]; exact List.mem_append_left _ hℓ)
    exact ⟨ReleaseAbsValsMin.freshLoan hmin₁
      (fun w hw => hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_right _ hw)) hf_rem,
      fun w hw => hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_left _ hw)⟩
  obtain ⟨Ω'_l, hseq_rest, hrel_final⟩ :=
    seq_endShrCancelBors hnodup_ss hshr_ss hfresh_ss hnodup_ts hA₀_mid (huniq₀.removeAbs A₁.absId)
      hrem_mid hp₀' hmin₀.to_releaseAbsVals hnodup_v₀ hfresh_v₀ hrel_min (fun t ht => (hfresh_ts t ht).2)
  exact ⟨Ω'_l, .trans (.endAbs hcan_A₁.to_isEndAbsWithLoans) hseq_rest, hrel_final⟩

/-! ## Helpers for `reborrowSharedBorrow_eq` and `reborrowSharedLoan_eq` -/

theorem State.AllUniqueAbs.findAbs?_of_mem {Ω : State} {B : RegionAbs}
    (hu : Ω.AllUniqueAbs) (hB : B ∈ Ω.abs) : Ω.findAbs? B.absId = some B := by
  simp only [State.AllUniqueAbs, State.findAbs?] at hu ⊢
  generalize Ω.abs = As at hu hB
  induction As with
  | nil => nomatch hB
  | cons C As ih =>
    obtain ⟨hnot, hu'⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hB with rfl | hB'
    · simp [List.find?]
    · have hne : (C.absId == B.absId) = Bool.false :=
        beq_eq_false_iff_ne.mpr fun e => hnot (e ▸ List.mem_map_of_mem hB')
      simp [List.find?, hne, ih hu' hB']

theorem State.AllUniqueAbs.of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hu : Ω.AllUniqueAbs) (hupd : Ω.update h w = some Ω') : Ω'.AllUniqueAbs := by
  obtain ⟨v_r, hupd₀⟩ := State.update_eq_update_root hupd
  cases hr : h.root with
  | id i =>
    rw [hr] at hupd₀; simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
    subst hupd₀; exact hu
  | abs absId idx =>
    rw [hr] at hupd₀; simp only [Hole.ofRoot, State.update] at hupd₀
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd₀
    | some A =>
      simp only [hf] at hupd₀; split at hupd₀ <;> try contradiction
      simp only [Option.some.injEq] at hupd₀; subst hupd₀
      have hmap : ((Ω.updateAbsVals absId (A.vals.set idx v_r)).abs.map RegionAbs.absId) =
          Ω.abs.map RegionAbs.absId := by
        simp only [State.updateAbsVals, List.map_map]
        congr 1; funext B; simp only [Function.comp_apply]; split <;> rfl
      simpa only [State.AllUniqueAbs, hmap] using hu

theorem State.exists_lookup_loanShr_of_containsLoanShr {Ω : State} {ℓ : Loan}
    (hu : Ω.AllUniqueAbs) (hc : Ω.containsLoanShr ℓ) :
    ∃ h u, Ω.lookup h = some (.loanShr ℓ u) := by
  rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBv⟩
  · obtain ⟨vh, u, hl⟩ := Val.exists_lookup_loanShr_of_containsLoanShr hv
    have hroot : Ω.lookup (.id id) = some v := hg
    exact ⟨(Hole.id id).append vh, u, by rw [State.lookup_append hroot]; exact hl⟩
  · obtain ⟨v, hv_mem, hv⟩ := List.any_eq_true.mp hBv
    obtain ⟨pre, suf, hvals⟩ := List.append_of_mem hv_mem
    obtain ⟨vh, u, hl⟩ := Val.exists_lookup_loanShr_of_containsLoanShr hv
    have hroot : Ω.lookup (.abs B.absId pre.length) = some v := by
      simp [State.lookup, hu.findAbs?_of_mem hB, hvals]
    exact ⟨(Hole.abs B.absId pre.length).append vh, u, by rw [State.lookup_append hroot]; exact hl⟩

inductive StripLoansVal : Val → Val → List Loan → Prop where
  | refl (v : Val) : StripLoansVal v v []
  | left {v v' : Val} {ls : List Loan} (τ : Ty) :
      StripLoansVal v v' ls → StripLoansVal (.left v τ) (.left v' τ) ls
  | right {v v' : Val} {ls : List Loan} (τ : Ty) :
      StripLoansVal v v' ls → StripLoansVal (.right v τ) (.right v' τ) ls
  | pair {a a' b b' : Val} {ls_a ls_b : List Loan} :
      StripLoansVal a a' ls_a → StripLoansVal b b' ls_b →
      StripLoansVal (.pair a b) (.pair a' b') (ls_a ++ ls_b)
  | loanShr_keep {ℓ : Loan} {v v' : Val} {ls : List Loan} :
      StripLoansVal v v' ls → StripLoansVal (.loanShr ℓ v) (.loanShr ℓ v') ls
  | loanShr_strip {ℓ : Loan} {v v' : Val} {ls : List Loan} :
      StripLoansVal v v' ls → StripLoansVal (.loanShr ℓ v) v' (ℓ :: ls)

theorem StripLoansVal.eq_of_nil {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (hnil : ls = []) : v' = v := by
  induction hs with
  | refl _ => rfl
  | left _ _ ih => rw [ih hnil]
  | right _ _ ih => rw [ih hnil]
  | pair _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp hnil
    rw [iha ha, ihb hb]
  | loanShr_keep _ ih => rw [ih hnil]
  | loanShr_strip _ _ => cases hnil

theorem StripLoansVal.invariants {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (ℓ : Loan) :
    v'.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    v'.containsLoanMut ℓ = v.containsLoanMut ℓ ∧
    v'.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction hs with
  | refl _ => exact ⟨rfl, rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_strip _ ih =>
    simpa [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut] using ih
  | pair _ _ iha ihb =>
    simp [Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut,
      iha.1, iha.2.1, iha.2.2, ihb.1, ihb.2.1, ihb.2.2]

theorem StripLoansVal.peel_one {w w' : Val} {ls : List Loan}
    (hs : StripLoansVal w w' ls) (hne : ls ≠ []) :
    ∃ vh ℓ u w₁ ls₁,
      w.lookup vh = some (.loanShr ℓ u) ∧
      w.update vh u = some w₁ ∧
      StripLoansVal w₁ w' ls₁ ∧
      ls.Perm (ℓ :: ls₁) := by
  induction hs with
  | refl _ => exact False.elim (hne rfl)
  | loanShr_strip hrest _ =>
    exact ⟨.here, _, _, _, _, rfl, rfl, hrest, List.Perm.refl _⟩
  | loanShr_keep _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .loanShr vh, ℓ, u, .loanShr _ v₁, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .loanShr_keep hs₁, hp₁⟩
  | left τ _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .left vh, ℓ, u, .left v₁ τ, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .left τ hs₁, hp₁⟩
  | right τ _ ih =>
    obtain ⟨vh, ℓ, u, v₁, ls₁, hl, hu, hs₁, hp₁⟩ := ih hne
    exact ⟨Hole.ValHole.prepend .right vh, ℓ, u, .right v₁ τ, ls₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
      by rw [Val.update_prepend]; simp [hu], .right τ hs₁, hp₁⟩
  | @pair a a' b b' ls_a ls_b h_a h_b iha ihb =>
    by_cases ha : ls_a = []
    · have ha_eq := h_a.eq_of_nil ha; subst ha_eq; subst ha
      simp only [List.nil_append] at hne ⊢
      obtain ⟨vh, ℓ, u, b₁, ls₁, hl, hu, hs₁, hp₁⟩ := ihb hne
      exact ⟨Hole.ValHole.prepend .snd vh, ℓ, u, .pair a' b₁, ls₁,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu], .pair (.refl a') hs₁, hp₁⟩
    · obtain ⟨vh, ℓ, u, a₁, ls_a₁, hl, hu, hs₁, hp₁⟩ := iha ha
      exact ⟨Hole.ValHole.prepend .fst vh, ℓ, u, .pair a₁ b, ls_a₁ ++ ls_b,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl,
        by rw [Val.update_prepend]; simp [hu], .pair hs₁ h_b, hp₁.append_right ls_b⟩

theorem Val.update_loanShr_preserves_parts {w u w' : Val} {vh : ValHole} {ℓ ℓ' : Loan}
    (hlook : w.lookup vh = some (.loanShr ℓ u))
    (hupd : w.update vh u = some w') :
    w'.containsLoanMut ℓ' = w.containsLoanMut ℓ' ∧
    w'.containsBorrowMut ℓ' = w.containsBorrowMut ℓ' ∧
    w'.containsBorrowShrRes ℓ' = w.containsBorrowShrRes ℓ' := by
  obtain ⟨hs, _⟩ := Val.update_loanShr_invariants hlook hupd
  refine ⟨?_, ?_, ?_⟩
  · rw [← Val.stripLoansShr_containsLoanMut w', hs, Val.stripLoansShr_containsLoanMut]
  · rw [← Val.stripLoansShr_containsBorrowMut w', hs, Val.stripLoansShr_containsBorrowMut]
  · rw [← Val.stripLoansShr_containsBorrowShrRes w', hs, Val.stripLoansShr_containsBorrowShrRes]

theorem freshLoan_after_strip_one {Ω Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ : Loan} {v v₁ : Val}
    (hlook : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd₁ : Ω.update h_loan (.loanShr ℓ₀ v₁) = some Ω₁)
    (hne₀ : ℓ ≠ ℓ₀)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hℓ_in_v : ℓ ∈ v.allLoansShr)
    (hℓ_not_v₁ : ℓ ∉ v₁.allLoansShr)
    (hnoMut_v₁ : v₁.containsLoanMut ℓ = Bool.false ∧ v₁.containsBorrowMut ℓ = Bool.false)
    (hbor_eq : v₁.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ)
    (huniqInner : ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    Ω₁.FreshLoan ℓ := by
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  obtain ⟨hc_ls, hc_lm, hc_bm⟩ := huniqInner Ω_c hupd_c ℓ hℓ_in_v
  have hupd_c_1 : Ω_c.update h_loan (.loanShr ℓ₀ v₁) = some Ω₁ :=
    (State.update_idem hupd_c _).trans hupd₁
  have hv₁_ls : v₁.containsLoanShr ℓ = Bool.false := by
    cases hc : v₁.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hℓ_not_v₁ (Val.mem_allLoansShr_iff.mpr hc))
  have hw_ls : (Val.loanShr ℓ₀ v₁).containsLoanShr ℓ = Bool.false := by
    simp [Val.containsLoanShr, beq_eq_false_iff_ne.mpr hne₀, hv₁_ls]
  have hv_bor : v.containsBorrowShrRes ℓ = Bool.false := by
    simpa [Val.containsBorrowShrRes] using Val.containsBorrowShrRes_false_of_lookup_not hlook hnoBor
  exact State.freshLoan_of_not_parts
    (State.not_containsLoanMut_of_update_any hupd_c_1 hc_lm (by simpa [Val.containsLoanMut] using hnoMut_v₁.1))
    (State.not_containsBorrowMut_of_update_any hupd_c_1 hc_bm (by simpa [Val.containsBorrowMut] using hnoMut_v₁.2))
    (State.not_containsLoanShr_of_update_any hupd_c_1 hc_ls hw_ls)
    (State.not_containsBorrowShrRes_of_update_any hupd₁ hnoBor (by simp [Val.containsBorrowShrRes, hbor_eq, hv_bor]))

theorem StripLoansVal.execute_at_loanShr_aux (n : Nat) :
    ∀ {Ω Ω_target : State} {h_loan : Hole} {ℓ₀ : Loan} {v v' : Val} {ls : List Loan},
      ls.length = n →
      StripLoansVal v v' ls →
      Ω.lookup h_loan = some (.loanShr ℓ₀ v) →
      Ω.update h_loan (.loanShr ℓ₀ v') = some Ω_target →
      h_loan.UniqueAbsIn Ω →
      v.allLoansShr.Nodup →
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsBorrowMut ℓ = Bool.false) →
      (∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr,
          ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') →
      (∀ ℓ' ∈ ls, ℓ' ≠ ℓ₀ ∧ ¬ Ω.containsBorrowShrRes ℓ') →
      (h_loan.insideAbs = Bool.false → IsEndLoanNotAbsSeq Ω Ω_target) ∧
      (h_loan.insideAbs = Bool.true → StateRelM 0 Ω Ω_target) := by
  induction n with
  | zero =>
    intro Ω Ω_target h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq _ _ _ _
    have hv_eq := hstrip.eq_of_nil (List.eq_nil_of_length_eq_zero hlen)
    subst hv_eq
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd_t
    injection hupd_t with hEq; subst hEq
    exact ⟨fun _ => .refl Ω, fun _ => .refl Ω⟩
  | succ n ih =>
    intro Ω Ω_target h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq hnodup hnoMut huniqIn hbor
    obtain ⟨vh, ℓ, u, v₁, ls₁, hlook_vh, hupd_vh, hs₁, hp_ls⟩ :=
      hstrip.peel_one (fun e => by simp [e] at hlen)
    obtain ⟨_, hp_all⟩ := Val.update_loanShr_invariants hlook_vh hupd_vh
    obtain ⟨hne₀, hnoBor_ℓ⟩ := hbor ℓ (hp_ls.mem_iff.mpr (.head _))
    obtain ⟨hℓ_not_v₁, hnodup₁⟩ := List.nodup_cons.mp (hp_all.nodup_iff.mp hnodup)
    let h_s := (h_loan.step .loanShr).append vh
    have hlook_step : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
    have hlook_s : Ω.lookup h_s = some (.loanShr ℓ u) := by
      rw [State.lookup_append hlook_step]; exact hlook_vh
    obtain ⟨Ω₁, hupd₁_loan, hlook₁_loan⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v₁)
    have hupd_s : Ω.update h_s u = some Ω₁ := by
      have hstep_upd : Ω.update (h_loan.step .loanShr) v₁ = Ω.update h_loan (.loanShr ℓ₀ v₁) := by
        simp [State.update, hlook]
      rw [State.update_append hlook_step vh hupd_vh, hstep_upd, hupd₁_loan]
    have hlen₁ : ls₁.length = n := by
      have hl := hp_ls.length_eq; simp only [List.length_cons, hlen] at hl; omega
    have hnoMut₁ : ∀ ℓ', v₁.containsLoanMut ℓ' = Bool.false ∧ v₁.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ'
      obtain ⟨hlm, hbm, _⟩ := Val.update_loanShr_preserves_parts hlook_vh hupd_vh (ℓ' := ℓ')
      exact ⟨hlm.trans (hnoMut ℓ').1, hbm.trans (hnoMut ℓ').2⟩
    have hbor₁ : ∀ ℓ' ∈ ls₁, ℓ' ≠ ℓ₀ ∧ ¬ Ω₁.containsBorrowShrRes ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨hne', hnb'⟩ := hbor ℓ' (hp_ls.mem_iff.mpr (.tail _ hℓ'))
      obtain ⟨_, _, hbs⟩ := Val.update_loanShr_preserves_parts hlook_vh hupd_vh (ℓ' := ℓ')
      have hv_b : v.containsBorrowShrRes ℓ' = Bool.false := by
        simpa [Val.containsBorrowShrRes] using Val.containsBorrowShrRes_false_of_lookup_not hlook hnb'
      exact ⟨hne', State.not_containsBorrowShrRes_of_update_any hupd₁_loan hnb'
        (by simp [Val.containsBorrowShrRes, hbs, hv_b])⟩
    have hrest := ih hlen₁ hs₁ hlook₁_loan ((State.update_idem hupd₁_loan _).trans hupd_t)
      (huniq.of_update hupd₁_loan) hnodup₁ hnoMut₁
      (fun Ω_c hc ℓ' hℓ' => huniqIn Ω_c ((State.update_idem hupd₁_loan _).symm.trans hc) ℓ'
        (hp_all.mem_iff.mpr (.tail _ hℓ')))
      hbor₁
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · have hin_s : h_s.insideAbs = Bool.false := by simp [h_s, Hole.insideAbs_append, Hole.insideAbs, hf]
      exact .step (Or.inr ⟨h_s, ℓ, u, hin_s, hlook_s, hnoBor_ℓ, hupd_s⟩) (hrest.1 hf)
    · have hin_s : h_s.insideAbs = Bool.true := by simp [h_s, Hole.insideAbs_append, Hole.insideAbs, ht]
      have hfresh₁ := freshLoan_after_strip_one hlook hupd₁_loan hne₀ hnoBor_ℓ
        (hp_all.mem_iff.mpr (.head _)) hℓ_not_v₁ (hnoMut₁ ℓ)
        (Val.update_loanShr_preserves_parts hlook_vh hupd_vh).2.2 huniqIn
      have huniq_s : h_s.UniqueAbsIn Ω := by
        simpa [h_s, Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root] using huniq
      exact (StateRelM.absEndSharedLoan hin_s hlook_s hnoBor_ℓ hupd_s hfresh₁ huniq_s).trans₀ (hrest.2 ht)

theorem StripLoansVal.execute_at_loanShr {Ω Ω_target : State} {h_loan : Hole}
    {ℓ₀ : Loan} {v v' : Val} {ls : List Loan}
    (hstrip : StripLoansVal v v' ls)
    (hlook : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd_t : Ω.update h_loan (.loanShr ℓ₀ v') = some Ω_target)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hnodup : v.allLoansShr.Nodup)
    (hnoMut : ∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsBorrowMut ℓ = Bool.false)
    (huniqIn : ∀ Ω_c, Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (hbor : ∀ ℓ' ∈ ls, ℓ' ≠ ℓ₀ ∧ ¬ Ω.containsBorrowShrRes ℓ') :
    ∃ Ω_mid, IsEndLoanNotAbsSeq Ω Ω_mid ∧ StateRelM 0 Ω_mid Ω_target := by
  have h := StripLoansVal.execute_at_loanShr_aux ls.length rfl hstrip hlook hupd_t
    huniq hnodup hnoMut huniqIn hbor
  cases hin : h_loan.insideAbs with
  | false => exact ⟨Ω_target, h.1 hin, .refl Ω_target⟩
  | true => exact ⟨Ω, .refl Ω, h.2 hin⟩

theorem Val.stripLoansShr_eq_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) : v.stripLoansShr = v := by
  induction v <;> simp_all [Val.isPlainVal, Val.stripLoansShr]

inductive SplitRenameVal (ls_ended : List Loan) : List (Loan × Loan) → Val → Val → Prop where
  | refl (v : Val) : SplitRenameVal ls_ended [] v v
  | left {splits : List (Loan × Loan)} {v v' : Val} (τ : Ty) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.left v τ) (.left v' τ)
  | right {splits : List (Loan × Loan)} {v v' : Val} (τ : Ty) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.right v τ) (.right v' τ)
  | pair {splits_a splits_b : List (Loan × Loan)} {a a' b b' : Val} :
      SplitRenameVal ls_ended splits_a a a' →
      SplitRenameVal ls_ended splits_b b b' →
      SplitRenameVal ls_ended (splits_a ++ splits_b) (.pair a b) (.pair a' b')
  | loanShr_keep {splits : List (Loan × Loan)} {ℓ : Loan} {v v' : Val} :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended splits (.loanShr ℓ v) (.loanShr ℓ v')
  | loanShr_noop {splits : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {v v' : Val}
      (hmem : ℓ_r ∈ ls_ended) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits) (.loanShr ℓ_a v) (.loanShr ℓ_a v')
  | loanShr_rename {splits : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {v v' : Val}
      (hmem : ℓ_a ∈ ls_ended) :
      SplitRenameVal ls_ended splits v v' →
      SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits) (.loanShr ℓ_a v) (.loanShr ℓ_r v')

theorem SplitRenameVal.mono {ls₁ ls₂ : List Loan} {splits : List (Loan × Loan)} {w w' : Val}
    (hsub : ∀ ℓ ∈ ls₁, ℓ ∈ ls₂) (hs : SplitRenameVal ls₁ splits w w') :
    SplitRenameVal ls₂ splits w w' := by
  induction hs with
  | refl v => exact .refl v
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ iha ihb => exact .pair iha ihb
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_noop hm _ ih => exact .loanShr_noop (hsub _ hm) ih
  | loanShr_rename hm _ ih => exact .loanShr_rename (hsub _ hm) ih

theorem SplitRenameVal.eq_of_nil {ls : List Loan} {splits : List (Loan × Loan)} {w w' : Val}
    (hs : SplitRenameVal ls splits w w') (hnil : splits = []) : w' = w := by
  induction hs with
  | refl _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih => rw [ih hnil]
  | pair _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp hnil
    rw [iha ha, ihb hb]
  | loanShr_noop _ _ _ | loanShr_rename _ _ _ => simp at hnil

theorem SplitRenameVal.containsSym_eq {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') (σ : SymId) :
    w'.containsSym σ = w.containsSym σ := by
  induction hs <;> simp_all [Val.containsSym]

theorem SplitRenameVal.fst_sublist_allLoansShr {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') :
    (splits.map Prod.fst).Sublist w.allLoansShr := by
  induction hs with
  | refl _ => simp
  | left _ _ ih | right _ _ ih => simpa [Val.allLoansShr] using ih
  | pair _ _ iha ihb => simpa [List.map_append, Val.allLoansShr] using iha.append ihb
  | loanShr_keep _ ih => simpa [Val.allLoansShr] using List.Sublist.cons _ ih
  | loanShr_noop _ _ ih | loanShr_rename _ _ ih =>
    simp only [List.map_cons, Val.allLoansShr]
    exact List.Sublist.cons_cons _ ih

theorem SplitRenameVal.allLoansShr_mem_or {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') {ℓ : Loan} (hℓ : ℓ ∈ w.allLoansShr) :
    ℓ ∈ ls ∨ ℓ ∈ w'.allLoansShr := by
  induction hs with
  | refl _ => exact Or.inr hℓ
  | left _ _ ih | right _ _ ih => exact ih hℓ
  | pair _ _ iha ihb =>
    rcases List.mem_append.mp hℓ with ha | hb
    · exact (iha ha).imp id (List.mem_append_left _)
    · exact (ihb hb).imp id (List.mem_append_right _)
  | loanShr_keep _ ih | loanShr_noop _ _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inr (.head _)
    · exact (ih hℓ').imp id (.tail _)
  | loanShr_rename hm _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inl hm
    · exact (ih hℓ').imp id (.tail _)

theorem SplitRenameVal.substLoan_of_not_mem {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} {ℓ_new ℓ_old : Loan}
    (hs : SplitRenameVal ls splits w w')
    (hnot_fst : ℓ_old ∉ w.allLoansShr)
    (hnot_snd : ℓ_old ∉ splits.map Prod.snd) :
    SplitRenameVal ls splits (w.substLoan ℓ_new ℓ_old) (w'.substLoan ℓ_new ℓ_old) := by
  induction hs with
  | refl v => exact .refl (v.substLoan ℓ_new ℓ_old)
  | left τ _ ih =>
    exact .left τ (ih (by simpa [Val.allLoansShr] using hnot_fst) hnot_snd)
  | right τ _ ih =>
    exact .right τ (ih (by simpa [Val.allLoansShr] using hnot_fst) hnot_snd)
  | pair _ _ iha ihb =>
    simp only [Val.allLoansShr, List.mem_append, not_or] at hnot_fst
    simp only [List.map_append, List.mem_append, not_or] at hnot_snd
    exact .pair (iha hnot_fst.1 hnot_snd.1) (ihb hnot_fst.2 hnot_snd.2)
  | @loanShr_keep _ ℓ _ _ _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    simpa [Val.substLoan, hne] using .loanShr_keep (ih hnot_fst.2 hnot_snd)
  | @loanShr_noop _ ℓ_a ℓ_r _ _ hm _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_snd
    have hne : (ℓ_a == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    simpa [Val.substLoan, hne] using .loanShr_noop hm (ih hnot_fst.2 hnot_snd.2)
  | @loanShr_rename _ ℓ_a ℓ_r _ _ hm _ ih =>
    simp only [Val.allLoansShr, List.mem_cons, not_or] at hnot_fst
    simp only [List.map_cons, List.mem_cons, not_or] at hnot_snd
    have hne_a : (ℓ_a == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_fst.1)
    have hne_r : (ℓ_r == ℓ_old) = Bool.false := beq_false_of_ne (Ne.symm hnot_snd.1)
    simpa [Val.substLoan, hne_a, hne_r] using .loanShr_rename hm (ih hnot_fst.2 hnot_snd.2)

theorem SplitRenameVal.peel_cons {ls_ended : List Loan} {ℓ_a ℓ_r : Loan}
    {splits' : List (Loan × Loan)} {w w' : Val}
    (hs : SplitRenameVal ls_ended ((ℓ_a, ℓ_r) :: splits') w w')
    (hnodup : w.allLoansShr.Nodup)
    (hne : ℓ_r ≠ ℓ_a)
    (hnot_snd : ℓ_a ∉ splits'.map Prod.snd) :
    ℓ_a ∈ w.allLoansShr ∧
      ((ℓ_r ∈ ls_ended ∧ SplitRenameVal ls_ended splits' w w') ∨
       (ℓ_a ∈ ls_ended ∧ SplitRenameVal ls_ended splits' (w.substLoan ℓ_r ℓ_a) (w'.substLoan ℓ_r ℓ_a))) := by
  generalize hsp : (ℓ_a, ℓ_r) :: splits' = sp at hs
  induction hs generalizing splits' with
  | refl _ => simp at hsp
  | left τ _ ih =>
    obtain ⟨hm, hcases⟩ := ih (by simpa [Val.allLoansShr] using hnodup) hnot_snd hsp
    refine ⟨by simpa [Val.allLoansShr] using hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .left τ hs'⟩
    · exact Or.inr ⟨ha, .left τ hs'⟩
  | right τ _ ih =>
    obtain ⟨hm, hcases⟩ := ih (by simpa [Val.allLoansShr] using hnodup) hnot_snd hsp
    refine ⟨by simpa [Val.allLoansShr] using hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .right τ hs'⟩
    · exact Or.inr ⟨ha, .right τ hs'⟩
  | @loanShr_keep _ ℓ u u' _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hm, hcases⟩ := ih hnodup.2 hnot_snd hsp
    have hne_ℓ : (ℓ == ℓ_a) = Bool.false := beq_false_of_ne (fun e => hnodup.1 (e ▸ hm))
    refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
    rcases hcases with ⟨hr, hs'⟩ | ⟨ha, hs'⟩
    · exact Or.inl ⟨hr, .loanShr_keep hs'⟩
    · exact Or.inr ⟨ha, by simpa [Val.substLoan, hne_ℓ] using .loanShr_keep hs'⟩
  | @loanShr_noop _ ℓ_a' ℓ_r' u u' hm hsub _ =>
    injection hsp with hhd htl; injection hhd with ha_eq hr_eq; subst ha_eq hr_eq htl
    exact ⟨.head _, Or.inl ⟨hm, .loanShr_keep hsub⟩⟩
  | @loanShr_rename _ ℓ_a' ℓ_r' u u' hm hsub _ =>
    injection hsp with hhd htl; injection hhd with ha_eq hr_eq; subst ha_eq hr_eq htl
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    have hne_ra : (ℓ_r == ℓ_a) = Bool.false := beq_false_of_ne hne
    refine ⟨.head _, Or.inr ⟨hm, ?_⟩⟩
    simpa [Val.substLoan, hne_ra] using .loanShr_keep (hsub.substLoan_of_not_mem hnodup.1 hnot_snd)
  | @pair splits_a splits_b a a' b b' ha hb iha ihb =>
    have hnodup_ab : (a.allLoansShr ++ b.allLoansShr).Nodup := by simpa [Val.allLoansShr] using hnodup
    obtain ⟨hnodup_a, hnodup_b, hdisj_ab⟩ := List.nodup_append.mp hnodup_ab
    cases splits_a with
    | nil =>
      simp only [List.nil_append] at hsp
      have ha_eq := ha.eq_of_nil rfl; subst ha_eq
      obtain ⟨hm_b, hcases⟩ := ihb hnodup_b hnot_snd hsp
      refine ⟨by simpa [Val.allLoansShr] using List.mem_append_right _ hm_b, ?_⟩
      rcases hcases with ⟨hr, hsb'⟩ | ⟨ha_m, hsb'⟩
      · exact Or.inl ⟨hr, by simpa using .pair ha hsb'⟩
      · exact Or.inr ⟨ha_m, by simpa [Val.substLoan] using .pair (SplitRenameVal.refl (a'.substLoan ℓ_r ℓ_a)) hsb'⟩
    | cons p splits_a' =>
      simp only [List.cons_append, List.cons.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      simp only [List.map_append, List.mem_append, not_or] at hnot_snd
      obtain ⟨hm_a, hcases⟩ := iha hnodup_a hnot_snd.1 rfl
      have hnot_b : ℓ_a ∉ b.allLoansShr := fun hb_m => hdisj_ab _ hm_a _ hb_m rfl
      refine ⟨by simpa [Val.allLoansShr] using List.mem_append_left _ hm_a, ?_⟩
      rcases hcases with ⟨hr, hsa'⟩ | ⟨ha_m, hsa'⟩
      · exact Or.inl ⟨hr, .pair hsa' hb⟩
      · exact Or.inr ⟨ha_m, .pair hsa' (hb.substLoan_of_not_mem hnot_b hnot_snd.2)⟩

theorem SharedReborrowVal.factor_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∃ v_s ls_strip,
      StripLoansVal v v_s ls_strip ∧
      SplitRenameVal v_f.allLoansShr splits v_s v_k ∧
      (∀ ℓ ∈ ls_strip, ℓ ∈ v_f.allLoansShr) := by
  induction h with
  | lit l => exact ⟨.lit l, [], .refl _, .refl _, by simp⟩
  | borrowShr ℓ τ => exact ⟨.borrowShr ℓ τ, [], .refl _, .refl _, by simp⟩
  | sym _ _ _ _ => exact ⟨_, [], .refl _, .refl _, by simp⟩
  | left τ _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.left v_s τ, ls, .left τ hs, .left τ hr, hmem⟩
  | right τ _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.right v_s τ, ls, .right τ hs, .right τ hr, hmem⟩
  | pair _ _ _ iha ihb =>
    obtain ⟨a_s, lsa, hsa, hra, hma⟩ := iha
    obtain ⟨b_s, lsb, hsb, hrb, hmb⟩ := ihb
    refine ⟨.pair a_s b_s, lsa ++ lsb, .pair hsa hsb, .pair (hra.mono ?_) (hrb.mono ?_), ?_⟩
    · intro ℓ hℓ; exact List.mem_append_left _ hℓ
    · intro ℓ hℓ; exact List.mem_append_right _ hℓ
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with ha | hb
      · exact List.mem_append_left _ (hma ℓ ha)
      · exact List.mem_append_right _ (hmb ℓ hb)
  | loanShr_keep _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs, .loanShr_keep hr, hmem⟩
  | loanShr_fresh _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    refine ⟨v_s, _ :: ls, .loanShr_strip hs, hr.mono (fun _ hm => .tail _ hm), ?_⟩
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact .head _
    · exact .tail _ (hmem ℓ hℓ')
  | loanShr_split_keep _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs,
      .loanShr_noop (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨v_s, ls, hs, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, ls, .loanShr_keep hs,
      .loanShr_rename (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩

theorem SharedReborrowVal.noMut_and_borEq {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false ∧
    v.containsBorrowMut ℓ = Bool.false ∧
    v_k.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    v_f.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | sym hp _ _ _ =>
    have hno : ∀ w : Val, w.isPlainVal = Bool.true →
        w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false ∧
        w.containsBorrowShrRes ℓ = Bool.false := by
      intro w hw; induction w <;> simp_all [Val.isPlainVal, Val.containsLoanMut,
        Val.containsBorrowMut, Val.containsBorrowShrRes]
    obtain ⟨h₁, h₂, h₃⟩ := hno _ hp
    exact ⟨h₁, h₂, rfl, h₃.symm⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsLoanMut, Val.containsBorrowMut, Val.containsBorrowShrRes] using ih
  | pair _ _ _ iha ihb =>
    simp [Val.containsLoanMut, Val.containsBorrowMut, Val.containsBorrowShrRes,
      iha.1, iha.2.1, iha.2.2.1, iha.2.2.2, ihb.1, ihb.2.1, ihb.2.2.1, ihb.2.2.2]

theorem SharedReborrowVal.stripLoansShr_shape {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    (∀ ℓ u, v_k.stripLoansShr ≠ .borrowMut ℓ u ∧ v_f.stripLoansShr ≠ .borrowMut ℓ u) ∧
    (∀ ℓ τ, (v_k.stripLoansShr = .borrowShr ℓ τ ∨ v_f.stripLoansShr = .borrowShr ℓ τ) →
      ∃ vh, v.lookup vh = some (.borrowShr ℓ τ)) := by
  induction h with
  | lit _ => exact ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩,
      fun _ _ h => by simp [Val.stripLoansShr] at h⟩
  | borrowShr ℓ₀ τ₀ =>
    refine ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩, fun ℓ τ h => ?_⟩
    rcases h with h | h <;> (simp only [Val.stripLoansShr, Val.borrowShr.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨.here, rfl⟩)
  | sym hp _ _ _ =>
    rw [Val.stripLoansShr_eq_of_isPlainVal hp]
    refine ⟨fun _ _ => ⟨fun e => by simp [e, Val.isPlainVal] at hp, by simp [Val.stripLoansShr]⟩, fun _ _ h => ?_⟩
    rcases h with e | e
    · simp [e, Val.isPlainVal] at hp
    · simp [Val.stripLoansShr] at e
  | left _ _ _ | right _ _ _ | pair _ _ _ _ _ =>
    exact ⟨fun _ _ => ⟨by simp [Val.stripLoansShr], by simp [Val.stripLoansShr]⟩,
      fun _ _ h => by simp [Val.stripLoansShr] at h⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    refine ⟨ih.1, fun ℓ τ h => ?_⟩
    obtain ⟨vh, hl⟩ := ih.2 ℓ τ (by simpa [Val.stripLoansShr] using h)
    exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩

theorem RewriteBorrowShr.eq_of_freshLoan {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hf : Ω₂.FreshLoan ℓ₁) : Ω₁ = Ω₂ := by
  cases hrew with
  | refl => rfl
  | step _ _ hupd _ =>
    exfalso
    have hc := hf.containsLoan_false_of_lookup (State.lookup_of_update hupd)
    simp [Val.containsLoan] at hc

theorem RewriteBorrowShr.freshLoan_bwd {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hne : ℓ₀ ≠ ℓ) (hf : Ω₂.FreshLoan ℓ) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ih (State.FreshLoan.of_update hf hinv (by simp [Val.containsLoan, beq_false_of_ne hne.symm]))

theorem RewriteBorrowShrList.freshLoan_bwd {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hne : ∀ p ∈ splits, p.1 ≠ ℓ) (hf : Ω₂.FreshLoan ℓ) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | nil => exact hf
  | cons hhead _ ih =>
    exact hhead.freshLoan_bwd (hne _ (.head _)) (ih (fun p hp => hne p (.tail _ hp)) hf)

theorem RewriteBorrowShr.not_contains_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ ℓ, ¬ Ω₂.containsLoanShr ℓ → ¬ Ω₁.containsLoanShr ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsLoanMut ℓ → ¬ Ω₁.containsLoanMut ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsBorrowMut ℓ → ¬ Ω₁.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ¬ Ω₂.containsBorrowShrRes ℓ → ¬ Ω₁.containsBorrowShrRes ℓ) := by
  induction hrew with
  | refl => exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id⟩
  | step _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩

theorem RewriteBorrowShrList.containsLoanShr_fwd {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hc : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact hc
  | cons hhead _ ih =>
    exact ih (Classical.byContradiction fun hno => hhead.not_contains_inv.1 ℓ hno hc)

theorem RewriteBorrowShrList.allUniqueAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  simpa only [State.AllUniqueAbs, hrew.abs_map_absId_eq] using hu

theorem Val.allLoansShr_substLoan (w : Val) (ℓ_new ℓ_old : Loan) :
    (w.substLoan ℓ_new ℓ_old).allLoansShr =
      w.allLoansShr.map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
  induction w <;> simp_all [Val.substLoan, Val.allLoansShr]

theorem nodup_map_substLoan {l : List Loan} (hnodup : l.Nodup) {ℓ_new ℓ_old : Loan}
    (hnot : ℓ_new ∉ l) :
    (l.map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup hnot
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun y hy hEq => ?_, ih hnodup.2 hnot.2⟩
    by_cases hx : x == ℓ_old <;> by_cases hy' : y == ℓ_old
    · exact hnodup.1 ((eq_of_beq hx).trans (eq_of_beq hy').symm ▸ hy)
    · simp only [hx, hy', ↓reduceIte, Bool.false_eq_true] at hEq
      exact hnot.2 (hEq ▸ hy)
    · simp only [hx, hy', ↓reduceIte, Bool.false_eq_true] at hEq
      exact hnot.1 hEq
    · simp only [hx, hy', Bool.false_eq_true, ↓reduceIte] at hEq
      exact hnodup.1 (hEq ▸ hy)

theorem Val.nodup_allLoansShr_substLoan {w : Val} (hnodup : w.allLoansShr.Nodup)
    {ℓ_new ℓ_old : Loan} (hnot : ℓ_new ∉ w.allLoansShr) :
    (w.substLoan ℓ_new ℓ_old).allLoansShr.Nodup := by
  rw [Val.allLoansShr_substLoan]
  exact nodup_map_substLoan hnodup hnot

theorem Val.not_mem_allLoansShr_substLoan {w : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hnot : ℓ ∉ w.allLoansShr) (hne : ℓ ≠ ℓ_new) :
    ℓ ∉ (w.substLoan ℓ_new ℓ_old).allLoansShr := by
  rw [Val.allLoansShr_substLoan, List.mem_map]
  rintro ⟨y, hy, hEq⟩
  by_cases hy' : y == ℓ_old
  · simp only [hy', ↓reduceIte] at hEq; exact hne hEq.symm
  · simp only [hy', Bool.false_eq_true, ↓reduceIte] at hEq; exact hnot (hEq ▸ hy)

theorem Val.noMut_substLoan {w : Val}
    (hno : ∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false)
    (ℓ_new ℓ_old ℓ : Loan) :
    (w.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = Bool.false ∧
    (w.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.false := by
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ | borrowShr _ | borrowRes _ =>
    simp [Val.substLoan, Val.containsLoanMut, Val.containsBorrowMut]
  | loanMut ℓ₀ _ =>
    have h₀ := (hno ℓ₀).1; simp [Val.containsLoanMut] at h₀
  | borrowMut ℓ₀ _ _ =>
    have h₀ := (hno ℓ₀).2; simp [Val.containsBorrowMut] at h₀
  | left u _ ih | right u _ ih | loanShr _ u ih =>
    exact ih (fun ℓ' => by simpa [Val.containsLoanMut, Val.containsBorrowMut] using hno ℓ')
  | pair a b iha ihb =>
    have ha := iha (fun ℓ' => ⟨(Bool.or_eq_false_iff.mp (hno ℓ').1).1, (Bool.or_eq_false_iff.mp (hno ℓ').2).1⟩)
    have hb := ihb (fun ℓ' => ⟨(Bool.or_eq_false_iff.mp (hno ℓ').1).2, (Bool.or_eq_false_iff.mp (hno ℓ').2).2⟩)
    simp [Val.substLoan, Val.containsLoanMut, Val.containsBorrowMut, ha.1, ha.2, hb.1, hb.2]

theorem Val.containsLoan_substLoan_false {w : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : w.containsLoan ℓ = Bool.false) (hne : ℓ ≠ ℓ_new) :
    (w.substLoan ℓ_new ℓ_old).containsLoan ℓ = Bool.false := by
  have hne_b : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    simp [Val.substLoan, Val.containsLoan, iha hc.1, ihb hc.2]
  | loanMut ℓ₀ _ | borrowShr ℓ₀ | borrowRes ℓ₀ =>
    simp only [Val.substLoan, Val.containsLoan] at hc ⊢
    split <;> simp [hne_b, hc]
  | borrowMut ℓ₀ _ ih | loanShr ℓ₀ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    simp only [Val.substLoan, Val.containsLoan, ih hc.2, Bool.or_false]
    split <;> simp [hne_b, hc.1]

theorem State.FreshLoan.substLoan {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) (hne : ℓ ≠ ℓ_new) :
    (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ := by
  rintro (⟨id, z, hlook, hc⟩ | ⟨B, hB, hc⟩)
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
    obtain ⟨w, hw, rfl⟩ := hlook
    have hcw : w.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hct => hf (Or.inl ⟨id, w, hw, hct⟩)
    rw [Val.containsLoan_substLoan_false hcw hne] at hc; cases hc
  · simp only [State.substLoan, List.mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_map, List.any_eq_true,
      Function.comp_apply] at hc
    obtain ⟨w, hw, hcw⟩ := hc
    have hcw₀ : w.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hct => hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hct⟩⟩)
    rw [Val.containsLoan_substLoan_false hcw₀ hne] at hcw; cases hcw

theorem SplitRenameVal.execute {ls_ended : List Loan} {splits : List (Loan × Loan)}
    {Ω_cur Ω_rew Ω₃ : State} {h_loan : Hole} {ℓ_root : Loan} {w w' : Val}
    (hs : SplitRenameVal ls_ended splits w w')
    (hrew : RewriteBorrowShrList splits Ω_rew Ω₃)
    (hlook : Ω_cur.lookup h_loan = some (.loanShr ℓ_root w))
    (hupd : Ω_cur.update h_loan (.loanShr ℓ_root w') = some Ω_rew)
    (huniq : h_loan.UniqueAbsIn Ω_cur)
    (hnodup_w : w.allLoansShr.Nodup)
    (hnodup_s : (splits.map Prod.snd).Nodup)
    (hnoMut_w : ∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsBorrowMut ℓ = Bool.false)
    (hf_ended : ∀ ℓ' ∈ ls_ended, Ω₃.FreshLoan ℓ' ∧ ℓ' ≠ ℓ_root)
    (hf_snd : ∀ p ∈ splits, Ω_cur.FreshLoan p.2) :
    StateRelM 0 Ω_cur Ω₃ := by
  induction hrew generalizing Ω_cur w w' with
  | nil _ =>
    have hw_eq := hs.eq_of_nil rfl; subst hw_eq
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq; exact .refl _
  | @cons ℓ_a ℓ_r splits' Ω_rew Ω_mid Ω₃ hhead htail ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup_s
    have hfs_r := hf_snd (ℓ_a, ℓ_r) (.head _)
    have hlook_no_r := hfs_r.containsLoan_false_of_lookup hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hlook_no_r
    have hr_not_w : ℓ_r ∉ w.allLoansShr := fun hm => by
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
      rw [hlook_no_r.2] at hc; cases hc
    have hnodup_fst : ((ℓ_a, ℓ_r) :: splits').map Prod.fst |>.Nodup :=
      hs.fst_sublist_allLoansShr.nodup hnodup_w
    simp only [List.map_cons, List.nodup_cons] at hnodup_fst
    have ha_mem_w : ℓ_a ∈ w.allLoansShr :=
      hs.fst_sublist_allLoansShr.subset (.head _)
    have hne_ra : ℓ_r ≠ ℓ_a := fun e => hr_not_w (e ▸ ha_mem_w)
    have ha_not_snd : ℓ_a ∉ splits'.map Prod.snd := by
      rw [List.mem_map]; rintro ⟨q, hq, hq_eq⟩
      have hfq := (hf_snd q (.tail _ hq)).containsLoan_false_of_lookup hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hfq
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp ha_mem_w)
      rw [← hq_eq, hfq.2] at hc; cases hc
    obtain ⟨_, hcases⟩ := hs.peel_cons hnodup_w hne_ra ha_not_snd
    rcases hcases with ⟨hr_end, hs'⟩ | ⟨ha_end, hs'⟩
    · have hf_mid_r : Ω_mid.FreshLoan ℓ_r :=
        htail.freshLoan_bwd (fun q hq hEq => hr_not_w (hEq ▸ hs'.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hq)))
          (hf_ended ℓ_r hr_end).1
      have hEq_rew := hhead.eq_of_freshLoan hf_mid_r
      subst hEq_rew
      exact ih hs' hlook hupd huniq hnodup_w hnodup_s.2 hnoMut_w hf_ended
        (fun q hq => hf_snd q (.tail _ hq))
    · have hf_mid_a : Ω_mid.FreshLoan ℓ_a :=
        htail.freshLoan_bwd (fun q hq hEq => hnodup_fst.1 (hEq ▸ List.mem_map_of_mem hq))
          (hf_ended ℓ_a ha_end).1
      have hsub_rew : Ω_rew.substLoan ℓ_r ℓ_a = Ω_mid :=
        (RewriteBorrowShr.substLoan_eq hne_ra hhead).symm.trans
          (State.substLoan_eq_self_of_freshLoan hf_mid_a)
      have hne_root_a : ℓ_root ≠ ℓ_a := (hf_ended ℓ_a ha_end).2.symm
      have hne_root_b : (ℓ_root == ℓ_a) = Bool.false := beq_false_of_ne hne_root_a
      have hupd_inv : Ω_rew.update h_loan (.loanShr ℓ_root w) = some Ω_cur :=
        (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
      have hvalid_a : Ω_cur.ValidSubstLoan ℓ_a :=
        Or.inr ⟨State.containsLoanShr_of_lookup_val hlook
            (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp ha_mem_w]),
          State.not_containsLoanMut_of_update_any hupd_inv
            (hhead.not_contains_inv.2.1 ℓ_a (fun hc => hf_mid_a (State.containsLoan_of_containsLoanMut hc)))
            (by simpa [Val.containsLoanMut] using (hnoMut_w ℓ_a).1),
          State.not_containsBorrowMut_of_update_any hupd_inv
            (hhead.not_contains_inv.2.2.1 ℓ_a (fun hc => hf_mid_a (State.containsLoan_of_containsBorrowMut hc)))
            (by simpa [Val.containsBorrowMut] using (hnoMut_w ℓ_a).2)⟩
      have hstep₁ : StateRelM 0 Ω_cur (Ω_cur.substLoan ℓ_r ℓ_a) :=
        StateRelM.substLoan hfs_r hvalid_a
      have hlook' : (Ω_cur.substLoan ℓ_r ℓ_a).lookup h_loan =
          some (.loanShr ℓ_root (w.substLoan ℓ_r ℓ_a)) := by
        rw [State.lookup_substLoan, hlook]; simp [Val.substLoan, hne_root_b]
      have hupd' : (Ω_cur.substLoan ℓ_r ℓ_a).update h_loan (.loanShr ℓ_root (w'.substLoan ℓ_r ℓ_a)) =
          some Ω_mid := by
        have hu := State.update_substLoan Ω_cur h_loan (.loanShr ℓ_root w') ℓ_r ℓ_a
        simp only [Val.substLoan, hne_root_b, Bool.false_eq_true, ↓reduceIte,
          hupd, Option.map_some, hsub_rew] at hu
        exact hu
      refine hstep₁.trans₀ (ih hs' hlook' hupd' ((Hole.uniqueAbsIn_substLoan ℓ_r ℓ_a).mpr huniq)
        (Val.nodup_allLoansShr_substLoan hnodup_w hr_not_w) hnodup_s.2
        (Val.noMut_substLoan hnoMut_w ℓ_r ℓ_a) hf_ended
        (fun q hq => ?_))
      have hne_qr : q.2 ≠ ℓ_r := fun e => hnodup_s.1 (e ▸ List.mem_map_of_mem hq)
      exact (hf_snd q (.tail _ hq)).substLoan hne_qr

theorem StripLoansVal.allLoansShr_mem_or {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) {ℓ : Loan} (hℓ : ℓ ∈ v.allLoansShr) :
    ℓ ∈ ls ∨ ℓ ∈ v'.allLoansShr := by
  induction hs with
  | refl _ => exact Or.inr hℓ
  | left _ _ ih | right _ _ ih => exact ih hℓ
  | loanShr_strip _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inl (.head _)
    · exact (ih hℓ').imp (.tail _) id
  | loanShr_keep _ ih =>
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact Or.inr (.head _)
    · exact (ih hℓ').imp id (.tail _)
  | pair _ _ iha ihb =>
    rcases List.mem_append.mp hℓ with ha | hb
    · exact (iha ha).imp (List.mem_append_left _) (List.mem_append_left _)
    · exact (ihb hb).imp (List.mem_append_right _) (List.mem_append_right _)

theorem StripLoansVal.allLoansShr_perm {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) : (ls ++ v'.allLoansShr).Perm v.allLoansShr := by
  induction hs with
  | refl _ => simp
  | left _ _ ih | right _ _ ih => simpa [Val.allLoansShr] using ih
  | @loanShr_strip ℓ _ _ _ _ ih => simpa [Val.allLoansShr] using List.Perm.cons ℓ ih
  | @loanShr_keep ℓ _ _ ls_u _ ih =>
    simpa [Val.allLoansShr] using
      (List.perm_middle (l₁ := ls_u) (a := ℓ) (l₂ := _)).trans (List.Perm.cons ℓ ih)
  | @pair a a' b b' lsa lsb _ _ iha ihb =>
    have h₁ : ((lsa ++ lsb) ++ (a'.allLoansShr ++ b'.allLoansShr)).Perm
        ((lsa ++ a'.allLoansShr) ++ (lsb ++ b'.allLoansShr)) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm_assoc lsb a'.allLoansShr b'.allLoansShr).append_left lsa
    exact h₁.trans (iha.append ihb)

theorem StripLoansVal.noMut_eq {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) (ℓ : Loan) :
    v'.containsLoanMut ℓ = v.containsLoanMut ℓ ∧ v'.containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction hs <;> simp_all [Val.containsLoanMut, Val.containsBorrowMut]

theorem StripLoansVal.containsLoan_false {v v' : Val} {ls : List Loan}
    (hs : StripLoansVal v v' ls) {ℓ : Loan} (hc : v.containsLoan ℓ = Bool.false) :
    v'.containsLoan ℓ = Bool.false := by
  induction hs with
  | refl _ => exact hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | loanShr_strip _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    exact ih hc.2
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨hc.1, ih hc.2⟩
  | pair _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨iha hc.1, ihb hc.2⟩

theorem State.FreshLoan.not_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hf (Or.inl ⟨id, z, hg, Val.containsLoan_of_containsBorrowShrRes hc⟩)
  · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact hf (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsBorrowShrRes hzc⟩⟩)

private theorem lookup_pushAbs_of_freshAbsId {Ω : State} {B : RegionAbs} {h : Hole} {w : Val}
    (hf : Ω.FreshAbsId B.absId) (hlook : Ω.lookup h = some w) :
    (Ω.pushAbs B).lookup h = some w := by
  induction h generalizing w with
  | id _ => exact hlook
  | abs a idx =>
    simp only [State.lookup] at hlook ⊢
    cases hfind : Ω.findAbs? a with
    | none => simp [hfind] at hlook
    | some C =>
      have ⟨hC_mem, hC_id⟩ := State.mem_abs_of_findAbs? hfind
      have hne : a ≠ B.absId := fun e => hf ⟨C, hC_mem, hC_id.trans e⟩
      rw [State.findAbs?_pushAbs_ne Ω hne, hfind]
      simpa [hfind] using hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢ <;>
      (split at hlook <;> try contradiction) <;>
      rw [ih ‹_›] <;> exact hlook

private theorem lookup_set_unnamed_of_none {Ω : State} {u : Unnamed} {x w : Val} {h : Hole}
    (hnone : Ω (.unnamed u) = Option.none) (hlook : Ω.lookup h = some w) :
    (Ω.set (.unnamed u) x).lookup h = some w := by
  induction h generalizing w with
  | id i =>
    have hne : i ≠ .unnamed u := fun e => by
      subst e; change Ω (.unnamed u) = some w at hlook; rw [hnone] at hlook; cases hlook
    change (Ω.set (.unnamed u) x) i = some w
    rw [State.set_ne Ω x hne]; exact hlook
  | abs _ _ => exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢ <;>
      (split at hlook <;> try contradiction) <;>
      rw [ih ‹_›] <;> exact hlook

private theorem exists_lookup_of_stripLoansShr_borrowShr {v : Val} {ℓ : Loan} {τ : Ty}
    (h : v.stripLoansShr = .borrowShr ℓ τ) :
    ∃ vh, v.lookup vh = some (.borrowShr ℓ τ) := by
  induction v with
  | borrowShr ℓ₀ τ₀ =>
    simp only [Val.stripLoansShr, Val.borrowShr.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨.here, rfl⟩
  | loanShr _ _ ih =>
    obtain ⟨vh, hl⟩ := ih h
    exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | _ => simp [Val.stripLoansShr] at h

theorem release_two_borrows_rel {Ω_base Ω'_r : State} {h_first : Hole}
    {ℓ_first : Loan} {τ_first : Ty} {u_first w_sec : Val}
    (hu_abs : Ω_base.AllUniqueAbs)
    (hlook_first : Ω_base.lookup h_first = some (.loanShr ℓ_first u_first))
    (hty_first : EqUpToRegions u_first.ty τ_first)
    (hnot_mut : ∀ ℓ u, w_sec ≠ .borrowMut ℓ u)
    (hbacked : ∀ ℓ' τ', w_sec = .borrowShr ℓ' τ' →
      Ω_base.containsLoanShr ℓ' ∧
      ∀ h' u', Ω_base.lookup h' = some (.loanShr ℓ' u') → EqUpToRegions u'.ty τ')
    (hrel : ReleaseAbsVals Ω_base [.borrowShr ℓ_first τ_first, w_sec] Ω'_r) :
    StateRelM 0 Ω_base Ω'_r := by
  cases hrel with
  | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
  | @sharedBorrow _ _ _ _ _ u₀ hfresh_u₀ hrest =>
    have hstep₀ : StateRelM 0 Ω_base (Ω_base.set (.unnamed u₀) (.borrowShr ℓ_first τ_first)) :=
      .freshSharedBorrow hlook_first hfresh_u₀ hty_first
    generalize hw : w_sec = w₀ at hrest
    cases hrest with
    | plain _ hnil => cases hnil; exact hstep₀
    | mutBorrow _ _ _ _ _ _ => exact False.elim (hnot_mut _ _ hw)
    | @sharedBorrow _ _ ℓ' τ' _ u₁ hfresh_u₁ hnil =>
      cases hnil
      obtain ⟨hc_base, hty_sec⟩ := hbacked ℓ' τ' hw
      obtain ⟨h', u', hlook'_base⟩ := State.exists_lookup_loanShr_of_containsLoanShr hu_abs hc_base
      have hlook' := lookup_set_unnamed_of_none (x := .borrowShr ℓ_first τ_first) hfresh_u₀ hlook'_base
      exact hstep₀.trans₀ (.freshSharedBorrow hlook' hfresh_u₁ (hty_sec h' u' hlook'_base))

/-- `IsEndAbsWithLoans` commutes across `StateRel.reborrowSharedBorrow` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedBorrow_eq {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h τ, Ω_l.lookup h = some (.borrowShr ℓ τ)) → Ω_l.containsLoanShr ℓ)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (_hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hWF_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).WF :=
    (StateRelM.reborrowSharedBorrow hloan hpart _hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits _hneSplits hnodupSplits hrewSplits).preserves_wf hΩ_l
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, _, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  rw [hrem_eq] at hrel_vals hfresh_new
  obtain ⟨v_s, ls_strip, hstrip, hrename, hstrip_mem⟩ := hpart.factor_keep
  have hperm_vs := hstrip.allLoansShr_perm
  have hnodup_ls_vs : (ls_strip ++ v_s.allLoansShr).Nodup := hperm_vs.nodup_iff.mpr hnodupInner
  obtain ⟨_, hnodup_vs, hdisj_ls_vs⟩ := List.nodup_append.mp hnodup_ls_vs
  have hlook_no₁ := _hfreshLoan.containsLoan_false_of_lookup hloan
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hlook_no₁
  have hp1_ne_1 : ∀ p ∈ splits, p.1 ≠ ℓ₁ := by
    intro p hp rfl
    have hm : p.1 ∈ v.allLoansShr :=
      hperm_vs.subset (List.mem_append_right _ (hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)))
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
    rw [hlook_no₁.2] at hc; cases hc
  have hEq₁₂ : Ω₁ = Ω₂ :=
    hrew.eq_of_freshLoan (hrewSplits.freshLoan_bwd hp1_ne_1 (hfresh_new ℓ₁ (by simp [Val.allLoansShr])).1)
  subst hEq₁₂
  obtain ⟨Ω_s, hupd_s, hlook_s⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v_s)
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ Ω_l.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    obtain ⟨hf₃, hstrip₁⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hstrip_mem ℓ' hℓ'])
    have hne₀ : ℓ' ≠ ℓ₀ := by
      have hc := hstrip₁ (.borrowShr ℓ₀ v_keep.ty) (by simp [Val.stripLoansShr])
      simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc; exact hc
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne hf₃).not_containsBorrowShrRes
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
    have hvk_b : v_keep.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.1, hvk_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr hstrip
    hloan hupd_s huniq hnodupInner
    (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hrel_3 : StateRelM 0 Ω_s Ω₃ :=
    hrename.execute hrewSplits hlook_s ((State.update_idem hupd_s _).trans hupd)
      (huniq.of_update hupd_s) hnodup_vs hnodupSplits
      (fun ℓ => ⟨(hstrip.noMut_eq ℓ).1.trans (hpart.noMut_and_borEq ℓ).1,
        (hstrip.noMut_eq ℓ).2.trans (hpart.noMut_and_borEq ℓ).2.1⟩)
      (fun ℓ' hℓ' => by
        obtain ⟨hf₃, hst₃⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hℓ'])
        have hc := hst₃ (.borrowShr ℓ₀ v_keep.ty) (by simp [Val.stripLoansShr])
        simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc
        exact ⟨hf₃, hc⟩)
      (fun p hp => by
        have hf_l := hfreshSplits p hp
        have hno_l := hf_l.containsLoan_false_of_lookup hloan
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno_l
        exact State.FreshLoan.of_update hf_l hupd_s
          (by simp [Val.containsLoan, hno_l.1, hstrip.containsLoan_false hno_l.2]))
  have hu_abs₃ : Ω₃.AllUniqueAbs := hrewSplits.allUniqueAbs (hΩ_l.allUniqueAbs.of_update hupd)
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₀) hu_abs₃
    (hrewSplits.containsLoanShr_fwd (State.containsLoanShr_of_lookup_val (ℓ := ℓ₀) (State.lookup_of_update hupd)
      (by simp [Val.containsLoanShr])))
  have hlook_b0 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup
      (.abs absId 0) = some (.borrowShr ℓ₀ v_keep.ty) := by
    simp only [State.lookup]
    rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) hfreshAbs_3]
    rfl
  have hty_first : EqUpToRegions u_first.ty v_keep.ty :=
    hWF_push.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook_first) (Or.inl hlook_b0)
  refine ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_3.trans₀ (release_two_borrows_rel hu_abs₃
    hlook_first hty_first (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).2)
    (fun ℓ' τ' hw => ⟨?_, fun h' u' hlook' => ?_⟩) (by simpa [Val.stripLoansShr] using hrel_vals)))⟩
  · obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' τ' (Or.inr hw)
    have hlook_step : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
    have hc_l : Ω_l.containsLoanShr ℓ' :=
      hhasLoan ℓ' ⟨(h_loan.step .loanShr).append vh, τ', by rw [State.lookup_append hlook_step]; exact hlook_vh⟩
    have hnot_vf : ℓ' ∉ v_fresh.allLoansShr := fun hm => by
      have hf_st := (hfresh_new ℓ' (by simp [Val.allLoansShr, hm])).2
        v_fresh.stripLoansShr (by simp [Val.stripLoansShr])
      simp [hw, Val.containsLoan] at hf_st
    apply hrewSplits.containsLoanShr_fwd
    apply Classical.byContradiction; intro hno₁
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hno_c : ¬ Ω_c.containsLoanShr ℓ' :=
      State.not_containsLoanShr_of_update_any ((State.update_idem hupd _).trans hupd_c) hno₁ rfl
    have hupd_cl : Ω_c.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd_c _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
    cases hc_w : (Val.loanShr ℓ₀ v).containsLoanShr ℓ' with
    | false => exact State.not_containsLoanShr_of_update_any hupd_cl hno_c hc_w hc_l
    | true =>
      simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc_w
      rcases hc_w with rfl | hv_c
      · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
          (by simp [Val.containsLoanShr]))
      · rcases hstrip.allLoansShr_mem_or (Val.mem_allLoansShr_iff.mpr hv_c) with hm | hvs
        · exact hnot_vf (hstrip_mem ℓ' hm)
        · rcases hrename.allLoansShr_mem_or hvs with hm | hvk
          · exact hnot_vf hm
          · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
              (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvk]))
  · obtain ⟨vh_f, hlook_vf⟩ := exists_lookup_of_stripLoansShr_borrowShr hw
    have hlook_b1 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup
        ((Hole.abs absId 1).step .loanShr) = some v_fresh := by
      simp only [State.lookup]
      rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) hfreshAbs_3]
      rfl
    exact hWF_push.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook')
      (Or.inl (by rw [State.lookup_append hlook_b1]; exact hlook_vf))

inductive CoarsenVal (Ω : State) : Val → Val → Prop where
  | refl (v : Val) : CoarsenVal Ω v v
  | sym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hsize : v.sizeof = τ.sizeof)
      (hty : v.ty = τ) :
      CoarsenVal Ω v (.sym σ τ)
  | left {v v_f : Val} (τ : Ty) (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.left v τ) (.left v_f τ)
  | right {v v_f : Val} (τ : Ty) (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.right v τ) (.right v_f τ)
  | loanShr {ℓ : Loan} {v v_f : Val} (h : CoarsenVal Ω v v_f) :
      CoarsenVal Ω (.loanShr ℓ v) (.loanShr ℓ v_f)
  | pair {a a_f b b_f : Val}
      (ha : CoarsenVal Ω a a_f) (hb : CoarsenVal Ω b b_f)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      CoarsenVal Ω (.pair a b) (.pair a_f b_f)

theorem CoarsenVal.allLoansShr_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) : v_f.allLoansShr = v_s.allLoansShr := by
  induction hc with
  | refl _ => rfl
  | @sym v₀ _ _ hp _ _ _ =>
    rw [← Val.stripLoansShr_eq_of_isPlainVal hp, Val.stripLoansShr_allLoansShr]; rfl
  | left _ _ ih | right _ _ ih | loanShr _ ih => simp [Val.allLoansShr, ih]
  | pair _ _ _ iha ihb => simp [Val.allLoansShr, iha, ihb]

theorem CoarsenVal.noMut_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f)
    (hno : v_s.containsLoanMut ℓ = Bool.false ∧ v_s.containsBorrowMut ℓ = Bool.false) :
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction hc with
  | refl _ => exact hno
  | sym _ _ _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr _ ih =>
    exact ih (by simpa [Val.containsLoanMut, Val.containsBorrowMut] using hno)
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanMut, Val.containsBorrowMut, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨⟨(iha ⟨hno.1.1, hno.2.1⟩).1, (ihb ⟨hno.1.2, hno.2.2⟩).1⟩,
      ⟨(iha ⟨hno.1.1, hno.2.1⟩).2, (ihb ⟨hno.1.2, hno.2.2⟩).2⟩⟩

theorem CoarsenVal.containsLoan_false {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) {ℓ : Loan} (hno : v_s.containsLoan ℓ = Bool.false) :
    v_f.containsLoan ℓ = Bool.false := by
  induction hc with
  | refl _ => exact hno
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hno
  | loanShr _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨hno.1, ih hno.2⟩
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨iha hno.1, ihb hno.2⟩

theorem CoarsenVal.execute_aux {Ω₀ Ω Ω' : State} {h : Hole} {v_s v_f : Val}
    (hc : CoarsenVal Ω₀ v_s v_f)
    (hfs : ∀ σ, v_f.containsSym σ = Bool.true → Ω₀.FreshSym σ → Ω.FreshSym σ)
    (hlook : Ω.lookup h = some v_s)
    (hupd : Ω.update h v_f = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    StateRelM 0 Ω Ω' := by
  induction hc generalizing Ω Ω' h with
  | refl v =>
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq; exact .refl Ω
  | @sym v₀ σ τ hp hf hsize hty =>
    exact .toSymbolic hlook hp (hfs σ (by simp [Val.containsSym]) hf) hupd hsize hty huniq
  | left τ _ ih =>
    exact ih (h := h.step .left) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | right τ _ ih =>
    exact ih (h := h.step .right) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | loanShr _ ih =>
    exact ih (h := h.step .loanShr) (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | @pair a a_f b b_f _ _ hdisj iha ihb =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook (.pair a_f b)
    have hupd_fst : Ω.update (h.step .fst) a_f = some Ω_mid := by simp [State.update, hlook, hupd_mid]
    have hstep₁ : StateRelM 0 Ω Ω_mid :=
      iha (fun σ hσ hf => hfs σ (by simp [Val.containsSym, hσ]) hf)
        (by simp [State.lookup, hlook]) hupd_fst huniq
    have hupd_snd : Ω_mid.update (h.step .snd) b_f = some Ω' := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid _).trans hupd
    refine hstep₁.trans₀ (ihb (fun σ hσ hf => ?_)
      (by simp [State.lookup, hlook_mid]) hupd_snd (huniq.of_update hupd_fst))
    exact State.FreshSym.of_update (hfs σ (by simp [Val.containsSym, hσ]) hf) hupd_fst
      ((hdisj σ).resolve_right (by simp [hσ]))

theorem StripLoansVal.containsSym_eq {v v_s : Val} {ls : List Loan}
    (hs : StripLoansVal v v_s ls) (σ : SymId) : v_s.containsSym σ = v.containsSym σ := by
  induction hs <;> simp_all [Val.containsSym]

theorem SharedReborrowVal.factor_strip_coarsen {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∃ v_s v_c ls_strip,
      StripLoansVal v v_s ls_strip ∧
      CoarsenVal Ω v_s v_c ∧
      SplitRenameVal v_k.allLoansShr splits v_c v_f ∧
      (∀ ℓ ∈ ls_strip, ℓ ∈ v_k.allLoansShr) := by
  induction h with
  | lit l => exact ⟨.lit l, .lit l, [], .refl _, .refl _, .refl _, by simp⟩
  | borrowShr ℓ τ => exact ⟨.borrowShr ℓ τ, .borrowShr ℓ τ, [], .refl _, .refl _, .refl _, by simp⟩
  | @sym v₀ _ _ hp hf hsize hty =>
    exact ⟨v₀, _, [], .refl v₀, .sym hp hf hsize hty, .refl _, by simp⟩
  | left τ _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.left v_s τ, .left v_c τ, ls, .left τ hs, .left τ hc, .left τ hr, hmem⟩
  | right τ _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.right v_s τ, .right v_c τ, ls, .right τ hs, .right τ hc, .right τ hr, hmem⟩
  | pair _ _ hdisj iha ihb =>
    obtain ⟨a_s, a_c, lsa, hsa, hca, hra, hma⟩ := iha
    obtain ⟨b_s, b_c, lsb, hsb, hcb, hrb, hmb⟩ := ihb
    have hdisj_c : ∀ σ : SymId, a_c.containsSym σ = Bool.false ∨ b_c.containsSym σ = Bool.false := by
      intro σ
      rw [← hra.containsSym_eq σ, ← hrb.containsSym_eq σ]
      exact hdisj σ
    refine ⟨.pair a_s b_s, .pair a_c b_c, lsa ++ lsb, .pair hsa hsb, .pair hca hcb hdisj_c,
      .pair (hra.mono ?_) (hrb.mono ?_), ?_⟩
    · intro ℓ hℓ; exact List.mem_append_left _ hℓ
    · intro ℓ hℓ; exact List.mem_append_right _ hℓ
    · intro ℓ hℓ
      rcases List.mem_append.mp hℓ with ha | hb
      · exact List.mem_append_left _ (hma ℓ ha)
      · exact List.mem_append_right _ (hmb ℓ hb)
  | loanShr_keep _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    refine ⟨v_s, v_c, _ :: ls, .loanShr_strip hs, hc, hr.mono (fun _ hm => .tail _ hm), ?_⟩
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · exact .head _
    · exact .tail _ (hmem ℓ hℓ')
  | loanShr_fresh _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc, .loanShr_keep hr, hmem⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc,
      .loanShr_rename (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨v_s, v_c, ls, hs, hc, hr, hmem⟩ := ih
    exact ⟨.loanShr _ v_s, .loanShr _ v_c, ls, .loanShr_keep hs, .loanShr hc,
      .loanShr_noop (.head _) (hr.mono (fun _ hm => .tail _ hm)),
      fun ℓ hℓ => .tail _ (hmem ℓ hℓ)⟩

theorem RewriteBorrowShrRes.allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

theorem RewriteBorrowShrRes.not_contains_inv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ ℓ, ¬ Ω₂.containsLoanShr ℓ → ¬ Ω₁.containsLoanShr ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsLoanMut ℓ → ¬ Ω₁.containsLoanMut ℓ) ∧
    (∀ ℓ, ¬ Ω₂.containsBorrowMut ℓ → ¬ Ω₁.containsBorrowMut ℓ) ∧
    (∀ ℓ, ℓ ≠ ℓ₀ → ¬ Ω₂.containsBorrowShrRes ℓ → ¬ Ω₁.containsBorrowShrRes ℓ) := by
  induction hrew with
  | refl => exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id⟩
  | stepShr _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩
  | stepRes _ hlook hupd huniq ih =>
    have hinv := (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    exact ⟨fun ℓ h => ih.1 ℓ (State.not_containsLoanShr_of_update_any hinv h rfl),
      fun ℓ h => ih.2.1 ℓ (State.not_containsLoanMut_of_update_any hinv h rfl),
      fun ℓ h => ih.2.2.1 ℓ (State.not_containsBorrowMut_of_update_any hinv h rfl),
      fun ℓ hne h => ih.2.2.2 ℓ hne (State.not_containsBorrowShrRes_of_update_any hinv h
        (by simp [Val.containsBorrowShrRes, hne]))⟩

theorem RewriteBorrowShrRes.containsLoanShr_fwd {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hc : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ :=
  Classical.byContradiction fun hno₂ => hrew.not_contains_inv.1 ℓ hno₂ hc

theorem RewriteBorrowShrRes.substLoan_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ₁ ≠ ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.substLoan ℓ₁ ℓ₀ = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction hrew with
  | refl => rfl
  | @stepShr Ω_prev Ω_curr h τ _ hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowShr ℓ₁ τ) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowShr ℓ₁ τ) := by
      rw [State.lookup_substLoan, hlook]; simp [Val.substLoan]
    have hw_subst : (Val.borrowShr ℓ₁ τ).substLoan ℓ₁ ℓ₀ = .borrowShr ℓ₁ τ := by
      simp [Val.substLoan, beq_false_of_ne hne]
    rw [hw_subst, hupd, Option.map_some,
        State.update_self_of_lookup_uniqueAbsIn ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq) hlook_subst]
      at hupd_subst
    exact (Option.some.inj hupd_subst).symm.trans ih
  | @stepRes Ω_prev Ω_curr h τ _ hlook hupd huniq ih =>
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowRes ℓ₁ τ) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowRes ℓ₁ τ) := by
      rw [State.lookup_substLoan, hlook]; simp [Val.substLoan]
    have hw_subst : (Val.borrowRes ℓ₁ τ).substLoan ℓ₁ ℓ₀ = .borrowRes ℓ₁ τ := by
      simp [Val.substLoan, beq_false_of_ne hne]
    rw [hw_subst, hupd, Option.map_some,
        State.update_self_of_lookup_uniqueAbsIn ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq) hlook_subst]
      at hupd_subst
    exact (Option.some.inj hupd_subst).symm.trans ih

theorem SharedReborrowVal.fresh_noMut {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction h <;> simp_all [Val.containsLoanMut, Val.containsBorrowMut]

/-- `IsEndAbsWithLoans` commutes across `StateRel.reborrowSharedLoan` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedLoan_eq {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h τ, Ω_l.lookup h = some (.borrowShr ℓ τ)) → Ω_l.containsLoanShr ℓ)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (_hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (_hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hWF_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).WF :=
    (StateRelM.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd _hnoLoanShr hrew
      _hnoMut hnodupInner huniqInner huniq hfreshSplits _hneSplits hnodupSplits hrewSplits).preserves_wf hΩ_l
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, hnodup_new, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  rw [hrem_eq] at hrel_vals hfresh_new
  simp only [List.flatMap_cons, List.flatMap_nil, Val.allLoansShr, List.nil_append,
    List.append_nil] at hnodup_new
  obtain ⟨hℓ₀_not_vk, _⟩ := List.nodup_cons.mp hnodup_new
  have hf₃_ℓ₀ : Ω₃.FreshLoan ℓ₀ := (hfresh_new ℓ₀ (by simp [Val.allLoansShr])).1
  have hlook_no₁ := hfreshLoan.containsLoan_false_of_lookup hlook
  simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hlook_no₁
  obtain ⟨hne₀₁, hv_no₁⟩ := hlook_no₁
  obtain ⟨v_s, v_c, ls_strip, hstrip, hcoarsen, hrename, hstrip_mem⟩ := hpart.factor_strip_coarsen
  have hperm_vs := hstrip.allLoansShr_perm
  have hnodup_ls_vs : (ls_strip ++ v_s.allLoansShr).Nodup := hperm_vs.nodup_iff.mpr hnodupInner
  obtain ⟨_, hnodup_vs, hdisj_ls_vs⟩ := List.nodup_append.mp hnodup_ls_vs
  have hnodup_vc : v_c.allLoansShr.Nodup := hcoarsen.allLoansShr_eq.symm ▸ hnodup_vs
  have hℓ₀_not_vc : ℓ₀ ∉ v_c.allLoansShr := by
    intro hmc
    rcases hrename.allLoansShr_mem_or hmc with hvk | hvf
    · exact hℓ₀_not_vk hvk
    · exact _hnoLoanShr (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvf]))
  have hp1_ne_0 : ∀ p ∈ splits, p.1 ≠ ℓ₀ := fun p hp hEq =>
    hℓ₀_not_vc (hEq ▸ hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp))
  have hf₂_ℓ₀ : Ω₂.FreshLoan ℓ₀ := hrewSplits.freshLoan_bwd hp1_ne_0 hf₃_ℓ₀
  obtain ⟨Ω_s, hupd_s, hlook_s⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v_s)
  obtain ⟨Ω_c, hupd_c, hlook_c⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v_c)
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ Ω_l.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    have hvk' := hstrip_mem ℓ' hℓ'
    have hne₀ : ℓ' ≠ ℓ₀ := fun e => hℓ₀_not_vk (e ▸ hvk')
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hcoarsen.allLoansShr_eq ▸ hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₂ : ¬ Ω₂.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne (hfresh_new ℓ' (by simp [Val.allLoansShr, hvk'])).1).not_containsBorrowShrRes
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' := hrew.not_contains_inv.2.2.2 ℓ' hne₀ hnb₂
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hvf_b : v_fresh.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.2, hvf_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr hstrip hlook hupd_s huniq
    hnodupInner (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hrel_c : StateRelM 0 Ω_s Ω_c :=
    hcoarsen.execute_aux (h := h_loan.step .loanShr)
      (fun σ _ hf => State.FreshSym.of_update hf hupd_s
        (by simpa [Val.containsSym, hstrip.containsSym_eq σ] using hf.containsSym_false_of_lookup hlook))
      (by simp [State.lookup, hlook_s])
      (by simp only [State.update, hlook_s]; exact (State.update_idem hupd_s _).trans hupd_c)
      (huniq.of_update hupd_s)
  have hvc_no₁ : v_c.containsLoan ℓ₁ = Bool.false :=
    hcoarsen.containsLoan_false (hstrip.containsLoan_false hv_no₁)
  have hf_c_1 : Ω_c.FreshLoan ℓ₁ :=
    State.FreshLoan.of_update hfreshLoan hupd_c (by simp [Val.containsLoan, hne₀₁, hvc_no₁])
  have hvc_noMut : ∀ ℓ, v_c.containsLoanMut ℓ = Bool.false ∧ v_c.containsBorrowMut ℓ = Bool.false :=
    fun ℓ => hcoarsen.noMut_eq ⟨(hstrip.noMut_eq ℓ).1.trans (hpart.noMut_and_borEq ℓ).1,
      (hstrip.noMut_eq ℓ).2.trans (hpart.noMut_and_borEq ℓ).2.1⟩
  have hupd_1c : Ω₁.update h_loan (.loanShr ℓ₀ v_c) = some Ω_c :=
    (State.update_idem hupd _).trans hupd_c
  have hvalid_c_0 : Ω_c.ValidSubstLoan ℓ₀ :=
    Or.inr ⟨State.containsLoanShr_of_lookup_val hlook_c (by simp [Val.containsLoanShr]),
      State.not_containsLoanMut_of_update_any hupd_1c
        (hrew.not_contains_inv.2.1 ℓ₀ (fun hc => hf₂_ℓ₀ (State.containsLoan_of_containsLoanMut hc)))
        (by simpa [Val.containsLoanMut] using (hvc_noMut ℓ₀).1),
      State.not_containsBorrowMut_of_update_any hupd_1c
        (hrew.not_contains_inv.2.2.1 ℓ₀ (fun hc => hf₂_ℓ₀ (State.containsLoan_of_containsBorrowMut hc)))
        (by simpa [Val.containsBorrowMut] using (hvc_noMut ℓ₀).2)⟩
  have hrel_subst0 : StateRelM 0 Ω_c (Ω_c.substLoan ℓ₁ ℓ₀) :=
    StateRelM.substLoan hf_c_1 hvalid_c_0
  have hupd_c1 : Ω_c.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁ :=
    (State.update_idem hupd_c _).trans hupd
  have hsub_12 : Ω₁.substLoan ℓ₁ ℓ₀ = Ω₂ :=
    (RewriteBorrowShrRes.substLoan_eq hne₀₁ hrew).symm.trans
      (State.substLoan_eq_self_of_freshLoan hf₂_ℓ₀)
  have hupd_c_sub : (Ω_c.substLoan ℓ₁ ℓ₀).update h_loan (.loanShr ℓ₁ (v_fresh.substLoan ℓ₁ ℓ₀)) = some Ω₂ := by
    have hu := State.update_substLoan Ω_c h_loan (.loanShr ℓ₁ v_fresh) ℓ₁ ℓ₀
    simp only [Val.substLoan, beq_false_of_ne hne₀₁, Bool.false_eq_true, ↓reduceIte,
      hupd_c1, Option.map_some, hsub_12] at hu
    exact hu
  have hlook_c_sub : (Ω_c.substLoan ℓ₁ ℓ₀).lookup h_loan = some (.loanShr ℓ₁ (v_c.substLoan ℓ₁ ℓ₀)) := by
    rw [State.lookup_substLoan, hlook_c]; simp [Val.substLoan]
  have hℓ₀_not_snd : ℓ₀ ∉ splits.map Prod.snd := by
    rw [List.mem_map]; rintro ⟨p, hp, hp_eq⟩
    have hno := (hfreshSplits p hp).containsLoan_false_of_lookup hlook
    simp [← hp_eq, Val.containsLoan] at hno
  have hℓ₁_not_vc : ℓ₁ ∉ v_c.allLoansShr := fun hm => by
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hm)
    rw [hvc_no₁] at hc; cases hc
  have hrel_3 : StateRelM 0 (Ω_c.substLoan ℓ₁ ℓ₀) Ω₃ :=
    (hrename.substLoan_of_not_mem hℓ₀_not_vc hℓ₀_not_snd).execute hrewSplits
      hlook_c_sub hupd_c_sub ((Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr (huniq.of_update hupd_c))
      (Val.nodup_allLoansShr_substLoan hnodup_vc hℓ₁_not_vc) hnodupSplits
      (Val.noMut_substLoan hvc_noMut ℓ₁ ℓ₀)
      (fun ℓ' hℓ' => by
        obtain ⟨hf₃, hst₃⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hℓ'])
        have hc := hst₃ (.borrowShr ℓ₁ v_fresh.ty) (by simp [Val.stripLoansShr])
        simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc
        exact ⟨hf₃, hc⟩)
      (fun p hp => by
        have hf_l := hfreshSplits p hp
        have hno_l := hf_l.containsLoan_false_of_lookup hlook
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno_l
        have hf_c : Ω_c.FreshLoan p.2 :=
          State.FreshLoan.of_update hf_l hupd_c
            (by simp [Val.containsLoan, hno_l.1, hcoarsen.containsLoan_false (hstrip.containsLoan_false hno_l.2)])
        exact hf_c.substLoan (_hneSplits p hp))
  have hu_abs₃ : Ω₃.AllUniqueAbs :=
    hrewSplits.allUniqueAbs (hrew.allUniqueAbs (hΩ_l.allUniqueAbs.of_update hupd))
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₁) hu_abs₃
    (hrewSplits.containsLoanShr_fwd (hrew.containsLoanShr_fwd
      (State.containsLoanShr_of_lookup_val (ℓ := ℓ₁) (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr]))))
  have hlook_b0 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup
      (.abs absId 0) = some (.borrowShr ℓ₁ v_fresh.ty) := by
    simp only [State.lookup]
    rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) hfreshAbs_3]
    rfl
  have hty_first : EqUpToRegions u_first.ty v_fresh.ty :=
    hWF_push.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook_first) (Or.inl hlook_b0)
  refine ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_c.trans₀ (hrel_subst0.trans₀ (hrel_3.trans₀
    (release_two_borrows_rel hu_abs₃ hlook_first hty_first (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).1)
      (fun ℓ' τ' hw => ⟨?_, fun h' u' hlook' => ?_⟩) (by simpa [Val.stripLoansShr] using hrel_vals)))))⟩
  · obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' τ' (Or.inl hw)
    have hlook_step : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
    have hc_l : Ω_l.containsLoanShr ℓ' :=
      hhasLoan ℓ' ⟨(h_loan.step .loanShr).append vh, τ', by rw [State.lookup_append hlook_step]; exact hlook_vh⟩
    have hne'_0 : ℓ' ≠ ℓ₀ := by
      have hf := (hfresh_new ℓ₀ (by simp [Val.allLoansShr])).2 v_keep.stripLoansShr (by simp [Val.stripLoansShr])
      simp [hw, Val.containsLoan] at hf; exact Ne.symm hf
    have hnot_vk : ℓ' ∉ v_keep.allLoansShr := fun hm => by
      have hf := (hfresh_new ℓ' (by simp [Val.allLoansShr, hm])).2 v_keep.stripLoansShr (by simp [Val.stripLoansShr])
      simp [hw, Val.containsLoan] at hf
    apply hrewSplits.containsLoanShr_fwd
    apply hrew.containsLoanShr_fwd
    apply Classical.byContradiction; intro hno₁
    obtain ⟨Ω_u, hupd_u, _⟩ := State.update_lookup_self hlook (.lit .unit)
    have hno_u : ¬ Ω_u.containsLoanShr ℓ' :=
      State.not_containsLoanShr_of_update_any ((State.update_idem hupd _).trans hupd_u) hno₁ rfl
    have hupd_ul : Ω_u.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
      (State.update_idem hupd_u _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    cases hc_w : (Val.loanShr ℓ₀ v).containsLoanShr ℓ' with
    | false => exact State.not_containsLoanShr_of_update_any hupd_ul hno_u hc_w hc_l
    | true =>
      simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc_w
      rcases hc_w with hEq₀ | hv_c
      · exact hne'_0 hEq₀
      · rcases hstrip.allLoansShr_mem_or (Val.mem_allLoansShr_iff.mpr hv_c) with hm | hvs
        · exact hnot_vk (hstrip_mem ℓ' hm)
        · rw [← hcoarsen.allLoansShr_eq] at hvs
          rcases hrename.allLoansShr_mem_or hvs with hm | hvf
          · exact hnot_vk hm
          · exact hno₁ (State.containsLoanShr_of_lookup_val (State.lookup_of_update hupd)
              (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hvf]))
  · obtain ⟨vh_k, hlook_vk⟩ := exists_lookup_of_stripLoansShr_borrowShr hw
    have hlook_b1 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup
        ((Hole.abs absId 1).step .loanShr) = some v_keep := by
      simp only [State.lookup]
      rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) hfreshAbs_3]
      rfl
    exact hWF_push.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook')
      (Or.inl (by rw [State.lookup_append hlook_b1]; exact hlook_vk))

end LeanDev.LLBCSharp
