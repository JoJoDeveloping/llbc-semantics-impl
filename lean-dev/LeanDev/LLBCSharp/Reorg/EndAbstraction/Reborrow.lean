import LeanDev.LLBCSharp.Reorg.EndAbstraction.StripLoans
import LeanDev.LLBCSharp.Reorg.EndSharedLoan

namespace LeanDev.LLBCSharp

/-! ## `IsEndAbsOrLoanSeq` and `IsEndAbsWithLoans` Commutation Helpers -/

/-- Sequence of commutable left-hand `ReorgEnv .llbcPlus` steps produced when commuting
    `IsEndAbsWithLoans` across `MergeAbsSameTy`, `reborrowSharedBorrow`, and `reborrowSharedLoan`. -/
inductive IsEndAbsOrLoanSeq : EnvState → EnvState → Prop where
  | refl (S : EnvState) : IsEndAbsOrLoanSeq S S
  | trans {S₀ S₁ S₂ : EnvState} :
      IsEndAbsOrLoanSeq S₀ S₁ → IsEndAbsOrLoanSeq S₁ S₂ → IsEndAbsOrLoanSeq S₀ S₂
  | endAbs {a : AbsId} {S S' : EnvState} : IsEndAbsWithLoans a S S' → IsEndAbsOrLoanSeq S S'
  | shrResBor {S : EnvState} {Ω' : State} :
      IsZeroOrOneEndSharedReservedBorrow S.Ω Ω' → IsEndAbsOrLoanSeq S (S.stepTo Ω' S.ρ)
  | mutBor {S S' : EnvState} : IsZeroOrOneEndMutBorrowEnv S S' → IsEndAbsOrLoanSeq S S'
  | shrLoanNotAbs {S : EnvState} {Ω' : State} :
      IsZeroOrOneEndSharedLoanNotAbs S.Ω Ω' → IsEndAbsOrLoanSeq S (S.stepTo Ω' S.ρ)

theorem IsEndAbsOrLoanSeq.toReorg {S S' : EnvState}
    (h : IsEndAbsOrLoanSeq S S') : ReorgEnv .llbcPlus S S' := by
  induction h with
  | refl _ => exact .none
  | trans _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | endAbs h => exact h.toReorg
  | shrResBor h => exact h.toReorgEnv
  | mutBor h => exact h.toReorgEnv
  | shrLoanNotAbs h => exact h.toReorgEnv

theorem IsEndMutBorrowSeq.toEndAbsOrLoanSeq {S S' : EnvState}
    (h : IsEndMutBorrowSeq S S') : IsEndAbsOrLoanSeq S S' := by
  induction h with
  | refl S => exact .refl S
  | step h₁ _ ih => exact .trans (.mutBor h₁) ih

/-- Closure of `IsZeroOrOneEndSharedLoanNotAbs` (zero or more non-abstraction `endSharedLoan` steps,
    with no `endAbstraction` steps). -/
inductive IsEndLoanNotAbsSeq : State → State → Prop where
  | refl (Ω : State) : IsEndLoanNotAbsSeq Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} :
      IsZeroOrOneEndSharedLoanNotAbs Ω₀ Ω₁ → IsEndLoanNotAbsSeq Ω₁ Ω₂ → IsEndLoanNotAbsSeq Ω₀ Ω₂

theorem IsEndLoanNotAbsSeq.toReorgEnv {S : EnvState} {Ω' : State}
    (h : IsEndLoanNotAbsSeq S.Ω Ω') : ReorgEnv .llbcPlus S (S.stepTo Ω' S.ρ) := by
  rcases S with ⟨Ω₀, ρ⟩
  dsimp only [EnvState.stepTo] at h ⊢
  induction h with
  | refl _ => exact .none
  | step h₁ _ ih => exact .seq h₁.toReorgEnv ih

theorem IsEndLoanNotAbsSeq.toEndAbsOrLoanSeq {S : EnvState} {Ω' : State}
    (h : IsEndLoanNotAbsSeq S.Ω Ω') : IsEndAbsOrLoanSeq S (S.stepTo Ω' S.ρ) := by
  rcases S with ⟨Ω₀, ρ⟩
  dsimp only [EnvState.stepTo] at h ⊢
  induction h with
  | refl Ω => exact .refl { Ω := Ω, ρ := ρ }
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

theorem ReleaseAbsValsHLLC.append_shrCancels {Ω₀ Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω₁ pairs shrPairs) (Ω_fin : State) (scs : List (Loan × Ty)) :
    ∃ ss : List (Unnamed × Loan × Ty),
      ReleaseAbsValsHLLC Ω₀ (vs ++ scs.map (fun p => .borrowShr p.1 p.2))
        (ss.foldl setShrCancelBor Ω₁) pairs (shrPairs ++ ss) ∧
      ss.map (·.2) = scs ∧
      (ss.map (·.1)).Nodup ∧
      (∀ s ∈ ss, Ω₁ (.unnamed s.1) = Option.none ∧ Ω_fin (.unnamed s.1) = Option.none) := by
  induction scs generalizing vs Ω₁ shrPairs with
  | nil =>
    exact ⟨[], by simpa using hrel, rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | cons p scs ih =>
    rcases p with ⟨ℓ, τ⟩
    obtain ⟨u, hfresh₁, hfresh_fin⟩ := State.exists_common_fresh_unnamed Ω₁ Ω_fin
    have hstep : ReleaseAbsValsHLLC Ω₀ (vs ++ [.borrowShr ℓ τ]) (setShrCancelBor Ω₁ (u, ℓ, τ))
        pairs (shrPairs ++ [(u, ℓ, τ)]) :=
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

def setShrCancelBot (Ω : State) (s : Unnamed × Loan × Ty) : State :=
  Ω.set (.unnamed s.1) (.bot (.ref 0 s.2.2))

theorem foldl_setShrCancelBot_abs (ss : List (Unnamed × Loan × Ty)) (Ω : State) :
    (ss.foldl setShrCancelBot Ω).abs = Ω.abs := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldl_setShrCancelBot_apply_not_mem (ss : List (Unnamed × Loan × Ty))
    (Ω : State) {u : Unnamed} (hnot : u ∉ ss.map (·.1)) :
    (ss.foldl setShrCancelBot Ω) (.unnamed u) = Ω (.unnamed u) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : Ident.unnamed u ≠ .unnamed s.1 := fun e => hnot.1 (Ident.unnamed.inj e)
    rw [List.foldl_cons, ih _ hnot.2]
    exact State.set_ne Ω _ hne

theorem foldl_setShrCancelBot_removeAbs (ss : List (Unnamed × Loan × Ty))
    (Ω : State) (a : AbsId) :
    (ss.foldl setShrCancelBot Ω).removeAbs a = ss.foldl setShrCancelBot (Ω.removeAbs a) := by
  induction ss generalizing Ω with
  | nil => rfl
  | cons s ss ih => simp only [List.foldl_cons, setShrCancelBot, ← State.removeAbs_set, ih]

theorem State.FreshLoan.of_set_bot {Ω : State} {id : Ident} {τ : Ty} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : (Ω.set id (.bot τ)).FreshLoan ℓ := by
  rintro (⟨id', z, hg, hc⟩ | hB)
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hz; subst hz
      simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ heq] at hg
      exact hf (Or.inl ⟨id', z, hg, hc⟩)
  · exact hf (Or.inr hB)

theorem ReleaseAbsValsHLLC.foldl_setShrCancelBot {Ω_rem Ω_fin : State}
    {v₀ : List Val} {p₀ : List (Unnamed × SymId × Ty)} {sp₀ : List (Unnamed × Loan × Ty)}
    {ss : List (Unnamed × Loan × Ty)}
    (hnodup : (ss.map (·.1)).Nodup)
    (hfresh_fin : ∀ s ∈ ss, Ω_fin (.unnamed s.1) = Option.none)
    (hrel₀ : ReleaseAbsValsHLLC Ω_rem v₀ Ω_fin p₀ sp₀) :
    ReleaseAbsValsHLLC (ss.foldl setShrCancelBot Ω_rem) v₀ (ss.foldl setShrCancelBot Ω_fin) p₀ sp₀ := by
  induction ss generalizing Ω_rem Ω_fin with
  | nil => exact hrel₀
  | cons s ss ih =>
    rcases s with ⟨u, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hstep : ReleaseAbsValsHLLC (setShrCancelBot Ω_rem (u, ℓ, τ)) v₀
        (setShrCancelBot Ω_fin (u, ℓ, τ)) p₀ sp₀ :=
      hrel₀.set_comm_of_target_none (hfresh_fin _ (.head ss)) (fun _ => rfl)
    have hfresh' : ∀ s' ∈ ss, (setShrCancelBot Ω_fin (u, ℓ, τ)) (.unnamed s'.1) = Option.none := fun s' hs' => by
      have hne : Ident.unnamed s'.1 ≠ .unnamed u := fun e =>
        hu_not (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) hs')
      rw [setShrCancelBot, State.set_ne Ω_fin _ hne]
      exact hfresh_fin s' (.tail _ hs')
    exact ih hnodup' hfresh' hstep

theorem stateRelMEnv_foldl_setShrCancelBot {Ω_fin : State}
    {ss : List (Unnamed × Loan × Ty)} (ρ : HLLCEnv)
    (hnodup : (ss.map (·.1)).Nodup)
    (hfresh_fin : ∀ s ∈ ss, Ω_fin (.unnamed s.1) = Option.none) :
    ∃ ρ_out,
      StateRelMEnv 0 { Ω := ss.foldl setShrCancelBot Ω_fin, ρ := ρ } { Ω := Ω_fin, ρ := ρ_out } ∧
      (∀ σ, ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
      (∀ b, ρ_out.lookup? (backVar b) = ρ.lookup? (backVar b)) := by
  induction ss generalizing Ω_fin with
  | nil => exact ⟨ρ, .refl _, fun _ => rfl, fun _ => rfl⟩
  | cons s ss ih =>
    rcases s with ⟨u, ℓ, τ⟩
    obtain ⟨hu_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hfresh' : ∀ s' ∈ ss, (setShrCancelBot Ω_fin (u, ℓ, τ)) (.unnamed s'.1) = Option.none := fun s' hs' => by
      have hne : Ident.unnamed s'.1 ≠ .unnamed u := fun e =>
        hu_not (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) hs')
      rw [setShrCancelBot, State.set_ne Ω_fin _ hne]
      exact hfresh_fin s' (.tail _ hs')
    obtain ⟨ρ_mid, hrel₁, hsym₁, hback₁⟩ := ih hnodup' hfresh'
    have hbot := StateRelMEnv.of_set_bot (S := { Ω := setShrCancelBot Ω_fin (u, ℓ, τ), ρ := ρ_mid })
      rfl (hfresh_fin _ (.head ss))
    exact ⟨ρ_mid.erase (anonVar u), hrel₁.trans₀ hbot,
      fun σ' => (by simp [(anonVar_ne_symVar u σ').symm] : (ρ_mid.erase (anonVar u)).lookup? (symVar σ') = _).trans (hsym₁ σ'),
      fun b => (by simp [(anonVar_ne_backVar u b).symm] : (ρ_mid.erase (anonVar u)).lookup? (backVar b) = _).trans (hback₁ b)⟩

theorem State.FreshLoan.foldl_setShrCancelBot {Ω : State} {ℓ : Loan} (ss : List (Unnamed × Loan × Ty))
    (hf : Ω.FreshLoan ℓ) : (ss.foldl setShrCancelBot Ω).FreshLoan ℓ := by
  induction ss generalizing Ω with
  | nil => exact hf
  | cons _ _ ih => exact ih hf.of_set_bot

theorem State.FreshLoan.foldl_setMutCancelBot {Ω : State} {ℓ : Loan} (ts : List (Unnamed × SymId × Loan × Ty))
    (hf : Ω.FreshLoan ℓ) : (ts.foldl setMutCancelBot Ω).FreshLoan ℓ := by
  induction ts generalizing Ω with
  | nil => exact hf
  | cons _ _ ih => exact ih hf.of_set_bot

theorem State.updateAbsVals_idem (Ω : State) (a : AbsId) (v₁ v₂ : List Val) :
    (Ω.updateAbsVals a v₁).updateAbsVals a v₂ = Ω.updateAbsVals a v₂ := by
  refine State.ext (fun _ => rfl) ?_
  simp only [State.updateAbsVals, List.map_map]
  apply List.map_congr_left
  intro B _
  simp only [Function.comp_apply]
  by_cases h : B.absId == a <;> simp [h]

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

theorem endShrCancelBors_loop {Ω_base : State} {B₀ : RegionAbs}
    {ts : List (Unnamed × SymId × Loan × Ty)} {ss : List (Unnamed × Loan × Ty)} (ρ : HLLCEnv)
    (hnodup_ss : (ss.map (·.1)).Nodup)
    (hshr : ∀ s ∈ ss, ∃ v, .loanShr s.2.1 v ∈ B₀.vals)
    (hfresh_ss : ∀ s ∈ ss, (ts.foldl setMutCancelBor Ω_base) (.unnamed s.1) = Option.none)
    (hB₀ : Ω_base.findAbs? B₀.absId = some B₀) :
    IsEndAbsOrLoanSeq
      { Ω := ss.foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base), ρ := ρ }
      { Ω := ts.foldl setMutCancelBor (ss.foldl setShrCancelBot Ω_base), ρ := ρ } := by
  induction ss generalizing Ω_base with
  | nil => exact .refl _
  | cons s ss ih =>
    rcases s with ⟨u, ℓ, τ⟩
    obtain ⟨hu_not_ss, hnodup_ss'⟩ := List.nodup_cons.mp hnodup_ss
    have hf_ts := hfresh_ss (u, ℓ, τ) (.head ss)
    have hu_not_ts : u ∉ ts.map (·.1) := not_mem_of_foldl_setMutCancelBor_none hf_ts
    obtain ⟨v_s, hv_s⟩ := hshr (u, ℓ, τ) (.head ss)
    obtain ⟨pre_s, suf_s, hvals_s⟩ := List.append_of_mem hv_s
    let idx_s := pre_s.length
    have hget_s : B₀.vals[idx_s]? = some (.loanShr ℓ v_s) := by simp [hvals_s, idx_s]
    let Ω_cur := ((u, ℓ, τ) :: ss).foldl setShrCancelBor (ts.foldl setMutCancelBor Ω_base)
    have hcur_abs : Ω_cur.findAbs? B₀.absId = some B₀ := by
      simp only [State.findAbs?, Ω_cur, foldl_setShrCancelBor_abs, foldl_setMutCancelBor_abs]; exact hB₀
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
    have hfresh_ss' : ∀ s' ∈ ss, (ts.foldl setMutCancelBor Ω_base') (.unnamed s'.1) = Option.none := fun s' hs' => by
      have hne : Ident.unnamed s'.1 ≠ .unnamed u := fun e =>
        hu_not_ss (Ident.unnamed.inj e ▸ List.mem_map_of_mem (f := (·.1)) hs')
      rw [← foldl_setMutCancelBor_set_not_mem ts Ω_base (.bot (.ref 0 τ)) hu_not_ts, State.set_ne _ _ hne]
      exact hfresh_ss s' (.tail _ hs')
    exact .trans (.shrResBor (S := { Ω := Ω_cur, ρ := ρ }) hstep_shr)
      (ih hnodup_ss' (fun s' hs' => hshr s' (.tail _ hs')) hfresh_ss' hB₀)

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

theorem stripLoansInAbs_reorg_aux (n : Nat) :
    ∀ {a : AbsId} {S : EnvState} {A : RegionAbs},
      (A.vals.flatMap Val.allLoansShr).length = n →
      S.findAbs? a = some A →
      S.UniqueAbsAt a →
      (A.vals.flatMap Val.allLoansShr).Nodup →
      (∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (S.Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) →
      ReorgEnv .llbcPlus S (S.stepTo (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)) S.ρ) := by
  induction n with
  | zero =>
    intro a S A hlen hA huniq _ _
    have hall := List.flatMap_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen)
    have hId : A.absId = a := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hmap_eq : A.vals.map Val.stripLoansShr = A.vals := by
      have haux : ∀ l : List Val, (∀ w ∈ l, w.allLoansShr = []) → l.map Val.stripLoansShr = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons x xs ihx =>
          simp [Val.stripLoansShr_eq_self_of_allLoansShr_nil (hl x (.head _)),
            ihx (fun w hw => hl w (.tail _ hw))]
      exact haux A.vals hall
    have hA_Ω : S.Ω.findAbs? A.absId = some A := hId ▸ hA
    rw [hmap_eq, ← hId, State.updateAbsVals_self_of_findAbs? hA_Ω (hId ▸ huniq)]
    exact .none
  | succ n ih =>
    intro a S A hlen hA huniq hnodup hfresh
    have hne_all : A.vals.flatMap Val.allLoansShr ≠ [] := fun e => by simp [e] at hlen
    have hex_w : ∃ w ∈ A.vals, w.allLoansShr ≠ [] := by
      apply Classical.byContradiction; intro hno; apply hne_all
      exact List.flatMap_eq_nil_iff.mpr fun w hw => Classical.byContradiction fun hne => hno ⟨w, hw, hne⟩
    obtain ⟨w, hw_mem, hw_ne⟩ := hex_w
    obtain ⟨pre, suf, hvals_eq⟩ := List.append_of_mem hw_mem
    let idx := pre.length
    have hget : A.vals[idx]? = some w := by simp [hvals_eq, idx]
    obtain ⟨vh, ℓ, u, w', hlook_vh, hupd_vh⟩ := Val.exists_lookup_loanShr_of_allLoansShr_ne_nil hw_ne
    obtain ⟨hstrip_eq, hperm_w⟩ := Val.update_loanShr_invariants hlook_vh hupd_vh
    have hperm_all := List.flatMap_set_perm Val.allLoansShr hget hperm_w
    obtain ⟨hf_rem_ℓ, hf_strip_ℓ⟩ := hfresh ℓ (hperm_all.mem_iff.mpr (.head _))
    obtain ⟨hℓ_not_rest, hnodup'⟩ := List.nodup_cons.mp (hperm_all.nodup_iff.mp hnodup)
    let h_s := (Hole.abs a idx).append vh
    have hroot : h_s.root.absId? = some a := by simp [h_s, Hole.root_append, Hole.root, HoleRoot.absId?]
    have hlook₀ : S.Ω.lookup (.abs a idx) = some w := by simp [State.lookup, EnvState.findAbs?] at hA ⊢; simp [hA, hget]
    have hlook : S.lookup h_s = some (.loanShr ℓ u) := by
      change S.Ω.lookup h_s = _; rw [State.lookup_append hlook₀]; exact hlook_vh
    let vals' := A.vals.set idx w'
    let Ω₁ := S.Ω.updateAbsVals a vals'
    have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hget).1
    have hupd₀ : S.Ω.update (.abs a idx) w' = some Ω₁ := by
      simp [State.update, EnvState.findAbs?] at hA ⊢; simp [hA, hlt, Ω₁, vals']
    have hupd : S.Ω.update h_s u = some Ω₁ := by rw [State.update_append hlook₀ vh hupd_vh]; exact hupd₀
    have hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, Val.containsLoan_of_containsBorrowShrRes hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq hA _ hB heq; subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rw [← Val.stripLoansShr_containsBorrowShrRes] at hzc
          have hcon := Val.containsLoan_of_containsBorrowShrRes hzc
          rw [hf_strip_ℓ z.stripLoansShr (List.mem_map_of_mem hz)] at hcon; cases hcon
        · exact hf_rem_ℓ (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩,
            let ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
            List.any_eq_true.mpr ⟨z, hz, Val.containsLoan_of_containsBorrowShrRes hzc⟩⟩)
    have hId : A.absId = a := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hA₁ : Ω₁.findAbs? a = some { A with vals := vals' } := by
      simpa [hId] using State.findAbs?_updateAbsVals_self hA vals'
    have huniq₁ : Ω₁.UniqueAbsAt a := (State.uniqueAbsAt_updateAbsVals S.Ω a vals' a).mpr huniq
    have hrem₁ : Ω₁.removeAbs a = S.Ω.removeAbs a := State.removeAbs_updateAbsVals_self S.Ω a vals'
    have hmap_eq : vals'.map Val.stripLoansShr = A.vals.map Val.stripLoansShr :=
      List.map_set_eq_of_eq Val.stripLoansShr hget hstrip_eq
    have hfresh₁_ℓ : Ω₁.FreshLoan ℓ := by
      rintro (⟨id', z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf_rem_ℓ (Or.inl ⟨id', z, hg, hc⟩)
      · by_cases heq : B.absId = a
        · have hBeq := uniqueAbsAt_eq_of_findAbs huniq₁ hA₁ B hB heq; subst hBeq
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
          rcases (Bool.or_eq_true _ _).mp (Val.containsLoan_eq_or_stripLoansShr z ℓ ▸ hzc) with hls | hst
          · exact hℓ_not_rest (List.mem_flatMap.mpr ⟨z, hz, Val.mem_allLoansShr_iff.mpr hls⟩)
          · rw [hf_strip_ℓ z.stripLoansShr (hmap_eq ▸ List.mem_map_of_mem hz)] at hst; cases hst
        · exact hf_rem_ℓ (Or.inr ⟨B, by rw [← hrem₁]; exact List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩)
    have hlen' : (vals'.flatMap Val.allLoansShr).length = n := by
      have hp_len := hperm_all.length_eq
      dsimp only [vals']
      simp only [List.length_cons, hlen] at hp_len
      omega
    have huniq_s : h_s.UniqueAbsIn S.Ω := by simp [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, hroot]; exact huniq
    have hrest := ih (S := S.stepTo Ω₁ S.ρ) hlen' hA₁ huniq₁ hnodup' (fun ℓ' hℓ' => by
      obtain ⟨hf_r, hf_s⟩ := hfresh ℓ' (hperm_all.mem_iff.mpr (.tail _ hℓ'))
      exact ⟨by dsimp [EnvState.stepTo]; exact hrem₁.symm ▸ hf_r, hmap_eq.symm ▸ hf_s⟩)
    dsimp only [EnvState.stepTo] at hrest
    rw [State.updateAbsVals_idem, hmap_eq] at hrest
    exact .seq (.endSharedLoan hlook hnoBor hupd (fun _ => hfresh₁_ℓ) huniq_s) hrest

theorem IsEndAbsWithLoans.exists_of_wf {a : AbsId} {S : EnvState} {Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS : S.WF)
    (hA : S.findAbs? a = some A)
    (huniq : S.UniqueAbsAt a)
    (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω' pairs shrPairs)
    (hnodup : (A.vals.flatMap Val.allLoansShr).Nodup)
    (hfresh : ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (S.Ω.removeAbs a).FreshLoan ℓ ∧
      ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    ∃ ρ', ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ pairs shrPairs ρ' ∧
      IsEndAbsWithLoans a S (S.stepTo Ω' ρ') := by
  have hS_st := (stripLoansInAbs_reorg_aux _ rfl hA huniq hnodup hfresh).preserves_wf hS
  have hId : A.absId = a := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
  let A_st : RegionAbs := { absId := a, regions := A.regions, vals := A.vals.map Val.stripLoansShr }
  have hA_st : (S.stepTo (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)) S.ρ).findAbs? A_st.absId =
      some A_st := by
    dsimp only [EnvState.findAbs?, EnvState.stepTo, A_st]
    simpa [hId] using State.findAbs?_updateAbsVals_self hA (A.vals.map Val.stripLoansShr)
  have hrem_st : (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)).removeAbs a = S.Ω.removeAbs a :=
    State.removeAbs_updateAbsVals_self S.Ω a _
  obtain ⟨ρ', happly⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_st hA_st
    (by dsimp [EnvState.stepTo, A_st]; rwa [hrem_st])
  dsimp only [EnvState.stepTo, A_st] at happly; rw [hrem_st] at happly
  exact ⟨ρ', happly, CanEndAbsWithLoans.to_isEndAbsWithLoans ⟨hA, huniq, hrel, happly, hnodup, hfresh⟩⟩

theorem CanEndAbsWithLoans.exists_min_rel {a : AbsId} {S : EnvState} {Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
    (hS : S.WF)
    (hA : S.findAbs? a = some A)
    (huniq : S.UniqueAbsAt a)
    (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω' pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ pairs shrPairs ρ')
    (hnodup : (A.vals.flatMap Val.allLoansShr).Nodup)
    (hfresh : ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (S.Ω.removeAbs a).FreshLoan ℓ ∧
      ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false)
    (bound : Nat) :
    ∃ Ω'_min p_min sp_min ρ'_min,
      ReleaseAbsValsMin bound (S.Ω.removeAbs a) (A.vals.map Val.stripLoansShr) Ω'_min p_min sp_min ∧
      ApplyReleaseAbsValsEnv (S.Ω.removeAbs a) a S.ρ p_min sp_min ρ'_min ∧
      (S.stepTo Ω'_min ρ'_min).WF ∧
      StateRelMEnv 0 (S.stepTo Ω'_min ρ'_min) (S.stepTo Ω' ρ') := by
  have hS_st := (stripLoansInAbs_reorg_aux _ rfl hA huniq hnodup hfresh).preserves_wf hS
  have hId : A.absId = a := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
  let A_st : RegionAbs := { absId := a, regions := A.regions, vals := A.vals.map Val.stripLoansShr }
  have hA_st : (S.stepTo (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)) S.ρ).findAbs? A_st.absId =
      some A_st := by
    dsimp only [EnvState.findAbs?, EnvState.stepTo, A_st]
    simpa [hId] using State.findAbs?_updateAbsVals_self hA (A.vals.map Val.stripLoansShr)
  have huniq_st : (S.stepTo (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)) S.ρ).UniqueAbsAt A_st.absId :=
    (State.uniqueAbsAt_updateAbsVals S.Ω a _ a).mpr huniq
  have hrem_st : (S.Ω.updateAbsVals a (A.vals.map Val.stripLoansShr)).removeAbs a = S.Ω.removeAbs a :=
    State.removeAbs_updateAbsVals_self S.Ω a _
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, happly_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_st hA_st huniq_st
      (by dsimp [EnvState.stepTo, A_st]; rwa [hrem_st])
      (by dsimp [EnvState.stepTo, A_st]; rwa [hrem_st]) bound
  dsimp only [EnvState.stepTo, A_st] at hmin happly_min hrel_min; rw [hrem_st] at hmin happly_min
  have hwf_min := (CanEndAbsWithLoans.to_isEndAbsWithLoans
    ⟨hA, huniq, hmin.to_releaseAbsValsHLLC, happly_min, hnodup, hfresh⟩).toReorg.preserves_wf hS
  exact ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, happly_min, hwf_min, hrel_min⟩

theorem canEnd_A₁_invariants {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs}
    {v₀ v₁ : List Val} {scs mcs : List (Loan × Ty)}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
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
    (hrel_m : ReleaseAbsValsHLLC ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId)
      (A_m.vals.map Val.stripLoansShr) Ω'_r pairs shrPairs)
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

theorem flatMap_map_stripLoansShr_activeBorrowsMutTyped (vs : List Val) :
    (vs.map Val.stripLoansShr).flatMap Val.activeBorrowsMutTyped = vs.flatMap Val.activeBorrowsMutTyped := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- `IsEndAbsWithLoans` commutes across `StateRelEnv.mergeAbs` (with `MergeAbsSameTy`)
    when `a = A_m.absId`. -/
theorem endAbsWithLoans_comm_mergeAbs_same_ty {S_l S'_r : EnvState} {A₀ A₁ A_m : RegionAbs} {a : AbsId}
    (hS_l : S_l.SemWF [])
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsSameTy A₀ A₁ A_m)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : a = A_m.absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m)
        (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ)) S'_r) :
    ∃ S'_l, IsEndAbsOrLoanSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let Ω_rem := (S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId
  let S_r : EnvState := S_l.stepTo (Ω_rem.pushAbs A_m) (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ)
  have hS_r_wf : S_r.WF :=
    (StateRelEnv.mergeAbs hA₀ hA₁ hne (.mk hmerge.to_mergeAbs) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l.wf
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, huniq_r, hrel_vals, happly_vals, hnodup_m, hfresh_m⟩
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin_push, happly_min_push, hS'_min_wf, hrel_min⟩ :=
    CanEndAbsWithLoans.exists_min_rel hS_r_wf hA huniq_r hrel_vals happly_vals hnodup_m hfresh_m
      (max (S_l.Ω.removeAbs A₁.absId).maxSym Ω_rem.maxSym)
  dsimp only [EnvState.findAbs?, EnvState.stepTo] at hA
  rw [hEq_m, State.findAbs?_pushAbs_self hfreshAbs] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq : (Ω_rem.pushAbs A_m).removeAbs a = Ω_rem := hEq_m ▸ State.removeAbs_pushAbs_self hfreshAbs
  dsimp only [S_r, EnvState.stepTo] at hmin_push happly_min_push hfresh_m
  rw [hrem_eq] at hmin_push happly_min_push hfresh_m
  rw [hEq_m] at happly_min_push
  obtain ⟨v₀, v₁, scs, mcs, hm, hp₀, hp₁, hshr⟩ := hmerge.decompose
  obtain ⟨hnodup_A₁, hfresh_A₁⟩ :=
    canEnd_A₁_invariants hA₀ huniq₀ hm hp₀ hp₁ hshr hnoDupMut hmin_push.to_releaseAbsValsHLLC hnodup_m hfresh_m
  have hm_strip : A_m.vals.map Val.stripLoansShr = v₀.map Val.stripLoansShr ++ v₁.map Val.stripLoansShr := by
    rw [hm, List.map_append]
  obtain ⟨Ω_m0, p₀, p₁, sp₀, sp₁, hp_eq, hsp_eq, hmin₀_o, hmin₁_o⟩ :=
    ReleaseAbsValsMin.append_iff.mp (hm_strip ▸ hmin_push)
  subst hp_eq; subst hsp_eq
  obtain ⟨Ω_mid_min, hmin₁, hmin₀⟩ := hmin₀_o.comm_append hmin₁_o
  let Ω_mid_l : State := { Ω_mid_min with abs := (S_l.Ω.removeAbs A₁.absId).abs }
  have hmin₁_l : ReleaseAbsValsMin _ (S_l.Ω.removeAbs A₁.absId) (v₁.map Val.stripLoansShr) Ω_mid_l p₁ sp₁ :=
    hmin₁.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  obtain ⟨ts, hrel₁_mcs, hmap_ts, hnodup_ts, hfresh_ts⟩ :=
    hmin₁_l.to_releaseAbsValsHLLC.append_mutCancels Ω'_min mcs
  obtain ⟨ss, hrel₁_all, hmap_ss, hnodup_ss, hfresh_ss⟩ :=
    hrel₁_mcs.append_shrCancels Ω'_min scs
  have hp₁_strip : (A₁.vals.map Val.stripLoansShr).Perm
      (v₁.map Val.stripLoansShr ++ mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) ++
        scs.map (fun p => .borrowShr p.1 p.2)) := by
    have hms : (scs.map (fun p : Loan × Ty => Val.borrowShr p.1 p.2)).map Val.stripLoansShr =
        scs.map (fun p => Val.borrowShr p.1 p.2) := by rw [List.map_map]; rfl
    have hmm : (mcs.map (fun p : Loan × Ty => Val.borrowMut p.1 (.ignored p.2))).map Val.stripLoansShr =
        mcs.map (fun p => .borrowMut p.1 (.ignored p.2)) := by rw [List.map_map]; rfl
    have hp := hp₁.map Val.stripLoansShr
    simp only [List.map_append, hms, hmm, List.append_assoc] at hp ⊢
    exact hp.trans (List.Perm.append_left _ List.perm_append_comm)
  obtain ⟨p_A₁, sp_A₁, hp_A₁, _, hrel_A₁⟩ := ReleaseAbsValsHLLC.of_perm hp₁_strip hrel₁_all
  obtain ⟨ρ₁_l, happly_A₁, hEnd_A₁⟩ := IsEndAbsWithLoans.exists_of_wf hS_l.wf hA₁ huniq₁ hrel_A₁ hnodup_A₁ hfresh_A₁
  have hS₁_wf := hEnd_A₁.toReorg.preserves_wf hS_l.wf
  have hAm_noLoans : A_m.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (fun ℓ =>
      (Val.stripLoansShr_containsLoanMut w ℓ).symm.trans
        (hmin_push.to_releaseAbsValsHLLC.containsLoanMut_false_of_mem (List.mem_map_of_mem hw) ℓ)))
  have hA₁_noLoans : A₁.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (fun ℓ =>
      (Val.stripLoansShr_containsLoanMut w ℓ).symm.trans
        (hrel_A₁.containsLoanMut_false_of_mem (List.mem_map_of_mem hw) ℓ)))
  have hA₀_mem := (State.mem_abs_of_findAbs? hA₀).1
  have hA₁_mem := (State.mem_abs_of_findAbs? hA₁).1
  obtain ⟨f₀, hlk₀, hf₀⟩ := hS_l.abs_wt A₀ hA₀_mem
  obtain ⟨f₁, hlk₁, hf₁⟩ := hS_l.abs_wt A₁ hA₁_mem
  obtain ⟨f_m, bvs₁, bvs₀, hlk_m, hbvs₁, hbvs₀, hp₁_ev, hp₀_ev, hfm_ev⟩ :=
    applyMergeAbsHLLC_eval_unit hAm_noLoans hA₁_noLoans hS_l.wf.no_tmp hlk₀ hlk₁ hf₀ hf₁
  obtain ⟨hback_A₁, hsym_A₁_not, hsym_A₁_mem⟩ := happly_A₁.eval_lookup_sym_back hlk₁ hp₁_ev
  obtain ⟨hback_r, hsym_r_not, hsym_r_mem⟩ := happly_min_push.eval_lookup_sym_back hlk_m hfm_ev
  have hB₀_mid : Ω_mid_l.findAbs? A₀.absId = some A₀ := by
    change (S_l.Ω.removeAbs A₁.absId).findAbs? A₀.absId = some A₀; rwa [State.findAbs?_removeAbs_ne S_l.Ω hne]
  have hshr_ss : ∀ s ∈ ss, ∃ v, .loanShr s.2.1 v ∈ A₀.vals := fun s hs => by
    obtain ⟨v, hv⟩ := hshr s.2 (hmap_ss ▸ List.mem_map_of_mem (f := (·.2)) hs)
    exact ⟨v, hp₀.mem_iff.mpr (List.mem_append_left _ hv)⟩
  have hseq_shr := endShrCancelBors_loop ρ₁_l hnodup_ss hshr_ss (fun s hs => (hfresh_ss s hs).1) hB₀_mid
  have hS₁_shr_wf := hseq_shr.toReorg.preserves_wf hS₁_wf
  have hlen₀ : bvs₀.length = A₀.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hbvs₀.length_eq
  have hlen₁ : bvs₁.length = A₁.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hbvs₁.length_eq
  have hrem_mid : Ω_mid_l.removeAbs A₀.absId = Ω_mid_min := State.ext (fun _ => rfl) (by
    change ((S_l.Ω.removeAbs A₁.absId).removeAbs A₀.absId).abs = _
    rw [State.removeAbs_comm]; exact hmin₁.to_releaseAbsValsHLLC.abs_eq.symm)
  have hp₀_ts : A₀.vals.Perm (ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) ++ v₀) := by
    have h1 : mcs.map (fun p => Val.loanMut p.1 p.2) = ts.map (fun t => .loanMut t.2.2.1 t.2.2.2) := by
      rw [← hmap_ts, List.map_map]; rfl
    exact (h1 ▸ hp₀).trans List.perm_append_comm
  have ht_not_ss : ∀ t ∈ ts, t.1 ∉ ss.map (·.1) := fun t ht hm => by
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    exact not_mem_of_foldl_setMutCancelBor_none (hfresh_ss s hs).1 (heq ▸ List.mem_map_of_mem ht)
  have ht_sym : ∀ t ∈ ts, ρ₁_l.lookup? (symVar t.2.1) =
      some (lookupLoanVal (A₁.borrowsMutTyped.zip bvs₁) (t.2.2.1, eraseTySharp t.2.2.2)) := fun ⟨u, σ, ℓ, τ⟩ ht => by
    have hm_pA₁ : (u, σ, τ) ∈ p_A₁ := hp_A₁.mem_iff.mpr
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Unnamed × SymId × Loan × Ty => (t.1, t.2.1, t.2.2.2)) ht))
    obtain ⟨ℓ', hget', _, hlk'⟩ := hsym_A₁_mem hrel_A₁
      (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; exact hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₁_mem)
      (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; exact hlen₁) hm_pA₁
    rw [foldl_setShrCancelBor_apply_not_mem ss _ (ht_not_ss _ ht),
        foldl_setMutCancelBor_apply_mem_nodup Ω_mid_l hnodup_ts ht] at hget'
    injection hget' with hEq; cases hEq
    simpa [flatMap_map_stripLoansShr_activeBorrowsMutTyped, RegionAbs.borrowsMutTyped] using hlk'
  obtain ⟨Ω_base_fin, A₀_fin, ρ_mid, f₀_fin, hseq_mut, hid_fin, hbmt_fin, hB_fin, huniq_fin, hrem_fin,
      hp_fin, _, hlk_mid, hne_mid, _, hev₀_fin⟩ :=
    endMutCancelBors_loop (Ω_base := ss.foldl setShrCancelBot Ω_mid_l)
      (Ω_rem_cur := ss.foldl setShrCancelBot Ω_mid_min) (ρ_cur := ρ₁_l) (f_cur := f₀) hnodup_ts
      (by simp only [State.findAbs?, foldl_setShrCancelBot_abs]; exact hB₀_mid)
      (by simpa [State.UniqueAbsAt, foldl_setShrCancelBot_abs] using huniq₀.removeAbs A₁.absId)
      (by rw [foldl_setShrCancelBot_removeAbs, hrem_mid]) hp₀_ts
      (hS_l.wf.wf_Ω.nodup_loansMutTyped hA₀_mem) hS₁_wf.no_tmp
      ((hback_A₁ A₀.absId).trans (by simp [mt backVar_inj.mp hne, hlk₀])) hf₀ hbvs₀ hp₀_ev
      (fun _ _ => lookupLoanVal_hasType hbvs₁ _) ht_sym
  have ht_fresh_shr : ∀ t ∈ ts, (ss.foldl setShrCancelBot Ω'_min) (.unnamed t.1) = Option.none := fun t ht => by
    rw [foldl_setShrCancelBot_apply_not_mem ss _ (ht_not_ss t ht)]; exact (hfresh_ts t ht).2
  have hrel₀_bot := (hmin₀.to_releaseAbsValsHLLC.foldl_setShrCancelBot hnodup_ss (fun s hs => (hfresh_ss s hs).2)).foldl_setMutCancelBot_snoc_sym hnodup_ts ht_fresh_shr
  have hp_fin_strip : (A₀_fin.vals.map Val.stripLoansShr).Perm
      (v₀.map Val.stripLoansShr ++ ts.map (fun t => .sym t.2.1 t.2.2.2)) := by
    have hms : (ts.map (fun t : Unnamed × SymId × Loan × Ty => Val.sym t.2.1 t.2.2.2)).map Val.stripLoansShr =
        ts.map (fun t => .sym t.2.1 t.2.2.2) := by rw [List.map_map]; rfl
    simpa only [List.map_append, hms] using hp_fin.map Val.stripLoansShr
  obtain ⟨p_A₀, sp_A₀, hp_A₀, _, hrel_A₀_bot⟩ := ReleaseAbsValsHLLC.of_perm hp_fin_strip hrel₀_bot
  have hrel_A₀ : ReleaseAbsValsHLLC (Ω_base_fin.removeAbs A₀_fin.absId) (A₀_fin.vals.map Val.stripLoansShr)
      (ts.foldl setMutCancelBot (ss.foldl setShrCancelBot Ω'_min)) p_A₀ sp_A₀ := by rwa [hid_fin, hrem_fin]
  have hS_mid_wf := hseq_mut.toReorgEnv.preserves_wf hS₁_shr_wf
  have hp_all₀ : (A₀_fin.vals.flatMap Val.allLoansShr).Perm (v₀.flatMap Val.allLoansShr) := by
    have hnil_ts : (ts.map (fun t : Unnamed × SymId × Loan × Ty => Val.sym t.2.1 t.2.2.2)).flatMap Val.allLoansShr = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    simpa only [List.flatMap_append, hnil_ts, List.append_nil] using List.Perm.flatMap_perm Val.allLoansShr hp_fin
  have hnodup_A₀_fin : (A₀_fin.vals.flatMap Val.allLoansShr).Nodup :=
    hp_all₀.nodup_iff.mpr (nodup_append_parts (by simpa only [hm, List.flatMap_append] using hnodup_m)).1
  have hfresh_A₀_fin : ∀ ℓ ∈ A₀_fin.vals.flatMap Val.allLoansShr,
      (Ω_base_fin.removeAbs A₀_fin.absId).FreshLoan ℓ ∧
      ∀ w ∈ A₀_fin.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := fun ℓ hℓ => by
    have hℓ_v₀ := hp_all₀.subset hℓ
    obtain ⟨hf_rem, hf_strip⟩ := hfresh_m ℓ (by rw [hm, List.flatMap_append]; exact List.mem_append_left _ hℓ_v₀)
    have hf_mid : Ω_mid_min.FreshLoan ℓ := ReleaseAbsValsMin.freshLoan hmin₁
      (fun w hw => hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_right _ hw)) hf_rem
    refine ⟨by rw [hid_fin, hrem_fin]; exact (hf_mid.foldl_setShrCancelBot ss).foldl_setMutCancelBot ts, fun w hw => ?_⟩
    rcases List.mem_append.mp (hp_fin_strip.subset hw) with hw₀ | hwt
    · exact hf_strip w (by rw [hm, List.map_append]; exact List.mem_append_left _ hw₀)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hwt; rfl
  obtain ⟨ρ₂_l, happly_A₀, hEnd_A₀⟩ :=
    IsEndAbsWithLoans.exists_of_wf hS_mid_wf (hid_fin ▸ hB_fin) (hid_fin ▸ huniq_fin) hrel_A₀ hnodup_A₀_fin hfresh_A₀_fin
  have hA₀_fin_noLoans : A₀_fin.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (fun ℓ =>
      (Val.stripLoansShr_containsLoanMut w ℓ).symm.trans
        (hrel_A₀.containsLoanMut_false_of_mem (List.mem_map_of_mem hw) ℓ)))
  have hev₀_unit : EvalPureHLLC (.app (.val f₀_fin) (.val (.lit .unit))) (some (mkTupleVal bvs₀)) := by
    simpa [hA₀_fin_noLoans, mkTupleVal] using hev₀_fin
  obtain ⟨hback_A₀, hsym_A₀_not, hsym_A₀_mem⟩ := happly_A₀.eval_lookup_sym_back (hid_fin ▸ hlk_mid) hev₀_unit
  obtain ⟨ρ₂_m, hrel_mbots, hsym_mbots, hback_mbots⟩ :=
    stateRelMEnv_foldl_setMutCancelBot ρ₂_l hnodup_ts ht_fresh_shr
  obtain ⟨ρ₃_l, hrel_sbots, hsym_sbots, hback_sbots⟩ :=
    stateRelMEnv_foldl_setShrCancelBot ρ₂_m hnodup_ss (fun s hs => (hfresh_ss s hs).2)
  have hrel_bots := hrel_mbots.trans₀ hrel_sbots
  have hsym_bots : ∀ σ, ρ₃_l.lookup? (symVar σ) = ρ₂_l.lookup? (symVar σ) := fun σ => (hsym_sbots σ).trans (hsym_mbots σ)
  have hback_bots : ∀ b, ρ₃_l.lookup? (backVar b) = ρ₂_l.lookup? (backVar b) := fun b => (hback_sbots b).trans (hback_mbots b)
  have hS₃_wf := hrel_bots.preserves_wf (hEnd_A₀.toReorg.preserves_wf hS_mid_wf)
  have hAm_mem : A_m ∈ S_r.Ω.abs := by simp [S_r, EnvState.stepTo, State.pushAbs]
  have heq_min : StateRelMEnv 0 { Ω := Ω'_min, ρ := ρ₃_l } { Ω := Ω'_min, ρ := ρ'_min } := by
    refine mergeAbs_reconcile_stateRelMEnv (ρ_base := S_l.ρ) (bvs₁ := bvs₁) hmin₀ (hm_strip ▸ hmin_push) hS₃_wf hS'_min_wf hlen₀
      (hS_r_wf.wf_Ω.nodup_borrowsMutTyped hAm_mem)
      (hS_l.wf.wf_Ω.nodup_borrowsMutTyped_append hA₀_mem hA₁_mem hne) ?_ ?_ ?_ ?_ ?_ ?_
    · intro B hB
      have hB_rem : B ∈ Ω_rem.abs := hmin_push.to_releaseAbsValsHLLC.abs_eq ▸ hB
      have hne₀ : B.absId ≠ A₀.absId := fun e => by
        have h1 : B ∈ (S_l.Ω.removeAbs A₀.absId).abs := (List.mem_filter.mp hB_rem).1
        simp [State.removeAbs, e] at h1
      have hne₁ : B.absId ≠ A₁.absId := fun e => by simp [Ω_rem, State.removeAbs, e] at hB_rem
      have hne_m : B.absId ≠ A_m.absId := fun e => hfreshAbs ⟨B, hB_rem, e⟩
      refine ⟨?_, ?_⟩
      · rw [hback_bots, hback_A₀]
        simp only [HLLCEnv.lookup?_erase, mt backVar_inj.mp (hid_fin ▸ hne₀), ↓reduceIte]
        rw [hne_mid _ (mt backVar_inj.mp hne₀), hback_A₁]
        simp [mt backVar_inj.mp hne₁]
      · rw [hback_r]
        simp [applyMergeAbsHLLC, mt backVar_inj.mp hne_m, mt backVar_inj.mp hne₀, mt backVar_inj.mp hne₁]
    · intro σ hnot
      rw [hsym_r_not σ hnot]; simp [applyMergeAbsHLLC, symVar_ne_backVar]
    · intro u σ τ hm_all
      simpa [flatMap_map_stripLoansShr_activeBorrowsMutTyped, RegionAbs.borrowsMutTyped] using
        hsym_r_mem hmin_push.to_releaseAbsValsHLLC
          (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; exact hS_r_wf.wf_Ω.nodup_borrowsMutTyped hAm_mem)
          (by simp [flatMap_map_stripLoansShr_activeBorrowsMutTyped, RegionAbs.borrowsMutTyped]) hm_all
    · intro u σ τ hm₀
      have hm_pA₀ := hp_A₀.mem_iff.mpr hm₀
      obtain ⟨ℓ, hget_bot, hmem_fin, hlk₂⟩ := hsym_A₀_mem hrel_A₀
        (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; change (A₀_fin.borrowsMutTyped.map Prod.fst).Nodup; rw [hbmt_fin]; exact hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₀_mem)
        (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; change bvs₀.length = A₀_fin.borrowsMutTyped.length; rw [hbmt_fin]; exact hlen₀) hm_pA₀
      obtain ⟨ℓ_m, hg_m⟩ := hmin₀.to_releaseAbsValsHLLC.exists_borrowMut_of_mem_pairs hm₀
      have hu_not_ts : u ∉ ts.map (·.1) := fun hmem => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem; rw [(hfresh_ts t ht).2] at hg_m; cases hg_m
      have hu_not_ss : u ∉ ss.map (·.1) := fun hmem => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem; rw [(hfresh_ss s hs).2] at hg_m; cases hg_m
      rw [foldl_setMutCancelBot_apply_not_mem ts _ hu_not_ts, foldl_setShrCancelBot_apply_not_mem ss _ hu_not_ss] at hget_bot
      rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped] at hmem_fin hlk₂
      exact ⟨ℓ, hget_bot, hbmt_fin ▸ (hmem_fin : _ ∈ A₀_fin.borrowsMutTyped),
        (hsym_bots σ).trans (by change _ = some (lookupLoanVal (A₀_fin.borrowsMutTyped.zip bvs₀) _) at hlk₂; rwa [hbmt_fin] at hlk₂)⟩
    · intro u σ τ hm₁
      have hm_pA₁ := hp_A₁.mem_iff.mpr (List.mem_append_left _ hm₁)
      obtain ⟨ℓ, hget_bor, hmem₁, hlk₁_sym⟩ := hsym_A₁_mem hrel_A₁
        (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; exact hS_l.wf.wf_Ω.nodup_borrowsMutTyped hA₁_mem)
        (by rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped]; exact hlen₁) hm_pA₁
      obtain ⟨ℓ_m, hg_m⟩ := hmin₁_l.to_releaseAbsValsHLLC.exists_borrowMut_of_mem_pairs hm₁
      have hu_not_ts : u ∉ ts.map (·.1) := fun hmem => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem; rw [(hfresh_ts t ht).1] at hg_m; cases hg_m
      have hu_not_ss : u ∉ ss.map (·.1) := fun hmem => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
        have hnone := (hfresh_ss s hs).1
        rw [foldl_setMutCancelBor_apply_not_mem ts _ hu_not_ts, hg_m] at hnone; cases hnone
      rw [foldl_setShrCancelBor_apply_not_mem ss _ hu_not_ss, foldl_setMutCancelBor_apply_not_mem ts _ hu_not_ts] at hget_bor
      rw [flatMap_map_stripLoansShr_activeBorrowsMutTyped] at hmem₁ hlk₁_sym
      have hnp₀ : ∀ u' τ', (u', σ, τ') ∉ p_A₀ := fun u' τ' h =>
        (hmin₀.to_releaseAbsValsHLLC.freshSym_of_mem_pairs (hp_A₀.mem_iff.mp h))
          (Or.inl ⟨.unnamed u, _, hg_m, by simp [Val.containsSym]⟩)
      exact ⟨ℓ, hget_bor, hmem₁, (hsym_bots σ).trans ((hsym_A₀_not σ hnp₀).trans ((hne_mid _ (symVar_ne_backVar σ _)).trans hlk₁_sym))⟩
    · intro σ hc_rem
      have hnp₀ : ∀ u' τ', (u', σ, τ') ∉ p_A₀ := fun u' τ' h =>
        (hmin_push.to_releaseAbsValsHLLC.freshSym_of_mem_pairs (List.mem_append_left p₁ (hp_A₀.mem_iff.mp h))) hc_rem
      have hnp₁ : ∀ u' τ', (u', σ, τ') ∉ p_A₁ := fun u' τ' h => by
        rcases List.mem_append.mp (hp_A₁.mem_iff.mp h) with hm₁ | hm_ts
        · exact (hmin_push.to_releaseAbsValsHLLC.freshSym_of_mem_pairs (List.mem_append_right p₀ hm₁)) hc_rem
        · exact (hrel₁_mcs.freshSym_of_mem_pairs (List.mem_append_right _ hm_ts))
            (by rcases hc_rem with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
                · exact Or.inl ⟨id, z, hg, hc⟩
                · change B ∈ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs at hB
                  rw [State.removeAbs_comm] at hB
                  exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
      rw [hsym_bots, hsym_A₀_not σ hnp₀, hne_mid _ (symVar_ne_backVar σ _), hsym_A₁_not σ hnp₁]
  exact ⟨_, .trans (.endAbs hEnd_A₁) (.trans hseq_shr (.trans hseq_mut.toEndAbsOrLoanSeq (.endAbs hEnd_A₀))),
    hrel_bots.trans₀ (heq_min.trans₀ hrel_min)⟩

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
    ∀ {Ω Ω_target : State} (ρ : HLLCEnv) {h_loan : Hole} {ℓ₀ : Loan} {v v' : Val} {ls : List Loan},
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
      (h_loan.insideAbs = Bool.true → StateRelMEnv 0 { Ω := Ω, ρ := ρ } { Ω := Ω_target, ρ := ρ }) := by
  induction n with
  | zero =>
    intro Ω Ω_target ρ h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq _ _ _ _
    have hv_eq := hstrip.eq_of_nil (List.eq_nil_of_length_eq_zero hlen)
    subst hv_eq
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd_t
    injection hupd_t with hEq; subst hEq
    exact ⟨fun _ => .refl Ω, fun _ => .refl _⟩
  | succ n ih =>
    intro Ω Ω_target ρ h_loan ℓ₀ v v' ls hlen hstrip hlook hupd_t huniq hnodup hnoMut huniqIn hbor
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
    have hrest := ih ρ hlen₁ hs₁ hlook₁_loan ((State.update_idem hupd₁_loan _).trans hupd_t)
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
      exact (StateRelMEnv.absEndSharedLoan (S_l := { Ω := Ω, ρ := ρ })
        hin_s hlook_s hnoBor_ℓ hupd_s hfresh₁ huniq_s).trans₀ (hrest.2 ht)

theorem StripLoansVal.execute_at_loanShr {Ω Ω_target : State} (ρ : HLLCEnv) {h_loan : Hole}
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
    ∃ Ω_mid, IsEndLoanNotAbsSeq Ω Ω_mid ∧
      StateRelMEnv 0 { Ω := Ω_mid, ρ := ρ } { Ω := Ω_target, ρ := ρ } := by
  have h := StripLoansVal.execute_at_loanShr_aux ls.length ρ rfl hstrip hlook hupd_t
    huniq hnodup hnoMut huniqIn hbor
  cases hin : h_loan.insideAbs with
  | false => exact ⟨Ω_target, h.1 hin, .refl _⟩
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

theorem SplitRenameVal.ty_eq {ls : List Loan} {splits : List (Loan × Loan)} {w w' : Val}
    (hs : SplitRenameVal ls splits w w') : w'.ty = w.ty := by
  induction hs <;> simp_all [Val.ty]

theorem SplitRenameVal.bindValSymsEnv_eq {ls : List Loan} {splits : List (Loan × Loan)}
    {w w' : Val} (hs : SplitRenameVal ls splits w w') (hv : HLLC.Val) (ρ : HLLCEnv) :
    bindValSymsEnv w' hv ρ = bindValSymsEnv w hv ρ := by
  induction hs generalizing hv ρ with
  | refl _ => rfl
  | left τ h ih | right τ h ih =>
    cases hv <;> simp [bindValSymsEnv, h.ty_eq, ih]
  | pair ha hb iha ihb =>
    cases hv <;> simp [bindValSymsEnv, ha.ty_eq, hb.ty_eq, iha, ihb]
  | loanShr_keep _ ih | loanShr_noop _ _ ih | loanShr_rename _ _ ih =>
    exact ih hv ρ

theorem SplitRenameVal.execute {ls_ended : List Loan} {splits : List (Loan × Loan)}
    {Ω_cur Ω_rew Ω₃ : State} (ρ : HLLCEnv) {h_loan : Hole} {ℓ_root : Loan} {w w' : Val}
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
    StateRelMEnv 0 { Ω := Ω_cur, ρ := ρ } { Ω := Ω₃, ρ := ρ } := by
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
      have hstep₁ : StateRelMEnv 0 { Ω := Ω_cur, ρ := ρ } { Ω := Ω_cur.substLoan ℓ_r ℓ_a, ρ := ρ } :=
        StateRelMEnv.substLoan (S_l := { Ω := Ω_cur, ρ := ρ }) hfs_r hvalid_a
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

theorem release_two_borrows_rel {S_base : EnvState} {Ω'_r : State} {h_first : Hole}
    {ℓ_first : Loan} {τ_first : Ty} {u_first w_sec : Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_base : S_base.WF)
    (hlook_first : S_base.Ω.lookup h_first = some (.loanShr ℓ_first u_first))
    (hty_first : EqUpToRegions u_first.ty τ_first)
    (hnot_mut : ∀ ℓ u, w_sec ≠ .borrowMut ℓ u)
    (hbacked : ∀ ℓ' τ', w_sec = .borrowShr ℓ' τ' →
      S_base.Ω.containsLoanShr ℓ' ∧
      ∀ h' u', S_base.Ω.lookup h' = some (.loanShr ℓ' u') → EqUpToRegions u'.ty τ')
    (hrel : ReleaseAbsValsHLLC S_base.Ω [.borrowShr ℓ_first τ_first, w_sec] Ω'_r pairs shrPairs) :
    pairs = [] ∧ ∃ ρ_two,
      StateRelMEnv 0 S_base (S_base.stepTo Ω'_r ρ_two) ∧
      (∀ σ, ρ_two.lookup? (symVar σ) = S_base.ρ.lookup? (symVar σ)) ∧
      (∀ b, ρ_two.lookup? (backVar b) = S_base.ρ.lookup? (backVar b)) := by
  cases hrel with
  | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
  | @sharedBorrow _ _ _ _ _ u₀ _ _ hfresh_u₀ hrest =>
    obtain ⟨hv₀?, heval₀⟩ := EvalHoleOrVal.exists_of_wf hS_base h_first
      (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook_first (by simpa [Val.containsBorrowShrRes] using hc))
    have hstep₀ : StateRelMEnv 0 S_base
        (S_base.stepTo (S_base.Ω.set (.unnamed u₀) (.borrowShr ℓ_first τ_first))
          (S_base.ρ.setOpt (anonVar u₀) hv₀?)) :=
      .freshSharedBorrow hlook_first hfresh_u₀ heval₀ hty_first
    have hsym₀ : ∀ σ, (S_base.ρ.setOpt (anonVar u₀) hv₀?).lookup? (symVar σ) = S_base.ρ.lookup? (symVar σ) :=
      fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm hv₀?
    have hback₀ : ∀ b, (S_base.ρ.setOpt (anonVar u₀) hv₀?).lookup? (backVar b) = S_base.ρ.lookup? (backVar b) :=
      fun b => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ b).symm hv₀?
    generalize hw : w_sec = w₀ at hrest
    cases hrest with
    | plain _ hnil =>
      cases hnil; exact ⟨rfl, _, hstep₀, hsym₀, hback₀⟩
    | mutBorrow _ _ _ _ _ _ => exact False.elim (hnot_mut _ _ hw)
    | @sharedBorrow _ _ ℓ' τ' _ u₁ _ _ hfresh_u₁ hnil =>
      cases hnil
      have hS₁ := hstep₀.preserves_wf hS_base
      obtain ⟨hc_base, hty_sec⟩ := hbacked ℓ' τ' hw
      obtain ⟨h', u', hlook'_base⟩ :=
        State.exists_lookup_loanShr_of_containsLoanShr hS_base.wf_Ω.allUniqueAbs hc_base
      have hlook' := lookup_set_unnamed_of_none (x := .borrowShr ℓ_first τ_first) hfresh_u₀ hlook'_base
      obtain ⟨hv₁?, heval₁⟩ := EvalHoleOrVal.exists_of_wf hS₁ h'
        (fun ℓ₂ hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
      have hstep₁ : StateRelMEnv 0
          (S_base.stepTo (S_base.Ω.set (.unnamed u₀) (.borrowShr ℓ_first τ_first))
            (S_base.ρ.setOpt (anonVar u₀) hv₀?))
          (S_base.stepTo ((S_base.Ω.set (.unnamed u₀) (.borrowShr ℓ_first τ_first)).set (.unnamed u₁) (.borrowShr ℓ' τ'))
            ((S_base.ρ.setOpt (anonVar u₀) hv₀?).setOpt (anonVar u₁) hv₁?)) :=
        .freshSharedBorrow hlook' hfresh_u₁ heval₁ (hty_sec h' u' hlook'_base)
      exact ⟨rfl, _, hstep₀.trans₀ hstep₁,
        fun σ => (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₁ σ).symm hv₁?).trans (hsym₀ σ),
        fun b => (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₁ b).symm hv₁?).trans (hback₀ b)⟩

private theorem lookup?_bindValSymsOptEnv_of_containsSym_false {w : Val} {σ : SymId}
    (hfalse : w.containsSym σ = Bool.false) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    (bindValSymsOptEnv w hv? ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  suffices ∀ hv ρ, (bindValSymsEnv w hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) by
    simp [bindValSymsOptEnv, this]
  induction w with
  | sym σ' _ =>
    intro hv ρ; simp only [Val.containsSym, beq_eq_false_iff_ne] at hfalse
    simp [bindValSymsEnv, HLLCEnv.lookup?_set, mt symVar_inj.mp hfalse]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse
    intro hv ρ; cases hv <;> simp [bindValSymsEnv, ih₀ hfalse.1, ih₁ hfalse.2]
  | left _ _ ih | right _ _ ih =>
    intro hv ρ; cases hv <;> simp [bindValSymsEnv, ih hfalse]
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hfalse
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _; rfl

private theorem SharedReborrowVal.freshSym_of_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId} :
    (v_f.containsSym σ = Bool.true → Ω.FreshSym σ) ∧
    (v_k.containsSym σ = Bool.true → v.containsSym σ = Bool.true) := by
  induction h with
  | lit _ | borrowShr _ _ => simp [Val.containsSym]
  | sym _ hf _ _ => exact ⟨fun hc => (beq_iff_eq.mp hc) ▸ hf, id⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · exact (Bool.or_eq_true _ _).mp hc |>.elim iha.1 ihb.1
    · simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
      exact hc.imp iha.2 ihb.2

private theorem RewriteBorrowShrList.freshSym_fwd {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShrList splits Ω₁ Ω₂) {σ : SymId} (hf : Ω₁.FreshSym σ) :
    Ω₂.FreshSym σ := by
  have h1 : ∀ {ℓ₀ ℓ₁ Ωa Ωb}, RewriteBorrowShr ℓ₀ ℓ₁ Ωa Ωb → Ωa.FreshSym σ → Ωb.FreshSym σ := by
    intro _ _ _ _ hr hfa
    induction hr with
    | refl => exact hfa
    | step _ _ hupd _ ih => exact State.FreshSym.of_update ih hupd rfl
  induction h with
  | nil _ => exact hf
  | cons hstep _ ih => exact ih (h1 hstep hf)

/-- `IsEndAbsWithLoans` commutes across `StateRelEnv.reborrowSharedBorrow` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedBorrow_eq {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h τ, S_l.Ω.lookup h = some (.borrowShr ℓ τ)) → S_l.Ω.containsLoanShr ℓ)
    (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (_hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) S'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq S_l.Ω Ω'_l ∧ StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) S'_r := by
  let S_push := S_l.stepTo
    (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
    ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  have hS_push : S_push.WF :=
    (StateRelMEnv.reborrowSharedBorrow hloan hpart _hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits _hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
  have hS'_r : S'_r.WF := hstep.toReorg.preserves_wf hS_push
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, happly, _, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  dsimp only [S_push, EnvState.stepTo, EnvState.findAbs?] at hA hrel_vals happly hfresh_new
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  rw [hrem_eq] at hrel_vals happly hfresh_new
  rw [hEq] at happly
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
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ S_l.Ω.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    obtain ⟨hf₃, hstrip₁⟩ := hfresh_new ℓ' (by simp [Val.allLoansShr, hstrip_mem ℓ' hℓ'])
    have hne₀ : ℓ' ≠ ℓ₀ := by
      have hc := hstrip₁ (.borrowShr ℓ₀ v_keep.ty) (by simp [Val.stripLoansShr])
      simp only [Val.containsLoan, beq_eq_false_iff_ne] at hc; exact hc
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne hf₃).not_containsBorrowShrRes
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some S_l.Ω :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hloan)
    have hvk_b : v_keep.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.1, hvk_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr S_l.ρ hstrip
    hloan hupd_s huniq hnodupInner
    (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hrel_3 : StateRelMEnv 0 { Ω := Ω_s, ρ := S_l.ρ } { Ω := Ω₃, ρ := S_l.ρ } :=
    hrename.execute S_l.ρ hrewSplits hlook_s ((State.update_idem hupd_s _).trans hupd)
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
  have hS₃ : ({ Ω := Ω₃, ρ := S_l.ρ } : EnvState).WF :=
    hrel_3.preserves_wf (hrel_s.preserves_wf (hseq_l.toReorgEnv.preserves_wf hS_l))
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₀)
    hS₃.wf_Ω.allUniqueAbs
    (hrewSplits.containsLoanShr_fwd (State.containsLoanShr_of_lookup_val (ℓ := ℓ₀) (State.lookup_of_update hupd)
      (by simp [Val.containsLoanShr])))
  have hlook_b0 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup
      (.abs absId 0) = some (.borrowShr ℓ₀ v_keep.ty) := by
    simp only [State.lookup]
    rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) hfreshAbs_3]
    rfl
  have hty_first : EqUpToRegions u_first.ty v_keep.ty :=
    hS_push.wf_Ω.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook_first) (Or.inl hlook_b0)
  have hbacked : ∀ ℓ' τ', v_fresh.stripLoansShr = .borrowShr ℓ' τ' →
      Ω₃.containsLoanShr ℓ' ∧ ∀ h' u', Ω₃.lookup h' = some (.loanShr ℓ' u') → EqUpToRegions u'.ty τ' := by
    intro ℓ' τ' hw
    refine ⟨?_, fun h' u' hlook' => ?_⟩
    · obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' τ' (Or.inr hw)
      have hlook_step : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by
        simp [State.lookup, EnvState.lookup] at hloan ⊢; simp [hloan]
      have hc_l : S_l.Ω.containsLoanShr ℓ' :=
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
      have hupd_cl : Ω_c.update h_loan (.loanShr ℓ₀ v) = some S_l.Ω :=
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
      exact hS_push.wf_Ω.eqUpToRegions_of_loanShr_borrowShrRes
        (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook')
        (by dsimp only [S_push, EnvState.stepTo]; exact Or.inl (by rw [State.lookup_append hlook_b1]; exact hlook_vf))
  obtain ⟨rfl, ρ_two, hrel_two, hsym_two, hback_two⟩ := release_two_borrows_rel hS₃ hlook_first hty_first
    (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).2) hbacked (by simpa [Val.stripLoansShr] using hrel_vals)
  have hunit_ev : EvalPureHLLC (.app (.val (.lam (tmpVar 0) (.val (.lit .unit)))) (.val (.lit .unit)))
      (some (mkTupleVal [])) := .val (.appVal (.val 1 _) (.val 1 _) (.val 0 _))
  obtain ⟨hback_r, hsym_r, _⟩ := happly.eval_lookup_sym_back (by simp) hunit_ev
  have heq_r := by
    refine StateRelMEnv.of_wf_sym_abs ?_ (hrel_two.preserves_wf hS₃) hS'_r
      (fun σ hnot => by
        have hc₃ : Ω₃.containsSym σ :=
          (hrel_vals.containsSym_inv (Classical.not_not.mp hnot)).resolve_right (by rintro ⟨_, _, ⟨⟩⟩)
        have hnot_l : ¬ S_l.Ω.FreshSym σ := fun hf_l => by
          have hv_f := hf_l.containsSym_false_of_lookup hloan
          have hvk_f : v_keep.containsSym σ = Bool.false := by
            cases h : v_keep.containsSym σ with
            | false => rfl
            | true =>
              have hc_v := hpart.freshSym_of_containsSym_fresh.2 h
              simp [Val.containsSym, hc_v] at hv_f
          exact hrewSplits.freshSym_fwd (State.FreshSym.of_update hf_l hupd (by simpa [Val.containsSym] using hvk_f)) hc₃
        have hvf_f : v_fresh.containsSym σ = Bool.false := by
          cases h : v_fresh.containsSym σ with
          | false => rfl
          | true => exact False.elim (hnot_l (hpart.freshSym_of_containsSym_fresh.1 h))
        dsimp only [EnvState.stepTo]
        rw [hsym_two, hsym_r σ (fun _ _ h => nomatch h), HLLCEnv.lookup?_set]
        simp only [symVar_ne_backVar σ absId, ↓reduceIte]
        exact (lookup?_bindValSymsOptEnv_of_containsSym_false hvf_f _ _).symm)
      (fun B hB f₀ f₁ hf₀ hf₁ => by
        have hne_b : B.absId ≠ absId := fun e => hfreshAbs_3 ⟨B, hrel_vals.abs_eq ▸ hB, e⟩
        dsimp only [EnvState.stepTo] at hf₀ hf₁
        rw [hback_two] at hf₀
        rw [hback_r] at hf₁
        simp only [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_set, mt backVar_inj.mp hne_b, ↓reduceIte,
          bindValSymsOptEnv, HLLCEnv.lookup?_bindValSymsEnv_backVar] at hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)
    rfl
  exact ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_3.trans₀ (hrel_two.trans₀ heq_r))⟩

inductive CoarsenVal (Ω : State) : Val → Val → Prop where
  | lit (l : Lit) : CoarsenVal Ω (.lit l) (.lit l)
  | borrowShr (ℓ : Loan) (τ : Ty) : CoarsenVal Ω (.borrowShr ℓ τ) (.borrowShr ℓ τ)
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
  | lit _ | borrowShr _ _ => rfl
  | @sym v₀ _ _ hp _ _ _ =>
    rw [← Val.stripLoansShr_eq_of_isPlainVal hp, Val.stripLoansShr_allLoansShr]; rfl
  | left _ _ ih | right _ _ ih | loanShr _ ih => simp [Val.allLoansShr, ih]
  | pair _ _ _ iha ihb => simp [Val.allLoansShr, iha, ihb]

theorem CoarsenVal.noMut_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f)
    (hno : v_s.containsLoanMut ℓ = Bool.false ∧ v_s.containsBorrowMut ℓ = Bool.false) :
    v_f.containsLoanMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false := by
  induction hc with
  | lit _ | borrowShr _ _ => exact hno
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
  | lit _ | borrowShr _ _ => exact hno
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hno
  | loanShr _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨hno.1, ih hno.2⟩
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno ⊢
    exact ⟨iha hno.1, ihb hno.2⟩

theorem CoarsenVal.freshSym_of_containsSym {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) {σ : SymId} (hsym : v_f.containsSym σ = Bool.true) :
    Ω.FreshSym σ := by
  induction hc with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hsym
  | sym _ hf _ _ => exact (beq_iff_eq.mp hsym) ▸ hf
  | left _ _ ih | right _ _ ih | loanShr _ ih => exact ih hsym
  | pair _ _ _ iha ihb => exact (Bool.or_eq_true _ _).mp hsym |>.elim iha ihb

private theorem isPlainVal_findSharedLoan_none_and_noBor {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.findSharedLoan? ℓ = none ∧ v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.findSharedLoan?, Val.containsBorrowShrRes, (iha hp.1).1, (iha hp.1).2, (ihb hp.2).1, (ihb hp.2).2,
      HOrElse.hOrElse, OrElse.orElse]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

theorem CoarsenVal.containsBorrowShrRes_eq {Ω : State} {v_s v_f : Val}
    (hc : CoarsenVal Ω v_s v_f) (ℓ : Loan) :
    v_f.containsBorrowShrRes ℓ = v_s.containsBorrowShrRes ℓ := by
  induction hc with
  | lit _ | borrowShr _ _ => rfl
  | sym hp _ _ _ => exact (isPlainVal_findSharedLoan_none_and_noBor hp ℓ).2.symm
  | left _ _ ih | right _ _ ih | loanShr _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsBorrowShrRes, iha, ihb]

theorem CoarsenVal.execute_aux {Ω₀ : State} {S : EnvState} {Ω' : State} {h : Hole}
    {v_s v_f : Val} {hv : HLLC.Val}
    (hc : CoarsenVal Ω₀ v_s v_f)
    (hS : S.WF)
    (hev : EvalVal S.Ω S.ρ v_s (some hv))
    (hfs : ∀ σ, v_f.containsSym σ = Bool.true → Ω₀.FreshSym σ → S.Ω.FreshSym σ)
    (hlook : S.Ω.lookup h = some v_s)
    (hupd : S.Ω.update h v_f = some Ω')
    (huniq : h.UniqueAbsIn S.Ω) :
    StateRelMEnv 0 S (S.stepTo Ω' (bindValSymsEnv v_f hv S.ρ)) ∧
    SharedLoansEvalPreserved S (S.stepTo Ω' (bindValSymsEnv v_f hv S.ρ)) := by
  induction hc generalizing S Ω' h hv with
  | lit _ | borrowShr _ _ =>
    rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq
    exact ⟨.refl S, fun _ w₁ _ _ hf hw => ⟨w₁, hf, hw⟩⟩
  | @sym v₀ σ τ hp hf hsize hty =>
    have hfs_σ := hfs σ (by simp [Val.containsSym]) hf
    have hstep : StateRelMEnv 0 S (S.stepTo Ω' (S.ρ.set (symVar σ) hv)) :=
      .toSymbolic hlook hp hfs_σ hupd hev hsize hty huniq
    have hWF' := hstep.preserves_wf hS
    refine ⟨hstep, SharedLoansEvalPreserved.of_hole_update_sub hS hWF'.uniqueLoanShr hlook hupd huniq
      (fun σ' hnfr => by
        have hne : symVar σ' ≠ symVar σ := fun e => hnfr (symVar_inj.mp e ▸ hfs_σ)
        simp [bindValSymsEnv, HLLCEnv.lookup?_set, hne])
      (fun ℓ _ _ hfu => by rw [(isPlainVal_findSharedLoan_none_and_noBor hp ℓ).1] at hfu; cases hfu)
      (.inr fun _ hev_u _ => by
        cases hev_u.det hev
        dsimp only [bindValSymsEnv]
        simpa [HLLCEnv.lookup?_set] using (EvalVal.sym σ τ (Ω := Ω') (ρ := S.ρ.set (symVar σ) hv)))⟩
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @left _ _ hv₀? hev₀ =>
      cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ih (h := h.step .left) hS hev₀ (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
        (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @right _ _ hv₀? hev₀ =>
      cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ih (h := h.step .right) hS hev₀ (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
        (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | loanShr _ ih =>
    cases hev with
    | loanShr _ hev₀ =>
      exact ih (h := h.step .loanShr) hS hev₀ (fun σ hσ hf => hfs σ (by simpa [Val.containsSym] using hσ) hf)
        (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd]) huniq
  | @pair a a_f b b_f ha _ hdisj iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @pair _ _ ha? hb? ha_ev hb_ev =>
      cases ha? <;> cases hb? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      rename_i hva hvb; subst hout
      obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook (.pair a_f b)
      have hupd_fst : S.Ω.update (h.step .fst) a_f = some Ω_mid := by simp [State.update, hlook, hupd_mid]
      obtain ⟨hstep₁, hshr₁⟩ := iha (h := h.step .fst) hS ha_ev
        (fun σ hσ hf => hfs σ (by simp [Val.containsSym, hσ]) hf)
        (by simp [State.lookup, hlook]) hupd_fst huniq
      let S_mid := S.stepTo Ω_mid (bindValSymsEnv a_f hva S.ρ)
      have hb_ev_mid : EvalVal S_mid.Ω S_mid.ρ b (some hvb) :=
        hb_ev.frame (S₂ := S_mid)
          (fun σ hb_sym => by
            have haf_f : a_f.containsSym σ = Bool.false := by
              cases haf : a_f.containsSym σ with
              | false => rfl
              | true =>
                have hc := (hfs σ (by simp [Val.containsSym, haf]) (ha.freshSym_of_containsSym haf)).containsSym_false_of_lookup hlook
                simp [Val.containsSym, hb_sym] at hc
            simpa [S_mid, EnvState.stepTo, bindValSymsOptEnv] using
              lookup?_bindValSymsOptEnv_of_containsSym_false haf_f (some hva) S.ρ)
          (fun ℓ hb_bor => containsBorrowShrRes_of_lookup hlook (by simp [Val.containsBorrowShrRes, hb_bor]))
          hshr₁
      have hupd_snd : S_mid.Ω.update (h.step .snd) b_f = some Ω' := by
        simp only [S_mid, EnvState.stepTo, State.update, hlook_mid]
        exact (State.update_idem hupd_mid _).trans hupd
      obtain ⟨hstep₂, hshr₂⟩ := ihb (h := h.step .snd) (hstep₁.preserves_wf hS) hb_ev_mid
        (fun σ hσ hf => State.FreshSym.of_update (hfs σ (by simp [Val.containsSym, hσ]) hf) hupd_fst
          ((hdisj σ).resolve_right (by simp [hσ])))
        (by simp [EnvState.stepTo, State.lookup, hlook_mid]) hupd_snd (huniq.of_update hupd_fst)
      refine ⟨hstep₁.trans₀ hstep₂, fun ℓ w₁ hv₀ hbor_S hf₁ hw₁ => ?_⟩
      obtain ⟨w_mid, hf_mid, hw_mid⟩ := hshr₁ ℓ w₁ hv₀ hbor_S hf₁ hw₁
      have hbor_mid : S_mid.Ω.containsBorrowShrRes ℓ := Classical.byContradiction fun hno_mid => by
        have hupd_inv : Ω_mid.update (h.step .fst) a = some S.Ω :=
          (State.update_idem hupd_fst _).trans (State.update_self_of_lookup_uniqueAbsIn huniq (by simp [State.lookup, hlook]))
        have ha_bor : a.containsBorrowShrRes ℓ = Bool.false :=
          (ha.containsBorrowShrRes_eq ℓ).symm.trans
            (Val.containsBorrowShrRes_false_of_lookup_not (h := h.step .fst)
              (by simp [S_mid, EnvState.stepTo, State.lookup, hlook_mid]) hno_mid)
        exact State.not_containsBorrowShrRes_of_update_any hupd_inv hno_mid ha_bor hbor_S
      exact hshr₂ ℓ w_mid hv₀ hbor_mid hf_mid hw_mid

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
  | lit l => exact ⟨.lit l, .lit l, [], .refl _, .lit l, .refl _, by simp⟩
  | borrowShr ℓ τ => exact ⟨.borrowShr ℓ τ, .borrowShr ℓ τ, [], .refl _, .borrowShr ℓ τ, .refl _, by simp⟩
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

private theorem StripLoansVal.evalVal {Ω : State} {ρ : HLLCEnv} {v v_s : Val} {ls : List Loan}
    {out : Option HLLC.Val} (hs : StripLoansVal v v_s ls) (hev : EvalVal Ω ρ v out) :
    EvalVal Ω ρ v_s out := by
  induction hs generalizing out with
  | refl _ => exact hev
  | left τ _ ih => cases hev with | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases hev with | right _ h => exact .right τ (ih h)
  | pair _ _ iha ihb => cases hev with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | @loanShr_keep ℓ₀ _ _ _ _ ih => cases hev with | loanShr _ h => exact .loanShr ℓ₀ (ih h)
  | loanShr_strip _ ih => cases hev with | loanShr _ h => exact ih h

private theorem StripLoansVal.findSharedLoan?_none {v v_s : Val} {ls : List Loan}
    (hs : StripLoansVal v v_s ls) {ℓ : Loan} (hn : v.findSharedLoan? ℓ = none) :
    v_s.findSharedLoan? ℓ = none := by
  induction hs with
  | refl _ => exact hn
  | left _ _ ih | right _ _ ih => exact ih hn
  | @pair a _ _ _ _ _ _ _ iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hn ⊢
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => simp [hfa] at hn
    | none => simp [hfa] at hn; simp [iha hfa, ihb hn]
  | @loanShr_keep ℓ₀ _ _ _ _ ih =>
    by_cases hℓ : ℓ₀ == ℓ <;> simp_all [Val.findSharedLoan?]
  | @loanShr_strip ℓ₀ _ _ _ _ ih =>
    by_cases hℓ : ℓ₀ == ℓ <;> simp_all [Val.findSharedLoan?]

private theorem StripLoansVal.findSharedLoan?_some {v v_s : Val} {ls : List Loan}
    (hs : StripLoansVal v v_s ls) {ℓ : Loan} {z₁ : Val}
    (hne : ∀ ℓ' ∈ ls, ℓ' ≠ ℓ) (hf : v.findSharedLoan? ℓ = some z₁) :
    ∃ z₂ ls₂, v_s.findSharedLoan? ℓ = some z₂ ∧ StripLoansVal z₁ z₂ ls₂ := by
  induction hs with
  | refl _ => exact ⟨z₁, [], hf, .refl z₁⟩
  | left _ _ ih | right _ _ ih => exact ih hne hf
  | @pair a _ _ _ _ _ ha _ iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hf ⊢
    cases hfa : a.findSharedLoan? ℓ with
    | some za =>
      rw [hfa] at hf; injection hf with e; subst e
      obtain ⟨z₂, ls₂, hf₂, hs₂⟩ := iha (fun ℓ' h => hne ℓ' (List.mem_append_left _ h)) hfa
      exact ⟨z₂, ls₂, by simp [hf₂], hs₂⟩
    | none =>
      rw [hfa] at hf
      have hna : _ = none := ha.findSharedLoan?_none hfa
      rw [hna]; dsimp only
      exact ihb (fun ℓ' h => hne ℓ' (List.mem_append_right _ h)) hf
  | @loanShr_keep ℓ₀ u u_s ls₀ hu ih =>
    simp only [Val.findSharedLoan?] at hf ⊢
    by_cases hℓ : ℓ₀ == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf ⊢; subst hf; exact ⟨u_s, ls₀, rfl, hu⟩
    · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact ih hne hf
  | @loanShr_strip ℓ₀ _ _ _ _ ih =>
    have hne₀ : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne (hne ℓ₀ (.head _))
    simp only [Val.findSharedLoan?, hne₀, Bool.false_eq_true, ↓reduceIte] at hf
    exact ih (fun ℓ' h => hne ℓ' (.tail _ h)) hf

private theorem badBorrowShrResTy_of_findSharedLoan_zero {v z : Val} {ℓ ℓ' : Loan} {τ_ref : Ty}
    (hf : v.findSharedLoan? ℓ = some z) (hz : v.badBorrowShrResTy ℓ' τ_ref = 0) :
    z.badBorrowShrResTy ℓ' τ_ref = 0 := by
  induction v with
  | loanShr ℓ₀ _ ih =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at hf hz
    by_cases hℓ : ℓ₀ == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact hz
    · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at hf; exact ih hf hz
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hf hz
    cases ha : a.findSharedLoan? ℓ with
    | some _ => rw [ha] at hf; injection hf with e; subst e; exact iha ha (by omega)
    | none => rw [ha] at hf; exact ihb hf (by omega)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf) (by simpa [Val.badBorrowShrResTy] using hz)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem StripLoansVal.evalVal_at_loanShr {S_l : EnvState} {Ω_s : State} {h_loan : Hole}
    {ℓ₀ : Loan} {v v_s : Val} {ls : List Loan} {hv : HLLC.Val}
    (hS_l : S_l.WF) (hS_s : (S_l.stepTo Ω_s S_l.ρ).WF)
    (hs : StripLoansVal v v_s ls)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd_s : S_l.Ω.update h_loan (.loanShr ℓ₀ v_s) = some Ω_s)
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hbor : ∀ ℓ' ∈ ls, ¬ S_l.Ω.containsBorrowShrRes ℓ')
    (hev : EvalVal S_l.Ω S_l.ρ v (some hv)) :
    EvalVal Ω_s S_l.ρ v_s (some hv) := by
  let h_v := h_loan.step .loanShr
  have hlook_v : S_l.Ω.lookup h_v = some v := by simp [h_v, State.lookup, hlook]
  have hupd_v : S_l.Ω.update h_v v_s = some Ω_s := by simp [h_v, State.update, hlook, hupd_s]
  have hshr : SharedLoansEvalPreserved S_l (S_l.stepTo Ω_s S_l.ρ) :=
    SharedLoansEvalPreserved.of_hole_update hS_l hS_s.uniqueLoanShr hlook_v hupd_v huniq (fun _ _ => rfl)
      (fun ℓ z₁ hv₁ hbor_ℓ hfu hev_z₁ ih_lt => by
        obtain ⟨z₂, _, hfu₂, hs₂⟩ := hs.findSharedLoan?_some (fun ℓ' hm e => hbor ℓ' hm (e ▸ hbor_ℓ)) hfu
        have hf₁ := State.findSharedLoanVal?_of_lookup (hS_l.uniqueLoanShr ℓ) hlook_v huniq hfu
        refine ⟨z₂, State.findSharedLoanVal?_of_lookup (hS_s.uniqueLoanShr ℓ)
          (State.lookup_of_update_uniqueAbsIn hupd_v huniq) (Hole.uniqueAbsIn_of_update hupd_v huniq) hfu₂,
          hs₂.evalVal (evalVal_frame_lt (S₂ := S_l.stepTo Ω_s S_l.ρ) hS_l (fun _ _ => rfl) ih_lt hev_z₁
            (fun _ hs' hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf₁ hs'))
            (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf₁ hb)
            (fun _ _ hz => badBorrowShrResTy_of_findSharedLoan_zero hfu (badBorrowShrResTy_of_lookup hz hlook_v))
            (Nat.le_refl _))⟩)
      (.inr fun hv_u hev_u ih_lt =>
        hs.evalVal (evalVal_frame_lt (S₂ := S_l.stepTo Ω_s S_l.ρ) hS_l (fun _ _ => rfl) ih_lt hev_u
          (fun _ hs' hfr => hfr (EnvState.containsSym_of_lookup hlook_v hs'))
          (fun _ hb => containsBorrowShrRes_of_lookup hlook_v hb)
          (fun _ _ hz => badBorrowShrResTy_of_lookup hz hlook_v) (Nat.le_refl _)))
  exact hs.evalVal (hev.frame (S₂ := S_l.stepTo Ω_s S_l.ρ) (fun _ _ => rfl)
    (fun _ hb => containsBorrowShrRes_of_lookup hlook_v hb) hshr)

/-- `IsEndAbsWithLoans` commutes across `StateRelEnv.reborrowSharedLoan` when `a = absId`. -/
theorem endAbsWithLoans_comm_reborrowSharedLoan_eq {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hhasLoan : ∀ ℓ : Loan, (∃ h τ, S_l.Ω.lookup h = some (.borrowShr ℓ τ)) → S_l.Ω.containsLoanShr ℓ)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (_hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (_hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hEq : a = absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) S'_r) :
    ∃ Ω'_l, IsEndLoanNotAbsSeq S_l.Ω Ω'_l ∧ StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) S'_r := by
  have hS_push : (S_l.stepTo
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).WF :=
    (StateRelMEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd _hnoLoanShr hrew heval
      _hnoMut hnodupInner huniqInner huniq hfreshSplits _hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
  have hS'_r : S'_r.WF := hstep.toReorg.preserves_wf hS_push
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, happly, hnodup_new, hfresh_new⟩
  have hfreshAbs_3 : Ω₃.FreshAbsId absId :=
    hrewSplits.freshAbsId (hrew.freshAbsId (State.freshAbsId_of_update hfreshAbs hupd))
  dsimp only [EnvState.findAbs?, EnvState.stepTo] at hA
  rw [hEq, State.findAbs?_pushAbs_self hfreshAbs_3] at hA
  injection hA with hA_eq; subst hA_eq
  have hrem_eq :
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).removeAbs a =
        Ω₃ := by
    rw [hEq]; exact State.removeAbs_pushAbs_self hfreshAbs_3
  dsimp only [EnvState.stepTo] at hrel_vals happly hfresh_new
  rw [hrem_eq] at hrel_vals happly hfresh_new
  rw [hEq] at happly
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
  have hbor_strip : ∀ ℓ' ∈ ls_strip, ℓ' ≠ ℓ₀ ∧ ¬ S_l.Ω.containsBorrowShrRes ℓ' := by
    intro ℓ' hℓ'
    have hvk' := hstrip_mem ℓ' hℓ'
    have hne₀ : ℓ' ≠ ℓ₀ := fun e => hℓ₀_not_vk (e ▸ hvk')
    have hp1_ne : ∀ p ∈ splits, p.1 ≠ ℓ' := fun p hp hEq =>
      hdisj_ls_vs ℓ' hℓ' p.1 (hcoarsen.allLoansShr_eq ▸ hrename.fst_sublist_allLoansShr.subset (List.mem_map_of_mem hp)) hEq.symm
    have hnb₂ : ¬ Ω₂.containsBorrowShrRes ℓ' :=
      (hrewSplits.freshLoan_bwd hp1_ne (hfresh_new ℓ' (by simp [Val.allLoansShr, hvk'])).1).not_containsBorrowShrRes
    have hnb₁ : ¬ Ω₁.containsBorrowShrRes ℓ' := hrew.not_contains_inv.2.2.2 ℓ' hne₀ hnb₂
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some S_l.Ω :=
      (State.update_idem hupd _).trans (State.update_self_of_lookup_uniqueAbsIn huniq hlook)
    have hvf_b : v_fresh.containsBorrowShrRes ℓ' = Bool.false := by
      simpa [Val.containsBorrowShrRes] using
        Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnb₁
    exact ⟨hne₀, State.not_containsBorrowShrRes_of_update_any hupd_inv hnb₁
      (by simp [Val.containsBorrowShrRes, ← (hpart.noMut_and_borEq ℓ').2.2.2, hvf_b])⟩
  obtain ⟨Ω'_l, hseq_l, hrel_s⟩ := StripLoansVal.execute_at_loanShr S_l.ρ hstrip hlook hupd_s huniq
    hnodupInner (fun ℓ => ⟨(hpart.noMut_and_borEq ℓ).1, (hpart.noMut_and_borEq ℓ).2.1⟩) huniqInner hbor_strip
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  have hS_s : (S_l.stepTo Ω_s S_l.ρ).WF := hrel_s.preserves_wf (hseq_l.toReorgEnv.preserves_wf hS_l)
  have hev_vs : EvalVal Ω_s S_l.ρ v_s (some hv_v) :=
    hstrip.evalVal_at_loanShr hS_l hS_s hlook hupd_s huniq (fun ℓ' h => (hbor_strip ℓ' h).2) hev_v
  let ρ_c := bindValSymsEnv v_c hv_v S_l.ρ
  have hrel_c : StateRelMEnv 0 { Ω := Ω_s, ρ := S_l.ρ } { Ω := Ω_c, ρ := ρ_c } :=
    (hcoarsen.execute_aux (S := { Ω := Ω_s, ρ := S_l.ρ }) (h := h_loan.step .loanShr) hS_s hev_vs
      (fun σ _ hf => State.FreshSym.of_update hf hupd_s
        (by simpa [Val.containsSym, hstrip.containsSym_eq σ] using hf.containsSym_false_of_lookup hlook))
      (by simp [State.lookup, hlook_s])
      (by simp only [State.update, hlook_s]; exact (State.update_idem hupd_s _).trans hupd_c)
      (huniq.of_update hupd_s)).1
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
  have hrel_subst0 : StateRelMEnv 0 { Ω := Ω_c, ρ := ρ_c } { Ω := Ω_c.substLoan ℓ₁ ℓ₀, ρ := ρ_c } :=
    StateRelMEnv.substLoan (S_l := { Ω := Ω_c, ρ := ρ_c }) hf_c_1 hvalid_c_0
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
  have hrel_3 : StateRelMEnv 0 { Ω := Ω_c.substLoan ℓ₁ ℓ₀, ρ := ρ_c } { Ω := Ω₃, ρ := ρ_c } :=
    (hrename.substLoan_of_not_mem hℓ₀_not_vc hℓ₀_not_snd).execute ρ_c hrewSplits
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
  have hS₃ : ({ Ω := Ω₃, ρ := ρ_c } : EnvState).WF :=
    hrel_3.preserves_wf (hrel_subst0.preserves_wf (hrel_c.preserves_wf hS_s))
  obtain ⟨h_first, u_first, hlook_first⟩ := State.exists_lookup_loanShr_of_containsLoanShr (ℓ := ℓ₁) hS₃.wf_Ω.allUniqueAbs
    (hrewSplits.containsLoanShr_fwd (hrew.containsLoanShr_fwd
      (State.containsLoanShr_of_lookup_val (ℓ := ℓ₁) (State.lookup_of_update hupd)
        (by simp [Val.containsLoanShr]))))
  have hlook_b0 : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup
      (.abs absId 0) = some (.borrowShr ℓ₁ v_fresh.ty) := by
    simp only [State.lookup]
    rw [State.findAbs?_pushAbs_self (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) hfreshAbs_3]
    rfl
  have hty_first : EqUpToRegions u_first.ty v_fresh.ty :=
    hS_push.wf_Ω.eqUpToRegions_of_loanShr_borrowShrRes
      (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook_first) (Or.inl hlook_b0)
  have hbacked : ∀ ℓ' τ', v_keep.stripLoansShr = .borrowShr ℓ' τ' →
      Ω₃.containsLoanShr ℓ' ∧ ∀ h' u', Ω₃.lookup h' = some (.loanShr ℓ' u') → EqUpToRegions u'.ty τ' := by
    intro ℓ' τ' hw
    refine ⟨?_, fun h' u' hlook' => ?_⟩
    · obtain ⟨vh, hlook_vh⟩ := hpart.stripLoansShr_shape.2 ℓ' τ' (Or.inl hw)
      have hlook_step : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by
        simp [State.lookup, EnvState.lookup] at hlook ⊢; simp [hlook]
      have hc_l : S_l.Ω.containsLoanShr ℓ' :=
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
      have hupd_ul : Ω_u.update h_loan (.loanShr ℓ₀ v) = some S_l.Ω :=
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
      exact hS_push.wf_Ω.eqUpToRegions_of_loanShr_borrowShrRes
        (lookup_pushAbs_of_freshAbsId hfreshAbs_3 hlook')
        (by dsimp only [EnvState.stepTo]; exact Or.inl (by rw [State.lookup_append hlook_b1]; exact hlook_vk))
  obtain ⟨rfl, ρ_two, hrel_two, hsym_two, hback_two⟩ := release_two_borrows_rel hS₃ hlook_first hty_first
    (fun ℓ u => (hpart.stripLoansShr_shape.1 ℓ u).1) hbacked (by simpa [Val.stripLoansShr] using hrel_vals)
  have hunit_ev : EvalPureHLLC (.app (.val (.lam (tmpVar 0) (.val (.lit .unit)))) (.val (.lit .unit)))
      (some (mkTupleVal [])) := .val (.appVal (.val 1 _) (.val 1 _) (.val 0 _))
  obtain ⟨hback_r, hsym_r, _⟩ := happly.eval_lookup_sym_back (by simp) hunit_ev
  have heq_r := by
    refine StateRelMEnv.of_wf_sym_abs ?_ (hrel_two.preserves_wf hS₃) hS'_r
      (fun σ _ => by
        dsimp only [EnvState.stepTo, ρ_c]
        rw [hsym_two, hsym_r σ (fun _ _ h => nomatch h), HLLCEnv.lookup?_set]
        simp only [symVar_ne_backVar σ absId, ↓reduceIte, bindValSymsOptEnv, Option.getD_some]
        rw [hrename.bindValSymsEnv_eq hv_v S_l.ρ])
      (fun B hB f₀ f₁ hf₀ hf₁ => by
        have hne_b : B.absId ≠ absId := fun e => hfreshAbs_3 ⟨B, hrel_vals.abs_eq ▸ hB, e⟩
        dsimp only [EnvState.stepTo, ρ_c] at hf₀ hf₁
        rw [hback_two, HLLCEnv.lookup?_bindValSymsEnv_backVar] at hf₀
        rw [hback_r] at hf₁
        simp only [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_set, mt backVar_inj.mp hne_b, ↓reduceIte,
          bindValSymsOptEnv, HLLCEnv.lookup?_bindValSymsEnv_backVar] at hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)
    rfl
  exact ⟨Ω'_l, hseq_l, hrel_s.trans₀ (hrel_c.trans₀ (hrel_subst0.trans₀ (hrel_3.trans₀ (hrel_two.trans₀ heq_r))))⟩

end LeanDev.LLBCSharp
