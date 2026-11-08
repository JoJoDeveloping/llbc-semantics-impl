import LeanDev.LLBCSharp.Reorg.Pullback
import LeanDev.LLBCSharp.Reborrow.Closure

namespace LeanDev.LLBCSharp

/-! ## State lookup and update helpers in region abstractions -/

theorem State.lookup_abs_append_self {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (L : List Val) (idx : Nat) (vh : ValHole) :
    (Ω.updateAbsVals A.absId L).lookup (Hole.append (.abs A.absId idx) vh) =
      match L[idx]? with | some u => u.lookup vh | none => none := by
  have hfind := State.findAbs?_updateAbsVals_self hA L
  cases hL : L[idx]? with
  | none =>
    have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = none := by
      simp only [State.lookup, hfind, hL]
    rw [State.lookup_append_none hlook]
  | some u =>
    have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = some u := by
      simp only [State.lookup, hfind, hL]
    rw [State.lookup_append hlook]

theorem State.lookup_abs_append {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (idx : Nat) (vh : ValHole) :
    Ω.lookup (Hole.append (.abs A.absId idx) vh) =
      match A.vals[idx]? with | some u => u.lookup vh | none => none := by
  cases hget : A.vals[idx]? with
  | none =>
    have hlook : Ω.lookup (.abs A.absId idx) = none := by
      simp only [State.lookup, hA, hget]
    rw [State.lookup_append_none hlook]
  | some u =>
    have hlook : Ω.lookup (.abs A.absId idx) = some u := by
      simp only [State.lookup, hA, hget]
    rw [State.lookup_append hlook]

theorem State.update_abs_append {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (idx : Nat) (vh : ValHole)
    {u u' w : Val} (hget : A.vals[idx]? = some u) (hupd : u.update vh w = some u') :
    Ω.update (Hole.append (.abs A.absId idx) vh) w =
      some (Ω.updateAbsVals A.absId (A.vals.set idx u')) := by
  have hlen : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlook : Ω.lookup (.abs A.absId idx) = some u := by
    simp only [State.lookup, hA, hget]
  rw [State.update_append hlook vh hupd]
  simp only [State.update, hA, hlen, ↓reduceIte]

theorem State.update_abs_append_self {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (L : List Val) (idx : Nat) (vh : ValHole)
    {u u' w : Val} (hget : L[idx]? = some u) (hupd : u.update vh w = some u') :
    (Ω.updateAbsVals A.absId L).update (Hole.append (.abs A.absId idx) vh) w =
      some (Ω.updateAbsVals A.absId (L.set idx u')) := by
  have hfind := State.findAbs?_updateAbsVals_self hA L
  have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = some u := by
    simp only [State.lookup, hfind, hget]
  rw [State.update_append hlook vh hupd]
  have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hget).1
  simp only [State.update, hfind, hlen, ↓reduceIte]
  rw [State.updateAbsVals_updateAbsVals]

theorem not_lookup_loanShr_of_sym {σ : SymId} {τ : Ty} {ℓ : Loan} {vh : ValHole} {w : Val}
    (hl : (Val.sym σ τ).lookup vh = some (.loanShr ℓ w)) : False := by
  obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hl
  cases heq

theorem State.FreshSym.of_updateAbsVals_subset
    {Ω : State} {A : RegionAbs} {L L' : List Val} {σ : SymId}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hvals : A.vals = L)
    (hsub : ∀ w ∈ L, w.containsSym σ = Bool.true → ∃ w' ∈ L', w'.containsSym σ = Bool.true)
    (hfresh : (Ω.updateAbsVals A.absId L').FreshSym σ) :
    Ω.FreshSym σ := by
  let Ω_r := Ω.updateAbsVals A.absId L'
  have hA_r : Ω_r.findAbs? A.absId = some { A with vals := L' } :=
    State.findAbs?_updateAbsVals_self hA L'
  rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hfresh (Or.inl ⟨id, v, hg, hc⟩)
  · by_cases hB_id : (B.absId == A.absId) = Bool.true
    · have hBeq : B = A := State.UniqueAbsAt.eq_of_findAbs? huniq hA B hB hB_id
      have hcon : ∃ w' ∈ L', w'.containsSym σ = Bool.true := by
        rw [hBeq] at hc
        simp only [RegionAbs.containsSym, List.any_eq_true] at hc
        obtain ⟨w, hw, hwc⟩ := hc
        rw [hvals] at hw
        exact hsub w hw hwc
      obtain ⟨w', hw', hwc'⟩ := hcon
      have hA_r_mem : ({ A with vals := L' } : RegionAbs) ∈ Ω_r.abs :=
        (State.mem_abs_of_findAbs? hA_r).1
      have hc_r : ({ A with vals := L' } : RegionAbs).containsSym σ = Bool.true := by
        simp only [RegionAbs.containsSym, List.any_eq_true]
        exact ⟨w', hw', hwc'⟩
      exact hfresh (Or.inr ⟨{ A with vals := L' }, hA_r_mem, hc_r⟩)
    · have hB_ne_id : B.absId ≠ A.absId := by
        intro h; apply hB_id; simp [h]
      have hB_r : B ∈ Ω_r.abs := by
        simp only [Ω_r, State.updateAbsVals, List.mem_map]
        refine ⟨B, hB, ?_⟩
        simp [hB_ne_id]
      exact hfresh (Or.inr ⟨B, hB_r, hc⟩)

theorem State.FreshSym.of_updateAbsVals_deconstructSum
    {Ω : State} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hw : w = .left v τ_s ∨ w = .right v τ_s)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (huniq : Ω.UniqueAbsAt A.absId)
    {σ : SymId}
    (hfresh : (Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)).FreshSym σ) :
    Ω.FreshSym σ := by
  refine State.FreshSym.of_updateAbsVals_subset hA huniq hvals ?_ hfresh
  intro x hx hxc
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (hp | rfl) | hs
  · exact ⟨x, by simp [hp], hxc⟩
  · rcases hw with rfl | rfl
    · exact ⟨v, by simp, hxc⟩
    · exact ⟨v, by simp, hxc⟩
  · exact ⟨x, by simp [hs], hxc⟩

theorem State.FreshSym.of_updateAbsVals_deconstructPair
    {Ω : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (huniq : Ω.UniqueAbsAt A.absId)
    {σ : SymId}
    (hfresh : (Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).FreshSym σ) :
    Ω.FreshSym σ := by
  refine State.FreshSym.of_updateAbsVals_subset hA huniq hvals ?_ hfresh
  intro x hx hxc
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (hp | rfl) | hs
  · exact ⟨x, by simp [hp], hxc⟩
  · simp only [Val.containsSym, Bool.or_eq_true] at hxc
    rcases hxc with h0 | h1
    · exact ⟨v₀, by simp, h0⟩
    · exact ⟨v₁, by simp, h1⟩
  · exact ⟨x, by simp [hs], hxc⟩

theorem State.FreshSym.of_updateAbsVals_dupBorrow
    {Ω : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (huniq : Ω.UniqueAbsAt A.absId)
    {σ : SymId}
    (hfresh : (Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).FreshSym σ) :
    Ω.FreshSym σ := by
  refine State.FreshSym.of_updateAbsVals_subset hA huniq hvals ?_ hfresh
  intro x hx hxc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hp | rfl | rfl) | hs
  · exact ⟨x, by simp [hp], hxc⟩
  · simp only [Val.containsSym] at hxc; contradiction
  · simp only [Val.containsSym] at hxc; contradiction
  · exact ⟨x, by simp [hs], hxc⟩

theorem Val.lookup_left_prepend {v : Val} {τ : Ty} {vh : ValHole} :
    (Val.left v τ).lookup (Hole.ValHole.prepend .left vh) = v.lookup vh := by
  rw [lookup_prepend]; simp [Val.lookup]

theorem Val.lookup_right_prepend {v : Val} {τ : Ty} {vh : ValHole} :
    (Val.right v τ).lookup (Hole.ValHole.prepend .right vh) = v.lookup vh := by
  rw [lookup_prepend]; simp [Val.lookup]

theorem Val.update_left_prepend {v v' w : Val} {τ : Ty} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.left v τ).update (Hole.ValHole.prepend .left vh) w = some (Val.left v' τ) := by
  rw [update_prepend]; simp [hupd]

theorem Val.update_right_prepend {v v' w : Val} {τ : Ty} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.right v τ).update (Hole.ValHole.prepend .right vh) w = some (Val.right v' τ) := by
  rw [update_prepend]; simp [hupd]

theorem Val.lookup_pair_fst_prepend {v₀ v₁ : Val} {vh : ValHole} :
    (Val.pair v₀ v₁).lookup (Hole.ValHole.prepend .fst vh) = v₀.lookup vh := by
  rw [lookup_prepend]; simp [Val.lookup]

theorem Val.lookup_pair_snd_prepend {v₀ v₁ : Val} {vh : ValHole} :
    (Val.pair v₀ v₁).lookup (Hole.ValHole.prepend .snd vh) = v₁.lookup vh := by
  rw [lookup_prepend]; simp [Val.lookup]

theorem Val.update_pair_fst_prepend {v₀ v₀' v₁ w : Val} {vh : ValHole}
    (hupd : v₀.update vh w = some v₀') :
    (Val.pair v₀ v₁).update (Hole.ValHole.prepend .fst vh) w = some (Val.pair v₀' v₁) := by
  rw [update_prepend]; simp [hupd]

theorem Val.update_pair_snd_prepend {v₀ v₁ v₁' w : Val} {vh : ValHole}
    (hupd : v₁.update vh w = some v₁') :
    (Val.pair v₀ v₁).update (Hole.ValHole.prepend .snd vh) w = some (Val.pair v₀ v₁') := by
  rw [update_prepend]; simp [hupd]

/-! ## Commutation Theorems for ExpandPair -/

theorem expandPair_comm_absDeconstructSum
    {S_l S'_r : EnvState} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hw : w = .left v τ_s ∨ w = .right v τ_s)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absDeconstructSum hA hw hvals hplain huniq⟩
  · by_cases hnotAbs : h.insideAbs = Bool.false
    · exact ReorgEnv.expandPair_comm_abs_only hS_l hnotAbs hlook hlook_ρ hfresh₀ hfresh₁ hne hupd rfl
        (fun x σ₀' σ₁' => StateRelEnv.absDeconstructSum
          (S_l := S_l.stepTo { x with abs := Ω_l.abs } ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
          hA hw hvals hplain huniq)
    · dsimp only [EnvState.stepTo, EnvState.lookup, EnvState.FreshSym] at hlook hlook_ρ hfresh₀ hfresh₁ hupd huniq_h
      change (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h = _ at hlook
      change (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h _ = _ at hupd
      have hinAbs : h.insideAbs = Bool.true := by
        cases hc : h.insideAbs
        · contradiction
        · rfl
      let ρ' := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        exfalso
        rw [h_eq, hr, Hole.ofRoot, Hole.insideAbs_append] at hinAbs
        simp [Hole.insideAbs] at hinAbs
      | abs absId idx =>
        have heq_h : h = Hole.append (.abs absId idx) vh := by
          rw [h_eq, hr, Hole.ofRoot]
        have hroot_id : h.absId? = some absId := by
          rw [Hole.absId?_eq_root_absId?, hr, HoleRoot.absId?]
        by_cases heq_abs : absId = A.absId
        · subst heq_abs
          have hlook_app : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup
              (Hole.append (.abs A.absId idx) vh) = some (.sym σ (.pair τ₀ τ₁)) := by
            rwa [← heq_h]
          rw [State.lookup_abs_append_self hA (pre ++ [v] ++ suf) idx vh] at hlook_app
          cases hu : (pre ++ [v] ++ suf)[idx]? with
          | none => rw [hu] at hlook_app; contradiction
          | some u =>
            rw [hu] at hlook_app
            dsimp only at hlook_app
            by_cases hidx : idx = pre.length
            · subst hidx
              rw [List.getElem?_append_mid pre suf v] at hu
              injection hu with heq_u; subst heq_u
              have hlook_v : v.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := hlook_app
              have hw_noBor : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).hasNoBorrows = Bool.true := by
                simp [Val.hasNoBorrows]
              obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_v (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
              have hv'_bor : v'.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_update hplain hw_noBor hv'_upd
              have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₀
              have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₁
              have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre ++ [v'] ++ suf)) := by
                rw [heq_h, State.update_abs_append_self hA (pre ++ [v] ++ suf) pre.length vh
                  (List.getElem?_append_mid pre suf v) hv'_upd]
                rw [List.set_append_mid pre suf v v']
              rw [hupd] at hupd_r_eq
              injection hupd_r_eq with heq_r; subst heq_r
              rcases hw with hw_l | hw_r
              · let vh_l := Hole.ValHole.prepend .left vh
                let h_l := Hole.append (.abs A.absId pre.length) vh_l
                have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                  rw [State.lookup_abs_append hA pre.length vh_l]
                  rw [hvals, List.getElem?_append_mid pre suf w]
                  dsimp only
                  rw [hw_l, Val.lookup_left_prepend, hlook_v]
                have hw_upd : w.update vh_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some (.left v' τ_s) := by
                  rw [hw_l, Val.update_left_prepend hv'_upd]
                have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre ++ [.left v' τ_s] ++ suf)) := by
                  rw [State.update_abs_append hA pre.length vh_l (by rw [hvals]; exact List.getElem?_append_mid pre suf w) hw_upd]
                  rw [hvals, List.set_append_mid pre suf w (.left v' τ_s)]
                let Ω'_l := Ω_l.updateAbsVals A.absId (pre ++ [.left v' τ_s] ++ suf)
                have hA'_l : Ω'_l.findAbs? A.absId =
                    some { A with vals := pre ++ [.left v' τ_s] ++ suf } :=
                  State.findAbs?_updateAbsVals_self hA (pre ++ [.left v' τ_s] ++ suf)
                have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                  unfold State.UniqueAbsAt at huniq ⊢
                  rw [State.countP_absId_eq_of_update A.absId hupd_l]
                  exact huniq
                have hrel' := StateRelEnv.absDeconstructSum
                  (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre ++ [.left v' τ_s] ++ suf })
                  hA'_l (Or.inl rfl) rfl hv'_bor huniq'_l
                dsimp only [EnvState.stepTo, Ω'_l] at hrel'
                rw [State.updateAbsVals_updateAbsVals] at hrel'
                have huniq_l : h_l.UniqueAbsIn Ω_l := by
                  unfold Hole.UniqueAbsIn
                  rw [Hole.absId?_append]
                  exact huniq
                exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
              · let vh_l := Hole.ValHole.prepend .right vh
                let h_l := Hole.append (.abs A.absId pre.length) vh_l
                have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                  rw [State.lookup_abs_append hA pre.length vh_l]
                  rw [hvals, List.getElem?_append_mid pre suf w]
                  dsimp only
                  rw [hw_r, Val.lookup_right_prepend, hlook_v]
                have hw_upd : w.update vh_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some (.right v' τ_s) := by
                  rw [hw_r, Val.update_right_prepend hv'_upd]
                have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre ++ [.right v' τ_s] ++ suf)) := by
                  rw [State.update_abs_append hA pre.length vh_l (by rw [hvals]; exact List.getElem?_append_mid pre suf w) hw_upd]
                  rw [hvals, List.set_append_mid pre suf w (.right v' τ_s)]
                let Ω'_l := Ω_l.updateAbsVals A.absId (pre ++ [.right v' τ_s] ++ suf)
                have hA'_l : Ω'_l.findAbs? A.absId =
                    some { A with vals := pre ++ [.right v' τ_s] ++ suf } :=
                  State.findAbs?_updateAbsVals_self hA (pre ++ [.right v' τ_s] ++ suf)
                have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                  unfold State.UniqueAbsAt at huniq ⊢
                  rw [State.countP_absId_eq_of_update A.absId hupd_l]
                  exact huniq
                have hrel' := StateRelEnv.absDeconstructSum
                  (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre ++ [.right v' τ_s] ++ suf })
                  hA'_l (Or.inr rfl) rfl hv'_bor huniq'_l
                dsimp only [EnvState.stepTo, Ω'_l] at hrel'
                rw [State.updateAbsVals_updateAbsVals] at hrel'
                have huniq_l : h_l.UniqueAbsIn Ω_l := by
                  unfold Hole.UniqueAbsIn
                  rw [Hole.absId?_append]
                  exact huniq
                exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
            · have hu_l : (pre ++ [w] ++ suf)[idx]? = some u := by
                rw [List.getElem?_append_ne_mid pre suf w v idx hidx, hu]
              have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
                rw [heq_h, State.lookup_abs_append hA idx vh]
                rw [hvals, hu_l]
                dsimp only
                exact hlook_app
              obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hlook_app (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
              obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_ne_mid pre suf w v u' idx hidx
              have hupd_l : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre' ++ [w] ++ suf')) := by
                rw [heq_h, State.update_abs_append hA idx vh (by rw [hvals]; exact hu_l) hu'_upd]
                rw [hvals, hset_w]
              have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre' ++ [v] ++ suf')) := by
                rw [heq_h, State.update_abs_append_self hA (pre ++ [v] ++ suf) idx vh hu hu'_upd]
                rw [hset_v]
              rw [hupd] at hupd_r_eq
              injection hupd_r_eq with heq_r; subst heq_r
              have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₀
              have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₁
              let Ω'_l := Ω_l.updateAbsVals A.absId (pre' ++ [w] ++ suf')
              have hA'_l : Ω'_l.findAbs? A.absId =
                  some { A with vals := pre' ++ [w] ++ suf' } :=
                State.findAbs?_updateAbsVals_self hA (pre' ++ [w] ++ suf')
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd_l]
                exact huniq
              have hrel' := StateRelEnv.absDeconstructSum
                (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre' ++ [w] ++ suf' })
                hA'_l hw rfl hplain huniq'_l
              dsimp only [EnvState.stepTo, Ω'_l] at hrel'
              rw [State.updateAbsVals_updateAbsVals] at hrel'
              have huniq_l : h.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                rw [hroot_id]
                exact huniq
              exact ⟨_, Or.inr ⟨_, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
        · have hne_abs : h.absId? ≠ some A.absId := by
            rw [hroot_id]
            intro hc; injection hc with heq; exact heq_abs heq
          have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [← State.lookup_updateAbsVals_ne_absId (vals' := pre ++ [v] ++ suf) hne_abs, hlook]
          obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hupd_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v] ++ suf) hne_abs hupd_l
          rw [hupd] at hupd_r'
          injection hupd_r' with heq_r; subst heq_r
          have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₀
          have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructSum hA hw hvals huniq hfresh₁
          have hA'_l : Ω'_l.findAbs? A.absId = some A := by
            have hne_root : h.root.absId? ≠ some A.absId := by
              rwa [← Hole.absId?_eq_root_absId?]
            rw [State.findAbs?_of_update_ne_root_absId hne_root hupd_l, hA]
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd_l]
            exact huniq
          have hrel' := StateRelEnv.absDeconstructSum (S_l := S_l.stepTo Ω'_l ρ') hA'_l hw hvals hplain huniq'_l
          have huniq_l : h.UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn at huniq_h ⊢
            rw [hroot_id] at huniq_h ⊢
            dsimp only at huniq_h ⊢
            rwa [State.uniqueAbsAt_updateAbsVals] at huniq_h
          exact ⟨_, Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩

private theorem getElem?_append_dup_ne {α : Type} (pre suf : List α) (b₁ b₂ : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [b₁, b₂] ++ suf)[idx_l]? = (pre ++ [b₁] ++ suf)[idx]? := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    have hlen₁ : idx < (pre ++ [b₁, b₂]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [b₁]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt]
    have hle₁ : (pre ++ [b₁, b₂]).length ≤ idx + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [b₁]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    have hlen_eq : idx + 1 - (pre ++ [b₁, b₂]).length = idx - (pre ++ [b₁]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hlen_eq]

private theorem set_append_dup_ne' {α : Type} (pre suf : List α) (b₁ b₂ u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b₁, b₂] ++ suf).set idx_l u = pre' ++ [b₁, b₂] ++ suf' ∧
      (pre ++ [b₁] ++ suf).set idx u = pre' ++ [b₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [ite_eq_left hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [b₁, b₂] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [b₁] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [ite_eq_right hlt]
    have hsub₁ : idx + 1 - (pre.length + 2) = idx - pre.length - 1 := by omega
    have hsub₂ : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [b₁, b₂]).length ≤ idx + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx + 1) u (s := pre ++ [b₁, b₂]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      rw [hrew, hsub₁]
    · have hle : (pre ++ [b₁]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [b₁]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub₂]

theorem expandPair_comm_absEndDupSharedBorrow
    {S_l S'_r : EnvState} {A : RegionAbs} {ℓ : Loan} {τ_b₁ τ_b₂ : Ty} {pre suf : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf)
    (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absEndDupSharedBorrow hA hvals hloan huniq⟩
  · dsimp only [EnvState.stepTo, EnvState.lookup, EnvState.FreshSym] at hlook hlook_ρ hfresh₀ hfresh₁ hupd huniq_h
    change (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)).lookup h = _ at hlook
    change (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)).update h _ = _ at hupd
    let ρ' := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
    by_cases hnotAbs : h.insideAbs = Bool.false
    · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)
      have henv : Ω_r.env = Ω_l.env := rfl
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨hupd_r_eq, habs'_l⟩ :=
        State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_r) henv.symm hnotAbs hupd_l
      rw [hupd] at hupd_r_eq
      injection hupd_r_eq with heq_r; subst heq_r
      have hfresh₀_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₀
      have hfresh₁_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₁
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        unfold State.findAbs?; rw [habs'_l]; exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        unfold State.UniqueAbsAt; rw [habs'_l]; exact huniq
      have hno_ls : ∀ vh w, (Val.sym σ (.pair τ₀ τ₁)).lookup vh ≠ some (.loanShr ℓ w) :=
        fun vh w hl => not_lookup_loanShr_of_sym hl
      obtain ⟨h_loan, v_loan, hl⟩ := hloan
      obtain ⟨v'_loan, hl'⟩ := State.exists_loanShr_after_update hl hlook_l hupd_l hno_ls
      have hloan'_l : ∃ h_loan v_loan, (S_l.stepTo Ω'_l ρ').lookup h_loan = some (.loanShr ℓ v_loan) :=
        ⟨h_loan, v'_loan, hl'⟩
      have hrel' := StateRelEnv.absEndDupSharedBorrow (S_l := S_l.stepTo Ω'_l ρ') hA'_l hvals hloan'_l huniq'_l
      have hΩ'_eq : Ω'_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf) = { Ω'_l with abs := Ω_r.abs } := by
        apply State.ext
        · intro id; rfl
        · simp only [State.updateAbsVals, Ω_r]; rw [habs'_l]
      dsimp only [EnvState.stepTo] at hrel'
      rw [hΩ'_eq] at hrel'
      have huniq_l : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
      exact ⟨_, Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
    · have hinAbs : h.insideAbs = Bool.true := by
        cases hc : h.insideAbs
        · contradiction
        · rfl
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        exfalso
        rw [h_eq, hr, Hole.ofRoot, Hole.insideAbs_append] at hinAbs
        simp [Hole.insideAbs] at hinAbs
      | abs absId idx =>
        have heq_h : h = Hole.append (.abs absId idx) vh := by
          rw [h_eq, hr, Hole.ofRoot]
        have hroot_id : h.absId? = some absId := by
          rw [Hole.absId?_eq_root_absId?, hr, HoleRoot.absId?]
        by_cases heq_abs : absId = A.absId
        · subst heq_abs
          have hlook_app : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)).lookup
              (Hole.append (.abs A.absId idx) vh) = some (.sym σ (.pair τ₀ τ₁)) := by
            rwa [← heq_h]
          rw [State.lookup_abs_append_self hA] at hlook_app
          cases hu : (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)[idx]? with
          | none => rw [hu] at hlook_app; contradiction
          | some u =>
            rw [hu] at hlook_app
            dsimp only at hlook_app
            by_cases hidx : idx = pre.length
            · subst hidx
              rw [List.getElem?_append_mid pre suf (.borrowShr ℓ τ_b₁)] at hu
              injection hu with heq_u; subst heq_u
              exact False.elim (not_lookup_sym_of_borrowShr hlook_app)
            · let idx_l := if idx < pre.length then idx else idx + 1
              have hu_l : (pre ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf)[idx_l]? = some u := by
                rw [getElem?_append_dup_ne pre suf (.borrowShr ℓ τ_b₁) (.borrowShr ℓ τ_b₂) idx hidx, hu]
              let h_l := Hole.append (.abs A.absId idx_l) vh
              have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                rw [State.lookup_abs_append hA idx_l vh]
                rw [hvals, hu_l]
                dsimp only
                exact hlook_app
              obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hlook_app (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
              obtain ⟨pre', suf', hset_l, hset_r⟩ :=
                set_append_dup_ne' pre suf (.borrowShr ℓ τ_b₁) (.borrowShr ℓ τ_b₂) u' idx hidx
              have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf')) := by
                rw [State.update_abs_append hA idx_l vh (by rw [hvals]; exact hu_l) hu'_upd]
                rw [hvals, hset_l]
              have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ_b₁] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ τ_b₁] ++ suf')) := by
                rw [heq_h, State.update_abs_append_self hA _ idx vh hu hu'_upd]
                rw [hset_r]
              rw [hupd] at hupd_r_eq
              injection hupd_r_eq with heq_r; subst heq_r
              have hfresh₀_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₀
              have hfresh₁_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₁
              let Ω'_l := Ω_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf')
              have hA'_l : Ω'_l.findAbs? A.absId =
                  some { A with vals := pre' ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf' } :=
                State.findAbs?_updateAbsVals_self hA (pre' ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf')
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd_l]
                exact huniq
              have hno_ls : ∀ vh w, (Val.sym σ (.pair τ₀ τ₁)).lookup vh ≠ some (.loanShr ℓ w) :=
                fun vh w hl => not_lookup_loanShr_of_sym hl
              obtain ⟨h_loan, v_loan, hl⟩ := hloan
              obtain ⟨v'_loan, hl'⟩ := State.exists_loanShr_after_update hl hlook_l hupd_l hno_ls
              have hloan'_l : ∃ h_loan v_loan,
                  (S_l.stepTo Ω'_l ρ').lookup h_loan = some (.loanShr ℓ v_loan) :=
                ⟨h_loan, v'_loan, hl'⟩
              have hrel' := StateRelEnv.absEndDupSharedBorrow
                (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre' ++ [.borrowShr ℓ τ_b₁, .borrowShr ℓ τ_b₂] ++ suf' })
                hA'_l rfl hloan'_l huniq'_l
              dsimp only [EnvState.stepTo, Ω'_l] at hrel'
              rw [State.updateAbsVals_updateAbsVals] at hrel'
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                rw [Hole.absId?_append]
                exact huniq
              exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
        · have hne_abs : h.absId? ≠ some A.absId := by
            rw [hroot_id]
            intro hc; injection hc with heq; exact heq_abs heq
          have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [← State.lookup_updateAbsVals_ne_absId (vals' := pre ++ [.borrowShr ℓ τ_b₁] ++ suf) hne_abs, hlook]
          obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hupd_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [.borrowShr ℓ τ_b₁] ++ suf) hne_abs hupd_l
          rw [hupd] at hupd_r'
          injection hupd_r' with heq_r; subst heq_r
          have hfresh₀_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₀
          have hfresh₁_l := State.FreshSym.of_updateAbsVals_dupBorrow hA hvals huniq hfresh₁
          have hA'_l : Ω'_l.findAbs? A.absId = some A := by
            have hne_root : h.root.absId? ≠ some A.absId := by
              rwa [← Hole.absId?_eq_root_absId?]
            rw [State.findAbs?_of_update_ne_root_absId hne_root hupd_l, hA]
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd_l]
            exact huniq
          have hno_ls : ∀ vh w, (Val.sym σ (.pair τ₀ τ₁)).lookup vh ≠ some (.loanShr ℓ w) :=
            fun vh w hl => not_lookup_loanShr_of_sym hl
          obtain ⟨h_loan, v_loan, hl⟩ := hloan
          obtain ⟨v'_loan, hl'⟩ := State.exists_loanShr_after_update hl hlook_l hupd_l hno_ls
          have hloan'_l : ∃ h_loan v_loan, (S_l.stepTo Ω'_l ρ').lookup h_loan = some (.loanShr ℓ v_loan) :=
            ⟨h_loan, v'_loan, hl'⟩
          have hrel' := StateRelEnv.absEndDupSharedBorrow (S_l := S_l.stepTo Ω'_l ρ') hA'_l hvals hloan'_l huniq'_l
          have huniq_l : h.UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn at huniq_h ⊢
            rw [hroot_id] at huniq_h ⊢
            dsimp only at huniq_h ⊢
            rwa [State.uniqueAbsAt_updateAbsVals] at huniq_h
          exact ⟨_, Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩

theorem expandPair_comm_absDeconstructPair
    {S_l S'_r : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hS_l : S_l.WF)
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  change Ω_l.findAbs? A.absId = some A at hA
  change Ω_l.UniqueAbsAt A.absId at huniq
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
  · by_cases hnotAbs : h.insideAbs = Bool.false
    · exact ReorgEnv.expandPair_comm_abs_only hS_l hnotAbs hlook hlook_ρ hfresh₀ hfresh₁ hne hupd rfl
        (fun x σ₀' σ₁' => StateRelEnv.absDeconstructPair
          (S_l := S_l.stepTo { x with abs := Ω_l.abs } ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
          hA hvals hplain₀ hplain₁ huniq)
    · dsimp only [EnvState.stepTo, EnvState.lookup, EnvState.FreshSym] at hlook hlook_ρ hfresh₀ hfresh₁ hupd huniq_h
      change (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = _ at hlook
      change (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h _ = _ at hupd
      let ρ' := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
      have hinAbs : h.insideAbs = Bool.true := by
        cases hc : h.insideAbs
        · contradiction
        · rfl
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        exfalso
        rw [h_eq, hr, Hole.ofRoot, Hole.insideAbs_append] at hinAbs
        simp [Hole.insideAbs] at hinAbs
      | abs absId idx =>
        have heq_h : h = Hole.append (.abs absId idx) vh := by
          rw [h_eq, hr, Hole.ofRoot]
        have hroot_id : h.absId? = some absId := by
          rw [Hole.absId?_eq_root_absId?, hr, HoleRoot.absId?]
        by_cases heq_abs : absId = A.absId
        · subst heq_abs
          have hlook_app : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup
              (Hole.append (.abs A.absId idx) vh) = some (.sym σ (.pair τ₀ τ₁)) := by
            rwa [← heq_h]
          rw [State.lookup_abs_append_self hA] at hlook_app
          cases hu : (pre ++ [v₀, v₁] ++ suf)[idx]? with
          | none => rw [hu] at hlook_app; contradiction
          | some u =>
            rw [hu] at hlook_app
            dsimp only at hlook_app
            by_cases hidx₀ : idx = pre.length
            · subst hidx₀
              rw [List.getElem?_append_pair_fst pre suf v₀ v₁] at hu
              injection hu with heq_u; subst heq_u
              have hlook_v₀ : v₀.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := hlook_app
              have hw_noBor : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).hasNoBorrows = Bool.true := by
                simp [Val.hasNoBorrows]
              obtain ⟨v₀', hv₀'_upd, _⟩ := Val.update_lookup_self v₀ vh hlook_v₀ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
              have hv₀'_bor : v₀'.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_update hplain₀ hw_noBor hv₀'_upd
              have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₀
              have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₁
              have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre ++ [v₀', v₁] ++ suf)) := by
                rw [heq_h, State.update_abs_append_self hA _ pre.length vh
                  (List.getElem?_append_pair_fst pre suf v₀ v₁) hv₀'_upd]
                rw [List.set_append_pair_fst pre suf v₀ v₀' v₁]
              rw [hupd] at hupd_r_eq
              injection hupd_r_eq with heq_r; subst heq_r
              let vh_l := Hole.ValHole.prepend .fst vh
              let h_l := Hole.append (.abs A.absId pre.length) vh_l
              have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                rw [State.lookup_abs_append hA pre.length vh_l]
                rw [hvals, List.getElem?_append_mid pre suf (.pair v₀ v₁)]
                dsimp only
                rw [Val.lookup_pair_fst_prepend, hlook_v₀]
              have hw_upd : (Val.pair v₀ v₁).update vh_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some (.pair v₀' v₁) := by
                rw [Val.update_pair_fst_prepend hv₀'_upd]
              have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                  some (Ω_l.updateAbsVals A.absId (pre ++ [.pair v₀' v₁] ++ suf)) := by
                rw [State.update_abs_append hA pre.length vh_l (by rw [hvals]; exact List.getElem?_append_mid pre suf (.pair v₀ v₁)) hw_upd]
                rw [hvals, List.set_append_mid pre suf (.pair v₀ v₁) (.pair v₀' v₁)]
              let Ω'_l := Ω_l.updateAbsVals A.absId (pre ++ [.pair v₀' v₁] ++ suf)
              have hA'_l : Ω'_l.findAbs? A.absId =
                  some { A with vals := pre ++ [.pair v₀' v₁] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA (pre ++ [.pair v₀' v₁] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd_l]
                exact huniq
              have hrel' := StateRelEnv.absDeconstructPair
                (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre ++ [.pair v₀' v₁] ++ suf })
                hA'_l rfl hv₀'_bor hplain₁ huniq'_l
              dsimp only [EnvState.stepTo, Ω'_l] at hrel'
              rw [State.updateAbsVals_updateAbsVals] at hrel'
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                rw [Hole.absId?_append]
                exact huniq
              exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
            · by_cases hidx₁ : idx = pre.length + 1
              · subst hidx₁
                rw [List.getElem?_append_pair_snd pre suf v₀ v₁] at hu
                injection hu with heq_u; subst heq_u
                have hlook_v₁ : v₁.lookup vh = some (.sym σ (.pair τ₀ τ₁)) := hlook_app
                have hw_noBor : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).hasNoBorrows = Bool.true := by
                  simp [Val.hasNoBorrows]
                obtain ⟨v₁', hv₁'_upd, _⟩ := Val.update_lookup_self v₁ vh hlook_v₁ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
                have hv₁'_bor : v₁'.hasNoBorrows = Bool.true :=
                  Val.hasNoBorrows_update hplain₁ hw_noBor hv₁'_upd
                have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₀
                have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₁
                have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁'] ++ suf)) := by
                  rw [heq_h, State.update_abs_append_self hA _ (pre.length + 1) vh
                    (List.getElem?_append_pair_snd pre suf v₀ v₁) hv₁'_upd]
                  rw [List.set_append_pair_snd pre suf v₀ v₁ v₁']
                rw [hupd] at hupd_r_eq
                injection hupd_r_eq with heq_r; subst heq_r
                let vh_l := Hole.ValHole.prepend .snd vh
                let h_l := Hole.append (.abs A.absId pre.length) vh_l
                have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                  rw [State.lookup_abs_append hA pre.length vh_l]
                  rw [hvals, List.getElem?_append_mid pre suf (.pair v₀ v₁)]
                  dsimp only
                  rw [Val.lookup_pair_snd_prepend, hlook_v₁]
                have hw_upd : (Val.pair v₀ v₁).update vh_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some (.pair v₀ v₁') := by
                  rw [Val.update_pair_snd_prepend hv₁'_upd]
                have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre ++ [.pair v₀ v₁'] ++ suf)) := by
                  rw [State.update_abs_append hA pre.length vh_l (by rw [hvals]; exact List.getElem?_append_mid pre suf (.pair v₀ v₁)) hw_upd]
                  rw [hvals, List.set_append_mid pre suf (.pair v₀ v₁) (.pair v₀ v₁')]
                let Ω'_l := Ω_l.updateAbsVals A.absId (pre ++ [.pair v₀ v₁'] ++ suf)
                have hA'_l : Ω'_l.findAbs? A.absId =
                    some { A with vals := pre ++ [.pair v₀ v₁'] ++ suf } :=
                  State.findAbs?_updateAbsVals_self hA (pre ++ [.pair v₀ v₁'] ++ suf)
                have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                  unfold State.UniqueAbsAt at huniq ⊢
                  rw [State.countP_absId_eq_of_update A.absId hupd_l]
                  exact huniq
                have hrel' := StateRelEnv.absDeconstructPair
                  (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre ++ [.pair v₀ v₁'] ++ suf })
                  hA'_l rfl hplain₀ hv₁'_bor huniq'_l
                dsimp only [EnvState.stepTo, Ω'_l] at hrel'
                rw [State.updateAbsVals_updateAbsVals] at hrel'
                have huniq_l : h_l.UniqueAbsIn Ω_l := by
                  unfold Hole.UniqueAbsIn
                  rw [Hole.absId?_append]
                  exact huniq
                exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
              · let idx_l := if idx < pre.length then idx else idx - 1
                have hu_l : (pre ++ [.pair v₀ v₁] ++ suf)[idx_l]? = some u := by
                  rw [← List.getElem?_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ idx hidx₀ hidx₁, hu]
                let h_l := Hole.append (.abs A.absId idx_l) vh
                have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
                  rw [State.lookup_abs_append hA idx_l vh]
                  rw [hvals, hu_l]
                  dsimp only
                  exact hlook_app
                obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hlook_app (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
                obtain ⟨pre', suf', hset_l, hset_r⟩ :=
                  List.set_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ u' idx hidx₀ hidx₁
                have hupd_l : Ω_l.update h_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre' ++ [.pair v₀ v₁] ++ suf')) := by
                  rw [State.update_abs_append hA idx_l vh (by rw [hvals]; exact hu_l) hu'_upd]
                  rw [hvals, hset_l]
                have hupd_r_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                    some (Ω_l.updateAbsVals A.absId (pre' ++ [v₀, v₁] ++ suf')) := by
                  rw [heq_h, State.update_abs_append_self hA _ idx vh hu hu'_upd]
                  rw [hset_r]
                rw [hupd] at hupd_r_eq
                injection hupd_r_eq with heq_r; subst heq_r
                have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₀
                have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₁
                let Ω'_l := Ω_l.updateAbsVals A.absId (pre' ++ [.pair v₀ v₁] ++ suf')
                have hA'_l : Ω'_l.findAbs? A.absId =
                    some { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' } :=
                  State.findAbs?_updateAbsVals_self hA (pre' ++ [.pair v₀ v₁] ++ suf')
                have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                  unfold State.UniqueAbsAt at huniq ⊢
                  rw [State.countP_absId_eq_of_update A.absId hupd_l]
                  exact huniq
                have hrel' := StateRelEnv.absDeconstructPair
                  (S_l := S_l.stepTo Ω'_l ρ') (A := { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' })
                  hA'_l rfl hplain₀ hplain₁ huniq'_l
                dsimp only [EnvState.stepTo, Ω'_l] at hrel'
                rw [State.updateAbsVals_updateAbsVals] at hrel'
                have huniq_l : h_l.UniqueAbsIn Ω_l := by
                  unfold Hole.UniqueAbsIn
                  rw [Hole.absId?_append]
                  exact huniq
                exact ⟨_, Or.inr ⟨_, h_l, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩
        · have hne_abs : h.absId? ≠ some A.absId := by
            rw [hroot_id]
            intro hc; injection hc with heq; exact heq_abs heq
          have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [← State.lookup_updateAbsVals_ne_absId (vals' := pre ++ [v₀, v₁] ++ suf) hne_abs, hlook]
          obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hupd_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v₀, v₁] ++ suf) hne_abs hupd_l
          rw [hupd] at hupd_r'; injection hupd_r' with heq_r; subst heq_r
          have hfresh₀_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₀
          have hfresh₁_l := State.FreshSym.of_updateAbsVals_deconstructPair hA hvals huniq hfresh₁
          have hA'_l : Ω'_l.findAbs? A.absId = some A := by
            have hne_root : h.root.absId? ≠ some A.absId := by
              rwa [← Hole.absId?_eq_root_absId?]
            rw [State.findAbs?_of_update_ne_root_absId hne_root hupd_l, hA]
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd_l]
            exact huniq
          have hrel' := StateRelEnv.absDeconstructPair (S_l := S_l.stepTo Ω'_l ρ') hA'_l hvals hplain₀ hplain₁ huniq'_l
          have huniq_l : h.UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn at huniq_h ⊢
            rw [hroot_id] at huniq_h ⊢
            dsimp only at huniq_h ⊢
            rwa [State.uniqueAbsAt_updateAbsVals] at huniq_h
          exact ⟨_, Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩, hrel'⟩

theorem StateRelEnv.expandPair_refine_helper
    {S_r : EnvState} {Ω'_r_prime Ω'_r : State} {h : Hole} {σ σ₀ σ₁ σ₀' σ₁' : SymId}
    {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_mid : (S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)).WF)
    (hlook : S_r.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hupd' : S_r.Ω.update h (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_r_prime)
    (hne' : σ₀' ≠ σ₁')
    (hfr0' : Ω'_r.FreshSym σ₀')
    (hfr1' : Ω'_r.FreshSym σ₁')
    (hfresh₀ : S_r.Ω.FreshSym σ₀)
    (hfresh₁ : S_r.Ω.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : S_r.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    StateRelEnv
      (S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
      (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  let S_mid := S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)
  obtain ⟨Ω_ref, hupd_self, _⟩ := State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
  have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
    State.FreshSym.of_update hfresh₀ hupd_self (hfresh₀.containsSym_false_of_lookup hlook)
  have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
    State.FreshSym.of_update hfresh₁ hupd_self (hfresh₁.containsSym_false_of_lookup hlook)
  have hlook' : S_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
    State.lookup_of_update hupd'
  have hupd_ref : Ω'_r_prime.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
    (State.update_idem hupd' _).trans hupd_self
  have hupd_r : Ω'_r_prime.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd' _).trans hupd
  have huniq' : ∀ absId, h.root.absId? = some absId → Ω'_r_prime.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hupd']
      exact Hole.uniqueAbsIn_iff_countP.mp huniq a ha
  have hp := StateRelMEnv.toSymbolic_pair_of_update_fresh hS_mid hlook' rfl rfl
    (by simpa [S_mid, mt symVar_inj.mp hne'] using EvalVal.sym (Ω := S_mid.Ω) (ρ := S_mid.ρ) σ₀' τ₀)
    (by simpa [S_mid] using EvalVal.sym (Ω := S_mid.Ω) (ρ := S_mid.ρ) σ₁' τ₁)
    rfl rfl huniq' hupd_ref hfresh₀_ref hfresh₁_ref hne hupd_r
  let ρ'_r := (S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
  have hno_Sr : S_r.ρ.NoTmpVars := fun i => by
    have h0 := hS_mid.no_tmp i
    simpa [S_mid, (symVar_ne_tmpVar _ i).symm] using h0
  refine (hp.trans_zero_right (StateRelMEnv.of_wf_left_eq (hp.preserves_wf hS_mid) ρ'_r
    (HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hno_Sr (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _)
    (fun σ' hnot => ?_) (fun A _ => by simp [ρ'_r, (symVar_ne_backVar _ A.absId).symm])
    (fun id _ => by simp [ρ'_r, identToHLLC_ne_symVar id]))).to_stateRelEnv
  have hn0' : σ' ≠ σ₀' := fun e => hnot (e ▸ hfr0')
  have hn1' : σ' ≠ σ₁' := fun e => hnot (e ▸ hfr1')
  by_cases h1 : σ' = σ₁
  · subst h1; simp [ρ'_r]
  · by_cases h0 : σ' = σ₀ <;>
      simp [ρ'_r, h0, mt symVar_inj.mp h1, mt symVar_inj.mp hn0', mt symVar_inj.mp hn1']

alias StateRelEnv.expandPair_refine := StateRelEnv.expandPair_refine_helper

private theorem State.lookup_pushAbs_of_not_insideAbs_priv {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup, ih hnotAbs]

private theorem State.update_pushAbs_of_not_insideAbs_priv
    (Ω : State) (A : RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_not_insideAbs_priv (Ω := Ω) (h := h') hnotAbs A
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

theorem State.update_pushAbsList_of_not_insideAbs_helper
    (Ω : State) (As : List RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction As generalizing Ω with
  | nil => simp [State.pushAbsList]
  | cons A As ih =>
    have h_eq : Ω.pushAbsList (A :: As) = (Ω.pushAbs A).pushAbsList As := by
      cases Ω; simp [State.pushAbsList, State.pushAbs]
    rw [h_eq, ih (Ω.pushAbs A), State.update_pushAbs_of_not_insideAbs_priv Ω A w hnotAbs]
    cases hupd : Ω.update h w with
    | none => simp
    | some Ω' =>
      simp only [Option.map_some, Option.some.injEq]
      cases Ω'; simp [State.pushAbsList, State.pushAbs]

theorem ToAbs.exists_lookup_sym {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {u₀ : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hA : A ∈ As) (hu₀ : u₀ ∈ A.vals)
    (hsub : u₀.lookup vh = some (.sym σ τ)) :
    ∃ vh', v.lookup vh' = some (.sym σ τ) := by
  induction hto generalizing A u₀ vh with
  | empty _ =>
    nomatch hA
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | sumLeft _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .left vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sumRight _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .right vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hAl | hAr
    · obtain ⟨vh', hvh'⟩ := ihl hAl hu₀ hsub
      exact ⟨Hole.ValHole.prepend .fst vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
    · obtain ⟨vh', hvh'⟩ := ihr hAr hu₀ hsub
      exact ⟨Hole.ValHole.prepend .snd vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sharedBorrow _ _ ℓ' =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hsub
    cases hEq
  | sharedLoan _ _ ℓ' v' =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | mutLoan _ _ ℓ' τ' =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hsub
    cases hEq
  | @mutBorrow ℓ' v_in As_in _ _ τ' _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu₀
    rcases hu₀ with rfl | ⟨A_in, hA_in, hu_in⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hsub
      · rw [Val.lookup_prepend] at hsub
        cases δ₀ <;> simp [Val.lookup] at hsub
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hsub
        cases hEq
    · obtain ⟨vh', hvh'⟩ := ih hA_in hu_in hsub
      exact ⟨Hole.ValHole.prepend .borrowMut vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩

theorem MergeAbs.update_val {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    {idx : Nat} {u : Val} (hu : A.vals[idx]? = some u)
    {vh : ValHole} {σ : SymId} {τ₀ τ₁ : Ty}
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    {w u' : Val} (hupd : u.update vh w = some u') :
    (∃ idx₀, A₀.vals[idx₀]? = some u ∧
      MergeAbs { A₀ with vals := A₀.vals.set idx₀ u' } A₁ { A with vals := A.vals.set idx u' }) ∨
    (∃ idx₁, A₁.vals[idx₁]? = some u ∧
      MergeAbs A₀ { A₁ with vals := A₁.vals.set idx₁ u' } { A with vals := A.vals.set idx u' }) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    by_cases hlt : idx < A₀.vals.length
    · left
      refine ⟨idx, ?_, ?_⟩
      · rw [List.getElem?_append_left hlt] at hu; exact hu
      · have hset := List.set_append_left idx u' (s := A₀.vals) (t := A₁.vals) hlt
        have hm := MergeAbs.union { A₀ with vals := A₀.vals.set idx u' } A₁ absId
        dsimp only at hm ⊢
        rw [hset]
        exact hm
    · right
      have hle : A₀.vals.length ≤ idx := by omega
      let idx₁ := idx - A₀.vals.length
      refine ⟨idx₁, ?_, ?_⟩
      · rw [List.getElem?_append_right hle] at hu; exact hu
      · have hset := List.set_append_right idx u' (s := A₀.vals) (t := A₁.vals) hle
        have hm := MergeAbs.union A₀ { A₁ with vals := A₁.vals.set idx₁ u' } absId
        dsimp only at hm ⊢
        rw [hset]
        exact hm
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hinner ih =>
    rcases ih hu with ⟨idx₀, hu₀, hm₀⟩ | ⟨idx₁, hu₁, hm₁⟩
    · left
      by_cases hlt : idx₀ < pre₀.length
      · refine ⟨idx₀, ?_, ?_⟩
        · rw [hvals₀, List.getElem?_append_left]
          · rw [List.getElem?_append_left hlt]
            rw [List.getElem?_append_left hlt] at hu₀
            exact hu₀
          · simp only [List.length_append, List.length_singleton]; omega
        · rw [hvals₀]
          have hlen : idx₀ < (pre₀ ++ [Val.loanMut ℓ τ]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_left idx₀ u' (s := pre₀ ++ [Val.loanMut ℓ τ]) (t := suf₀) hlen
          have h2 := List.set_append_left idx₀ u' (s := pre₀) (t := [Val.loanMut ℓ τ]) hlt
          have h3 := List.set_append_left idx₀ u' (s := pre₀) (t := suf₀) hlt
          have hgoal : MergeAbs
              { absId := A₀.absId, regions := A₀.regions, vals := (pre₀.set idx₀ u') ++ [Val.loanMut ℓ τ] ++ suf₀ }
              A₁
              { absId := A.absId, regions := A.regions, vals := A.vals.set idx u' } :=
            MergeAbs.mutCancel rfl hvals₁ (by rwa [h3] at hm₀)
          rw [h1, h2]
          exact hgoal
      · have hle : pre₀.length ≤ idx₀ := by omega
        refine ⟨idx₀ + 1, ?_, ?_⟩
        · rw [hvals₀]
          have hle' : (pre₀ ++ [Val.loanMut ℓ τ]).length ≤ idx₀ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [List.getElem?_append_right hle']
          rw [List.getElem?_append_right hle] at hu₀
          have hsub : idx₀ + 1 - (pre₀ ++ [Val.loanMut ℓ τ]).length = idx₀ - pre₀.length := by
            simp only [List.length_append, List.length_singleton]; omega
          rwa [hsub]
        · rw [hvals₀]
          have hle' : (pre₀ ++ [Val.loanMut ℓ τ]).length ≤ idx₀ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_right (idx₀ + 1) u' (s := pre₀ ++ [Val.loanMut ℓ τ]) (t := suf₀) hle'
          have h2 := List.set_append_right idx₀ u' (s := pre₀) (t := suf₀) hle
          have hsub : idx₀ + 1 - (pre₀ ++ [Val.loanMut ℓ τ]).length = idx₀ - pre₀.length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hgoal : MergeAbs
              { absId := A₀.absId, regions := A₀.regions, vals := pre₀ ++ [Val.loanMut ℓ τ] ++ (suf₀.set (idx₀ - pre₀.length) u') }
              A₁
              { absId := A.absId, regions := A.regions, vals := A.vals.set idx u' } :=
            MergeAbs.mutCancel rfl hvals₁ (by rwa [h2] at hm₀)
          rw [h1, hsub]
          exact hgoal
    · right
      by_cases hlt : idx₁ < pre₁.length
      · refine ⟨idx₁, ?_, ?_⟩
        · rw [hvals₁, List.getElem?_append_left]
          · rw [List.getElem?_append_left hlt]
            rw [List.getElem?_append_left hlt] at hu₁
            exact hu₁
          · simp only [List.length_append, List.length_singleton]; omega
        · rw [hvals₁]
          have hlen : idx₁ < (pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_left idx₁ u' (s := pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]) (t := suf₁) hlen
          have h2 := List.set_append_left idx₁ u' (s := pre₁) (t := [Val.borrowMut ℓ (.ignored τ)]) hlt
          have h3 := List.set_append_left idx₁ u' (s := pre₁) (t := suf₁) hlt
          have hgoal : MergeAbs
              A₀
              { absId := A₁.absId, regions := A₁.regions, vals := (pre₁.set idx₁ u') ++ [Val.borrowMut ℓ (.ignored τ)] ++ suf₁ }
              { absId := A.absId, regions := A.regions, vals := A.vals.set idx u' } :=
            MergeAbs.mutCancel hvals₀ rfl (by rwa [h3] at hm₁)
          rw [h1, h2]
          exact hgoal
      · have hle : pre₁.length ≤ idx₁ := by omega
        refine ⟨idx₁ + 1, ?_, ?_⟩
        · rw [hvals₁]
          have hle' : (pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]).length ≤ idx₁ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [List.getElem?_append_right hle']
          rw [List.getElem?_append_right hle] at hu₁
          have hsub : idx₁ + 1 - (pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]).length = idx₁ - pre₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          rwa [hsub]
        · rw [hvals₁]
          have hle' : (pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]).length ≤ idx₁ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_right (idx₁ + 1) u' (s := pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]) (t := suf₁) hle'
          have h2 := List.set_append_right idx₁ u' (s := pre₁) (t := suf₁) hle
          have hsub : idx₁ + 1 - (pre₁ ++ [Val.borrowMut ℓ (.ignored τ)]).length = idx₁ - pre₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hgoal : MergeAbs
              A₀
              { absId := A₁.absId, regions := A₁.regions, vals := pre₁ ++ [Val.borrowMut ℓ (.ignored τ)] ++ (suf₁.set (idx₁ - pre₁.length) u') }
              { absId := A.absId, regions := A.regions, vals := A.vals.set idx u' } :=
            MergeAbs.mutCancel hvals₀ rfl (by rwa [h2] at hm₁)
          rw [h1, hsub]
          exact hgoal
  | @sharedCancel A₀ A₁ A ℓ τ_shr v pre₁ suf₁ hloan hvals₁ hinner ih =>
    rcases ih hu with ⟨idx₀, hu₀, hm₀⟩ | ⟨idx₁, hu₁, hm₁⟩
    · left
      refine ⟨idx₀, hu₀, ?_⟩
      by_cases heq : u = Val.loanShr ℓ v
      · subst heq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Val.lookup] at hlook
        · rw [Val.lookup_prepend] at hlook
          cases δ <;> simp only [Val.lookup] at hlook <;> try contradiction
          rw [Val.update_prepend] at hupd
          dsimp only at hupd
          obtain ⟨v'_in, hv_upd, _⟩ := Val.update_lookup_self v vh' hlook w
          rw [hv_upd] at hupd
          simp only [Option.map] at hupd
          injection hupd with heq_u'
          subst heq_u'
          have hlen : idx₀ < A₀.vals.length := (List.getElem?_eq_some_iff.mp hu₀).1
          have hmem' : Val.loanShr ℓ v'_in ∈ (A₀.vals.set idx₀ (.loanShr ℓ v'_in)) :=
            List.mem_of_getElem? (List.getElem?_set_self hlen)
          exact MergeAbs.sharedCancel hmem' hvals₁ hm₀
      · have hlen : idx₀ < A₀.vals.length := (List.getElem?_eq_some_iff.mp hu₀).1
        have hmem' : Val.loanShr ℓ v ∈ (A₀.vals.set idx₀ u') := by
          obtain ⟨idx_loan, hidx_loan⟩ := List.mem_iff_getElem?.mp hloan
          have hne_idx : idx₀ ≠ idx_loan := by
            intro hc; subst hc; rw [hu₀] at hidx_loan; injection hidx_loan with h_inj; exact heq h_inj
          exact List.mem_of_getElem? (by rw [List.getElem?_set_ne hne_idx, hidx_loan])
        exact MergeAbs.sharedCancel hmem' hvals₁ hm₀
    · right
      by_cases hlt : idx₁ < pre₁.length
      · refine ⟨idx₁, ?_, ?_⟩
        · rw [hvals₁, List.getElem?_append_left]
          · rw [List.getElem?_append_left hlt]
            rw [List.getElem?_append_left hlt] at hu₁
            exact hu₁
          · simp only [List.length_append, List.length_singleton]; omega
        · have hlen : idx₁ < (pre₁ ++ [Val.borrowShr ℓ τ_shr]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_left idx₁ u' (s := pre₁ ++ [Val.borrowShr ℓ τ_shr]) (t := suf₁) hlen
          have h2 := List.set_append_left idx₁ u' (s := pre₁) (t := [Val.borrowShr ℓ τ_shr]) hlt
          have h3 := List.set_append_left idx₁ u' (s := pre₁) (t := suf₁) hlt
          have hgoal : MergeAbs A₀ { absId := A₁.absId, regions := A₁.regions, vals := (pre₁.set idx₁ u') ++ [Val.borrowShr ℓ τ_shr] ++ suf₁ }
              { A with vals := A.vals.set idx u' } :=
            MergeAbs.sharedCancel hloan rfl (by rwa [h3] at hm₁)
          rw [hvals₁, h1, h2]
          exact hgoal
      · have hle : pre₁.length ≤ idx₁ := by omega
        refine ⟨idx₁ + 1, ?_, ?_⟩
        · rw [hvals₁]
          have hle' : (pre₁ ++ [Val.borrowShr ℓ τ_shr]).length ≤ idx₁ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [List.getElem?_append_right hle']
          rw [List.getElem?_append_right hle] at hu₁
          have hsub : idx₁ + 1 - (pre₁ ++ [Val.borrowShr ℓ τ_shr]).length = idx₁ - pre₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          rwa [hsub]
        · have hle' : (pre₁ ++ [Val.borrowShr ℓ τ_shr]).length ≤ idx₁ + 1 := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.set_append_right (idx₁ + 1) u' (s := pre₁ ++ [Val.borrowShr ℓ τ_shr]) (t := suf₁) hle'
          have h2 := List.set_append_right idx₁ u' (s := pre₁) (t := suf₁) hle
          have hsub : idx₁ + 1 - (pre₁ ++ [Val.borrowShr ℓ τ_shr]).length = idx₁ - pre₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hgoal : MergeAbs A₀ { absId := A₁.absId, regions := A₁.regions, vals := pre₁ ++ [Val.borrowShr ℓ τ_shr] ++ (suf₁.set (idx₁ - pre₁.length) u') }
              { A with vals := A.vals.set idx u' } :=
            MergeAbs.sharedCancel hloan rfl (by rwa [h2] at hm₁)
          rw [hvals₁, h1, hsub]
          exact hgoal

theorem ToAbs.update_val {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As)
    {B : RegionAbs} (hB : B ∈ As)
    {idx : Nat} {u : Val} (hu : B.vals[idx]? = some u)
    {vh : ValHole} {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty}
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    {u' : Val} (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    ∃ vh_v v',
      v.lookup vh_v = some (.sym σ (.pair τ₀ τ₁)) ∧
      v.update vh_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v' ∧
      ToAbs v' (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx u' } else C)) := by
  induction hto generalizing B idx u vh u' with
  | empty _ => nomatch hB
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      refine ⟨vh, u', hlook, hupd, ?_⟩
      simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero]
      exact ToAbs.plain absId regions (Val.isPlainVal_update hplain rfl hupd)
  | @sumLeft _ τ_r _ _ ih =>
    obtain ⟨vh_v, v'', hlk, hup, hto'⟩ := ih hB hu hlook hupd
    refine ⟨Hole.ValHole.prepend .left vh_v, .left v'' τ_r, ?_, ?_, ToAbs.sumLeft hto'⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk
    · rw [Val.update_prepend]; simpa [Val.update] using hup
  | @sumRight _ τ_l _ _ ih =>
    obtain ⟨vh_v, v'', hlk, hup, hto'⟩ := ih hB hu hlook hupd
    refine ⟨Hole.ValHole.prepend .right vh_v, .right v'' τ_l, ?_, ?_, ToAbs.sumRight hto'⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk
    · rw [Val.update_prepend]; simpa [Val.update] using hup
  | @pair v_l v_r As_l As_r hl hr hdisj ihl ihr =>
    rcases List.mem_append.mp hB with hBl | hBr
    · obtain ⟨vh_l, v'_l, hlk, hup, hto_l⟩ := ihl hBl hu hlook hupd
      have hnot_r : B.absId ∉ As_r.map RegionAbs.absId := hdisj B.absId (List.mem_map_of_mem hBl)
      refine ⟨Hole.ValHole.prepend .fst vh_l, .pair v'_l v_r, ?_, ?_, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk
      · rw [Val.update_prepend]; simpa [Val.update] using hup
      · rw [List.map_append, RegionAbs.map_set_vals_eq_self hnot_r]
        exact ToAbs.pair hto_l hr (by rwa [RegionAbs.map_absId_set_vals])
    · obtain ⟨vh_r, v'_r, hlk, hup, hto_r⟩ := ihr hBr hu hlook hupd
      have hnot_l : B.absId ∉ As_l.map RegionAbs.absId := fun hm => hdisj B.absId hm (List.mem_map_of_mem hBr)
      refine ⟨Hole.ValHole.prepend .snd vh_r, .pair v_l v'_r, ?_, ?_, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk
      · rw [Val.update_prepend]; simpa [Val.update] using hup
      · rw [List.map_append, RegionAbs.map_set_vals_eq_self hnot_l]
        exact ToAbs.pair hl hto_r (by rwa [RegionAbs.map_absId_set_vals])
  | sharedBorrow absId regions ℓ' =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      exact False.elim (not_lookup_sym_of_borrowShr hlook)
  | sharedLoan absId regions ℓ' v_s =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp only [Val.lookup] at hlook <;> try contradiction
        rw [Val.update_prepend] at hupd
        obtain ⟨v'_s, hvs_upd, _⟩ := Val.update_lookup_self v_s vh' hlook (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
        dsimp only [Val.update] at hupd; rw [hvs_upd] at hupd; injection hupd with hu'_eq; subst hu'_eq
        refine ⟨Hole.ValHole.prepend .loanShr vh', .loanShr ℓ' v'_s, ?_, ?_, ?_⟩
        · rw [Val.lookup_prepend]; exact hlook
        · rw [Val.update_prepend]; simp [hvs_upd]
        · simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero]
          exact ToAbs.sharedLoan absId regions ℓ' v'_s
  | mutLoan absId regions ℓ' τ' =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook; cases hEq
  | @mutBorrow ℓ' v_in As_in absId regions τ' hnoBorBot hinner hnotMem hsize hty ih =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨B_in, hB_in, j, hBj, hset_flat⟩ := RegionAbs.flatMap_vals_getElem?_set hinner.nodup_absId hu u'
      obtain ⟨vh_in, v'_in, hlk_in, hup_in, hto_in⟩ := ih hB_in hBj hlook hupd
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, .borrowMut ℓ' v'_in, ?_, ?_, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk_in
      · rw [Val.update_prepend]; simpa [Val.update] using hup_in
      · simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_succ, ← hset_flat]
        exact ToAbs.mutBorrow absId regions (Val.hasNoBorrowsOrBot_update hnoBorBot rfl hup_in) hto_in
          (by rwa [RegionAbs.map_absId_set_vals])
          ((Val.update_sizeof_eq hlk_in hup_in rfl).trans hsize)
          ((Val.update_ty_eq hlk_in hup_in rfl).trans hty)

theorem exists_fresh_sym_pair₃ (Ω₁ Ω₂ Ω₃ : State) :
    ∃ σ₀' σ₁' : SymId, σ₀' ≠ σ₁' ∧
      Ω₁.FreshSym σ₀' ∧ Ω₁.FreshSym σ₁' ∧
      Ω₂.FreshSym σ₀' ∧ Ω₂.FreshSym σ₁' ∧
      Ω₃.FreshSym σ₀' ∧ Ω₃.FreshSym σ₁' := by
  refine ⟨max (max Ω₁.maxSym Ω₂.maxSym) Ω₃.maxSym + 1, max (max Ω₁.maxSym Ω₂.maxSym) Ω₃.maxSym + 2,
    Nat.ne_of_lt (by omega),
    State.freshSym_of_maxSym_lt (by omega), State.freshSym_of_maxSym_lt (by omega),
    State.freshSym_of_maxSym_lt (by omega), State.freshSym_of_maxSym_lt (by omega),
    State.freshSym_of_maxSym_lt (by omega), State.freshSym_of_maxSym_lt (by omega)⟩

theorem StateRelEnv.expandPair_refine_wf
    {S_r : EnvState} {Ω'_r_prime Ω'_r : State} {h : Hole} {σ σ₀ σ₁ σ₀' σ₁' : SymId}
    {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_r : S_r.WF)
    (hlook : S_r.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : S_r.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hupd' : S_r.Ω.update h (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_r_prime)
    (hfresh₀'_r : S_r.Ω.FreshSym σ₀')
    (hfresh₁'_r : S_r.Ω.FreshSym σ₁')
    (hne' : σ₀' ≠ σ₁')
    (hfr0' : Ω'_r.FreshSym σ₀')
    (hfr1' : Ω'_r.FreshSym σ₁')
    (hfresh₀ : S_r.Ω.FreshSym σ₀)
    (hfresh₁ : S_r.Ω.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : S_r.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    (S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)).WF ∧
    StateRelEnv
      (S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
      (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  have hstep_mid : IsZeroOrOneExpandPairEnv S_r
      (S_r.stepTo Ω'_r_prime ((S_r.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)) :=
    Or.inr ⟨Ω'_r_prime, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook, hlook_ρ,
      hfresh₀'_r, hfresh₁'_r, hne', hupd', huniq, rfl⟩
  have hS_mid := ReorgEnv.preserves_wf hS_r hstep_mid.toReorgEnv
  exact ⟨hS_mid, StateRelEnv.expandPair_refine_helper hS_mid hlook hupd' hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq⟩

theorem list_flatMap_set_eq_of_eq {α β : Type} {f : α → List β} :
    ∀ {L : List α} {idx : Nat} {u w : α},
      L[idx]? = some u → f w = f u → (L.set idx w).flatMap f = L.flatMap f
  | [], _, _, _, hget, _ => by simp at hget
  | x :: xs, 0, u, w, hget, hfw => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp [hfw]
  | x :: xs, n + 1, u, w, hget, hfw => by
    simp only [List.getElem?_cons_succ] at hget
    simp [list_flatMap_set_eq_of_eq hget hfw]

theorem Val.expandPair_invariance {v v' : Val} {vh : ValHole}
    {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty}
    (hlook : v.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : v.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v') :
    v'.activeLoansMut = v.activeLoansMut ∧
    v'.activeLoansMutTyped = v.activeLoansMutTyped ∧
    v'.activeBorrowsMutTyped = v.activeBorrowsMutTyped ∧
    (∀ e_u table, reconstructBorrowedVal v' e_u table = reconstructBorrowedVal v e_u table) ∧
    (∀ e_u table, extractBorrowsMutExprs v' e_u table = extractBorrowsMutExprs v e_u table) := by
  let w_new := Val.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)
  change v.update vh w_new = some v' at hupd
  induction v generalizing vh v' with
  | sym s t =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      rcases hlook with ⟨rfl, rfl⟩; subst hupd
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> dsimp only [Val.lookup, Option.bind, Val.update] at hlook hupd <;> try contradiction
      · cases hup : a.update vh' w_new with
        | none => simp [hup] at hupd
        | some a' =>
          simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
          obtain ⟨h1, h2, h3, h4, h5⟩ := iha hlook hup
          exact ⟨by simp [Val.activeLoansMut, h1], by simp [Val.activeLoansMutTyped, h2],
            by simp [Val.activeBorrowsMutTyped, h3],
            fun e_u tb => by simp [reconstructBorrowedVal, h1, h4],
            fun e_u tb => by simp [extractBorrowsMutExprs, h5]⟩
      · cases hup : b.update vh' w_new with
        | none => simp [hup] at hupd
        | some b' =>
          simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
          obtain ⟨h1, h2, h3, h4, h5⟩ := ihb hlook hup
          exact ⟨by simp [Val.activeLoansMut, h1], by simp [Val.activeLoansMutTyped, h2],
            by simp [Val.activeBorrowsMutTyped, h3],
            fun e_u tb => by simp [reconstructBorrowedVal, h1, h4],
            fun e_u tb => by simp [extractBorrowsMutExprs, h5]⟩
  | left a τ_r iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> dsimp only [Val.lookup, Option.bind, Val.update] at hlook hupd <;> try contradiction
      cases hup : a.update vh' w_new with
      | none => simp [hup] at hupd
      | some a' =>
        simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
        obtain ⟨h1, h2, h3, h4, h5⟩ := iha hlook hup
        exact ⟨h1, h2, h3, fun e_u tb => by simp [reconstructBorrowedVal, h1, h4],
          fun e_u tb => by simp [extractBorrowsMutExprs, h5]⟩
  | right a τ_l iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> dsimp only [Val.lookup, Option.bind, Val.update] at hlook hupd <;> try contradiction
      cases hup : a.update vh' w_new with
      | none => simp [hup] at hupd
      | some a' =>
        simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
        obtain ⟨h1, h2, h3, h4, h5⟩ := iha hlook hup
        exact ⟨h1, h2, h3, fun e_u tb => by simp [reconstructBorrowedVal, h1, h4],
          fun e_u tb => by simp [extractBorrowsMutExprs, h5]⟩
  | borrowMut ℓ a iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> dsimp only [Val.lookup, Option.bind, Val.update] at hlook hupd <;> try contradiction
      cases hup : a.update vh' w_new with
      | none => simp [hup] at hupd
      | some a' =>
        simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
        obtain ⟨h1, h2, _, h4, _⟩ := iha hlook hup
        exact ⟨h1, h2, by simp [Val.activeBorrowsMutTyped, Val.update_ty_eq hlook hup rfl],
          fun e_u tb => h4 e_u tb, fun e_u tb => by simp [extractBorrowsMutExprs, h4]⟩
  | loanShr ℓ a iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> dsimp only [Val.lookup, Option.bind, Val.update] at hlook hupd <;> try contradiction
      cases hup : a.update vh' w_new with
      | none => simp [hup] at hupd
      | some a' =>
        simp only [hup, Option.map_some, Option.some.injEq] at hupd; subst hupd
        obtain ⟨h1, h2, h3, h4, h5⟩ := iha hlook hup
        exact ⟨h1, h2, h3, h4, h5⟩

theorem ToAbsEnv.update_val {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx_env : Nat}
    (hto : ToAbsEnv e_u v As ρ idx_env ρ_out)
    {B : RegionAbs} (hB : B ∈ As)
    {idx : Nat} {u : Val} (hu : B.vals[idx]? = some u)
    {vh : ValHole} {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty}
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    {u' : Val} (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    ∃ vh_v v',
      v.lookup vh_v = some (.sym σ (.pair τ₀ τ₁)) ∧
      v.update vh_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v' ∧
      ToAbsEnv e_u v'
        (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx u' } else C))
        ρ idx_env ρ_out := by
  induction hto generalizing B idx u vh u' with
  | empty _ => nomatch hB
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      refine ⟨vh, u', hlook, hupd, ?_⟩
      simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero]
      exact ToAbsEnv.plain absId regions (Val.isPlainVal_update hplain rfl hupd)
  | @sumLeft _ _ τ_r _ _ _ _ _ ih =>
    obtain ⟨vh_v, v'', hlk, hup, hto'⟩ := ih hB hu hlook hupd
    exact ⟨Hole.ValHole.prepend .left vh_v, .left v'' τ_r,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
      by rw [Val.update_prepend]; simpa [Val.update] using hup, ToAbsEnv.sumLeft hto'⟩
  | @sumRight _ _ τ_l _ _ _ _ _ ih =>
    obtain ⟨vh_v, v'', hlk, hup, hto'⟩ := ih hB hu hlook hupd
    exact ⟨Hole.ValHole.prepend .right vh_v, .right v'' τ_l,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
      by rw [Val.update_prepend]; simpa [Val.update] using hup, ToAbsEnv.sumRight hto'⟩
  | @pair _ v_l v_r As_l As_r _ _ _ _ hl hr hdisj ihl ihr =>
    rcases List.mem_append.mp hB with hBl | hBr
    · obtain ⟨vh_l, v'_l, hlk, hup, hto_l⟩ := ihl hBl hu hlook hupd
      have hnot_r : B.absId ∉ As_r.map RegionAbs.absId := hdisj B.absId (List.mem_map_of_mem hBl)
      refine ⟨Hole.ValHole.prepend .fst vh_l, .pair v'_l v_r,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
        by rw [Val.update_prepend]; simpa [Val.update] using hup, ?_⟩
      rw [List.map_append, RegionAbs.map_set_vals_eq_self hnot_r]
      exact ToAbsEnv.pair hto_l hr (by rwa [RegionAbs.map_absId_set_vals])
    · obtain ⟨vh_r, v'_r, hlk, hup, hto_r⟩ := ihr hBr hu hlook hupd
      have hnot_l : B.absId ∉ As_l.map RegionAbs.absId := fun hm => hdisj B.absId hm (List.mem_map_of_mem hBr)
      refine ⟨Hole.ValHole.prepend .snd vh_r, .pair v_l v'_r,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
        by rw [Val.update_prepend]; simpa [Val.update] using hup, ?_⟩
      rw [List.map_append, RegionAbs.map_set_vals_eq_self hnot_l]
      exact ToAbsEnv.pair hl hto_r (by rwa [RegionAbs.map_absId_set_vals])
  | sharedBorrow _ _ _ _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      exact False.elim (not_lookup_sym_of_borrowShr hlook)
  | @sharedLoan e_cur absId regions ℓ' v_s ρ_cur idx₀ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp only [Val.lookup] at hlook <;> try contradiction
        rw [Val.update_prepend] at hupd
        obtain ⟨v'_s, hvs_upd, _⟩ := Val.update_lookup_self v_s vh' hlook (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
        dsimp only [Val.update] at hupd; rw [hvs_upd] at hupd; injection hupd with hu'_eq; subst hu'_eq
        obtain ⟨_, h2, _, _, h5⟩ := Val.expandPair_invariance hlook hvs_upd
        have happly : applyToAbsSharedLoanEnv e_cur v'_s absId ρ_cur idx₀ =
            applyToAbsSharedLoanEnv e_cur v_s absId ρ_cur idx₀ := by
          simp only [applyToAbsSharedLoanEnv, h2, h5]
        refine ⟨Hole.ValHole.prepend .loanShr vh', .loanShr ℓ' v'_s,
          by rw [Val.lookup_prepend]; exact hlook,
          by rw [Val.update_prepend]; simp [hvs_upd], ?_⟩
        simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero, ← happly]
        exact ToAbsEnv.sharedLoan absId regions ℓ' v'_s
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook; cases hEq
  | @mutBorrow e_cur ℓ' v_in As_in absId regions τ' ρ_cur idx₀ hnoBorBot hinner hnotMem hsize hty =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨B_in, hB_in, j, hBj, hset_flat⟩ := RegionAbs.flatMap_vals_getElem?_set hinner.nodup_absId hu u'
      obtain ⟨vh_in, v'_in, hlk_in, hup_in, hto_in⟩ := ToAbs.update_val hinner hB_in hBj hlook hupd
      let As'_in := As_in.map (fun C => if C.absId == B_in.absId then { C with vals := B_in.vals.set j u' } else C)
      have hloans_eq : (As'_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped =
          (As_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped :=
        (congrArg (List.flatMap Val.activeLoansMutTyped) hset_flat).trans
          (list_flatMap_set_eq_of_eq hu (Val.expandPair_invariance hlook hupd).2.1)
      have happly : applyToAbsMutBorrowEnv e_cur v'_in As'_in absId ρ_cur idx₀ =
          applyToAbsMutBorrowEnv e_cur v_in As_in absId ρ_cur idx₀ := by
        simp only [applyToAbsMutBorrowEnv, hloans_eq, (Val.expandPair_invariance hlk_in hup_in).2.2.2.1]
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, .borrowMut ℓ' v'_in,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk_in,
        by rw [Val.update_prepend]; simpa [Val.update] using hup_in, ?_⟩
      simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_succ, ← hset_flat, ← happly]
      exact ToAbsEnv.mutBorrow absId regions (Val.hasNoBorrowsOrBot_update hnoBorBot rfl hup_in) hto_in
        (by rwa [RegionAbs.map_absId_set_vals])
        ((Val.update_sizeof_eq hlk_in hup_in rfl).trans hsize)
        ((Val.update_ty_eq hlk_in hup_in rfl).trans hty)

private theorem expandPair_comm_toAbs_finish
    {S_l : EnvState} {Ω'_l Ω'_r : State} {u : Unnamed} {v_u v'_u : Val}
    {As As' : List RegionAbs} {e_src : HLLC.Expr} {ρ_out : HLLCEnv}
    {h : Hole} {σ σ₀ σ₁ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hS_r : (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).WF)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v_u e_src)
    (hstep_l : IsZeroOrOneExpandPairEnv S_l
      (S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)))
    (hlook'_u : Ω'_l (.unnamed u) = some v'_u)
    (hv'_bot : v'_u.isBot = v_u.isBot)
    (hv'_ty : v'_u.ty = v_u.ty)
    (htoAbs_new : ToAbsEnv e_src v'_u As' (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup' : (As'.map RegionAbs.absId).Nodup)
    (hfreshAbs' : ∀ A ∈ As', Ω'_l.FreshAbsId A.absId)
    (hlook_h : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : ρ_out.lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hupd' : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).update h (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
      some ((Ω'_l.erase (.unnamed u)).pushAbsList As'))
    (hfresh₀'_r : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).FreshSym σ₀')
    (hfresh₁'_r : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).FreshSym σ₁')
    (hne' : σ₀' ≠ σ₁')
    (hfr0' : Ω'_r.FreshSym σ₀')
    (hfr1' : Ω'_r.FreshSym σ₁')
    (hfresh₀ : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).FreshSym σ₀)
    (hfresh₁ : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq_h : h.UniqueAbsIn ((S_l.Ω.erase (.unnamed u)).pushAbsList As)) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧
      StateRelEnv S'_l
        ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r
          ((ρ_out.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  let S_r := S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out
  let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
  have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
  have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) := by
    simp [ρ'_l, anonVar_ne_symVar u _]
  have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v'_u e_src := by
    cases hsrc with
    | bound hb => exact .bound (hu_eq.trans hb)
    | unbound hbot hu => rw [← hv'_ty]; exact .unbound (hv'_bot.trans hbot) (hu_eq.trans hu)
  obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs_new.reexec_closed he_src (ρ'_l.erase (anonVar u))
  have hrel_toAbs : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo ((Ω'_l.erase (.unnamed u)).pushAbsList As') ρ'_mid) :=
    StateRelEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'_u hsrc' htoAbs' hnodup' hfreshAbs'
  obtain ⟨hS_mid, hrel_refine⟩ := StateRelEnv.expandPair_refine_wf hS_r hlook_h hlook_ρ hupd'
    hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
  have heq_mid : StateRelEnv
      ((S_l.stepTo Ω'_l ρ'_l).stepTo ((Ω'_l.erase (.unnamed u)).pushAbsList As') ρ'_mid)
      (S_r.stepTo ((Ω'_l.erase (.unnamed u)).pushAbsList As') ((ρ_out.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)) :=
    StateRelEnv.of_wf_sym_abs rfl (hrel_toAbs.preserves_wf hS'_l) hS_mid
      (fun σ'' _ => by
        dsimp only [S_r, EnvState.stepTo]
        rw [(hs_ta σ'').1]
        simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ'').symm, ↓reduceIte, ρ'_l]
        by_cases h1 : σ'' = σ₁'
        · subst h1; simp
        · by_cases h0 : σ'' = σ₀'
          · subst h0; simp [mt symVar_inj.mp h1]
          · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, (hs_ta σ'').2, (anonVar_ne_symVar u σ'').symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp only [S_r, EnvState.stepTo] at hf₀ hf₁
        have h_rhs : ((ρ_out.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁).lookup? (backVar B.absId) =
            ρ_out.lookup? (backVar B.absId) := by simp [(symVar_ne_backVar _ B.absId).symm]
        have h_lhs : ρ'_mid.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId) := by
          by_cases hex : ∃ C ∈ As', C.absId = B.absId
          · obtain ⟨C, hC, hEq⟩ := hex; rw [← hEq]; exact hm_ta C hC
          · have hneB : ∀ C ∈ As', C.absId ≠ B.absId := fun C hC he => hex ⟨C, hC, he⟩
            rw [(hb_ta B.absId hneB).1, (hb_ta B.absId hneB).2]
            simp [ρ'_l, (anonVar_ne_backVar u B.absId).symm, (symVar_ne_backVar _ B.absId).symm]
        rw [h_lhs, ← h_rhs, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨S_l.stepTo Ω'_l ρ'_l, hstep_l, hrel_toAbs.trans (heq_mid.trans hrel_refine)⟩

theorem expandPair_comm_toAbs
    {S_l S'_r : EnvState} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v_u)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v_u e_src)
    (htoAbs : ToAbsEnv e_src v_u As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfreshAbs : ∀ A ∈ As, S_l.FreshAbsId A.absId)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let Ω_l := S_l.Ω
  let Ω_e := Ω_l.erase (.unnamed u)
  let Ω_r := Ω_e.pushAbsList As
  change Ω_l (.unnamed u) = some v_u at hlook
  change ∀ A ∈ As, Ω_l.FreshAbsId A.absId at hfreshAbs
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_h, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl, StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfreshAbs⟩
  · dsimp only [EnvState.stepTo, EnvState.lookup, EnvState.FreshSym] at hlook_h hlook_ρ hfresh₀ hfresh₁ hupd huniq_h
    change Ω_r.lookup h = _ at hlook_h
    change Ω_r.FreshSym _ at hfresh₀ hfresh₁
    change Ω_r.update h _ = _ at hupd
    change h.UniqueAbsIn Ω_r at huniq_h
    have hS_r : (S_l.stepTo Ω_r ρ_out).WF :=
      (StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfreshAbs).preserves_wf hS_l
    have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
    obtain ⟨_, _, hs_ta₀, _, _⟩ := htoAbs.reexec_closed he_src (S_l.ρ.erase (anonVar u))
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      have h0 := (hs_ta₀ σ).2
      simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ).symm, ↓reduceIte] at h0
      exact h0.symm.trans hlook_ρ
    obtain ⟨σ₀', σ₁', hne', hfresh₀'_l, hfresh₁'_l, hfresh₀'_r, hfresh₁'_r, hfr0', hfr1'⟩ :=
      exists_fresh_sym_pair₃ Ω_l Ω_r Ω'_r
    let w_new := Val.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)
    by_cases hnotAbs : h.insideAbs = Bool.false
    · have hlook_e : Ω_e.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_r) (Ω₂ := Ω_e) rfl hnotAbs, hlook_h]
      have hne_root : h.root ≠ .id (.unnamed u) := fun hr => by
        obtain ⟨vh, heq⟩ := Hole.exists_root_append h
        rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hlook_e
        cases hlook_e
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rwa [State.lookup_erase_ne_root Ω_l hne_root] at hlook_e
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_new
      have hlook'_u : Ω'_l (.unnamed u) = some v_u := by rw [State.update_apply_ne_root hupd_l hne_root, hlook]
      have habs'_l : Ω'_l.abs = Ω_l.abs :=
        (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hnotAbs hupd_l).2
      have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
        hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
      have hupd_r_eq : Ω_r.update h w_new = some ((Ω'_l.erase (.unnamed u)).pushAbsList As) := by
        rw [State.update_pushAbsList_of_not_insideAbs_helper Ω_e As w_new hnotAbs,
          State.update_erase_ne_root Ω_l w_new hne_root, hupd_l]; rfl
      exact expandPair_comm_toAbs_finish hS_l hS_r hsrc
        (Or.inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l,
          hne', hupd_l, Hole.uniqueAbsIn_of_insideAbs_false hnotAbs, rfl⟩)
        hlook'_u rfl rfl htoAbs hnodup hfreshAbs' hlook_h hlook_ρ hupd_r_eq
        hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
    · have hinAbs : h.insideAbs = Bool.true := by
        cases hc : h.insideAbs
        · contradiction
        · rfl
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        rw [h_eq, hr, Hole.ofRoot, Hole.insideAbs_append] at hinAbs; simp [Hole.insideAbs] at hinAbs
      | abs absId idx =>
        have heq_h : h = Hole.append (.abs absId idx) vh := by rw [h_eq, hr, Hole.ofRoot]
        have hroot_id : h.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hr, HoleRoot.absId?]
        by_cases hnotInAs : ∀ B ∈ As, absId ≠ B.absId
        · have hne_h : ∀ B ∈ As, h.absId? ≠ some B.absId := fun B hB hc => by
            rw [hroot_id] at hc; injection hc with heq; exact hnotInAs B hB heq
          have hlook_e : Ω_e.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [← State.lookup_pushAbsList_of_ne_absId hne_h, hlook_h]
          have hne_root : h.root ≠ .id (.unnamed u) := by rw [hr]; intro hc; cases hc
          have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
            rwa [State.lookup_erase_ne_root Ω_l hne_root] at hlook_e
          obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_new
          have hlook'_u : Ω'_l (.unnamed u) = some v_u := by rw [State.update_apply_ne_root hupd_l hne_root, hlook]
          have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ => by
            have hmem : A.absId ∈ Ω'_l.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, hid⟩
            rw [State.abs_map_absId_update hupd_l] at hmem
            obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem
            exact hfreshAbs A hA ⟨B', hB', hid'⟩
          have huniq_l : h.UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn at huniq_h ⊢; rw [hroot_id] at huniq_h ⊢; dsimp only at huniq_h ⊢
            rwa [← State.uniqueAbsAt_pushAbsList_of_ne hnotInAs]
          have hupd_r_eq : Ω_r.update h w_new = some ((Ω'_l.erase (.unnamed u)).pushAbsList As) := by
            rw [State.update_pushAbsList_of_ne_absId hne_h,
              State.update_erase_ne_root Ω_l w_new hne_root, hupd_l]; rfl
          exact expandPair_comm_toAbs_finish hS_l hS_r hsrc
            (Or.inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l,
              hne', hupd_l, huniq_l, rfl⟩)
            hlook'_u rfl rfl htoAbs hnodup hfreshAbs' hlook_h hlook_ρ hupd_r_eq
            hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
        · obtain ⟨B, hB_mem, hB_id⟩ : ∃ B ∈ As, B.absId = absId :=
            Classical.byContradiction fun hall => hnotInAs fun B hB hEq => hall ⟨B, hB, hEq.symm⟩
          have hfreshB_e : Ω_e.FreshAbsId B.absId := fun ⟨C, hC, hid⟩ => hfreshAbs B hB_mem ⟨C, hC, hid⟩
          have hfindB : Ω_r.findAbs? B.absId = some B :=
            State.findAbs?_pushAbsList_of_mem hfreshB_e hnodup hB_mem
          have hlook_abs := hlook_h
          rw [heq_h, ← hB_id, State.lookup_abs_append hfindB idx vh] at hlook_abs
          cases hgetB : B.vals[idx]? with
          | none => rw [hgetB] at hlook_abs; cases hlook_abs
          | some w_b =>
            rw [hgetB] at hlook_abs
            obtain ⟨w'_b, hw_upd, _⟩ := Val.update_lookup_self w_b vh hlook_abs w_new
            obtain ⟨vh_u, v'_u, hv_look, hv_upd, htoAbs'⟩ :=
              ToAbsEnv.update_val htoAbs hB_mem hgetB hlook_abs hw_upd
            have hroot_u : Ω_l.lookup (.id (.unnamed u)) = some v_u := hlook
            have hlook_l : Ω_l.lookup (Hole.append (.id (.unnamed u)) vh_u) = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_append hroot_u vh_u, hv_look]
            have hupd_l : Ω_l.update (Hole.append (.id (.unnamed u)) vh_u) w_new = some (Ω_l.set (.unnamed u) v'_u) := by
              rw [State.update_append hroot_u vh_u hv_upd]; rfl
            have huniq_l : (Hole.append (.id (.unnamed u)) vh_u).UniqueAbsIn Ω_l :=
              Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; rfl)
            let As' := As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w'_b } else C)
            have hnodup' : (As'.map RegionAbs.absId).Nodup := by rwa [RegionAbs.map_absId_set_vals]
            have hfreshAbs' : ∀ A ∈ As', (Ω_l.set (.unnamed u) v'_u).FreshAbsId A.absId := fun A hA ⟨C, hC, hid⟩ => by
              have hmem : A.absId ∈ As.map RegionAbs.absId := by
                rw [← RegionAbs.map_absId_set_vals As B.absId (B.vals.set idx w'_b)]
                exact List.mem_map_of_mem hA
              obtain ⟨A₀, hA₀, hA₀_id⟩ := List.mem_map.mp hmem
              exact hfreshAbs A₀ hA₀ ⟨C, hC, hid.trans hA₀_id.symm⟩
            have herase_eq : (Ω_l.set (.unnamed u) v'_u).erase (.unnamed u) = Ω_e :=
              State.ext (fun x => by by_cases hx : x = .unnamed u <;> simp [Ω_e, hx]) rfl
            have hupd_r_new : Ω_r.update h w_new = some (((Ω_l.set (.unnamed u) v'_u).erase (.unnamed u)).pushAbsList As') := by
              rw [herase_eq, heq_h, ← hB_id, State.update_abs_append hfindB idx vh hgetB hw_upd,
                State.updateAbsVals_pushAbsList_of_fresh hfreshB_e]
            have hnot_bot : ∀ {z y : Val} {vh₀ : ValHole}, z.lookup vh₀ = some y → z.isBot = Bool.true → y = z := by
              intro z y vh₀ hlk hb
              cases z <;> simp only [Val.isBot] at hb <;> try contradiction
              rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, _, rfl⟩
              · simp only [Val.lookup, Option.some.injEq] at hlk; exact hlk.symm
              · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> simp [Val.lookup] at hlk
            have hv'_bot : v'_u.isBot = v_u.isBot := by
              cases hb₁ : v'_u.isBot <;> cases hb₂ : v_u.isBot <;> try rfl
              · have hz := hnot_bot hv_look hb₂; rw [← hz] at hb₂; cases hb₂
              · have hz := hnot_bot (Val.lookup_of_update hv_upd) hb₁; rw [← hz] at hb₁; cases hb₁
            exact expandPair_comm_toAbs_finish hS_l hS_r hsrc
              (Or.inr ⟨Ω_l.set (.unnamed u) v'_u, Hole.append (.id (.unnamed u)) vh_u, σ, σ₀', σ₁', τ₀, τ₁,
                hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l, hne', hupd_l, huniq_l, rfl⟩)
              (State.set_self Ω_l (.unnamed u) v'_u) hv'_bot (Val.update_ty_eq hv_look hv_upd rfl)
              htoAbs' hnodup' hfreshAbs' hlook_h hlook_ρ hupd_r_new
              hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h

theorem val_congr_of_lookup_update {f : Val → Bool}
    (hcong : ∀ {a a'}, f a' = f a →
      (∀ b, f (.pair a' b) = f (.pair a b) ∧ f (.pair b a') = f (.pair b a)) ∧
      (∀ τ, f (.left a' τ) = f (.left a τ) ∧ f (.right a' τ) = f (.right a τ)) ∧
      (∀ ℓ', f (.borrowMut ℓ' a') = f (.borrowMut ℓ' a) ∧ f (.loanShr ℓ' a') = f (.loanShr ℓ' a)))
    {u s w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some s) (hupd : u.update vh w = some u') (hfw : f w = f s) :
    f u' = f u := by
  induction vh generalizing s w u' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd; exact hfw
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₀).2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₀).2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').1
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').2

theorem containsLoan_set_expandPair (A : RegionAbs) {idx : Nat} {u u' : Val} {vh : ValHole}
    {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} (ℓ : Loan)
    (hget : A.vals[idx]? = some u)
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    ({ A with vals := A.vals.set idx u' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ :=
  list_any_set_eq_of_eq hget <| val_congr_of_lookup_update
    (by intro a a' h; simp [Val.containsLoan, h]) hlook hupd rfl

theorem containsBorrowShrRes_set_expandPair (A : RegionAbs) {idx : Nat} {u u' : Val} {vh : ValHole}
    {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} (ℓ : Loan)
    (hget : A.vals[idx]? = some u)
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    ({ A with vals := A.vals.set idx u' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ :=
  list_any_set_eq_of_eq hget <| val_congr_of_lookup_update
    (by intro a a' h; simp [Val.containsBorrowShrRes, h]) hlook hupd rfl

theorem containsLoanMut_set_expandPair (A : RegionAbs) {idx : Nat} {u u' : Val} {vh : ValHole}
    {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} (ℓ : Loan)
    (hget : A.vals[idx]? = some u)
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    ({ A with vals := A.vals.set idx u' } : RegionAbs).containsLoanMut ℓ = A.containsLoanMut ℓ :=
  list_any_set_eq_of_eq hget <| val_congr_of_lookup_update
    (by intro a a' h; simp [Val.containsLoanMut, h]) hlook hupd rfl

theorem Val.length_activeBorrowsMut_eq (v : Val) :
    v.activeBorrowsMut.length = v.activeBorrowsMutTyped.length := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ | borrowMut _ _ => rfl
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ iha ihb => simp [Val.activeBorrowsMut, Val.activeBorrowsMutTyped, iha, ihb]

theorem RegionAbs.numBorrowsMut_eq_length_borrowsMutTyped (B : RegionAbs) :
    B.numBorrowsMut = B.borrowsMutTyped.length := by
  unfold RegionAbs.numBorrowsMut RegionAbs.borrowsMut RegionAbs.borrowsMutTyped
  induction B.vals with
  | nil => rfl
  | cons v _ ih => simp [Val.length_activeBorrowsMut_eq v, ih]

theorem RegionAbs.set_expandPair_invariance (B : RegionAbs) {idx : Nat} {u u' : Val} {vh : ValHole}
    {σ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty}
    (hget : B.vals[idx]? = some u)
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : u.update vh (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some u') :
    let B' : RegionAbs := { B with vals := B.vals.set idx u' }
    B'.loansMut = B.loansMut ∧ B'.numLoansMut = B.numLoansMut ∧
    B'.loansMutTyped = B.loansMutTyped ∧ B'.borrowsMutTyped = B.borrowsMutTyped ∧
    B'.numBorrowsMut = B.numBorrowsMut := by
  obtain ⟨h1, h2, h3, _, _⟩ := Val.expandPair_invariance hlook hupd
  have hl : ({ B with vals := B.vals.set idx u' } : RegionAbs).loansMut = B.loansMut :=
    list_flatMap_set_eq_of_eq hget h1
  have hlt : ({ B with vals := B.vals.set idx u' } : RegionAbs).loansMutTyped = B.loansMutTyped :=
    list_flatMap_set_eq_of_eq hget h2
  have hbt : ({ B with vals := B.vals.set idx u' } : RegionAbs).borrowsMutTyped = B.borrowsMutTyped :=
    list_flatMap_set_eq_of_eq hget h3
  exact ⟨hl, congrArg List.length hl, hlt, hbt,
    (RegionAbs.numBorrowsMut_eq_length_borrowsMutTyped _).trans
      ((congrArg List.length hbt).trans (RegionAbs.numBorrowsMut_eq_length_borrowsMutTyped B).symm)⟩

theorem applyMergeAbsHLLC_lookup?_symVar (A₀ A₁ A : RegionAbs) (ρ : HLLCEnv) (s : SymId) :
    (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (symVar s) = ρ.lookup? (symVar s) := by
  unfold applyMergeAbsHLLC
  simp [symVar_ne_backVar s _]

theorem applyMergeAbsHLLC_lookup?_backVar_eq (A₀ A₁ A : RegionAbs) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (hback : ∀ c, ρ₁.lookup? (backVar c) = ρ₂.lookup? (backVar c)) (b : AbsId) :
    (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar b) =
    (applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? (backVar b) := by
  let P : Var → Prop := fun y => (∃ c, y = backVar c) ∨ (∃ i, y = tmpVar i)
  have htmp : ∀ i, P (tmpVar i) := fun i => .inr ⟨i, rfl⟩
  have hzip : ∀ {ls : List (Loan × HLLC.Ty)} {n k : Nat} (q : Loan × HLLC.Ty) (x : Var),
      (q, x) ∈ ls.zip ((List.range n).map (fun i => tmpVar (k + i))) → P x := by
    intro ls n k q x hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
    exact htmp _
  have hzip2 : ∀ {t₁ t₂ : List ((Loan × HLLC.Ty) × Var)},
      (∀ q' x', (q', x') ∈ t₁ → P x') → (∀ q' x', (q', x') ∈ t₂ → P x') →
      ∀ q x, (q, x) ∈ t₁ ++ t₂ → P x := fun h₁ h₂ q x hm => by
    rcases List.mem_append.mp hm with h | h
    · exact h₁ q x h
    · exact h₂ q x h
  unfold applyMergeAbsHLLC
  by_cases hb : b = A.absId
  · subst hb
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
    refine HLLC.Expr.SubstOn.letTuple htmp _
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
      (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
      (HLLC.Expr.SubstOn.letTuple htmp _
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
        (fun ρa ρb h => by
          simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl ⟨A₁.absId, rfl⟩)]
          exact congrArg _ (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
            exact HLLC.Expr.SubstOn.lookupLoanVarExpr p hzip) ρa ρb h))
        (HLLC.Expr.SubstOn.letTuple htmp _
          (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
          (fun ρa ρb h => by
            simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl ⟨A₀.absId, rfl⟩)]
            exact congrArg _ (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
              exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip2 hzip hzip)) ρa ρb h))
          (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
            exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip2 hzip hzip)))))
      ρ₁ ρ₂ fun y hy => ?_
    rcases hy with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact hback c
    · exact (hno₁ i).trans (hno₂ i).symm
  · simp [mt backVar_inj.mp hb, HLLCEnv.lookup?_erase, hback b]

theorem applyMergeAbsHLLC_congr {A₀ A₁ A A₀' A₁' A' : RegionAbs} (ρ : HLLCEnv)
    (h0 : A₀'.absId = A₀.absId ∧ A₀'.numBorrowsMut = A₀.numBorrowsMut ∧
          A₀'.loansMutTyped = A₀.loansMutTyped ∧ A₀'.borrowsMutTyped = A₀.borrowsMutTyped)
    (h1 : A₁'.absId = A₁.absId ∧ A₁'.numLoansMut = A₁.numLoansMut ∧ A₁'.numBorrowsMut = A₁.numBorrowsMut ∧
          A₁'.loansMutTyped = A₁.loansMutTyped ∧ A₁'.borrowsMutTyped = A₁.borrowsMutTyped)
    (hA : A'.absId = A.absId ∧ A'.numLoansMut = A.numLoansMut ∧
          A'.loansMutTyped = A.loansMutTyped ∧ A'.borrowsMutTyped = A.borrowsMutTyped) :
    applyMergeAbsHLLC A₀' A₁' A' ρ = applyMergeAbsHLLC A₀ A₁ A ρ := by
  simp only [applyMergeAbsHLLC, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]

private theorem expandPair_comm_mergeAbs_finish
    {S_l : EnvState} {Ω'_l Ω'_r_prime Ω'_r : State} {A₀ A₁ A A₀' A₁' A' : RegionAbs}
    {h : Hole} {σ σ₀ σ₁ σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hS_r : (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
      (applyMergeAbsHLLC A₀ A₁ A S_l.ρ)).WF)
    (hstep_l : IsZeroOrOneExpandPairEnv S_l
      (S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)))
    (hrel_merge : StateRelEnv
      (S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
      ((S_l.stepTo Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)).stepTo Ω'_r_prime
        (applyMergeAbsHLLC A₀' A₁' A' ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))))
    (happly_eq : applyMergeAbsHLLC A₀' A₁' A' ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁) =
      applyMergeAbsHLLC A₀ A₁ A ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁))
    (hlook_h : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : (applyMergeAbsHLLC A₀ A₁ A S_l.ρ).lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hupd' : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h
      (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_r_prime)
    (hfresh₀'_r : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).FreshSym σ₀')
    (hfresh₁'_r : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).FreshSym σ₁')
    (hne' : σ₀' ≠ σ₁')
    (hfr0' : Ω'_r.FreshSym σ₀')
    (hfr1' : Ω'_r.FreshSym σ₁')
    (hfresh₀ : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).FreshSym σ₀)
    (hfresh₁ : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h
      (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq_h : h.UniqueAbsIn (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧
      StateRelEnv S'_l
        ((S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
          (applyMergeAbsHLLC A₀ A₁ A S_l.ρ)).stepTo Ω'_r
            (((applyMergeAbsHLLC A₀ A₁ A S_l.ρ).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) := by
  let S_r := S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) (applyMergeAbsHLLC A₀ A₁ A S_l.ρ)
  let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
  obtain ⟨hS_mid, hrel_refine⟩ := StateRelEnv.expandPair_refine_wf hS_r hlook_h hlook_ρ hupd'
    hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
  have heq_mid : StateRelEnv
      ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_r_prime (applyMergeAbsHLLC A₀' A₁' A' ρ'_l))
      (S_r.stepTo Ω'_r_prime (((applyMergeAbsHLLC A₀ A₁ A S_l.ρ).set (symVar σ₀') hv₀).set (symVar σ₁') hv₁)) :=
    StateRelEnv.of_wf_sym_abs rfl (hrel_merge.preserves_wf hS'_l) hS_mid
      (fun σ'' _ => by
        dsimp only [S_r, EnvState.stepTo]
        rw [happly_eq, applyMergeAbsHLLC_lookup?_symVar]
        by_cases h1 : σ'' = σ₁'
        · subst h1; simp
        · by_cases h0 : σ'' = σ₀'
          · subst h0; simp [mt symVar_inj.mp h1]
          · simp [mt symVar_inj.mp h1, mt symVar_inj.mp h0, applyMergeAbsHLLC_lookup?_symVar])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp only [S_r, EnvState.stepTo] at hf₀ hf₁
        have h_rhs : (((applyMergeAbsHLLC A₀ A₁ A S_l.ρ).set (symVar σ₀') hv₀).set (symVar σ₁') hv₁).lookup?
            (backVar B.absId) = (applyMergeAbsHLLC A₀ A₁ A S_l.ρ).lookup? (backVar B.absId) := by
          simp [(symVar_ne_backVar _ B.absId).symm]
        have h_lhs : (applyMergeAbsHLLC A₀' A₁' A' ρ'_l).lookup? (backVar B.absId) =
            (applyMergeAbsHLLC A₀ A₁ A S_l.ρ).lookup? (backVar B.absId) := by
          rw [happly_eq]
          exact applyMergeAbsHLLC_lookup?_backVar_eq A₀ A₁ A hS'_l.no_tmp hS_l.no_tmp
            (fun c => by simp [ρ'_l, (symVar_ne_backVar _ c).symm]) B.absId
        rw [h_lhs, ← h_rhs, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨S_l.stepTo Ω'_l ρ'_l, hstep_l, hrel_merge.trans (heq_mid.trans hrel_refine)⟩

theorem expandPair_comm_mergeAbs
    {S_l S'_r : EnvState} {A₀ A₁ A : RegionAbs} {ρ_out : HLLCEnv}
    (hS_l : S_l.WF)
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne_abs : A₀.absId ≠ A₁.absId)
    (hmerge_env : MergeAbsEnv A₀ A₁ A S_l.ρ ρ_out)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out) S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  cases hmerge_env with
  | mk hmerge =>
  let Ω_l := S_l.Ω
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  let Ω_r := Ω_rem.pushAbs A
  change Ω_l.findAbs? A₀.absId = some A₀ at hA₀
  change Ω_l.findAbs? A₁.absId = some A₁ at hA₁
  change Ω_l.UniqueAbsAt A₀.absId at huniq₀
  change Ω_l.UniqueAbsAt A₁.absId at huniq₁
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_h, hlook_ρ, hfresh₀, hfresh₁, hne, hupd, huniq_h, rfl⟩
  · exact ⟨S_l, Or.inl rfl,
      StateRelEnv.mergeAbs hA₀ hA₁ hne_abs (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  · dsimp only [EnvState.stepTo, EnvState.lookup, EnvState.FreshSym] at hlook_h hlook_ρ hfresh₀ hfresh₁ hupd huniq_h
    change Ω_r.lookup h = _ at hlook_h
    change Ω_r.FreshSym _ at hfresh₀ hfresh₁
    change Ω_r.update h _ = _ at hupd
    change h.UniqueAbsIn Ω_r at huniq_h
    have hS_r : (S_l.stepTo Ω_r (applyMergeAbsHLLC A₀ A₁ A S_l.ρ)).WF :=
      (StateRelEnv.mergeAbs hA₀ hA₁ hne_abs (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
    have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) :=
      (applyMergeAbsHLLC_lookup?_symVar A₀ A₁ A S_l.ρ σ).symm.trans hlook_ρ
    obtain ⟨σ₀', σ₁', hne', hfresh₀'_l, hfresh₁'_l, hfresh₀'_r, hfresh₁'_r, hfr0', hfr1'⟩ :=
      exists_fresh_sym_pair₃ Ω_l Ω_r Ω'_r
    let w_new := Val.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)
    let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
    by_cases hne_A : h.absId? ≠ some A.absId
    · have hne_list : ∀ B ∈ [A], h.absId? ≠ some B.absId := fun B hB =>
        (List.mem_singleton.mp hB) ▸ hne_A
      have hlook_rem : Ω_rem.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_pushAbsList_of_ne_absId (As := [A]) hne_list]; exact hlook_h
      have hne_root_A₁ : h.root.absId? ≠ some A₁.absId :=
        root_absId?_ne_of_lookup_removeAbs hlook_rem
      have hlook_rem₀ : (Ω_l.removeAbs A₀.absId).lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rwa [State.lookup_removeAbs_ne_root (Ω_l.removeAbs A₀.absId) hne_root_A₁] at hlook_rem
      have hne_root_A₀ : h.root.absId? ≠ some A₀.absId :=
        root_absId?_ne_of_lookup_removeAbs hlook_rem₀
      have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rwa [State.lookup_removeAbs_ne_root Ω_l hne_root_A₀] at hlook_rem₀
      have huniq_rem : h.UniqueAbsIn Ω_rem := by
        unfold Hole.UniqueAbsIn at huniq_h ⊢
        cases habs : h.absId? with
        | none => trivial
        | some a => rw [habs] at huniq_h; exact State.uniqueAbsAt_of_pushAbsList (As := [A]) huniq_h
      have huniq_l : h.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_rem ⊢
        cases habs : h.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_rem
          have hroot_a : h.root.absId? = some a := by rwa [← Hole.absId?_eq_root_absId?]
          exact State.uniqueAbsAt_of_removeAbs_ne (fun e => hne_root_A₀ (hroot_a.trans (congrArg some e)))
            (State.uniqueAbsAt_of_removeAbs_ne (fun e => hne_root_A₁ (hroot_a.trans (congrArg some e))) huniq_rem)
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_new
      have hupd_rem := State.update_removeAbs_ne_root hne_root_A₁
        (State.update_removeAbs_ne_root hne_root_A₀ hupd_l)
      let Ω'_rem := (Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId
      have hupd_r_new : Ω_r.update h w_new = some (Ω'_rem.pushAbs A) := by
        rw [show Ω_r = Ω_rem.pushAbsList [A] from rfl,
          State.update_pushAbsList_of_ne_absId (As := [A]) hne_list, hupd_rem]; rfl
      have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
        rw [State.findAbs?_of_update_ne_root_absId hne_root_A₀ hupd_l, hA₀]
      have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
        rw [State.findAbs?_of_update_ne_root_absId hne_root_A₁ hupd_l, hA₁]
      have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
        unfold State.UniqueAbsAt at huniq₀ ⊢; rwa [State.countP_absId_eq_of_update A₀.absId hupd_l]
      have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
        unfold State.UniqueAbsAt at huniq₁ ⊢; rwa [State.countP_absId_eq_of_update A₁.absId hupd_l]
      have hfreshAbs' : Ω'_rem.FreshAbsId A.absId := fun ⟨B, hB, hid⟩ => by
        have hmem : A.absId ∈ Ω'_rem.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, hid⟩
        rw [State.abs_map_absId_update hupd_rem] at hmem
        obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem; exact hfreshAbs ⟨B', hB', hid'⟩
      have hnoDupShr' : ∀ ℓ : Loan,
          A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
            ¬ Ω'_rem.containsLoanShr ℓ := fun ℓ h1 h2 =>
        isZeroOf_countLoanShr_iff.mp <|
          (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook_rem hupd_rem huniq_rem rfl).mpr
            (isZeroOf_countLoanShr_iff.mpr (hnoDupShr ℓ h1 h2))
      have hnoDupMut' : ∀ ℓ : Loan,
          A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
            Ω'_rem.FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false := fun ℓ h1 h2 =>
        ⟨State.FreshLoan.of_update (hnoDupMut ℓ h1 h2).1 hupd_rem rfl, (hnoDupMut ℓ h1 h2).2⟩
      exact expandPair_comm_mergeAbs_finish hS_l hS_r
        (Or.inr ⟨Ω'_l, h, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l,
          hne', hupd_l, huniq_l, rfl⟩)
        (StateRelEnv.mergeAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA₀' hA₁' hne_abs (.mk hmerge)
          huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut')
        rfl hlook_h hlook_ρ hupd_r_new hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
    · have habs_eq : h.absId? = some A.absId := Classical.not_not.mp hne_A
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      have hroot_id : h.root.absId? = some A.absId := by rwa [← Hole.absId?_eq_root_absId?]
      cases hr : h.root with
      | id _ => rw [hr] at hroot_id; cases hroot_id
      | abs absId idx =>
        rw [hr] at hroot_id h_eq
        injection hroot_id with hid_eq; subst hid_eq
        have heq_h : h = Hole.append (.abs A.absId idx) vh := h_eq
        have hfindA : Ω_r.findAbs? A.absId = some A :=
          State.findAbs?_pushAbsList_of_mem (As := [A]) hfreshAbs (by simp) (by simp)
        have hlook_abs := hlook_h
        rw [heq_h, State.lookup_abs_append hfindA idx vh] at hlook_abs
        cases hgetA : A.vals[idx]? with
        | none => rw [hgetA] at hlook_abs; cases hlook_abs
        | some u =>
          rw [hgetA] at hlook_abs
          obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hlook_abs w_new
          let A' : RegionAbs := { A with vals := A.vals.set idx u' }
          have hupd_r_new : Ω_r.update h w_new = some (Ω_rem.pushAbs A') := by
            rw [heq_h, State.update_abs_append hfindA idx vh hgetA hu'_upd]
            have heq := State.updateAbsVals_pushAbsList_of_fresh (As := [A]) hfreshAbs (A.vals.set idx u')
            simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte] at heq
            exact congrArg some heq
          obtain ⟨_, hA_nl, hA_lt, hA_bt, _⟩ := RegionAbs.set_expandPair_invariance A hgetA hlook_abs hu'_upd
          rcases MergeAbs.update_val hmerge hgetA hlook_abs hu'_upd with ⟨idx₀, hu₀, hm₀⟩ | ⟨idx₁, hu₁, hm₁⟩
          · let h_l := Hole.append (.abs A₀.absId idx₀) vh
            let A₀' : RegionAbs := { A₀ with vals := A₀.vals.set idx₀ u' }
            let Ω'_l := Ω_l.updateAbsVals A₀.absId (A₀.vals.set idx₀ u')
            have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_abs_append hA₀ idx₀ vh, hu₀]; exact hlook_abs
            have hupd_l : Ω_l.update h_l w_new = some Ω'_l :=
              State.update_abs_append hA₀ idx₀ vh hu₀ hu'_upd
            have huniq_l : h_l.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn; rw [Hole.absId?_append]; exact huniq₀
            have hA₀' : Ω'_l.findAbs? A₀'.absId = some A₀' :=
              State.findAbs?_updateAbsVals_self hA₀ (A₀.vals.set idx₀ u')
            have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
              rw [State.findAbs?_updateAbsVals_ne Ω_l hne_abs.symm, hA₁]
            have huniq₀' : Ω'_l.UniqueAbsAt A₀'.absId := by
              unfold State.UniqueAbsAt at huniq₀ ⊢; rwa [State.countP_absId_eq_of_update A₀.absId hupd_l]
            have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
              unfold State.UniqueAbsAt at huniq₁ ⊢; rwa [State.countP_absId_eq_of_update A₁.absId hupd_l]
            have hrem_eq : (Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId = Ω_rem := by
              dsimp only [Ω'_l, A₀', Ω_rem]; rw [State.removeAbs_updateAbsVals_self]
            have hnoDupShr' : ∀ ℓ : Loan,
                A₁.containsBorrowShrRes ℓ = Bool.true → A'.containsBorrowShrRes ℓ = Bool.false →
                  ¬ ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).containsLoanShr ℓ := fun ℓ h1 h2 => by
              rw [containsBorrowShrRes_set_expandPair A ℓ hgetA hlook_abs hu'_upd] at h2
              rw [hrem_eq]; exact hnoDupShr ℓ h1 h2
            have hnoDupMut' : ∀ ℓ : Loan,
                A₀'.containsLoanMut ℓ = Bool.true → A'.containsLoanMut ℓ = Bool.false →
                  ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = Bool.false := fun ℓ h1 h2 => by
              rw [containsLoanMut_set_expandPair A₀ ℓ hu₀ hlook_abs hu'_upd] at h1
              rw [containsLoanMut_set_expandPair A ℓ hgetA hlook_abs hu'_upd] at h2
              rw [hrem_eq, containsLoan_set_expandPair A ℓ hgetA hlook_abs hu'_upd]
              exact hnoDupMut ℓ h1 h2
            have hrel_merge : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
                ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω_rem.pushAbs A') (applyMergeAbsHLLC A₀' A₁ A' ρ'_l)) := by
              have h := StateRelEnv.mergeAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA₀' hA₁' hne_abs (.mk hm₀)
                huniq₀' huniq₁' (by dsimp only [EnvState.stepTo]; rw [hrem_eq]; exact hfreshAbs) hnoDupShr' hnoDupMut'
              dsimp only [EnvState.stepTo] at h ⊢; rwa [hrem_eq] at h
            obtain ⟨_, _, h0_lt, h0_bt, h0_nb⟩ := RegionAbs.set_expandPair_invariance A₀ hu₀ hlook_abs hu'_upd
            exact expandPair_comm_mergeAbs_finish hS_l hS_r
              (Or.inr ⟨Ω'_l, h_l, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l,
                hne', hupd_l, huniq_l, rfl⟩)
              hrel_merge
              (applyMergeAbsHLLC_congr ρ'_l ⟨rfl, h0_nb, h0_lt, h0_bt⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, hA_nl, hA_lt, hA_bt⟩)
              hlook_h hlook_ρ hupd_r_new hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h
          · let h_l := Hole.append (.abs A₁.absId idx₁) vh
            let A₁' : RegionAbs := { A₁ with vals := A₁.vals.set idx₁ u' }
            let Ω'_l := Ω_l.updateAbsVals A₁.absId (A₁.vals.set idx₁ u')
            have hlook_l : Ω_l.lookup h_l = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_abs_append hA₁ idx₁ vh, hu₁]; exact hlook_abs
            have hupd_l : Ω_l.update h_l w_new = some Ω'_l :=
              State.update_abs_append hA₁ idx₁ vh hu₁ hu'_upd
            have huniq_l : h_l.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn; rw [Hole.absId?_append]; exact huniq₁
            have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
              rw [State.findAbs?_updateAbsVals_ne Ω_l hne_abs, hA₀]
            have hA₁' : Ω'_l.findAbs? A₁'.absId = some A₁' :=
              State.findAbs?_updateAbsVals_self hA₁ (A₁.vals.set idx₁ u')
            have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
              unfold State.UniqueAbsAt at huniq₀ ⊢; rwa [State.countP_absId_eq_of_update A₀.absId hupd_l]
            have huniq₁' : Ω'_l.UniqueAbsAt A₁'.absId := by
              unfold State.UniqueAbsAt at huniq₁ ⊢; rwa [State.countP_absId_eq_of_update A₁.absId hupd_l]
            have hrem_eq : (Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId = Ω_rem := by
              dsimp only [Ω'_l, A₁', Ω_rem]; rw [State.removeAbs_updateAbsVals_ne Ω_l hne_abs.symm, State.removeAbs_updateAbsVals_self]
            have hnoDupShr' : ∀ ℓ : Loan,
                A₁'.containsBorrowShrRes ℓ = Bool.true → A'.containsBorrowShrRes ℓ = Bool.false →
                  ¬ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).containsLoanShr ℓ := fun ℓ h1 h2 => by
              rw [containsBorrowShrRes_set_expandPair A₁ ℓ hu₁ hlook_abs hu'_upd] at h1
              rw [containsBorrowShrRes_set_expandPair A ℓ hgetA hlook_abs hu'_upd] at h2
              rw [hrem_eq]; exact hnoDupShr ℓ h1 h2
            have hnoDupMut' : ∀ ℓ : Loan,
                A₀.containsLoanMut ℓ = Bool.true → A'.containsLoanMut ℓ = Bool.false →
                  ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = Bool.false := fun ℓ h1 h2 => by
              rw [containsLoanMut_set_expandPair A ℓ hgetA hlook_abs hu'_upd] at h2
              rw [hrem_eq, containsLoan_set_expandPair A ℓ hgetA hlook_abs hu'_upd]
              exact hnoDupMut ℓ h1 h2
            have hrel_merge : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
                ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω_rem.pushAbs A') (applyMergeAbsHLLC A₀ A₁' A' ρ'_l)) := by
              have h := StateRelEnv.mergeAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA₀' hA₁' hne_abs (.mk hm₁)
                huniq₀' huniq₁' (by dsimp only [EnvState.stepTo]; rw [hrem_eq]; exact hfreshAbs) hnoDupShr' hnoDupMut'
              dsimp only [EnvState.stepTo] at h ⊢; rwa [hrem_eq] at h
            obtain ⟨_, h1_nl, h1_lt, h1_bt, h1_nb⟩ := RegionAbs.set_expandPair_invariance A₁ hu₁ hlook_abs hu'_upd
            exact expandPair_comm_mergeAbs_finish hS_l hS_r
              (Or.inr ⟨Ω'_l, h_l, σ, σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀'_l, hfresh₁'_l,
                hne', hupd_l, huniq_l, rfl⟩)
              hrel_merge
              (applyMergeAbsHLLC_congr ρ'_l ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, h1_nl, h1_nb, h1_lt, h1_bt⟩ ⟨rfl, hA_nl, hA_lt, hA_bt⟩)
              hlook_h hlook_ρ hupd_r_new hfresh₀'_r hfresh₁'_r hne' hfr0' hfr1' hfresh₀ hfresh₁ hne hupd huniq_h

end LeanDev.LLBCSharp
