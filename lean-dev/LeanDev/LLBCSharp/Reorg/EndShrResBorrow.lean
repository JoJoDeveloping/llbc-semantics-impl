import LeanDev.LLBCSharp.Reorg.Pullback

namespace LeanDev.LLBCSharp

theorem State.exists_loanShr_of_updateAbsVals_deconstructPair
    {Ω : State} {A : RegionAbs} {a₀ a₁ : Val} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair a₀ a₁] ++ suf)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId (pre ++ [a₀, a₁] ++ suf)).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [a₀, a₁] ++ suf := List.mem_of_getElem? hget
      have hpair_mem : Val.pair a₀ a₁ ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
      rcases hmem' with (hpre | rfl | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hpre]) hsub
      · exact State.exists_lookup_of_mem_abs hA hpair_mem
          (vh := Hole.ValHole.prepend .fst vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA hpair_mem
          (vh := Hole.ValHole.prepend .snd vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_updateAbsVals_deconstructSum
    {Ω : State} {A : RegionAbs} {w_sum v_in : Val} {τ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hw : w_sum = .left v_in τ ∨ w_sum = .right v_in τ)
    (hvals : A.vals = pre ++ [w_sum] ++ suf)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId (pre ++ [v_in] ++ suf)).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [v_in] ++ suf := List.mem_of_getElem? hget
      have hsum_mem : w_sum ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_singleton] at hmem'
      rcases hmem' with (hpre | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hpre]) hsub
      · rcases hw with rfl | rfl
        · exact State.exists_lookup_of_mem_abs hA hsum_mem
            (vh := Hole.ValHole.prepend .left vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
        · exact State.exists_lookup_of_mem_abs hA hsum_mem
            (vh := Hole.ValHole.prepend .right vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_updateAbsVals_perm
    {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId vals').lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      exact State.exists_lookup_of_mem_abs hA (hperm.mem_iff.mpr (List.mem_of_getElem? hget)) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_updateAbsVals_dupBorrow
    {Ω : State} {A : RegionAbs} {ℓ₀ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.borrowShr ℓ₀ τ₁, .borrowShr ℓ₀ τ₂] ++ suf)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [.borrowShr ℓ₀ τ₁] ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff] at hmem' ⊢
        rcases hmem' with (hp | rfl | hF) | hs
        · simp [hp]
        · simp
        · contradiction
        · simp [hs]
      exact State.exists_lookup_of_mem_abs hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_mergeAbs
    {Ω : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω.findAbs? A₀.absId = some A₀) (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hmerge : MergeAbs A₀ A₁ A)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
    · rcases MergeAbs.vals_subset hmerge (List.mem_of_getElem? hget) with hmem₀ | hmem₁
      · exact State.exists_lookup_of_mem_abs hA₀ hmem₀ hsub
      · exact State.exists_lookup_of_mem_abs hA₁ hmem₁ hsub
    · have hfind_l := State.findAbs?_removeAbs_imp (State.findAbs?_removeAbs_imp hfind_old)
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind_l, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_toAbs
    {Ω : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (hu : Ω (.unnamed u) = some v) (hto : ToAbs v As)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : ((Ω.erase (.unnamed u)).pushAbsList As).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A, v₀, vh, rfl, hfind, hget, hsub⟩
  · simp only [State.pushAbsList_apply] at hid
    by_cases heq : id = .unnamed u
    · subst heq; rw [State.erase_self] at hid; cases hid
    · rw [State.erase_ne Ω heq] at hid
      have hroot : Ω.lookup (.id id) = some v₀ := hid
      exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbsList_mem_or_old hfind with hA_mem | hA_old
    · obtain ⟨vh', hvh'⟩ := hto.exists_lookup_loanShr hA_mem (List.mem_of_getElem? hget) hsub
      have hroot : Ω.lookup (.id (.unnamed u)) = some v := hu
      exact ⟨(Hole.id (.unnamed u)).append vh', by rw [State.lookup_append hroot vh', hvh']⟩
    · change Ω.findAbs? absId = some A at hA_old
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hA_old, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem State.exists_loanShr_of_absEndSharedLoan
    {Ω_l Ω_r : State} {h_a h_loan : Hole} {ℓ₀ ℓ : Loan} {v₀ w : Val}
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hupd_a : Ω_l.update h_a v₀ = some Ω_r)
    (hlook_loan : Ω_r.lookup h_loan = some (.loanShr ℓ w)) :
    ∃ h_l v'_l, Ω_l.lookup h_l = some (.loanShr ℓ v'_l) := by
  have hupd_inv : Ω_r.update h_a (.loanShr ℓ₀ v₀) = some Ω_l := by
    rw [State.update_idem hupd_a]
    exact State.update_self_of_lookup_uniqueAbsIn huniq_a hlook_a
  exact State.exists_lookup_loanShr_of_update_loanShr hlook_loan (State.lookup_of_update hupd_a) hupd_inv

private theorem findSharedLoanVal?_of_endSharedReservedBorrow
    {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hupd : Ω.update h (.bot v.ty) = some Ω') (ℓ' : Loan) :
    Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
  update_preserves_findSharedLoanVal?_of_find_eq hall hu
    (insideSharedValue_of_insideBorrowedValue_false hnotInBor)
    hlook hupd (Nat.zero_le _)
    (by rcases hv with ⟨_, rfl | rfl⟩ <;> rfl)

private theorem EvalValDefault.congr_find_same_rho {Ω₁ Ω₂ : State} {ρ : HLLCEnv}
    {v : Val} {hv? : Option HLLC.Val}
    (hev : EvalValDefault Ω₁ ρ v hv?)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) :
    EvalValDefault Ω₂ ρ v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind _).trans hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind _).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem EvalHoleOrVal.congr_find_lookup {Ω₁ Ω₂ : State} {ρ : HLLCEnv}
    {h : Hole} {v : Val} {hv? : Option HLLC.Val}
    (hev : EvalHoleOrVal Ω₁ ρ h v hv?)
    (hlook_eq : Ω₂.lookup h = Ω₁.lookup h)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) :
    EvalHoleOrVal Ω₂ ρ h v hv? := by
  have he_eq : holeToExprStateHLLC Ω₂ h = holeToExprStateHLLC Ω₁ h := by
    unfold holeToExprStateHLLC; rw [hlook_eq]
  cases hev with
  | someHole hs hv => exact .someHole (he_eq.trans hs) (hv.congr_findSharedLoanVal?_eq hfind)
  | noneHole hn hv => exact .noneHole (he_eq.trans hn) (hv.congr_find_same_rho hfind)

theorem endSharedReservedBorrow_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hm : MoveValueRel h_mv u τ_mv S_l.Ω S_r.Ω)
    (hsym : ∀ σ, S_r.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ))
    (hback : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (hstep : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, hm.toStateRelMEnv hS_l hS_r
      (fun σ _ => (hsym σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback B.absId, hf₀] at hf₁
        injection hf₁ with e; subst e; exact .refl _)⟩
  · have hbot_bor : ∀ vh, v.lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases hv with ⟨_, rfl | rfl⟩
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl; cases hEq
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
    have hbot_loan : ∀ vh, (Val.loanShr ℓ v').lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        exact ⟨.loanShr, vh', rfl, rfl⟩
    obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan v'
    obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan rfl (Or.inr rfl)
    have hsize_bot : (Val.bot v.ty).sizeof = v.sizeof := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> rfl
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hbot_bor hsize_bot (Or.inl rfl)
    have hnotAbs_l : (h.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      rw [Hole.insideAbs_replaceIdRoot hm.2.1, hnotInAbs]
    have hnotInBor_l : (h.replaceIdRoot (.unnamed u) h_mv).insideBorrowedValue = Bool.false := by
      rw [Hole.insideBorrowedValue_replaceIdRoot hm.1, hnotInBor]
    have hs_l : IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l :=
      Or.inr ⟨h.replaceIdRoot (.unnamed u) h_mv, h_loan.replaceIdRoot (.unnamed u) h_mv,
        ℓ, v, v', hlook_l, hv, hnotInBor_l, hnotAbs_l, hloan_l, hupd_l⟩
    have hs_r : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r :=
      Or.inr ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    exact ⟨Ω'_l, hs_l, hm'.toStateRelMEnv
      (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv) (ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv)
      (fun σ _ => (hsym σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback B.absId, hf₀] at hf₁
        injection hf₁ with e; subst e; exact .refl _)⟩

theorem FreshMutLoanRel.lookup_pullback
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State} {u_val : Val}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hne_u : h ≠ .id (.unnamed u))
    (hlm_guard : ∀ vh, u_val.lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh') :
    Ω_l.lookup (h.unwrapIdBorrowMut (.unnamed u) h_m) = some u_val := by
  obtain ⟨hnotShr, _, _, v_m, Ω₁, hlook_m, hupd_m, _, _, _, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_u h_eq)
    · have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      have hl := hlook
      rw [h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Hole.append_prepend] at h_eq
      subst h_eq
      rw [Hole.unwrapIdBorrowMut_step_append]
      rw [State.lookup_append hlook_m vh']
      exact hl
  · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ _ hroot] at hlook
    have hlook_lm : Ω₁.lookup h_m = some (.loanMut ℓ_m τ_m) := State.lookup_of_update hupd_m
    have hdisj : h_m.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_lm (Val.isAtomic_loanMut ℓ_m) hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_lm
        obtain ⟨_, vh', rfl⟩ := hlm_guard vh hlook_lm
        rw [Hole.append_prepend] at heq
        have hin : h_m.insideSharedValue = Bool.true := by
          rw [heq]; exact Hole.insideSharedValue_step_loanShr_append h vh'
        rw [hnotShr] at hin; cases hin
      · exact hdisj
    rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook₁

theorem endSharedReservedBorrow_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u S_l.Ω S_r.Ω)
    (hsym : ∀ σ, S_r.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ))
    (hback : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (hstep : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, hm.toStateRelMEnv hS_l hS_r
      (fun σ _ => (hsym σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback B.absId, hf₀] at hf₁
        injection hf₁ with e; subst e; exact .refl _)⟩
  · have hne_u : h ≠ .id (.unnamed u) := by
      rintro rfl
      obtain ⟨_, _, _, v_m, Ω₁, _, _, _, _, _, heq_r⟩ := hm
      have hset : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      rw [heq_r, hset] at hlook
      rcases hv with ⟨_, rfl | rfl⟩ <;> cases hlook
    have hne_loan_u : h_loan ≠ .id (.unnamed u) := by
      rintro rfl
      obtain ⟨_, _, _, v_m, Ω₁, _, _, _, _, _, heq_r⟩ := hm
      have hset : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      rw [heq_r, hset] at hloan
      cases hloan
    have hlm_bor : ∀ vh, v.lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      rcases hv with ⟨_, rfl | rfl⟩
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl; cases hEq
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
    have hlm_loan : ∀ vh, (Val.loanShr ℓ v').lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        exact ⟨fun h => by cases vh' <;> simp [Hole.ValHole.prepend] at h, vh', rfl⟩
    have hsize_bot : (Val.bot v.ty).sizeof = v.sizeof := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> rfl
    have hloan_l := hm.lookup_pullback hloan hne_loan_u hlm_loan
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
      hm.step_pullback hlook hupd hne_u hlm_bor hsize_bot rfl
    have hnotAbs_l : (h.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
      rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hnotInAbs]
    have hnotInBor_l : (h.unwrapIdBorrowMut (.unnamed u) h_m).insideBorrowedValue = Bool.false := by
      by_cases hroot : h.root = .id (.unnamed u)
      · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
        rw [hroot, Hole.ofRoot] at h_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hne_u h_eq)
        · obtain ⟨_, _, _, v_m, Ω₁, _, _, _, _, _, heq_r⟩ := hm
          have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
              some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
          have hl := hlook
          rw [heq_r, h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [Hole.append_prepend] at h_eq
          rw [h_eq, Hole.insideBorrowedValue_step_borrowMut_append] at hnotInBor
          cases hnotInBor
      · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
        exact hnotInBor
    have hs_l : IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l :=
      Or.inr ⟨h.unwrapIdBorrowMut (.unnamed u) h_m,
        h_loan.unwrapIdBorrowMut (.unnamed u) h_m,
        ℓ, v, v', hlook_l, hv, hnotInBor_l, hnotAbs_l, hloan_l, hupd_l⟩
    have hs_r : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r :=
      Or.inr ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    exact ⟨Ω'_l, hs_l, hm'.toStateRelMEnv
      (ReorgEnv.preserves_wf hS_l hs_l.toReorgEnv) (ReorgEnv.preserves_wf hS_r hs_r.toReorgEnv)
      (fun σ _ => (hsym σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁; rw [hback B.absId, hf₀] at hf₁
        injection hf₁ with e; subst e; exact .refl _)⟩

theorem endSharedReservedBorrow_comm_toSymbolic
    {S_l : EnvState} {Ω_r Ω'_r : State} {h_sym : Hole} {v_sym : Val} {σ : SymId} {τ : Ty}
    {hv_sym : HLLC.Val}
    (hlook_sym : S_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : S_l.FreshSym σ)
    (hupd_sym : S_l.Ω.update h_sym (.sym σ τ) = some Ω_r)
    (heval_sym : EvalVal S_l.Ω S_l.ρ v_sym (some hv_sym))
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : h_sym.UniqueAbsIn S_l.Ω)
    (hstep : IsZeroOrOneEndSharedReservedBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv_sym)).stepTo Ω'_r (S_l.ρ.set (symVar σ) hv_sym)) := by
  change S_l.Ω.lookup h_sym = some v_sym at hlook_sym
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v'_r, hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl,
      StateRelMEnv.toSymbolic hlook_sym hplain_sym hfresh_sym hupd_sym heval_sym hsize_sym hty_sym huniq_sym⟩
  · have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
    have hdisj_h : h_sym.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        have hatom_v : v.IsAtomic := by
          rcases hv with ⟨_, rfl | rfl⟩
          · exact Val.isAtomic_borrowShr ℓ
          · exact Val.isAtomic_borrowRes ℓ
        rw [State.lookup_append hlook vh] at hlook_sym_r
        obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_sym_r
        rcases hv with ⟨_, rfl | rfl⟩ <;> cases heq
      · exact hdisj
    have hex_loan_l : ∃ v'_l, S_l.Ω.lookup h_loan = some (.loanShr ℓ v'_l) := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hloan with
        ⟨vh, rfl⟩ | hdisj_loan
      · cases hlook_loan_l : S_l.Ω.lookup h_loan with
        | none =>
          rw [State.lookup_append_none hlook_loan_l] at hlook_sym
          contradiction
        | some w_l =>
          have hw_look : w_l.lookup vh = some v_sym := by
            rwa [State.lookup_append hlook_loan_l] at hlook_sym
          obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_loan_l vh hupd_sym
          have hw_r_eq : w_r = .loanShr ℓ v'_r := by
            have hlr := State.lookup_of_update hupd_h_r
            rw [hloan] at hlr
            exact (Option.some.inj hlr).symm
          subst hw_r_eq
          obtain ⟨v'_l, _, rfl, _, _, _⟩ :=
            Val.loanShr_of_update_eq_loanShr hw_look hw_upd
          exact ⟨v'_l, rfl⟩
      · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan⟩
    obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
    have hlook_l : S_l.Ω.lookup h = some v := by
      rwa [State.lookup_of_update_disjoint hdisj_h hupd_sym] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
    obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_sym hupd_l
    rw [hupd] at hcomm₁
    injection hcomm₁ with hEq; subst hEq
    have hlook'_sym : (S_l.stepTo Ω'_l S_l.ρ).lookup h_sym = some v_sym := by
      change Ω'_l.lookup h_sym = some v_sym
      rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l, hlook_sym]
    have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ).FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd_l rfl
    exact ⟨Ω'_l,
      Or.inr ⟨h, h_loan, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
      StateRelMEnv.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂
        (EvalVal.of_isPlainVal hplain_sym heval_sym (fun _ _ => rfl))
        hsize_sym hty_sym (huniq_sym.of_update hupd_l)⟩

theorem endSharedReservedBorrow_comm_anonValue
    {S_l : EnvState} {u : Unnamed} {v_anon : Val} {hv? : Option HLLC.Val} {Ω'_r : State}
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (heval : EvalValDefault S_l.Ω S_l.ρ v_anon hv?)
    (hstep : IsZeroOrOneEndSharedReservedBorrow (S_l.Ω.set (.unnamed u) v_anon) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo (S_l.Ω.set (.unnamed u) v_anon) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo
          Ω'_r (S_l.ρ.setOpt (anonVar u) hv?)) := by
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.anonValue hfreshAnon hclear heval⟩
  · have hcon_v : v.containsLoan ℓ = Bool.true := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.containsLoan]
    have hne_h : h.root ≠ .id (.unnamed u) :=
      State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hlook hcon_v
    have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
      State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
    have hlook_l : S_l.Ω.lookup h = some v := by
      rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_h] at hlook
    have hloan_l : S_l.Ω.lookup h_loan = some (.loanShr ℓ v') := by
      rwa [State.lookup_set_ne_root S_l.Ω v_anon hne_loan] at hloan
    rw [State.update_set_ne_root S_l.Ω v_anon (.bot v.ty) hne_h] at hupd
    cases hupd_l : S_l.Ω.update h (.bot v.ty) with
    | none => simp [hupd_l] at hupd
    | some Ω'_l =>
      simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = Option.none := by
        change Ω'_l (.unnamed u) = Option.none
        rw [State.update_apply_ne_root hupd_l hne_h]; exact hfreshAnon
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan, ℓ, v, v', hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.anonValue hfresh'_l hclear (EvalValDefault.of_isAnonClearable hclear heval)⟩

theorem endSharedReservedBorrow_comm_freshSharedBorrow
    {S_l : EnvState} {h₀ : Hole} {ℓ₀ : Loan} {τ₀ : Ty} {v₀ : Val} {u : Unnamed}
    {hv? : Option HLLC.Val} {Ω'_r : State}
    (hS_l : S_l.WF)
    (hloan₀ : S_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h₀ v₀ hv?)
    (hty₀ : EqUpToRegions v₀.ty τ₀)
    (hstep : IsZeroOrOneEndSharedReservedBorrow (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo
          Ω'_r (S_l.ρ.setOpt (anonVar u) hv?)) := by
  have hrel_fsb := StateRelMEnv.freshSharedBorrow hloan₀ hfreshAnon heval hty₀
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, hrel_fsb⟩
  · have hs_r : IsZeroOrOneEndSharedReservedBorrow (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) Ω'_r :=
      Or.inr ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    have hS'_r := ReorgEnv.preserves_wf (hrel_fsb.preserves_wf hS_l) hs_r.toReorgEnv
    by_cases hroot : h.root = .id (.unnamed u)
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
      rw [hroot, Hole.ofRoot] at h_eq
      have hlook_u : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup (.id (.unnamed u)) =
          some (.borrowShr ℓ₀ τ₀) := State.set_self S_l.Ω (.unnamed u) _
      rw [h_eq, State.lookup_append hlook_u vh] at hlook
      obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hlook
      simp only [Hole.append] at h_eq
      subst h_eq
      simp only [State.update, State.set_set_self, Option.some.injEq] at hupd
      subst hupd
      have hstep₁ := StateRelMEnv.anonValue (S_l := S_l) hfreshAnon (v := .bot v.ty) rfl (.bot v.ty)
      exact ⟨S_l.Ω, Or.inl rfl, hstep₁.trans_zero_right
        (StateRelMEnv.of_wf_sym_abs rfl (hstep₁.preserves_wf hS_l) hS'_r
          (fun σ _ => by
            cases hv? <;> simp only [EnvState.stepTo, HLLCEnv.setOpt,
              HLLCEnv.lookup?_set_ne (anonVar_ne_symVar u σ).symm])
          (fun B _ f₀ f₁ hf₀ hf₁ => by
            cases hv? <;> simp only [EnvState.stepTo, HLLCEnv.setOpt,
              HLLCEnv.lookup?_set_ne (anonVar_ne_backVar u B.absId).symm] at hf₀ hf₁ <;>
              (rw [hf₀] at hf₁; injection hf₁ with e; subst e; exact .refl _)))⟩
    · have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
        intro hroot_loan
        obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
        rw [hroot_loan, Hole.ofRoot] at h_eq
        have hlook_u : (S_l.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ₀)).lookup (.id (.unnamed u)) =
            some (.borrowShr ℓ₀ τ₀) := State.set_self S_l.Ω (.unnamed u) _
        rw [h_eq, State.lookup_append hlook_u vh] at hloan
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan
        cases hEq
      have hlook_l : S_l.Ω.lookup h = some v := by
        rwa [State.lookup_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) hroot] at hlook
      have hloan_l : S_l.Ω.lookup h_loan = some (.loanShr ℓ v') := by
        rwa [State.lookup_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) hne_loan] at hloan
      rw [State.update_set_ne_root S_l.Ω (.borrowShr ℓ₀ τ₀) (.bot v.ty) hroot] at hupd
      cases hupd_l : S_l.Ω.update h (.bot v.ty) with
      | none => simp [hupd_l] at hupd
      | some Ω'_l =>
        simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
        subst hupd
        have hloan₀_Ω : S_l.Ω.lookup h₀ = some (.loanShr ℓ₀ v₀) := hloan₀
        have hdisj := Hole.disjoint_of_lookup_borrowShrRes_not_insideBorrowedValue
          hlook_l hv hnotInBor hloan₀_Ω
        have hloan₀' : (S_l.stepTo Ω'_l S_l.ρ).lookup h₀ = some (.loanShr ℓ₀ v₀) := by
          change Ω'_l.lookup h₀ = some (.loanShr ℓ₀ v₀)
          rw [State.lookup_of_update_disjoint hdisj hupd_l, hloan₀_Ω]
        have hfresh'_l : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = Option.none := by
          change Ω'_l (.unnamed u) = Option.none
          rw [State.update_apply_ne_root hupd_l hroot]; exact hfreshAnon
        have hfind' := findSharedLoanVal?_of_endSharedReservedBorrow
          hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hlook_l hv hnotInBor hupd_l
        exact ⟨Ω'_l,
          Or.inr ⟨h, h_loan, ℓ, v, v', hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
          StateRelMEnv.freshSharedBorrow hloan₀' hfresh'_l
            (heval.congr_find_lookup (hloan₀'.trans hloan₀_Ω.symm) hfind') hty₀⟩

theorem endSharedReservedBorrow_comm_toAbs
    {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out : HLLCEnv}
    (hlook_u : S_l (.unnamed u) = some v_u)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v_u e_src)
    (htoAbs : ToAbsEnv e_src v_u As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfreshAbs : ∀ A ∈ As, S_l.FreshAbsId A.absId)
    (hstep : IsZeroOrOneEndSharedReservedBorrow ((S_l.Ω.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ_out) := by
  let Ω_e := S_l.Ω.erase (.unnamed u)
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.toAbs hlook_u hsrc htoAbs hnodup hfreshAbs⟩
  · have hlook_e : Ω_e.lookup h = some v := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hlook]
    have hne_h : h.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h
      rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hlook_e
      cases hlook_e
    have hlook_l : S_l.Ω.lookup h = some v := by
      rwa [State.lookup_erase_ne_root S_l.Ω hne_h] at hlook_e
    obtain ⟨hupd_e, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd
    rw [State.update_erase_ne_root S_l.Ω (.bot v.ty) hne_h, Option.map_eq_some_iff] at hupd_e
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd_e
    have hlook'_u : (S_l.stepTo Ω'_l S_l.ρ) (.unnamed u) = some v_u := by
      change Ω'_l (.unnamed u) = some v_u
      rw [State.update_apply_ne_root hupd_l hne_h]; exact hlook_u
    have habs'_l : Ω'_l.abs = S_l.Ω.abs :=
      (State.update_of_env_eq_not_insideAbs (Ω₁ := S_l.Ω) (Ω₂ := S_l.Ω) rfl hnotInAbs hupd_l).2
    have hfreshAbs' : ∀ A ∈ As, (S_l.stepTo Ω'_l S_l.ρ).FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
      hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
    have hsrc' : ToAbsSourceExpr Ω'_l S_l.ρ u v_u e_src := by
      cases hsrc with
      | bound hb => exact .bound hb
      | unbound hbot hn => exact .unbound hbot hn
    have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
      apply State.ext
      · intro id
        exact (congrArg (fun s : State => s id) h'_eq).symm
      · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u
    obtain ⟨h_loan_l, hloan_l⟩ := State.exists_loanShr_of_toAbs hlook_u htoAbs.toToAbs hloan
    rw [hΩ'_r_eq]
    exact ⟨Ω'_l,
      Or.inr ⟨h, h_loan_l, ℓ, v, v', hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
      StateRelMEnv.toAbs hlook'_u hsrc' htoAbs hnodup hfreshAbs'⟩

theorem endSharedReservedBorrow_comm_absEndSharedLoan
    {S_l : EnvState} {Ω_r Ω'_r : State} {h_a : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : S_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (hnoBor_a : ¬ S_l.Ω.containsBorrowShrRes ℓ₀)
    (hupd_a : S_l.Ω.update h_a v₀ = some Ω_r)
    (hfresh₀ : Ω_r.FreshLoan ℓ₀)
    (huniq_a : h_a.UniqueAbsIn S_l.Ω)
    (hstep : IsZeroOrOneEndSharedReservedBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) ((S_l.stepTo Ω_r S_l.ρ).stepTo Ω'_r S_l.ρ) := by
  change S_l.Ω.lookup h_a = some (.loanShr ℓ₀ v₀) at hlook_a
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absEndSharedLoan hinAbs hlook_a hnoBor_a hupd_a hfresh₀ huniq_a⟩
  · obtain ⟨_, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := S_l.Ω) (Ω₂ := S_l.Ω) rfl hinAbs hupd_a
    have hlook_l : S_l.Ω.lookup h = some v := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hlook]
    obtain ⟨hupd_l, habs_u⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd
    obtain ⟨h_loan_l, v'_l, hloan_l⟩ := State.exists_loanShr_of_absEndSharedLoan hlook_a huniq_a hupd_a hloan
    have hnoBor'_a : ¬ ({ Ω'_r with abs := S_l.Ω.abs } : State).containsBorrowShrRes ℓ₀ :=
      State.not_containsBorrowShrRes_of_update_any hupd_l hnoBor_a rfl
    have hlook'_a : (S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ).lookup h_a = some (.loanShr ℓ₀ v₀) := by
      change ({ Ω'_r with abs := S_l.Ω.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀)
      rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := S_l.Ω.abs }) (Ω₂ := S_l.Ω) rfl hinAbs, hlook_a]
    have hupd'_a : ({ Ω'_r with abs := S_l.Ω.abs } : State).update h_a v₀ = some Ω'_r := by
      obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := S_l.Ω) (Ω₂ := { Ω'_r with abs := S_l.Ω.abs }) rfl hinAbs hupd_a
      rwa [State.with_abs_eq_self habs_u.symm] at hu
    have hfresh'₀ : Ω'_r.FreshLoan ℓ₀ :=
      State.FreshLoan.of_update hfresh₀ hupd rfl
    exact ⟨{ Ω'_r with abs := S_l.Ω.abs },
      Or.inr ⟨h, h_loan_l, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
      StateRelMEnv.absEndSharedLoan hinAbs hlook'_a hnoBor'_a hupd'_a hfresh'₀ huniq_a⟩

theorem endSharedReservedBorrow_comm_absEndDupSharedBorrow
    {S_l : EnvState} {Ω'_r : State} {A : RegionAbs} {ℓ₀ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ₀ τ₁, .borrowShr ℓ₀ τ₂] ++ suf)
    (hloan₀ : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ₀ v_loan))
    (huniq : S_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndSharedReservedBorrow (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) S_l.ρ).stepTo Ω'_r S_l.ρ) := by
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absEndDupSharedBorrow hA hvals hloan₀ huniq⟩
  · have hlook_l : S_l.Ω.lookup h = some v := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := S_l.Ω) rfl hnotInAbs, hlook]
    obtain ⟨hupd_l, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := S_l.Ω) rfl hnotInAbs hupd
    obtain ⟨h_loan_l, hloan_l⟩ := State.exists_loanShr_of_updateAbsVals_dupBorrow hA hvals hloan
    obtain ⟨h_l0, v_l0, hl0⟩ := hloan₀
    have hno_ls : ∀ vh w, v.lookup vh ≠ some (.loanShr ℓ₀ w) := by
      intro vh w hl
      rcases hv with ⟨_, rfl | rfl⟩
      · obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl; cases heq
      · obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases heq
    obtain ⟨v'_l0, hl0'⟩ := State.exists_loanShr_after_update hl0 hlook_l hupd_l hno_ls
    have hstep_rel := StateRelMEnv.absEndDupSharedBorrow
      (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ) hA hvals ⟨h_l0, v'_l0, hl0'⟩ huniq
    have hΩ'_eq : ({ Ω'_r with abs := S_l.Ω.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact habs_u.symm
    dsimp only [EnvState.stepTo] at hstep_rel
    rw [hΩ'_eq] at hstep_rel
    exact ⟨{ Ω'_r with abs := S_l.Ω.abs },
      Or.inr ⟨h, h_loan_l, ℓ, v, v', hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
      hstep_rel⟩

theorem endSharedReservedBorrow_comm_mergeAbs
    {S_l : EnvState} {Ω'_r : State} {A₀ A₁ A : RegionAbs} {ρ_out : HLLCEnv}
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsEnv A₀ A₁ A S_l.ρ ρ_out)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hstep : IsZeroOrOneEndSharedReservedBorrow
      (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv 1 (S_l.stepTo Ω'_l S_l.ρ)
        ((S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out).stepTo Ω'_r ρ_out) := by
  let Ω_rem := (S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId
  rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact ⟨S_l.Ω, Or.inl rfl,
      StateRelMEnv.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  · have hlook_l : S_l.Ω.lookup h = some v := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := S_l.Ω) rfl hnotInAbs, hlook]
    obtain ⟨hupd_l, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := S_l.Ω) rfl hnotInAbs hupd
    obtain ⟨h_loan_l, hloan_l⟩ := State.exists_loanShr_of_mergeAbs hA₀ hA₁ hmerge.toMergeAbs hloan
    obtain ⟨hupd_rem, _⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs hupd
    have hnoDupShr' : ∀ ℓ' : Loan,
        A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
          ¬ (({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ' := by
      intro ℓ' h1 h2
      have hno0 := hnoDupShr ℓ' h1 h2
      have hrem_eq : (({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
          { Ω'_r with abs := Ω_rem.abs } := by
        apply State.ext
        · intro _; rfl
        · rfl
      rw [hrem_eq]
      have huniq_rem : h.UniqueAbsIn Ω_rem := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
      have hcount_eq : (Val.bot v.ty).countLoanShr ℓ' = v.countLoanShr ℓ' := by
        rcases hv with ⟨_, rfl | rfl⟩ <;> rfl
      have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ')
        (by rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs, hlook])
        hupd_rem huniq_rem hcount_eq
      rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
      exact hiff.mpr hno0
    have hnoDupMut' : ∀ ℓ' : Loan,
        A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
          (({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' ∧
            A.containsLoan ℓ' = Bool.false := by
      intro ℓ' h1 h2
      obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
      have hf' : (({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' := by
        have hfresh_rem' : ({ Ω'_r with abs := Ω_rem.abs } : State).FreshLoan ℓ' :=
          State.FreshLoan.of_update hf0 hupd_rem rfl
        have hrem_eq : (({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
            { Ω'_r with abs := Ω_rem.abs } := by
          apply State.ext
          · intro _; rfl
          · rfl
        rwa [hrem_eq]
      exact ⟨hf', hA_c⟩
    have hΩ'_eq : Ω'_r = ((({ Ω'_r with abs := S_l.Ω.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · change Ω'_r.abs = (Ω_rem.pushAbs A).abs; exact habs_u
    rw [hΩ'_eq]
    exact ⟨{ Ω'_r with abs := S_l.Ω.abs },
      Or.inr ⟨h, h_loan_l, ℓ, v, v', hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
      StateRelMEnv.mergeAbs (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } S_l.ρ) hA₀ hA₁ hne hmerge huniq₀ huniq₁
        hfreshAbs hnoDupShr' hnoDupMut'⟩

theorem disjoint_of_lookup_borrow_and_update_loanShr
    {Ω_l Ω_r : State} {h_s h : Hole} {v_s v : Val} {ℓ_s ℓ : Loan}
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hlook : Ω_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) :
    h.Disjoint h_s := by
  have hlook_s_r : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s) := State.lookup_of_update hupd_s
  have hatom : v.IsAtomic := by
    rcases hv with ⟨_, rfl | rfl⟩ <;> intro δ <;> cases δ <;> rfl
  rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_s_r with ⟨vh, rfl⟩ | hdisj
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook
      rw [hlook_s_r] at hlook
      injection hlook with heq
      rcases hv with ⟨_, rfl | rfl⟩ <;> cases heq
    · rw [State.lookup_append hlook_s_r, Val.lookup_prepend] at hlook
      cases δ <;> simp only [Val.lookup, Option.bind] at hlook
      · cases hlook
      · cases hlook
      · cases hlook
      · cases hlook
      · cases hlook
      · have hcon := Hole.insideBorrowedValue_step_loanShr_append h_s vh'
        rw [Hole.append_prepend] at hnotInBor
        rw [hnotInBor] at hcon
        cases hcon
  · exact hdisj

theorem State.exists_loanShr_of_freshSharedLoan
    {Ω_l Ω_r : State} {h_s h_loan : Hole} {ℓ_s ℓ : Loan} {v_s v' : Val}
    (hlook_s : Ω_l.lookup h_s = some v_s)
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hne : ℓ ≠ ℓ_s)
    (hlook_loan : Ω_r.lookup h_loan = some (.loanShr ℓ v')) :
    ∃ h_l v'_l, Ω_l.lookup h_l = some (.loanShr ℓ v'_l) := by
  by_cases hp : h_s.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_loan
      rw [State.lookup_of_update hupd_s] at hlook_loan
      injection hlook_loan with heq
      injection heq with heq_l
      exact False.elim (hne heq_l.symm)
    · have hlook_step := hlook_loan
      rw [State.lookup_append (State.lookup_of_update hupd_s), Val.lookup_prepend] at hlook_step
      cases δ <;> simp only [Val.lookup, Option.bind] at hlook_step <;> try contradiction
      refine ⟨h_s.append vh', v', ?_⟩
      rw [State.lookup_append hlook_s vh', hlook_step]
  · by_cases hp' : h_loan.IsPrefixOf h_s
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hloan_l : Ω_l.lookup h_loan with
      | none => rw [State.lookup_append_none hloan_l] at hlook_s; contradiction
      | some u_l =>
        obtain ⟨u_r, hu_upd, hupd_root⟩ := State.update_append_inv hloan_l vh hupd_s
        have hu_r_eq : u_r = .loanShr ℓ v' :=
          Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook_loan)
        subst hu_r_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
        · simp only [Val.update] at hu_upd
          injection hu_upd with heq
          injection heq with heq_l
          exact False.elim (hne heq_l.symm)
        · have h_outer : u_l.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_l with
          | loanShr ℓ_orig v'_l =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer
            subst h_outer
            exact ⟨h_loan, v'_l, hloan_l⟩
          | _ => cases h_outer
    · have hdisj : h_loan.Disjoint h_s := ⟨hp', hp⟩
      have hl : Ω_l.lookup h_loan = some (.loanShr ℓ v') := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_loan]
      exact ⟨h_loan, v', hl⟩

theorem disjoint_of_lookup_borrow_and_update_borrowMut
    {Ω_l Ω_r : State} {h_m h : Hole} {v_m v : Val} {ℓ_m ℓ : Loan}
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ_m v_m) = some Ω_r)
    (hlook : Ω_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) :
    h.Disjoint h_m := by
  have hlook_m_r : Ω_r.lookup h_m = some (.borrowMut ℓ_m v_m) := State.lookup_of_update hupd_m
  have hatom : v.IsAtomic := by
    rcases hv with ⟨_, rfl | rfl⟩ <;> intro δ <;> cases δ <;> rfl
  rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_m_r with ⟨vh, rfl⟩ | hdisj
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook
      rw [hlook_m_r] at hlook
      injection hlook with heq
      rcases hv with ⟨_, rfl | rfl⟩ <;> cases heq
    · rw [State.lookup_append hlook_m_r, Val.lookup_prepend] at hlook
      cases δ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      have hcon := Hole.insideBorrowedValue_step_borrowMut_append h_m vh'
      rw [Hole.append_prepend] at hnotInBor
      rw [hnotInBor] at hcon
      cases hcon
  · exact hdisj

theorem State.exists_loanShr_of_update_borrowMut
    {Ω_l Ω₁ : State} {h_m h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {v_m v' : Val}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hlook_loan : Ω₁.lookup h_loan = some (.loanShr ℓ v')) :
    ∃ h_l v'_l, Ω_l.lookup h_l = some (.loanShr ℓ v'_l) := by
  by_cases hp : h_m.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_loan
      rw [State.lookup_of_update hupd_m] at hlook_loan
      cases hlook_loan
    · have hlook_step := hlook_loan
      rw [State.lookup_append (State.lookup_of_update hupd_m), Val.lookup_prepend] at hlook_step
      cases δ <;> simp only [Val.lookup, Option.bind] at hlook_step <;> try contradiction
      have hstep : Ω_l.lookup (h_m.step .borrowMut) = some v_m := by
        simp [State.lookup, hlook_m]
      refine ⟨(h_m.step .borrowMut).append vh', v', by rw [State.lookup_append hstep, hlook_step]⟩
  · by_cases hp' : h_loan.IsPrefixOf h_m
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hloan_l : Ω_l.lookup h_loan with
      | none => rw [State.lookup_append_none hloan_l] at hlook_m; contradiction
      | some u_l =>
        obtain ⟨u_r, hu_upd, hupd_root⟩ := State.update_append_inv hloan_l vh hupd_m
        have hu_r_eq : u_r = .loanShr ℓ v' :=
          Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook_loan)
        subst hu_r_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
        · simp only [Val.update] at hu_upd; cases hu_upd
        · have h_outer : u_l.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_l with
          | loanShr ℓ_orig v'_l =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer
            subst h_outer
            exact ⟨h_loan, v'_l, hloan_l⟩
          | _ => cases h_outer
    · have hdisj : h_loan.Disjoint h_m := ⟨hp', hp⟩
      have hl : Ω_l.lookup h_loan = some (.loanShr ℓ v') := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_m, hlook_loan]
      exact ⟨h_loan, v', hl⟩

theorem State.ValidSubstLoan.of_update_bot_borrow
    {Ω Ω' : State} {h : Hole} {u : Val} {ℓ_b ℓ_old : Loan} {τ_bot : Ty}
    (hvalid : Ω.ValidSubstLoan ℓ_old)
    (hlook : Ω.lookup h = some u)
    (hu : ∃ τ_b, u = .borrowShr ℓ_b τ_b ∨ u = .borrowRes ℓ_b τ_b)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ_bot) = some Ω')
    (hloan_old : ℓ_b = ℓ_old → Ω.containsLoanShr ℓ_old) :
    Ω'.ValidSubstLoan ℓ_old := by
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  by_cases hEqOld : ℓ_b = ℓ_old
  · subst hEqOld
    have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ_b).toHoleAdditive
      hlook hupd huniq (by rcases hu with ⟨_, rfl | rfl⟩ <;> rfl)
    have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ_b).toHoleAdditive
      hlook hupd huniq (by rcases hu with ⟨_, rfl | rfl⟩ <;> rfl)
    have h3 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ_b)
      hlook hupd huniq (by rcases hu with ⟨_, rfl | rfl⟩ <;> rfl)
    rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
    rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
    rcases hvalid with ⟨_, _, hn_ls, _⟩ | ⟨_, hn_lm, hn_bm⟩
    · exact False.elim (hn_ls (hloan_old rfl))
    · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno (hloan_old rfl), h1.mpr hn_lm, h2.mpr hn_bm⟩
  · have refi_ne : ¬ ℓ_old = ℓ_b := Ne.symm hEqOld
    refine hvalid.of_update_eq hlook hupd huniq ?_ ?_ ?_ ?_
    · rcases hu with ⟨_, rfl | rfl⟩ <;> rfl
    · rcases hu with ⟨_, rfl | rfl⟩ <;> rfl
    · rcases hu with ⟨_, rfl | rfl⟩ <;> rfl
    · rcases hu with ⟨_, rfl | rfl⟩ <;> simp [Val.countBorrowShrRes, refi_ne]

theorem RewriteBorrowShr.comm_update_bot
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'₂ : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook : Ω₂.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hupd : Ω₂.update h (.bot v.ty) = some Ω'₂) :
    ∃ Ω'₁ v₁ ℓ_b, Ω₁.update h (.bot v₁.ty) = some Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      Ω₁.lookup h = some v₁ ∧ (∃ τ_b, v₁ = .borrowShr ℓ_b τ_b ∨ v₁ = .borrowRes ℓ_b τ_b) ∧ (ℓ_b = ℓ ∨ ℓ_b = ℓ₀) := by
  induction hrew generalizing Ω'₂ v ℓ with
  | refl =>
    exact ⟨Ω'₂, v, ℓ, hupd, .refl Ω'₂, hlook, hv, Or.inl rfl⟩
  | @step Ω_a Ω_b h_b τ_s _ hlook_b hupd_b huniq_b ih =>
    have hatom : v.IsAtomic := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> intro δ <;> cases δ <;> rfl
    have hlook_b₂ : _ = some (Val.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hlook_vh : (Val.borrowShr ℓ₁ τ_s).lookup vh = some v := by
        have hl := hlook
        rw [heq, State.lookup_append hlook_b₂ vh] at hl
        exact hl
      obtain ⟨vh_eq, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hlook_vh
      have heq_h : h = h_b := by rw [heq, vh_eq, Hole.append_here]
      subst heq_h
      have hupd_a : Ω_a.update h (.bot (Val.borrowShr ℓ₀ τ_s).ty) = some Ω'₂ := by
        dsimp [Val.ty] at hupd ⊢
        rw [← State.update_idem hupd_b (.bot (.ref 0 τ_s))]; exact hupd
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_b ⟨τ_s, Or.inl rfl⟩ hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, Or.inr (by cases hℓ_res <;> assumption)⟩
    · have hlook_a : Ω_a.lookup h = some v := by
        rwa [State.lookup_of_update_disjoint hdisj.symm hupd_b] at hlook
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.bot v.ty)
      obtain ⟨Ω'_b, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_a hv hupd_a
      have hlook'_b : Ω'_a.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      have huniq'_b : h_b.UniqueAbsIn Ω'_a := huniq_b.of_update hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, .step hrew' hlook'_b hc₂ huniq'_b, hl₁, hv₁, hℓ_res⟩

theorem RewriteBorrowShrRes.comm_update_bot
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'₂ : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook : Ω₂.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hupd : Ω₂.update h (.bot v.ty) = some Ω'₂) :
    ∃ Ω'₁ v₁ ℓ_b, Ω₁.update h (.bot v₁.ty) = some Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      Ω₁.lookup h = some v₁ ∧ (∃ τ_b, v₁ = .borrowShr ℓ_b τ_b ∨ v₁ = .borrowRes ℓ_b τ_b) ∧ (ℓ_b = ℓ ∨ ℓ_b = ℓ₀) := by
  induction hrew generalizing Ω'₂ v ℓ with
  | refl =>
    exact ⟨Ω'₂, v, ℓ, hupd, .refl Ω'₂, hlook, hv, Or.inl rfl⟩
  | @stepShr Ω_a Ω_b h_b τ_s _ hlook_b hupd_b huniq_b ih =>
    have hatom : v.IsAtomic := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> intro δ <;> cases δ <;> rfl
    have hlook_b₂ : _ = some (Val.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hlook_vh : (Val.borrowShr ℓ₁ τ_s).lookup vh = some v := by
        have hl := hlook
        rw [heq, State.lookup_append hlook_b₂ vh] at hl
        exact hl
      obtain ⟨vh_eq, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hlook_vh
      have heq_h : h = h_b := by rw [heq, vh_eq, Hole.append_here]
      subst heq_h
      have hupd_a : Ω_a.update h (.bot (Val.borrowShr ℓ₀ τ_s).ty) = some Ω'₂ := by
        dsimp [Val.ty] at hupd ⊢
        rw [← State.update_idem hupd_b (.bot (.ref 0 τ_s))]; exact hupd
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_b ⟨τ_s, Or.inl rfl⟩ hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, Or.inr (by cases hℓ_res <;> assumption)⟩
    · have hlook_a : Ω_a.lookup h = some v := by
        rwa [State.lookup_of_update_disjoint hdisj.symm hupd_b] at hlook
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.bot v.ty)
      obtain ⟨Ω'_b, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_a hv hupd_a
      have hlook'_b : Ω'_a.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      have huniq'_b : h_b.UniqueAbsIn Ω'_a := huniq_b.of_update hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, .stepShr hrew' hlook'_b hc₂ huniq'_b, hl₁, hv₁, hℓ_res⟩
  | @stepRes Ω_a Ω_b h_b τ_s _ hlook_b hupd_b huniq_b ih =>
    have hatom : v.IsAtomic := by
      rcases hv with ⟨_, rfl | rfl⟩ <;> intro δ <;> cases δ <;> rfl
    have hlook_b₂ : _ = some (Val.borrowRes ℓ₁ τ_s) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hlook_vh : (Val.borrowRes ℓ₁ τ_s).lookup vh = some v := by
        have hl := hlook
        rw [heq, State.lookup_append hlook_b₂ vh] at hl
        exact hl
      obtain ⟨vh_eq, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hlook_vh
      have heq_h : h = h_b := by rw [heq, vh_eq, Hole.append_here]
      subst heq_h
      have hupd_a : Ω_a.update h (.bot (Val.borrowRes ℓ₀ τ_s).ty) = some Ω'₂ := by
        dsimp [Val.ty] at hupd ⊢
        rw [← State.update_idem hupd_b (.bot (.refMut 0 τ_s))]; exact hupd
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_b ⟨τ_s, Or.inr rfl⟩ hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, Or.inr (by cases hℓ_res <;> assumption)⟩
    · have hlook_a : Ω_a.lookup h = some v := by
        rwa [State.lookup_of_update_disjoint hdisj.symm hupd_b] at hlook
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.bot v.ty)
      obtain ⟨Ω'_b, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      obtain ⟨Ω'₁, v₁, ℓ_res, hupd'₁, hrew', hl₁, hv₁, hℓ_res⟩ := ih hlook_a hv hupd_a
      have hlook'_b : Ω'_a.lookup h_b = some (.borrowRes ℓ₀ τ_s) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      have huniq'_b : h_b.UniqueAbsIn Ω'_a := huniq_b.of_update hupd_a
      exact ⟨Ω'₁, v₁, ℓ_res, hupd'₁, .stepRes hrew' hlook'_b hc₂ huniq'_b, hl₁, hv₁, hℓ_res⟩

theorem RewriteBorrowShrRes.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih
  | stepRes _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih

theorem RewriteBorrowShrRes.preserves_freshLoan_of_ne {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne₁ : ℓ ≠ ℓ₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hfresh : Ω₁.FreshLoan ℓ) :
    Ω₂.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hfresh
  | stepShr _ hlook hupd huniq ih =>
    exact State.FreshLoan.of_update ih hupd (by simp [Val.containsLoan, beq_false_of_ne hne₁])
  | stepRes _ hlook hupd huniq ih =>
    exact State.FreshLoan.of_update ih hupd (by simp [Val.containsLoan, beq_false_of_ne hne₁])

theorem RewriteBorrowShr.exists_loanShr
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ : Loan} {w₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook : Ω₂.lookup h_loan = some (.loanShr ℓ w₂)) :
    ∃ w₁, Ω₁.lookup h_loan = some (.loanShr ℓ w₁) := by
  induction hrew generalizing w₂ with
  | refl => exact ⟨w₂, hlook⟩
  | @step Ω_a Ω_b h_b τ_s _ hlook_b hupd_b _ ih =>
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
    have hatom₂ : (Val.borrowShr ℓ₁ τ_s).IsAtomic := Val.isAtomic_borrowShr ℓ₁
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b₂ hatom₂ hlook with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
      · have heq' : h_b = h_loan := by rw [heq, Hole.append_here]
        subst heq'
        rw [hlook_b₂] at hlook
        cases hlook
      · have hupd_b' := hupd_b
        rw [heq] at hupd_b'
        have hlook_b' := hlook_b
        rw [heq] at hlook_b'
        cases hlook_a : Ω_a.lookup h_loan with
        | none => rw [State.lookup_append_none hlook_a] at hlook_b'; contradiction
        | some u_a =>
          obtain ⟨u_b, hu_upd, hupd_root⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ vh_tail) hupd_b'
          have hu_b_eq : u_b = .loanShr ℓ w₂ :=
            Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook)
          subst hu_b_eq
          have h_outer : u_a.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_a with
          | loanShr ℓ_orig w_a =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
            exact ih hlook_a
          | _ => cases h_outer
    · rw [State.lookup_of_update_disjoint hdisj hupd_b] at hlook
      exact ih hlook

theorem RewriteBorrowShrRes.exists_loanShr
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ : Loan} {w₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook : Ω₂.lookup h_loan = some (.loanShr ℓ w₂)) :
    ∃ w₁, Ω₁.lookup h_loan = some (.loanShr ℓ w₁) := by
  induction hrew generalizing w₂ with
  | refl => exact ⟨w₂, hlook⟩
  | @stepShr Ω_a Ω_b h_b τ_s _ hlook_b hupd_b _ ih =>
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
    have hatom₂ : (Val.borrowShr ℓ₁ τ_s).IsAtomic := Val.isAtomic_borrowShr ℓ₁
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b₂ hatom₂ hlook with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
      · have heq' : h_b = h_loan := by rw [heq, Hole.append_here]
        subst heq'
        rw [hlook_b₂] at hlook
        cases hlook
      · have hupd_b' := hupd_b
        rw [heq] at hupd_b'
        have hlook_b' := hlook_b
        rw [heq] at hlook_b'
        cases hlook_a : Ω_a.lookup h_loan with
        | none => rw [State.lookup_append_none hlook_a] at hlook_b'; contradiction
        | some u_a =>
          obtain ⟨u_b, hu_upd, hupd_root⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ vh_tail) hupd_b'
          have hu_b_eq : u_b = .loanShr ℓ w₂ :=
            Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook)
          subst hu_b_eq
          have h_outer : u_a.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_a with
          | loanShr ℓ_orig w_a =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
            exact ih hlook_a
          | _ => cases h_outer
    · rw [State.lookup_of_update_disjoint hdisj hupd_b] at hlook
      exact ih hlook
  | @stepRes Ω_a Ω_b h_b τ_s _ hlook_b hupd_b _ ih =>
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowRes ℓ₁ τ_s) := State.lookup_of_update hupd_b
    have hatom₂ : (Val.borrowRes ℓ₁ τ_s).IsAtomic := Val.isAtomic_borrowRes ℓ₁
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b₂ hatom₂ hlook with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
      · have heq' : h_b = h_loan := by rw [heq, Hole.append_here]
        subst heq'
        rw [hlook_b₂] at hlook
        cases hlook
      · have hupd_b' := hupd_b
        rw [heq] at hupd_b'
        have hlook_b' := hlook_b
        rw [heq] at hlook_b'
        cases hlook_a : Ω_a.lookup h_loan with
        | none => rw [State.lookup_append_none hlook_a] at hlook_b'; contradiction
        | some u_a =>
          obtain ⟨u_b, hu_upd, hupd_root⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ vh_tail) hupd_b'
          have hu_b_eq : u_b = .loanShr ℓ w₂ :=
            Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook)
          subst hu_b_eq
          have h_outer : u_a.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_a with
          | loanShr ℓ_orig w_a =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
            exact ih hlook_a
          | _ => cases h_outer
    · rw [State.lookup_of_update_disjoint hdisj hupd_b] at hlook
      exact ih hlook

theorem RewriteBorrowShrList.comm_update_bot
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ Ω'₂ : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook : Ω₂.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hupd : Ω₂.update h (.bot v.ty) = some Ω'₂) :
    ∃ Ω'₁ v₁ ℓ_b, Ω₁.update h (.bot v₁.ty) = some Ω'₁ ∧ RewriteBorrowShrList splits Ω'₁ Ω'₂ ∧
      Ω₁.lookup h = some v₁ ∧ (∃ τ_b, v₁ = .borrowShr ℓ_b τ_b ∨ v₁ = .borrowRes ℓ_b τ_b) ∧
      (ℓ_b = ℓ ∨ ∃ p ∈ splits, ℓ_b = p.1) := by
  induction hrew generalizing Ω'₂ v ℓ with
  | nil Ω =>
    exact ⟨Ω'₂, v, ℓ, hupd, .nil Ω'₂, hlook, hv, Or.inl rfl⟩
  | @cons ℓ_a ℓ_r splits' Ω₀ Ω_mid Ω₂ hstep hrest ih =>
    obtain ⟨Ω'_mid, v_mid, ℓ_mid, hupd_mid, hrest', hlook_mid, hv_mid, hℓ_mid⟩ :=
      ih hlook hv hupd
    obtain ⟨Ω'₀, v₀, ℓ_b, hupd_0, hstep', hlook_0, hv_0, hℓ_b⟩ :=
      RewriteBorrowShr.comm_update_bot hstep hlook_mid hv_mid hupd_mid
    refine ⟨Ω'₀, v₀, ℓ_b, hupd_0, .cons hstep' hrest', hlook_0, hv_0, ?_⟩
    rcases hℓ_b with rfl | rfl
    · rcases hℓ_mid with rfl | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    · exact Or.inr ⟨(ℓ_b, ℓ_r), List.mem_cons_self, rfl⟩

theorem RewriteBorrowShrList.exists_loanShr
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ : Loan} {w₂ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook : Ω₂.lookup h_loan = some (.loanShr ℓ w₂)) :
    ∃ w₁, Ω₁.lookup h_loan = some (.loanShr ℓ w₁) := by
  induction hrew generalizing w₂ with
  | nil => exact ⟨w₂, hlook⟩
  | cons hstep _ ih =>
    obtain ⟨w_mid, hlook_mid⟩ := ih hlook
    exact RewriteBorrowShr.exists_loanShr hstep hlook_mid

theorem Val.exists_lookup_loanShr_of_mem_allLoansShr {v : Val} {ℓ : Loan}
    (hmem : ℓ ∈ v.allLoansShr) :
    ∃ vh w, v.lookup vh = some (.loanShr ℓ w) := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ | loanMut _ _ =>
    simp [Val.allLoansShr] at hmem
  | left u τ ih =>
    obtain ⟨vh, w, hl⟩ := ih hmem
    exact ⟨Hole.ValHole.prepend .left vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | right u τ ih =>
    obtain ⟨vh, w, hl⟩ := ih hmem
    exact ⟨Hole.ValHole.prepend .right vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | borrowMut ℓ' u ih =>
    obtain ⟨vh, w, hl⟩ := ih hmem
    exact ⟨Hole.ValHole.prepend .borrowMut vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    rcases List.mem_append.mp hmem with h₀ | h₁
    · obtain ⟨vh, w, hl⟩ := ih₀ h₀
      exact ⟨Hole.ValHole.prepend .fst vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
    · obtain ⟨vh, w, hl⟩ := ih₁ h₁
      exact ⟨Hole.ValHole.prepend .snd vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | loanShr ℓ' u ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨.here, u, rfl⟩
    · obtain ⟨vh, w, hl⟩ := ih hrest
      exact ⟨Hole.ValHole.prepend .loanShr vh, w, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩

theorem SharedReborrowVal.exists_loanShr_of_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_k.lookup vh = some (.loanShr ℓ_r w_r))
    (hneSplits : ∀ p ∈ splits, ℓ_r ≠ p.2) :
    ∃ vh_l w_l, v.lookup vh_l = some (.loanShr ℓ_r w_l) := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | sym hplain _ _ _ =>
    have hp := Val.isPlainVal_of_lookup hplain hsub
    simp [Val.isPlainVal] at hp
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .left vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .right vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | pair _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨vh_l, w_l, hlook_l⟩ := iha hsub (fun p hp => hneSplits p (List.mem_append_left _ hp))
        exact ⟨Hole.ValHole.prepend .fst vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
      · obtain ⟨vh_l, w_l, hlook_l⟩ := ihb hsub (fun p hp => hneSplits p (List.mem_append_right _ hp))
        exact ⟨Hole.ValHole.prepend .snd vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_keep ℓ v₀ v₀_k _ _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | loanShr_fresh _ ih =>
    obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
    exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_split_keep ℓ_a ℓ_r' v₀ v₀_k _ _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub (fun p hp => hneSplits p (List.mem_cons_of_mem _ hp))
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_split_fresh ℓ_a ℓ_r' v₀ v₀_k _ _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact False.elim (hneSplits (ℓ_a, ℓ_r') List.mem_cons_self rfl)
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub (fun p hp => hneSplits p (List.mem_cons_of_mem _ hp))
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩

theorem SharedReborrowVal.exists_loanShr_of_fresh {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_f.lookup vh = some (.loanShr ℓ_r w_r))
    (hneSplits : ∀ p ∈ splits, ℓ_r ≠ p.2) :
    ∃ vh_l w_l, v.lookup vh_l = some (.loanShr ℓ_r w_l) := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | @sym _ σ τ _ _ _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hsub
    cases hEq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .left vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .right vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | pair _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨vh_l, w_l, hlook_l⟩ := iha hsub (fun p hp => hneSplits p (List.mem_append_left _ hp))
        exact ⟨Hole.ValHole.prepend .fst vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
      · obtain ⟨vh_l, w_l, hlook_l⟩ := ihb hsub (fun p hp => hneSplits p (List.mem_append_right _ hp))
        exact ⟨Hole.ValHole.prepend .snd vh_l, w_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | loanShr_keep _ ih =>
    obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
    exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_fresh ℓ v₀ _ v₀_f _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub hneSplits
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_split_keep ℓ_a ℓ_r' v₀ _ v₀_f _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact False.elim (hneSplits (ℓ_a, ℓ_r') List.mem_cons_self rfl)
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub (fun p hp => hneSplits p (List.mem_cons_of_mem _ hp))
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩
  | @loanShr_split_fresh ℓ_a ℓ_r' v₀ _ v₀_f _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨.here, v₀, rfl⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨vh_l, w_l, hlook_l⟩ := ih hsub (fun p hp => hneSplits p (List.mem_cons_of_mem _ hp))
      exact ⟨Hole.ValHole.prepend .loanShr vh_l, w_l,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l⟩

theorem State.exists_loanShr_of_update_loanShr_inner
    {Ω_l Ω₁ : State} {h_s h_loan : Hole} {ℓ_orig ℓ_w ℓ : Loan} {v_s w v' : Val}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_orig v_s))
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_w w) = some Ω₁)
    (hne_w : ℓ ≠ ℓ_w)
    (hsub_w : ∀ {vh : ValHole} {w'}, w.lookup vh = some (.loanShr ℓ w') →
      ∃ vh_l w_l, v_s.lookup vh_l = some (.loanShr ℓ w_l))
    (hlook_loan : Ω₁.lookup h_loan = some (.loanShr ℓ v')) :
    ∃ h_l v'_l, Ω_l.lookup h_l = some (.loanShr ℓ v'_l) := by
  by_cases hp : h_s.IsPrefixOf h_loan
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_loan
      rw [State.lookup_of_update hupd_s] at hlook_loan
      injection hlook_loan with heq
      injection heq with heq_l
      exact False.elim (hne_w heq_l.symm)
    · have hlook_step := hlook_loan
      rw [State.lookup_append (State.lookup_of_update hupd_s), Val.lookup_prepend] at hlook_step
      cases δ <;> simp only [Val.lookup, Option.bind] at hlook_step <;> try contradiction
      obtain ⟨vh_l, w_l, hlook_vl⟩ := hsub_w hlook_step
      have hstep : Ω_l.lookup (h_s.step .loanShr) = some v_s := by
        simp [State.lookup, hlook_s]
      exact ⟨(h_s.step .loanShr).append vh_l, w_l,
        by rw [State.lookup_append hstep vh_l, hlook_vl]⟩
  · by_cases hp' : h_loan.IsPrefixOf h_s
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hloan_l : Ω_l.lookup h_loan with
      | none => rw [State.lookup_append_none hloan_l] at hlook_s; contradiction
      | some u_l =>
        obtain ⟨u_r, hu_upd, hupd_root⟩ := State.update_append_inv hloan_l vh hupd_s
        have hu_r_eq : u_r = .loanShr ℓ v' :=
          Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook_loan)
        subst hu_r_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
        · simp only [Val.update] at hu_upd
          injection hu_upd with heq
          injection heq with heq_l
          exact False.elim (hne_w heq_l.symm)
        · have h_outer : u_l.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_l with
          | loanShr ℓ_orig v'_l =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
            exact ⟨h_loan, v'_l, hloan_l⟩
          | _ => cases h_outer
    · have hdisj : h_loan.Disjoint h_s := ⟨hp', hp⟩
      exact ⟨h_loan, v', by rw [← State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_loan]⟩

theorem Hole.insideBorrowedValue_of_insideSharedValue {h : Hole}
    (hinShr : h.insideSharedValue = Bool.true) :
    h.insideBorrowedValue = Bool.true := by
  induction h with
  | id _ => cases hinShr
  | abs _ _ => cases hinShr
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_true] at hinShr
    simp only [Hole.insideBorrowedValue, Bool.or_eq_true]
    rcases hinShr with hδ | hih
    · left; cases δ <;> simp only [ValStep.isShared, ValStep.isBorrowed] at hδ ⊢ <;>
        first | rfl | contradiction
    · right; exact ih hih

theorem disjoint_of_insideShared_and_not_insideBorrowed {h₁ h₂ : Hole}
    (hinShr : h₁.insideSharedValue = Bool.true)
    (hnotInBor : h₂.insideBorrowedValue = Bool.false)
    {Ω : State} {v₂ : Val} (hlook₂ : Ω.lookup h₂ = some v₂) (hatom : v₂.IsAtomic)
    {v₁ : Val} (hlook₁ : Ω.lookup h₁ = some v₁) :
    h₂.Disjoint h₁ := by
  refine ⟨fun hp₂ => ?_, fun hp₁ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook₁
    have hcon := Hole.insideBorrowedValue_of_insideSharedValue hinShr
    rw [Hole.append_here] at hcon
    rw [hnotInBor] at hcon; cases hcon
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    have hshr : (h₁.append vh).insideSharedValue = Bool.true := by
      simp [Hole.insideSharedValue_append, hinShr]
    have hcon := Hole.insideBorrowedValue_of_insideSharedValue hshr
    rw [hnotInBor] at hcon; cases hcon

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

theorem State.NoMixedLoans.of_update_bot {Ω Ω' : State} {h : Hole} {τ_bot : Ty}
    (hno : Ω.NoMixedLoans) (hupd : Ω.update h (.bot τ_bot) = some Ω') :
    Ω'.NoMixedLoans := by
  intro ℓ' hshr
  have hshr_Ω : Ω.containsLoanShr ℓ' := by
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd hshr with h | hbot
    · exact h
    · simp [Val.treeSum, fLoanShr] at hbot
  obtain ⟨hlm, hbm⟩ := hno ℓ' hshr_Ω
  refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
  · apply hlm
    rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
    rcases State.AnyValTree.of_update hupd hlm' with h | hbot
    · exact h
    · simp [Val.treeSum, fLoanMut] at hbot
  · apply hbm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
    rcases State.AnyValTree.of_update hupd hbm' with h | hbot
    · exact h
    · simp [Val.treeSum, fBorMut] at hbot

theorem State.reborrowSharedLoan_freshLoan_of_noMixedLoans
    {Ω_l Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoBor : ¬ Ω₂.containsBorrowShrRes ℓ₀) :
    Ω₂.FreshLoan ℓ₀ := by
  intro hcon
  have hshr_l : Ω_l.containsLoanShr ℓ₀ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  obtain ⟨hno_lm, hno_bm⟩ := hnoMixed ℓ₀ hshr_l
  rcases (State.containsLoan_iff_four Ω₂ ℓ₀).mp hcon with hls | hbs | hlm | hbm
  · apply hnoLoanShr
    rw [State.containsLoanShr_iff_anyValTree] at hls ⊢
    exact hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hls
  · exact hnoBor hbs
  · apply hno_lm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hlm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fLoanMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
  · apply hno_bm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hbm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fBorMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))

theorem endSharedReservedBorrow_step_m_eq {m : Nat} {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hstep : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv m (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  induction hrel generalizing Ω'_r with
  | refl S => exact ⟨Ω'_r, hstep, .refl _⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have hS_r := (StateRelMEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
    have hS'_l := ReorgEnv.preserves_wf hS_l (hstep.toReorgEnv (S := { Ω := Ω, ρ := ρ₀ }))
    have hS'_r := ReorgEnv.preserves_wf hS_r (hstep.toReorgEnv (S := { Ω := Ω, ρ := ρ₁ }))
    refine ⟨Ω'_r, hstep, StateRelMEnv.of_wf_sym_abs rfl hS'_l hS'_r
      (fun σ hnot => ?_) (fun A hA f₀ f₁ hf₀ hf₁ => ?_)⟩
    · have hnot_Ω : ¬ Ω.FreshSym σ := by
        rcases hstep with rfl | ⟨_, _, _, _, _, _, _, _, _, _, hupd⟩
        · exact hnot
        · exact fun hf => hnot (State.FreshSym.of_update hf hupd rfl)
      obtain ⟨hv, h₀, h₁⟩ := hsym σ hnot_Ω
      exact h₀.trans h₁.symm
    · have hA_Ω : A ∈ Ω.abs := by
        dsimp only [EnvState.stepTo] at hA hstep
        rcases hstep with rfl | ⟨_, _, _, _, _, _, _, _, hnotInAbs, _, hupd⟩
        · exact hA
        · rwa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] at hA
      obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, heq⟩ := habs A hA_Ω
      dsimp [EnvState.stepTo] at hf₀ hf₁
      rw [h₀] at hf₀; rw [h₁] at hf₁
      injection hf₀ with e₀; injection hf₁ with e₁; subst e₀; subst e₁; exact heq
  | trans hr₁ hr₂ ih₁ ih₂ =>
    have hS_mid := hr₁.preserves_wf hS_l
    obtain ⟨Ω'_mid, hs_mid, hr₂'⟩ := ih₂ hS_mid hstep
    obtain ⟨Ω'_l, hs_l, hr₁'⟩ := ih₁ hS_l hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁' hr₂'⟩
  | toSymbolic hlook hplain hfresh hupd heval hsize hty huniq =>
    exact endSharedReservedBorrow_comm_toSymbolic hlook hplain hfresh hupd heval hsize hty huniq hstep
  | @moveValue S_l Ω₁ h_mv v_mv u τ_mv hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hS_r := (StateRelMEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_l
    exact endSharedReservedBorrow_comm_moveValue hS_l hS_r
      ⟨hnotInBor, hnotInAbs, _, _, hlook, hnoOuter, hupd, hfresh, hsize, (eqUpToRegions_stateValTy_iff (Ω := S_l.Ω)).mp hty, rfl⟩
      (fun σ => (href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?))
      (fun a => (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?))
      hstep
  | anonValue hfreshAnon hclear heval =>
    exact endSharedReservedBorrow_comm_anonValue hfreshAnon hclear heval hstep
  | freshSharedBorrow hloan₀ hfreshAnon heval hty =>
    exact endSharedReservedBorrow_comm_freshSharedBorrow hS_l hloan₀ hfreshAnon heval hty hstep
  | @clearAbs S_l A hA hempty huniq =>
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.clearAbs hA hempty huniq⟩
    · exact endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs ⟨h_loan, v', State.lookup_of_removeAbs hloan⟩ hupd rfl
        (fun x => StateRelMEnv.clearAbs (S_l := S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ) hA hempty huniq)
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absClearValue hA hplain hvals huniq⟩
    · obtain ⟨h_loan_l, hl_l⟩ := State.exists_loanShr_of_updateAbsVals_clearValue hA hvals hloan
      exact endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs ⟨h_loan_l, v', hl_l⟩ hupd rfl
        (fun x => StateRelMEnv.absClearValue (S_l := S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ) hA hplain hvals huniq)
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · obtain ⟨h_loan_l, hl_l⟩ := State.exists_loanShr_of_updateAbsVals_deconstructPair hA hvals hloan
      exact endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs ⟨h_loan_l, v', hl_l⟩ hupd rfl
        (fun x => StateRelMEnv.absDeconstructPair (S_l := S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ) hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum S_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absDeconstructSum hA hw hvals hplain huniq⟩
    · obtain ⟨h_loan_l, hl_l⟩ := State.exists_loanShr_of_updateAbsVals_deconstructSum hA hw hvals hloan
      exact endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs ⟨h_loan_l, v', hl_l⟩ hupd rfl
        (fun x => StateRelMEnv.absDeconstructSum (S_l := S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ) hA hw hvals hplain huniq)
  | @absPerm S_l A vals' hA hperm huniq =>
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.absPerm hA hperm huniq⟩
    · obtain ⟨h_loan_l, hl_l⟩ := State.exists_loanShr_of_updateAbsVals_perm hA hperm hloan
      exact endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs ⟨h_loan_l, v', hl_l⟩ hupd rfl
        (fun x => StateRelMEnv.absPerm (S_l := S_l.stepTo { x with abs := S_l.Ω.abs } S_l.ρ) hA hperm huniq)
  | @freshMutLoan S_l Ω₁ h_m v_m ℓ_m τ_m u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hS_r := (StateRelMEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
    exact endSharedReservedBorrow_comm_freshMutLoan hS_l hS_r
      ⟨hnotInShr, hnotInAbs, hfreshLoan, _, _, hlook, hupd, hfreshAnon, hsize, (eqUpToRegions_stateValTy_iff (Ω := S_l.Ω)).mp hty, rfl⟩
      (fun σ => (href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h_m v_m τ_m _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?)))
      (fun a => (href.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h_m v_m τ_m _ a).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_backVar u a).symm hv?)))
      hstep
  | toAbs hlook hsrc htoAbs hnodup hfresh =>
    exact endSharedReservedBorrow_comm_toAbs hlook hsrc htoAbs hnodup hfresh hstep
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact endSharedReservedBorrow_comm_mergeAbs
      hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hstep
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endSharedReservedBorrow_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact endSharedReservedBorrow_comm_absEndDupSharedBorrow hA hvals hloan huniq hstep
  | @freshSharedLoan S_l Ω_r h_s v_s ℓ_s hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hnotStepShr hcan =>
    change S_l.Ω.lookup h_s = some v_s at hlook_s
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.freshSharedLoan hlook_s hfreshLoan hupd_s hnotLoanShr huniq_s hnotStepShr hcan⟩
    · have hdisj := disjoint_of_lookup_borrow_and_update_loanShr hupd_s hlook hv hnotInBor
      have hne_s : ℓ ≠ ℓ_s := by
        intro heq; subst heq
        have hno_l : ¬ S_l.Ω.containsBorrowShrRes ℓ := fun hc => by
          rcases hc with ⟨i, w, hg, hw⟩ | ⟨A, hA, hAw⟩
          · exact hfreshLoan (Or.inl ⟨i, w, hg, Val.containsLoan_of_containsBorrowShrRes hw⟩)
          · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAw
            obtain ⟨w, hw, hwc⟩ := hAw
            exact hfreshLoan (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes hwc⟩⟩)
        have hvs_bs : v_s.containsBorrowShrRes ℓ = Bool.false :=
          Val.containsBorrowShrRes_false_of_lookup_not hlook_s hno_l
        have hno_r := State.not_containsBorrowShrRes_of_update_any hupd_s hno_l
          (by simp [Val.containsBorrowShrRes, hvs_bs])
        have hbr := Val.containsBorrowShrRes_false_of_lookup_not hlook hno_r
        rcases hv with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hbr; simp [Val.containsBorrowShrRes] at hbr)
      obtain ⟨h_loan_l, v'_l, hloan_l⟩ :=
        State.exists_loanShr_of_freshSharedLoan hlook_s hupd_s hne_s hloan
      have hlook_l : S_l.Ω.lookup h = some v := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
      obtain ⟨Ω'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_s hupd_l
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_s : (S_l.stepTo Ω'_l S_l.ρ).lookup h_s = some v_s := by
        change Ω'_l.lookup h_s = some v_s
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_s]
      have hfreshLoan' : (S_l.stepTo Ω'_l S_l.ρ).FreshLoan ℓ_s :=
        State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := huniq_s.of_update hupd_l
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan_l, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.freshSharedLoan hlook'_s hfreshLoan' hc₂ hnotLoanShr huniq'_s hnotStepShr hcan⟩
  | @reborrowMutBorrow S_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ u hv? hlook_m hfreshLoan hupd_m hfreshAnon heval hsize huniq hty =>
    change S_l.Ω.lookup h_m = some (.borrowMut ℓ₀ v_m) at hlook_m
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨S_l.Ω, Or.inl rfl, StateRelMEnv.reborrowMutBorrow hlook_m hfreshLoan hupd_m hfreshAnon heval hsize huniq hty⟩
    · let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ)
      have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u := by
        simp [State.lookup]
      have hroot_u : h.root ≠ .id (.unnamed u) := by
        intro hr
        obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
        rw [hr, Hole.ofRoot] at h_eq
        have hl := hlook
        rw [h_eq, State.lookup_append hlook_wu] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Val.lookup] at hl
          injection hl with heq
          rcases hv with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at heq; dsimp [w_u] at heq; cases heq)
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, w_u, Option.bind] at hl <;> try contradiction
          have hcon := Hole.insideBorrowedValue_step_borrowMut_append (.id (.unnamed u)) vh'
          rw [h_eq, Hole.append_prepend] at hnotInBor
          rw [hnotInBor] at hcon; cases hcon
      have hlook_1 : Ω₁.lookup h = some v := by
        rwa [State.lookup_set_ne_root Ω₁ w_u hroot_u] at hlook
      rw [State.update_set_ne_root Ω₁ w_u (.bot v.ty) hroot_u] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨Ω'₁, hupd_1, rfl⟩
      have hdisj := disjoint_of_lookup_borrow_and_update_borrowMut hupd_m hlook_1 hv hnotInBor
      have hlook_l : S_l.Ω.lookup h = some v := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_m, hlook_1]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
      obtain ⟨Ω'₁_tmp, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_m hupd_l
      rw [hupd_1] at hc₁; injection hc₁ with heq; subst heq
      have hroot_loan_u : h_loan.root ≠ .id (.unnamed u) := by
        intro hr
        obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
        rw [hr, Hole.ofRoot] at h_eq
        have hl := hloan
        rw [h_eq, State.lookup_append hlook_wu] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Val.lookup, w_u] at hl
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup, w_u] at hl
          rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
          · simp [Val.lookup] at hl
          · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
      have hloan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ v') := by
        rwa [State.lookup_set_ne_root Ω₁ w_u hroot_loan_u] at hloan
      obtain ⟨h_loan_l, v'_l, hloan_l⟩ :=
        State.exists_loanShr_of_update_borrowMut hlook_m hupd_m hloan_1
      have hlook'_m : (S_l.stepTo Ω'_l S_l.ρ).lookup h_m = some (.borrowMut ℓ₀ v_m) := by
        change Ω'_l.lookup h_m = some (.borrowMut ℓ₀ v_m)
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_m]
      have hfreshLoan' : (S_l.stepTo Ω'_l S_l.ρ).FreshLoan ℓ₁ :=
        State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
      have hfreshAnon' : Ω'₁ (.unnamed u) = none := by
        rw [State.update_apply_ne_root hupd_1 hroot_u, hfreshAnon]
      have huniq'_m : h_m.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
      have hfind' := findSharedLoanVal?_of_endSharedReservedBorrow
        hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hlook_l hv hnotInBor hupd_l
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan_l, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.reborrowMutBorrow hlook'_m hfreshLoan' hc₂ hfreshAnon'
          (heval.congr_find_lookup (hlook'_m.trans hlook_m.symm) hfind')
          hsize huniq'_m ((eqUpToRegions_stateValTy_iff (Ω := Ω'_l)).mpr ((eqUpToRegions_stateValTy_iff (Ω := S_l.Ω)).mp hty))⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_s ℓ₀ ℓ₁ v_s v_keep v_fresh splits absId regions hv? hlook_s hpart hfreshLoan hfreshAbs hupd_s hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_s = some (.loanShr ℓ₀ v_s) at hlook_s
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelMEnv.reborrowSharedLoan hlook_s hpart hfreshLoan hfreshAbs hupd_s hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
    · let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
      have hlook_3 : Ω₃.lookup h = some v := by
        rw [← State.lookup_pushAbs_of_not_insideAbs_priv hnotInAbs A, hlook]
      rw [State.update_pushAbs_of_not_insideAbs_priv Ω₃ A (.bot v.ty) hnotInAbs] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨Ω'₃, hupd_3, rfl⟩
      obtain ⟨Ω'₂, v₂, ℓ₂, hupd_2, hrewSplits', hlook_2, hv_2, hℓ₂⟩ :=
        RewriteBorrowShrList.comm_update_bot hrewSplits hlook_3 hv hupd_3
      obtain ⟨Ω'₁, v₁, ℓ', hupd_1, hrew', hlook_1, hv_1, hℓ'⟩ :=
        RewriteBorrowShrRes.comm_update_bot hrew hlook_2 hv_2 hupd_2
      have hdisj := disjoint_of_lookup_borrow_and_update_loanShr hupd_s hlook_1 hv_1 hnotInBor
      have hlook_l : Ω_l.lookup h = some v₁ := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_1]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v₁.ty)
      obtain ⟨Ω'₁_tmp, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_s hupd_l
      rw [hupd_1] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v_s) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_s]
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
      have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
        State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
      have hfreshAbs' : Ω'_l.FreshAbsId absId := by
        intro ⟨B, hB, hid⟩
        rw [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd_l] at hB
        exact hfreshAbs ⟨B, hB, hid⟩
      have hpart' : SharedReborrowVal Ω'_l v_s v_keep v_fresh splits :=
        hpart.mono_freshSym (fun σ hf => State.FreshSym.of_update hf hupd_l rfl)
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
      have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_of_update_any hupd_1 hnoLoanShr rfl
      have hnoMixed' : Ω'_l.NoMixedLoans := State.NoMixedLoans.of_update_bot hS_l.wf_Ω.noMixedLoans hupd_l
      have hnoMut' : Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀) := by
        rcases hnoMut with rfl | _
        · have hv12 : v₁ = v₂ := Option.some.inj (hlook_1.symm.trans hlook_2)
          subst hv12
          rw [hupd_1] at hupd_2; injection hupd_2 with heq; subst heq
          exact Or.inl rfl
        · exact Or.inr (State.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed' hlook'_s hpart' hc₂ hnoLoanShr' hrew')
      have huniqInner' : ∀ Ω_c', Ω'_l.update h_s (.lit .unit) = some Ω_c' →
          ∀ ℓ' ∈ v_s.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
        intro Ω_c' hupd_c' ℓ' hin
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_s (.lit .unit)
        obtain ⟨Ω_mid, hc₁_c, hc₂_c⟩ := State.update_comm_of_disjoint hdisj.symm hupd_c hupd_l
        rw [hupd_c'] at hc₂_c; injection hc₂_c with heq; subst heq
        have hno := huniqInner Ω_c hupd_c ℓ' hin
        exact ⟨State.not_containsLoanShr_of_update_any hc₁_c hno.1 rfl,
               State.not_containsLoanMut_of_update_any hc₁_c hno.2.1 rfl,
               State.not_containsBorrowMut_of_update_any hc₁_c hno.2.2 rfl⟩
      have hex_loan : ∃ h_loan_l v'_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ' v'_l) := by
        rcases hℓ' with rfl | rfl
        · rcases hℓ₂ with rfl | ⟨p, hp, rfl⟩
          · by_cases hne₀ : ℓ' = ℓ₀
            · subst hne₀; exact ⟨h_s, v_s, hlook_s⟩
            · have hne₁ : ℓ' ≠ ℓ₁ := fun he => by
                subst he
                have hc := hfreshLoan.containsLoan_false_of_lookup hlook_l
                rcases hv_1 with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hc; simp only [Val.containsLoan, beq_self_eq_true] at hc; cases hc)
              have hneSplits_l : ∀ p ∈ splits, ℓ' ≠ p.2 := fun p hp he => by
                subst he
                have hc := (hfreshSplits p hp).containsLoan_false_of_lookup hlook_l
                rcases hv_1 with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hc; simp only [Val.containsLoan, beq_self_eq_true] at hc; cases hc)
              rcases State.decompose_lookup hloan with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId', idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
              · have hroot : Ω₃.lookup (.id id) = some v₀ := by rw [State.pushAbs_apply] at hid; exact hid
                have hloan₃ : Ω₃.lookup ((Hole.id id).append vh) = some (.loanShr ℓ' v') := by
                  rw [State.lookup_append hroot vh, hsub]
                obtain ⟨w₂, hloan₂⟩ := RewriteBorrowShrList.exists_loanShr hrewSplits hloan₃
                obtain ⟨w₁, hloan₁⟩ := RewriteBorrowShrRes.exists_loanShr hrew hloan₂
                exact State.exists_loanShr_of_update_loanShr_inner hlook_s hupd_s hne₁
                  (fun hsub_w => SharedReborrowVal.exists_loanShr_of_fresh hpart hsub_w hneSplits_l) hloan₁
              · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
                · have hmem : v₀ ∈ ([.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] : List Val) := List.mem_of_getElem? hget
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hsub
                    cases hEq
                  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
                    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
                      exact False.elim (hne₀ hsub.1.symm)
                    · rw [Val.lookup_prepend] at hsub
                      cases δ₀ <;> simp [Val.lookup] at hsub
                      obtain ⟨vh_l, w_l, hlook_vl⟩ := SharedReborrowVal.exists_loanShr_of_keep hpart hsub hneSplits_l
                      have hstep_s : Ω_l.lookup (h_s.step .loanShr) = some v_s := by
                        simp [State.lookup, hlook_s]
                      exact ⟨(h_s.step .loanShr).append vh_l, w_l,
                        by rw [State.lookup_append hstep_s vh_l, hlook_vl]⟩
                · have hroot : Ω₃.lookup (.abs absId' idx) = some v₀ := by
                    simp [State.lookup, hfind_old, hget]
                  have hloan₃ : Ω₃.lookup ((Hole.abs absId' idx).append vh) = some (.loanShr ℓ' v') := by
                    rw [State.lookup_append hroot vh, hsub]
                  obtain ⟨w₂, hloan₂⟩ := RewriteBorrowShrList.exists_loanShr hrewSplits hloan₃
                  obtain ⟨w₁, hloan₁⟩ := RewriteBorrowShrRes.exists_loanShr hrew hloan₂
                  exact State.exists_loanShr_of_update_loanShr_inner hlook_s hupd_s hne₁
                    (fun hsub_w => SharedReborrowVal.exists_loanShr_of_fresh hpart hsub_w hneSplits_l) hloan₁
          · obtain ⟨vh_l, w_l, hlook_vl⟩ :=
              Val.exists_lookup_loanShr_of_mem_allLoansShr (hpart.split_fst_mem_allLoansShr hp)
            have hstep_s : Ω_l.lookup (h_s.step .loanShr) = some v_s := by
              simp [State.lookup, hlook_s]
            exact ⟨(h_s.step .loanShr).append vh_l, w_l,
              by rw [State.lookup_append hstep_s vh_l, hlook_vl]⟩
        · exact ⟨h_s, v_s, hlook_s⟩
      obtain ⟨h_loan_l, v'_l, hloan_l⟩ := hex_loan
      have hfind' := findSharedLoanVal?_of_endSharedReservedBorrow
        hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hlook_l hv_1 hnotInBor hupd_l
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan_l, ℓ', v₁, v'_l, hlook_l, hv_1, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.reborrowSharedLoan (S_l := S_l.stepTo Ω'_l S_l.ρ)
          hlook'_s hpart' hfreshLoan' hfreshAbs' hc₂ hnoLoanShr' hrew'
          (heval.congr_find_lookup (hlook'_s.trans hlook_s.symm) hfind')
          hnoMut' hnodupInner huniqInner' huniq'_s hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_s ℓ₀ ℓ₁ v_s v_keep v_fresh splits absId regions hv? hlook_s hpart hfreshLoan hfreshAbs hupd_s hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_s = some (.loanShr ℓ₀ v_s) at hlook_s
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelMEnv.reborrowSharedBorrow hlook_s hpart hfreshLoan hfreshAbs hupd_s hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
    · let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
      have hlook_r : Ω_r.lookup h = some v := by
        rw [← State.lookup_pushAbs_of_not_insideAbs_priv hnotInAbs A, hlook]
      rw [State.update_pushAbs_of_not_insideAbs_priv Ω_r A (.bot v.ty) hnotInAbs] at hupd
      rcases Option.map_eq_some_iff.mp hupd with ⟨Ω'_r_inner, hupd_r, rfl⟩
      obtain ⟨Ω'₂, v₂, ℓ₂, hupd_2, hrewSplits', hlook_2, hv_2, hℓ₂⟩ :=
        RewriteBorrowShrList.comm_update_bot hrewSplits hlook_r hv hupd_r
      obtain ⟨Ω'₁, v₁, ℓ', hupd_1, hrew', hlook_1, hv_1, hℓ'⟩ :=
        RewriteBorrowShr.comm_update_bot hrew hlook_2 hv_2 hupd_2
      have hdisj := disjoint_of_lookup_borrow_and_update_loanShr hupd_s hlook_1 hv_1 hnotInBor
      have hlook_l : Ω_l.lookup h = some v₁ := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_1]
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v₁.ty)
      obtain ⟨Ω'₁_tmp, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_s hupd_l
      rw [hupd_1] at hc₁; injection hc₁ with heq; subst heq
      have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v_s) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook_s]
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
      have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
        State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
      have hfreshAbs' : Ω'_l.FreshAbsId absId := by
        intro ⟨A, hA, hid⟩
        rw [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd_l] at hA
        exact hfreshAbs ⟨A, hA, hid⟩
      have hpart' : SharedReborrowVal Ω'_l v_s v_keep v_fresh splits :=
        hpart.mono_freshSym (fun σ hf => State.FreshSym.of_update hf hupd_l rfl)
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
      have huniqInner' : ∀ Ω_c', Ω'_l.update h_s (.lit .unit) = some Ω_c' →
          ∀ ℓ' ∈ v_s.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
        intro Ω_c' hupd_c' ℓ' hin
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_s (.lit .unit)
        obtain ⟨Ω_mid, hc₁_c, hc₂_c⟩ := State.update_comm_of_disjoint hdisj.symm hupd_c hupd_l
        rw [hupd_c'] at hc₂_c; injection hc₂_c with heq; subst heq
        have hno := huniqInner Ω_c hupd_c ℓ' hin
        exact ⟨State.not_containsLoanShr_of_update_any hc₁_c hno.1 rfl,
               State.not_containsLoanMut_of_update_any hc₁_c hno.2.1 rfl,
               State.not_containsBorrowMut_of_update_any hc₁_c hno.2.2 rfl⟩
      have hex_loan : ∃ h_loan_l v'_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ' v'_l) := by
        rcases hℓ' with rfl | rfl
        · rcases hℓ₂ with rfl | ⟨p, hp, rfl⟩
          · by_cases hne₀ : ℓ' = ℓ₀
            · subst hne₀; exact ⟨h_s, v_s, hlook_s⟩
            · have hne₁ : ℓ' ≠ ℓ₁ := fun he => by
                subst he
                have hc := hfreshLoan.containsLoan_false_of_lookup hlook_l
                rcases hv_1 with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hc; simp only [Val.containsLoan, beq_self_eq_true] at hc; cases hc)
              have hneSplits_l : ∀ p ∈ splits, ℓ' ≠ p.2 := fun p hp he => by
                subst he
                have hc := (hfreshSplits p hp).containsLoan_false_of_lookup hlook_l
                rcases hv_1 with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hc; simp only [Val.containsLoan, beq_self_eq_true] at hc; cases hc)
              rcases State.decompose_lookup hloan with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId', idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
              · have hroot : Ω_r.lookup (.id id) = some v₀ := by rw [State.pushAbs_apply] at hid; exact hid
                have hloan_r : Ω_r.lookup ((Hole.id id).append vh) = some (.loanShr ℓ' v') := by
                  rw [State.lookup_append hroot vh, hsub]
                obtain ⟨w₂, hloan₂⟩ := RewriteBorrowShrList.exists_loanShr hrewSplits hloan_r
                obtain ⟨w₁, hloan₁⟩ := RewriteBorrowShr.exists_loanShr hrew hloan₂
                exact State.exists_loanShr_of_update_loanShr_inner hlook_s hupd_s hne₀
                  (fun hsub_w => SharedReborrowVal.exists_loanShr_of_keep hpart hsub_w hneSplits_l) hloan₁
              · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
                · have hmem : v₀ ∈ ([.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] : List Val) := List.mem_of_getElem? hget
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hsub
                    cases hEq
                  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
                    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
                      exact False.elim (hne₁ hsub.1.symm)
                    · rw [Val.lookup_prepend] at hsub
                      cases δ₀ <;> simp [Val.lookup] at hsub
                      obtain ⟨vh_l, w_l, hlook_vl⟩ := SharedReborrowVal.exists_loanShr_of_fresh hpart hsub hneSplits_l
                      have hstep_s : Ω_l.lookup (h_s.step .loanShr) = some v_s := by
                        simp [State.lookup, hlook_s]
                      exact ⟨(h_s.step .loanShr).append vh_l, w_l,
                        by rw [State.lookup_append hstep_s vh_l, hlook_vl]⟩
                · have hroot : Ω_r.lookup (.abs absId' idx) = some v₀ := by
                    simp [State.lookup, hfind_old, hget]
                  have hloan_r : Ω_r.lookup ((Hole.abs absId' idx).append vh) = some (.loanShr ℓ' v') := by
                    rw [State.lookup_append hroot vh, hsub]
                  obtain ⟨w₂, hloan₂⟩ := RewriteBorrowShrList.exists_loanShr hrewSplits hloan_r
                  obtain ⟨w₁, hloan₁⟩ := RewriteBorrowShr.exists_loanShr hrew hloan₂
                  exact State.exists_loanShr_of_update_loanShr_inner hlook_s hupd_s hne₀
                    (fun hsub_w => SharedReborrowVal.exists_loanShr_of_keep hpart hsub_w hneSplits_l) hloan₁
          · obtain ⟨vh_l, w_l, hlook_vl⟩ :=
              Val.exists_lookup_loanShr_of_mem_allLoansShr (hpart.split_fst_mem_allLoansShr hp)
            have hstep_s : Ω_l.lookup (h_s.step .loanShr) = some v_s := by
              simp [State.lookup, hlook_s]
            exact ⟨(h_s.step .loanShr).append vh_l, w_l,
              by rw [State.lookup_append hstep_s vh_l, hlook_vl]⟩
        · exact ⟨h_s, v_s, hlook_s⟩
      obtain ⟨h_loan_l, v'_l, hloan_l⟩ := hex_loan
      have hfind' := findSharedLoanVal?_of_endSharedReservedBorrow
        hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hlook_l hv_1 hnotInBor hupd_l
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan_l, ℓ', v₁, v'_l, hlook_l, hv_1, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.reborrowSharedBorrow (S_l := S_l.stepTo Ω'_l S_l.ρ)
          hlook'_s hpart' hfreshLoan' hfreshAbs' hc₂ hrew'
          (heval.congr_find_lookup (hlook'_s.trans hlook_s.symm) hfind')
          hnodupInner huniqInner' huniq'_s hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    let Ω_l := S_l.Ω
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelMEnv.substLoan hfresh hvalid⟩
    · rw [State.lookup_substLoan, Option.map_eq_some_iff] at hlook hloan
      obtain ⟨u, hlook_l, hu_eq⟩ := hlook
      obtain ⟨u_loan, hloan_l, hu_loan_eq⟩ := hloan
      obtain ⟨τ_v, hv_eq⟩ := hv
      rw [← hu_eq] at hv_eq
      have hu_cases : (∃ ℓ_b τ_b, u = .borrowShr ℓ_b τ_b ∧ (if ℓ_b == ℓ_old then ℓ_new else ℓ_b) = ℓ) ∨
                      (∃ ℓ_b τ_b, u = .borrowRes ℓ_b τ_b ∧ (if ℓ_b == ℓ_old then ℓ_new else ℓ_b) = ℓ) := by
        cases u <;> simp only [Val.substLoan] at hv_eq
        all_goals
          first
          | rcases hv_eq with h1 | h2
            · injection h1 with heq _; exact Or.inl ⟨_, _, rfl, heq⟩
            · cases h2
          | rcases hv_eq with h1 | h2
            · cases h1
            · injection h2 with heq _; exact Or.inr ⟨_, _, rfl, heq⟩
          | rcases hv_eq with h1 | h2 <;> (try cases h1) <;> (try cases h2)
      cases u_loan <;> simp only [Val.substLoan] at hu_loan_eq <;> try contradiction
      rename_i ℓ_loan w_l
      injection hu_loan_eq with hloan_eq hw_eq
      have hne_loan_new : ℓ_loan ≠ ℓ_new := fun he => by
        subst he
        have hc := hfresh.containsLoan_false_of_lookup hloan_l
        simp only [Val.containsLoan, beq_self_eq_true, Bool.true_or] at hc
        contradiction
      have hmain : ∀ (ℓ_b : Loan) (hu_bor : ∃ τ_b, u = .borrowShr ℓ_b τ_b ∨ u = .borrowRes ℓ_b τ_b)
                     (hveq_b : (if ℓ_b == ℓ_old then ℓ_new else ℓ_b) = ℓ),
          ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow Ω_l Ω'_l ∧
            StateRelMEnv 0 (S_l.stepTo Ω'_l S_l.ρ) ((S_l.stepTo (Ω_l.substLoan ℓ_new ℓ_old) S_l.ρ).stepTo Ω'_r S_l.ρ) := by
        intro ℓ_b hu_bor hveq_b
        have hne_b_new : ℓ_b ≠ ℓ_new := fun he => by
          subst he
          have hc := hfresh.containsLoan_false_of_lookup hlook_l
          rcases hu_bor with ⟨_, hveq | hveq⟩ <;> (rw [hveq] at hc; simp only [Val.containsLoan, beq_self_eq_true] at hc; contradiction)
        have h_eq_loans : ℓ_b = ℓ_loan := by
          by_cases hl : ℓ_loan = ℓ_old <;> by_cases hb : ℓ_b = ℓ_old
          · rw [hl, hb]
          · simp only [hl, beq_self_eq_true, ↓reduceIte] at hloan_eq
            have hfb : (ℓ_b == ℓ_old) = Bool.false := beq_false_of_ne hb
            simp only [hfb] at hveq_b
            exact False.elim (hne_b_new (hveq_b.trans hloan_eq.symm))
          · have hfl : (ℓ_loan == ℓ_old) = Bool.false := beq_false_of_ne hl
            simp only [hfl] at hloan_eq
            simp only [hb, beq_self_eq_true, ↓reduceIte] at hveq_b
            exact False.elim (hne_loan_new (hloan_eq.trans hveq_b.symm))
          · have hfl : (ℓ_loan == ℓ_old) = Bool.false := beq_false_of_ne hl
            have hfb : (ℓ_b == ℓ_old) = Bool.false := beq_false_of_ne hb
            simp only [hfl] at hloan_eq
            simp only [hfb] at hveq_b
            exact hveq_b.trans hloan_eq.symm
        subst h_eq_loans
        have huty : u.ty = v.ty := by
          rcases hu_bor with ⟨_, hveq | hveq⟩ <;> (subst hveq; subst hu_eq; rfl)
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot u.ty)
        have hupd_subst := State.update_substLoan S_l.Ω h (.bot u.ty) ℓ_new ℓ_old
        have hupd_r' : (S_l.Ω.substLoan ℓ_new ℓ_old).update h (.bot u.ty) = some Ω'_r := by
          rwa [huty]
        simp only [Val.substLoan, hupd_r', hupd_l, Option.map_some, Option.some.injEq] at hupd_subst
        have hfresh' : (S_l.stepTo Ω'_l S_l.ρ).FreshLoan ℓ_new :=
          State.FreshLoan.of_update hfresh hupd_l (by simp [Val.containsLoan])
        have hloan_old : ℓ_b = ℓ_old → Ω_l.containsLoanShr ℓ_old := by
          intro heq; subst heq
          exact State.containsLoanShr_of_lookup_val hloan_l (by simp [Val.containsLoanShr])
        have hvalid' : (S_l.stepTo Ω'_l S_l.ρ).ValidSubstLoan ℓ_old :=
          State.ValidSubstLoan.of_update_bot_borrow hvalid hlook_l hu_bor hnotInAbs hupd_l hloan_old
        subst hupd_subst
        exact ⟨Ω'_l,
          Or.inr ⟨h, h_loan, ℓ_b, u, w_l, hlook_l, hu_bor, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
          StateRelMEnv.substLoan (S_l := S_l.stepTo Ω'_l S_l.ρ) hfresh' hvalid'⟩
      rcases hu_cases with ⟨ℓ_b, τ_b, rfl, hveq_b⟩ | ⟨ℓ_b, τ_b, rfl, hveq_b⟩
      · exact hmain ℓ_b ⟨τ_b, Or.inl rfl⟩ hveq_b
      · exact hmain ℓ_b ⟨τ_b, Or.inr rfl⟩ hveq_b
  | @botCongr S_l Ω_r h_c τ₁ τ₂ hlook_c hupd_c hty_c huniq_c =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_c = some (.bot τ₁) at hlook_c
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v'_r, hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelMEnv.botCongr hlook_c hupd_c hty_c huniq_c⟩
    · have hlook_c_r : Ω_r.lookup h_c = some (.bot τ₂) := State.lookup_of_update hupd_c
      have hdisj_h : h_c.Disjoint h := by
        rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r Val.isAtomic_bot hlook with ⟨vh, rfl⟩ | hdisj
        · exfalso
          have hatom_v : v.IsAtomic := by
            rcases hv with ⟨_, rfl | rfl⟩
            · exact Val.isAtomic_borrowShr ℓ
            · exact Val.isAtomic_borrowRes ℓ
          rw [State.lookup_append hlook vh] at hlook_c_r
          obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_c_r
          rcases hv with ⟨_, rfl | rfl⟩ <;> cases heq
        · exact hdisj
      have hex_loan_l : ∃ v'_l, Ω_l.lookup h_loan = some (.loanShr ℓ v'_l) := by
        rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r Val.isAtomic_bot hloan with ⟨vh, rfl⟩ | hdisj_loan
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
          · simp only [Hole.append_here] at hlook_c_r
            rw [hlook_c_r] at hloan; cases hloan
          · cases hlook_loan_l : Ω_l.lookup h_loan with
            | none => rw [State.lookup_append_none hlook_loan_l] at hlook_c; contradiction
            | some w_l =>
              obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_loan_l (Hole.ValHole.prepend δ vh_tail) hupd_c
              have hw_r_eq : w_r = .loanShr ℓ v'_r :=
                Option.some.inj ((State.lookup_of_update hupd_h_r).symm.trans hloan)
              subst hw_r_eq
              have h_outer : w_l.outerLoanShr? = some ℓ := by
                rw [← Val.outerLoanShr?_of_update_prepend hw_upd]; rfl
              cases w_l with
              | loanShr ℓ_orig v'_l =>
                simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
                exact ⟨v'_l, rfl⟩
              | _ => cases h_outer
        · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_c] at hloan⟩
      obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
      have hlook_l : Ω_l.lookup h = some v := by
        rwa [State.lookup_of_update_disjoint hdisj_h hupd_c] at hlook
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
      obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_c hupd_l
      rw [hupd] at hcomm₁; injection hcomm₁ with hEq; subst hEq
      have hlook'_c : (S_l.stepTo Ω'_l S_l.ρ).lookup h_c = some (.bot τ₁) := by
        change Ω'_l.lookup h_c = some (.bot τ₁)
        rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l, hlook_c]
      exact ⟨Ω'_l,
        Or.inr ⟨h, h_loan, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
        StateRelMEnv.botCongr hlook'_c hcomm₂ hty_c (huniq_c.of_update hupd_l)⟩
  | @borrowCongr S_l Ω_r h_c ℓ_c τ₁ τ₂ v₁_c v₂_c hv_c hlook_c hupd_c hty_c huniq_c =>
    let Ω_l := S_l.Ω
    change Ω_l.lookup h_c = some v₁_c at hlook_c
    dsimp only [EnvState.stepTo] at hstep
    rcases hstep with rfl | ⟨h, h_loan, ℓ, v, v'_r, hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelMEnv.borrowCongr hv_c hlook_c hupd_c hty_c huniq_c⟩
    · have hlook_c_r : Ω_r.lookup h_c = some v₂_c := State.lookup_of_update hupd_c
      have hatom_c : v₂_c.IsAtomic := by
        rcases hv_c with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Val.isAtomic_borrowShr ℓ_c
        · exact Val.isAtomic_borrowRes ℓ_c
      have hex_loan_l : ∃ v'_l, Ω_l.lookup h_loan = some (.loanShr ℓ v'_l) := by
        rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom_c hloan with ⟨vh, rfl⟩ | hdisj_loan
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
          · simp only [Hole.append_here] at hlook_c_r
            rw [hlook_c_r] at hloan
            rcases hv_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hloan
          · cases hlook_loan_l : Ω_l.lookup h_loan with
            | none => rw [State.lookup_append_none hlook_loan_l] at hlook_c; contradiction
            | some w_l =>
              obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_loan_l (Hole.ValHole.prepend δ vh_tail) hupd_c
              have hw_r_eq : w_r = .loanShr ℓ v'_r :=
                Option.some.inj ((State.lookup_of_update hupd_h_r).symm.trans hloan)
              subst hw_r_eq
              have h_outer : w_l.outerLoanShr? = some ℓ := by
                rw [← Val.outerLoanShr?_of_update_prepend hw_upd]; rfl
              cases w_l with
              | loanShr ℓ_orig v'_l =>
                simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
                exact ⟨v'_l, rfl⟩
              | _ => cases h_outer
        · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_c] at hloan⟩
      obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom_c hlook with ⟨vh, rfl⟩ | hdisj_h
      · have hatom_v : v.IsAtomic := by
          rcases hv with ⟨_, rfl | rfl⟩
          · exact Val.isAtomic_borrowShr ℓ
          · exact Val.isAtomic_borrowRes ℓ
        rw [State.lookup_append hlook vh] at hlook_c_r
        obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_c_r
        simp only [Hole.append_here] at hlook_c hupd_c huniq_c
        have hℓ_eq : ℓ_c = ℓ := by
          rcases hv_c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hv with ⟨_, hveq | hveq⟩ <;> cases hveq <;> rfl
        subst hℓ_eq
        have hv₁_bor : ∃ τ_b, v₁_c = .borrowShr ℓ_c τ_b ∨ v₁_c = .borrowRes ℓ_c τ_b := by
          rcases hv_c with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ⟨τ₁, Or.inl rfl⟩
          · exact ⟨τ₁, Or.inr rfl⟩
        have hty_bot : EqUpToRegions v₁_c.ty v₂_c.ty := by
          rcases hv_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .ref 0 0 hty_c
          · exact .refMut 0 0 hty_c
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_c (.bot v₁_c.ty)
        have hupd_idem : Ω'_l.update h (.bot v₂_c.ty) = some Ω'_r := by
          rw [State.update_idem hupd_l, ← State.update_idem hupd_c, hupd]
        exact ⟨Ω'_l,
          Or.inr ⟨h, h_loan, ℓ_c, v₁_c, v'_l, hlook_c, hv₁_bor, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
          StateRelMEnv.botCongr (S_l := S_l.stepTo Ω'_l S_l.ρ)
            (State.lookup_of_update hupd_l) hupd_idem hty_bot (huniq_c.of_update hupd_l)⟩
      · have hlook_l : Ω_l.lookup h = some v := by
          rwa [State.lookup_of_update_disjoint hdisj_h hupd_c] at hlook
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
        obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_c hupd_l
        rw [hupd] at hcomm₁; injection hcomm₁ with hEq; subst hEq
        have hlook'_c : (S_l.stepTo Ω'_l S_l.ρ).lookup h_c = some v₁_c := by
          change Ω'_l.lookup h_c = some v₁_c
          rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l, hlook_c]
        exact ⟨Ω'_l,
          Or.inr ⟨h, h_loan, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
          StateRelMEnv.borrowCongr hv_c hlook'_c hcomm₂ hty_c (huniq_c.of_update hupd_l)⟩

theorem endSharedReservedBorrow_step_m {m : Nat} {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hstep : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r) :
    ∃ m' Ω'_l, m' ≤ m ∧ IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelMEnv m' (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endSharedReservedBorrow_step_m_eq hS_l hrel hstep
  exact ⟨m, Ω'_l, Nat.le_refl m, hs_l, hrel'⟩

theorem endSharedReservedBorrow_step {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hstep : IsZeroOrOneEndSharedReservedBorrow S_r.Ω Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow S_l.Ω Ω'_l ∧
      StateRelEnv (S_l.stepTo Ω'_l S_l.ρ) (S_r.stepTo Ω'_r S_r.ρ) := by
  obtain ⟨m, hrel_m⟩ := hrel.to_stateRelMEnv
  obtain ⟨Ω'_l, hs_l, hrel'_m⟩ := endSharedReservedBorrow_step_m_eq hS_l hrel_m hstep
  exact ⟨Ω'_l, hs_l, hrel'_m.to_stateRelEnv⟩

theorem ReorgEnv.endSharedReservedBorrow_r2l_m :
    ∀ {m : Nat} {S_l S_r : EnvState} {Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val},
      S_l.WF →
      StateRelMEnv m S_l S_r →
      S_r.lookup h = some v →
      (∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b) →
      h.insideBorrowedValue = Bool.false →
      h.insideAbs = Bool.false →
      S_r.lookup h_loan = some (.loanShr ℓ v') →
      S_r.Ω.update h (.bot v.ty) = some Ω'_r →
      ∃ m' S'_l, m' ≤ m ∧ ReorgEnv .llbcPlus S_l S'_l ∧
        StateRelMEnv m' S'_l (S_r.stepTo Ω'_r S_r.ρ) := by
  intro m S_l S_r Ω'_r h h_loan ℓ v v' hwf hrel hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endSharedReservedBorrow_step_m_eq hwf hrel
    (Or.inr ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩)
  exact ⟨m, S_l.stepTo Ω'_l S_l.ρ, Nat.le_refl m, hs_l.toReorgEnv, hrel'⟩

/-- Preservation of `StateRelEnv` across `ReorgEnv.endSharedReservedBorrow`. -/
theorem ReorgEnv.endSharedReservedBorrow_r2l :
    ∀ {S_l S_r : EnvState} {Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val},
      S_l.WF →
      StateRelEnv S_l S_r →
      S_r.lookup h = some v →
      (∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b) →
      h.insideBorrowedValue = Bool.false →
      h.insideAbs = Bool.false →
      S_r.lookup h_loan = some (.loanShr ℓ v') →
      S_r.Ω.update h (.bot v.ty) = some Ω'_r →
      ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r S_r.ρ) := by
  intro S_l S_r Ω'_r h h_loan ℓ v v' hwf hrel hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endSharedReservedBorrow_step hwf hrel
    (Or.inr ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩)
  exact ⟨S_l.stepTo Ω'_l S_l.ρ, hs_l.toReorgEnv, hrel'⟩

end LeanDev.LLBCSharp
