import LeanDev.LLBCSharp.LLBCPlus.Copy
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrow
import LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.Reborrow
import LeanDev.LLBCSharp.Reorg.Preservation

namespace LeanDev.LLBCSharp

/-! ### Framing and Unframing a Fresh Variable Across `EvalOp` (Option 1 for `E-Pair`) -/

/-- Whether program variable `y` occurs anywhere in `op`. -/
private def Operand.containsVar (y : Var) : Operand → Bool
  | .move p | .copy p => p.rootVar == y
  | .lit _ => Bool.false
  | .left op _ | .right op _ => op.containsVar y
  | .pair op₀ op₁ => op₀.containsVar y || op₁.containsVar y

/-- Maximum character length among all program variable names occurring in `op`. -/
private def Operand.maxVarLen : Operand → Nat
  | .move p | .copy p => p.rootVar.toList.length
  | .lit _ => 0
  | .left op _ | .right op _ => op.maxVarLen
  | .pair op₀ op₁ => max op₀.maxVarLen op₁.maxVarLen

private theorem Operand.containsVar_false_of_maxVarLen_lt {op : Operand} {y : Var}
    (hlt : op.maxVarLen < y.toList.length) :
    op.containsVar y = Bool.false := by
  induction op with
  | move p | copy p =>
    simp only [Operand.maxVarLen] at hlt
    simp only [Operand.containsVar, beq_eq_false_iff_ne]
    intro heq
    subst heq
    exact Nat.lt_irrefl _ hlt
  | lit _ => rfl
  | left op _ ih | right op _ ih =>
    exact ih hlt
  | pair op₀ op₁ ih₀ ih₁ =>
    simp only [Operand.maxVarLen] at hlt
    simp only [Operand.containsVar, Bool.or_eq_false_iff]
    exact ⟨ih₀ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt),
           ih₁ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt)⟩

private theorem EvalOp.id_none_iff {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) (id : Ident) :
    Ω₁ id = none ↔ Ω₀ id = none := by
  induction heval with
  | move _ hlook _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd id
  | copy _ _ | const _ =>
    exact Iff.rfl
  | sumLeft _ ih | sumRight _ ih =>
    exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ih₁.trans ih₀

private theorem EvalOp.env_containsSym_subset {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) {id : Ident} {u₁ : Val} {σ : SymId}
    (hlook₁ : Ω₁ id = some u₁) (hcon₁ : u₁.containsSym σ = Bool.true) :
    ∃ id₀ u₀, Ω₀ id₀ = some u₀ ∧ u₀.containsSym σ = Bool.true := by
  induction heval generalizing id u₁ with
  | move hres _ _ hupd _ =>
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    rcases State.env_containsSym_of_update_not_insideAbs hnotAbs hupd hlook₁ hcon₁ with hΩ₀ | hbot
    · exact hΩ₀
    · simp [Val.containsSym] at hbot
  | copy _ _ | const _ =>
    exact ⟨id, u₁, hlook₁, hcon₁⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ih hlook₁ hcon₁
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨id_m, u_m, hm, hcm⟩ := ih₁ hlook₁ hcon₁
    exact ih₀ hm hcm

private theorem State.env_containsSym_conservation
    {Ω Ω' : State} {h : Hole} {v w u : Val} {id : Ident} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hid : Ω id = some u)
    (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ ∃ id' u', Ω' id' = some u' ∧ u'.containsSym σ = Bool.true := by
  induction h generalizing v w Ω' with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    by_cases heq : id = i
    · subst heq
      rw [hid] at hlook
      injection hlook with hv; subst hv
      exact Or.inl hcon
    · exact Or.inr ⟨id, u, by rw [State.set_ne Ω w heq, hid], hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    obtain ⟨id₀, hroot₀⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hv; subst hv
      simp only [hpair] at hupd
      rcases ih hnotAbs hpair hupd with hpair_con | hΩ'
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hv₁
        · exact Or.inl hv₀
        · have hlook' := State.lookup_of_update hupd
          obtain ⟨u₀', hu₀', hcon₀'⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hlook'
            (by simp [Val.containsSym, hv₁])
          exact Or.inr ⟨id₀, u₀', hu₀', hcon₀'⟩
      · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hv; subst hv
      simp only [hpair] at hupd
      rcases ih hnotAbs hpair hupd with hpair_con | hΩ'
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hv₁
        · have hlook' := State.lookup_of_update hupd
          obtain ⟨u₀', hu₀', hcon₀'⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hlook'
            (by simp [Val.containsSym, hv₀])
          exact Or.inr ⟨id₀, u₀', hu₀', hcon₀'⟩
        · exact Or.inl hv₁
      · exact Or.inr hΩ'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      injection hlook with hv; subst hv
      simp only [hleft] at hupd
      have hres := ih hnotAbs hleft hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      injection hlook with hv; subst hv
      simp only [hright] at hupd
      have hres := ih hnotAbs hright hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      injection hlook with hv; subst hv
      simp only [hbor] at hupd
      have hres := ih hnotAbs hbor hupd
      simpa [Val.containsSym] using hres
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      injection hlook with hv; subst hv
      simp only [hloan] at hupd
      have hres := ih hnotAbs hloan hupd
      simpa [Val.containsSym] using hres

private theorem EvalOp.env_containsSym_conservation
    {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) {id : Ident} {u : Val} {σ : SymId}
    (hid : Ω₀ id = some u) (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ ∃ id' u', Ω₁ id' = some u' ∧ u'.containsSym σ = Bool.true := by
  induction heval generalizing id u with
  | move hres hlook _ hupd _ =>
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    exact State.env_containsSym_conservation hnotAbs hlook hupd hid hcon
  | copy _ _ | const _ =>
    exact Or.inr ⟨id, u, hid, hcon⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact (ih hid hcon).imp (fun h => by simpa [Val.containsSym] using h) (fun h => h)
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hid hcon with hv₀ | ⟨id_m, u_m, hm, hcm⟩
    · exact Or.inl (by simp [Val.containsSym, hv₀])
    · rcases ih₁ hm hcm with hv₁ | hΩ₁
      · exact Or.inl (by simp [Val.containsSym, hv₁])
      · exact Or.inr hΩ₁

private theorem ResolvePlace.set_of_eq_none {Ω : State} {id : Ident}
    (hnone : Ω id = none) (w : Val) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.set id w) k p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.set id w) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.set id w) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    have hne : Ident.var x ≠ id := by
      intro heq
      simp only [State.inDom, heq, hnone] at hdom
      cases hdom
    exact .base (by simp only [State.inDom, State.set_ne Ω w hne]; exact hdom)
  · intro k p h₀ v₀ v₁ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projPairFst ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ v₀ v₁ _ hlook hfst ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projPairSnd ih (by rw [State.lookup_set_ne_root Ω w hne, hlook]) hfst
  · intro k p h₀ v₀ τ₁ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projSumLeft ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ v₀ τ₀ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .projSumRight ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro k p h₀ ℓ v₀ hk _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .derefMutBorrow hk ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])
  · intro p h₀ h_loan ℓ v₀ _ hlook hloan ih
    have hne₀ := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hne_loan := State.root_ne_id_of_lookup_of_eq_none hloan hnone
    exact .derefSharedBorrow ih
      (by rw [State.lookup_set_ne_root Ω w hne₀, hlook])
      (by rw [State.lookup_set_ne_root Ω w hne_loan, hloan])
  · intro k p h₀ _ ih
    exact .sub ih
  · intro p h₀ ℓ v₀ _ hlook ih
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .sharedLoan ih (by rw [State.lookup_set_ne_root Ω w hne, hlook])

private theorem ReadPlace.set_of_eq_none {Ω : State} {id : Ident}
    (hnone : Ω id = none) (w : Val) {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.set id w) k p v := by
  cases hread with
  | mk hres hlook hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    exact .mk (hres.set_of_eq_none hnone w) (by rw [State.lookup_set_ne_root Ω w hne, hlook]) hsize

private theorem CopyVal.set_of_not_containsSym {m : SymMode} {Ω : State} {id : Ident} {w v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (havoid : ∀ σ, v'.containsSym σ = Bool.true →
      (∀ id₀ u, Ω id₀ = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false) :
    CopyVal m (Ω.set id w) v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan (ih havoid)
  | sumLeft _ ih =>
    exact .sumLeft (ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno))
  | sumRight _ ih =>
    exact .sumRight (ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun σ hv₀ hno => havoid σ (by simp [Val.containsSym, hv₀]) hno))
      (ih₁ (fun σ hv₁ hno => havoid σ (by simp [Val.containsSym, hv₁]) hno))
      hdisj
  | @sym σ σ' τ hm hfresh =>
    have hno_env : ∀ id₀ u, Ω id₀ = some u → u.containsSym σ' = Bool.false := by
      intro id₀ u hid₀
      cases hc : u.containsSym σ'
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨id₀, u, hid₀, hc⟩))
    have hw : w.containsSym σ' = Bool.false :=
      havoid σ' (by simp [Val.containsSym]) hno_env
    have hfresh_set : (Ω.set id w).FreshSym σ' := by
      rintro (⟨id', u', hlook, hcon⟩ | ⟨A, hA, hcon⟩)
      · simp only [State.set_apply] at hlook
        split at hlook
        · cases hlook
          rw [hw] at hcon
          contradiction
        · exact hfresh (Or.inl ⟨id', u', hlook, hcon⟩)
      · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
    exact .sym hm hfresh_set

private theorem EvalOp.set_of_eq_none {m : SymMode} {Ω₀ : State} {op : Operand} {v w : Val} {Ω₁ : State} {y₀ : Var}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hy₀ : Ω₀ (.var y₀) = none)
    (havoid : ∀ σ, v.containsSym σ = Bool.true →
      (∀ id u, Ω₀ id = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false) :
    EvalOp m (Ω₀.set (.var y₀) w) op v (Ω₁.set (.var y₀) w) := by
  induction heval with
  | @move Ω_a Ω_b p h v_m hres hlook hvalid hupd hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hy₀
    have hlook' : (Ω_a.set (.var y₀) w).lookup h = some v_m := by
      rw [State.lookup_set_ne_root Ω_a w hne, hlook]
    have hupd' : (Ω_a.set (.var y₀) w).update h (.bot p.ty) = some (Ω_b.set (.var y₀) w) := by
      rw [State.update_set_ne_root Ω_a w (.bot p.ty) hne, hupd]; rfl
    exact .move (hres.set_of_eq_none hy₀ w) hlook' hvalid hupd' hsize
  | copy hread hcopy =>
    exact .copy (hread.set_of_eq_none hy₀ w) (hcopy.set_of_not_containsSym havoid)
  | const l =>
    exact .const l
  | sumLeft _ ih =>
    exact .sumLeft (ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno))
  | sumRight _ ih =>
    exact .sumRight (ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno))
  | @pair Ω_a Ω_mid Ω_b op_a op_b v_a v_b heval_a _ hdisj_ab iha ihb =>
    have hy₀_mid : Ω_mid (.var y₀) = none :=
      (heval_a.id_none_iff (.var y₀)).mpr hy₀
    have havoid_a : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, Ω_a id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false :=
      fun σ hv_a hno => havoid σ (by simp [Val.containsSym, hv_a]) hno
    have havoid_b : ∀ σ, v_b.containsSym σ = Bool.true →
        (∀ id u, Ω_mid id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false := by
      intro σ hv_b hno_mid
      apply havoid σ (by simp [Val.containsSym, hv_b])
      intro id u hid
      cases hcu : u.containsSym σ
      · rfl
      · rcases heval_a.env_containsSym_conservation hid hcu with hv_a | ⟨id', u', hmid', hcu'⟩
        · have hbad := hdisj_ab σ hv_a hno_mid
          rw [hv_b] at hbad
          cases hbad
        · have hbad := hno_mid id' u' hmid'
          rw [hcu'] at hbad
          cases hbad
    have hdisj_set : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, (Ω_mid.set (.var y₀) w) id = some u → u.containsSym σ = Bool.false) →
        v_b.containsSym σ = Bool.false := by
      intro σ hv_a hno_set
      apply hdisj_ab σ hv_a
      intro id u hmid_id
      have hne_id : id ≠ .var y₀ := by
        intro heq; subst heq; rw [hy₀_mid] at hmid_id; cases hmid_id
      exact hno_set id u (by rw [State.set_ne Ω_mid w hne_id, hmid_id])
    exact .pair (iha hy₀ havoid_a) (ihb hy₀_mid havoid_b) hdisj_set

private theorem ResolvePlace.of_set_fresh_var {Ω : State} {y₀ : Var} {v₀ : Val}
    (_hy₀ : Ω (.var y₀) = none) (hv₀ : v₀.canTakeMutBor = Bool.true)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace (Ω.set (.var y₀) v₀) k p h)
    (hne_p : p.rootVar ≠ y₀) :
    ResolvePlace Ω k p h ∧ h.root ≠ .id (.var y₀) := by
  refine @ResolvePlace.rec (Ω.set (.var y₀) v₀)
    (fun k p h _ => p.rootVar ≠ y₀ → ResolvePlace Ω k p h ∧ h.root ≠ .id (.var y₀))
    (fun k p h _ => p.rootVar ≠ y₀ → ResolvePlaceIn Ω k p h ∧ h.root ≠ .id (.var y₀))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hne_p
  · intro k x τ hdom hne
    have hne_id : Ident.var x ≠ .var y₀ := fun h => hne (Ident.var.inj h)
    have hdom' : Ω.inDom x := by
      simp only [State.inDom, State.set_ne Ω v₀ hne_id] at hdom
      exact hdom
    exact ⟨.base hdom', fun h => hne (Ident.var.inj (HoleRoot.id.inj h))⟩
  · intro k p h₀ w₀ w₁ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projPairFst hp' hlook, hroot_ne⟩
  · intro k p h₀ w₀ w₁ _ hlook hfst ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projPairSnd hp' hlook hfst, hroot_ne⟩
  · intro k p h₀ w₀ τ₁ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projSumLeft hp' hlook, hroot_ne⟩
  · intro k p h₀ w₀ τ₀ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.projSumRight hp' hlook, hroot_ne⟩
  · intro k p h₀ ℓ w₀ hk _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.derefMutBorrow hk hp' hlook, hroot_ne⟩
  · intro p h₀ h_loan ℓ w₀ _ hlook hloan ih hne
    obtain ⟨hp', hroot_ne₀⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne₀] at hlook
    have hroot_loan_ne : h_loan.root ≠ .id (.var y₀) :=
      State.root_ne_id_of_lookup_loanShr_of_canTakeMutBor (State.set_self Ω (.var y₀) v₀) hv₀ hloan
    rw [State.lookup_set_ne_root Ω v₀ hroot_loan_ne] at hloan
    exact ⟨.derefSharedBorrow hp' hlook hloan, hroot_loan_ne⟩
  · intro k p h₀ _ ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    exact ⟨.sub hp', hroot_ne⟩
  · intro p h₀ ℓ w₀ _ hlook ih hne
    obtain ⟨hp', hroot_ne⟩ := ih hne
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact ⟨.sharedLoan hp' hlook, hroot_ne⟩

private theorem ReadPlace.of_set_fresh_var {Ω : State} {y₀ : Var} {v₀ : Val}
    (hy₀ : Ω (.var y₀) = none) (hv₀ : v₀.canTakeMutBor = Bool.true)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (Ω.set (.var y₀) v₀) k p v)
    (hne_p : p.rootVar ≠ y₀) :
    ReadPlace Ω k p v := by
  cases hread with
  | mk hres hlook hsize =>
    obtain ⟨hres', hroot_ne⟩ := hres.of_set_fresh_var hy₀ hv₀ hne_p
    rw [State.lookup_set_ne_root Ω v₀ hroot_ne] at hlook
    exact .mk hres' hlook hsize

private theorem CopyVal.of_set_fresh_var {m : SymMode} {Ω : State} {y₀ : Var} {v₀ v v' : Val}
    (hy₀ : Ω (.var y₀) = none)
    (hcopy : CopyVal m (Ω.set (.var y₀) v₀) v v') :
    CopyVal m Ω v v' ∧ (∀ σ, v'.containsSym σ = Bool.true → v₀.containsSym σ = Bool.false) := by
  induction hcopy with
  | scalar l =>
    exact ⟨.scalar l, fun σ h => by simp [Val.containsSym] at h⟩
  | sharedBorrow ℓ =>
    exact ⟨.sharedBorrow ℓ, fun σ h => by simp [Val.containsSym] at h⟩
  | sharedLoan _ ih =>
    exact ⟨.sharedLoan ih.1, ih.2⟩
  | sumLeft _ ih =>
    exact ⟨.sumLeft ih.1, fun σ h => ih.2 σ (by simpa [Val.containsSym] using h)⟩
  | sumRight _ ih =>
    exact ⟨.sumRight ih.1, fun σ h => ih.2 σ (by simpa [Val.containsSym] using h)⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    refine ⟨.pair ih₀.1 ih₁.1 hdisj, ?_⟩
    intro σ h
    simp only [Val.containsSym, Bool.or_eq_true] at h
    exact h.elim (ih₀.2 σ) (ih₁.2 σ)
  | @sym σ σ' τ hm hfresh_set =>
    have hfresh : Ω.FreshSym σ' := by
      rintro (⟨id, u, hid, hcon⟩ | ⟨A, hA, hcon⟩)
      · have hne : id ≠ .var y₀ := by
          intro heq; subst heq; rw [hy₀] at hid; cases hid
        exact hfresh_set (Or.inl ⟨id, u, by rw [State.set_ne Ω v₀ hne, hid], hcon⟩)
      · exact hfresh_set (Or.inr ⟨A, hA, hcon⟩)
    refine ⟨.sym hm hfresh, ?_⟩
    intro σ₀ hcon
    simp only [Val.containsSym, beq_iff_eq] at hcon
    subst hcon
    cases hc : v₀.containsSym σ₀
    · rfl
    · exact False.elim (hfresh_set (Or.inl ⟨.var y₀, v₀, State.set_self Ω (.var y₀) v₀, hc⟩))

private theorem EvalOp.of_set_fresh_var {m : SymMode} {Ω₀ Ω₁' : State} {y₀ : Var} {v₀ v : Val} {op : Operand}
    (heval : EvalOp m (Ω₀.set (.var y₀) v₀) op v Ω₁')
    (hy₀ : Ω₀ (.var y₀) = none)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hop : op.containsVar y₀ = Bool.false) :
    ∃ Ω₁,
      Ω₁' = Ω₁.set (.var y₀) v₀ ∧
      Ω₁ (.var y₀) = none ∧
      EvalOp m Ω₀ op v Ω₁ ∧
      (∀ σ, v₀.containsSym σ = Bool.true →
        (∀ id w, Ω₀ id = some w → w.containsSym σ = Bool.false) →
        v.containsSym σ = Bool.false) := by
  induction op generalizing Ω₀ Ω₁' v with
  | move p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | @move _ _ _ h _ hres hlook hvalid hupd hsize =>
      obtain ⟨hres₀, hroot_ne⟩ := hres.of_set_fresh_var hy₀ hv₀ hop
      rw [State.lookup_set_ne_root Ω₀ v₀ hroot_ne] at hlook
      rw [State.update_set_ne_root Ω₀ v₀ (.bot p.ty) hroot_ne] at hupd
      cases hupd₀ : Ω₀.update h (.bot p.ty) with
      | none => simp [hupd₀] at hupd
      | some Ω₁ =>
        simp only [hupd₀, Option.map_some, Option.some.injEq] at hupd
        subst hupd
        have hy₀_1 : Ω₁ (.var y₀) = none :=
          (State.update_eq_none_iff hlook hupd₀ (.var y₀)).mpr hy₀
        have hroot_p := (hres₀.root_and_flags_of_ne_imm (by decide)).1
        refine ⟨Ω₁, rfl, hy₀_1, .move hres₀ hlook hvalid hupd₀ hsize, ?_⟩
        intro σ _ hno_Ω₀
        cases hcv : v.containsSym σ
        · rfl
        · obtain ⟨u, hu, hcu⟩ := State.env_containsSym_of_lookup_root_id hroot_p hlook hcv
          have hbad := hno_Ω₀ (.var p.rootVar) u hu
          rw [hcu] at hbad
          cases hbad
  | copy p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | copy hread hcopy =>
      have hread₀ := hread.of_set_fresh_var hy₀ hv₀ hop
      obtain ⟨hcopy₀, hdisj_copy⟩ := hcopy.of_set_fresh_var hy₀
      refine ⟨Ω₀, rfl, hy₀, .copy hread₀ hcopy₀, ?_⟩
      intro σ hv₀_sym _
      cases hcv : v.containsSym σ
      · rfl
      · have hbad := hdisj_copy σ hcv
        rw [hv₀_sym] at hbad
        cases hbad
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨Ω₀, rfl, hy₀, .const l, fun _ _ _ => rfl⟩
  | left op₀ τ₁ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨Ω₁, rfl, hy₀_1, heval₀_un, havoid₀⟩ := ih heval₀ hy₀ hop
      exact ⟨Ω₁, rfl, hy₀_1, .sumLeft heval₀_un,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | right op₀ τ₀ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨Ω₁, rfl, hy₀_1, heval₀_un, havoid₀⟩ := ih heval₀ hy₀ hop
      exact ⟨Ω₁, rfl, hy₀_1, .sumRight heval₀_un,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | pair op_a op_b iha ihb =>
    simp only [Operand.containsVar, Bool.or_eq_false_iff] at hop
    cases heval with
    | @pair _ Ω_mid' _ _ _ v_a v_b heval_a heval_b hdisj_ab =>
      obtain ⟨Ω_mid, rfl, hy₀_mid, heval_a₀, havoid_a⟩ := iha heval_a hy₀ hop.1
      obtain ⟨Ω₁, rfl, hy₀_1, heval_b₀, havoid_b⟩ := ihb heval_b hy₀_mid hop.2
      have hdisj_ab₀ : ∀ σ, v_a.containsSym σ = Bool.true →
          (∀ id w, Ω_mid id = some w → w.containsSym σ = Bool.false) →
          v_b.containsSym σ = Bool.false := by
        intro σ hv_a hno_mid
        cases hv₀_sym : v₀.containsSym σ
        · apply hdisj_ab σ hv_a
          intro id w hlook
          simp only [State.set_apply] at hlook
          split at hlook
          · cases hlook; exact hv₀_sym
          · exact hno_mid id w hlook
        · exact havoid_b σ hv₀_sym hno_mid
      refine ⟨Ω₁, rfl, hy₀_1, .pair heval_a₀ heval_b₀ hdisj_ab₀, ?_⟩
      intro σ hv₀_sym hno_Ω₀
      have hva_false : v_a.containsSym σ = Bool.false := havoid_a σ hv₀_sym hno_Ω₀
      have hno_mid : ∀ id w, Ω_mid id = some w → w.containsSym σ = Bool.false := by
        intro id w hmid_w
        cases hcw : w.containsSym σ
        · rfl
        · obtain ⟨id₀, u₀, hu₀, hcu₀⟩ := heval_a₀.env_containsSym_subset hmid_w hcw
          have hbad := hno_Ω₀ id₀ u₀ hu₀
          rw [hcu₀] at hbad
          cases hbad
      have hvb_false : v_b.containsSym σ = Bool.false := havoid_b σ hv₀_sym hno_mid
      simp [Val.containsSym, hva_false, hvb_false]

/-! ### `RvalEdgeCaseHyp`, `EvalOp.preserves_rel`, and `PassArgs.preserves_rel` (Lemma C.1a) -/

/-- Hypothesis bundle capturing the remaining rvalue/copy preservation subcases across `StateRel`
    (discharged once the side-condition refinements in `Refinement.lean` / `Semantics.lean` are applied). -/
structure RvalEdgeCaseHyp : Prop where
  matchBranch_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      MatchBranch v_r s₀ s₁ s →
      ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s

  copy_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      CopyVal .llbcPlus Ω_r v_r v'_r →
      ∃ v_l v'_l,
        ReadPlace Ω_l .imm p v_l ∧
        CopyVal .llbcPlus Ω_l v_l v'_l ∧
        ValStateRel v'_l Ω_l v'_r Ω_r

  mutBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val} {ℓ_r : Loan} {τ : Ty},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_l .mut p h →
      ResolvePlace Ω_r .mut p h →
      Ω_l.lookup h = some v_l →
      Ω_r.lookup h = some v_r →
      v_l.canTakeMutBor = Bool.true →
      v_r.canTakeMutBor = Bool.true →
      Ω_r.FreshLoan ℓ_r →
      Ω_r.update h (.loanMut ℓ_r τ) = some Ω'_r →
      v_l.sizeof = τ.sizeof →
      v_r.sizeof = τ.sizeof →
      ∃ ℓ_l Ω'_l,
        Ω_l.FreshLoan ℓ_l ∧
        Ω_l.update h (.loanMut ℓ_l τ) = some Ω'_l ∧
        ValStateRel (.borrowMut ℓ_l v_l) Ω'_l (.borrowMut ℓ_r v_r) Ω'_r

  sharedBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h_r : Hole} {v_r v'_r : Val} {ℓ_r : Loan},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_r .imm p h_r →
      Ω_r.lookup h_r = some v_r →
      v_r.canTakeImmBor = Bool.true →
      SharedLoanStep Ω_r v_r v'_r ℓ_r →
      Ω_r.update h_r v'_r = some Ω'_r →
      ∃ h_l v_l v'_l ℓ_l Ω'_l,
        ResolvePlace Ω_l .imm p h_l ∧
        Ω_l.lookup h_l = some v_l ∧
        v_l.canTakeImmBor = Bool.true ∧
        SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
        Ω_l.update h_l v'_l = some Ω'_l ∧
        ValStateRel (.borrowShr ℓ_l) Ω'_l (.borrowShr ℓ_r) Ω'_r

  reservedBorrow_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ResolvePlace Ω_l .mut p h →
      ResolvePlace Ω_r .mut p h →
      Ω_l.lookup h = some v_l →
      Ω_r.lookup h = some v_r →
      v_l.canTakeImmBor = Bool.true →
      v_r.canTakeImmBor = Bool.true →
      SharedLoanStep Ω_r v_r v'_r ℓ_r →
      Ω_r.update h v'_r = some Ω'_r →
      ∃ v'_l ℓ_l Ω'_l,
        SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
        Ω_l.update h v'_l = some Ω'_l ∧
        ValStateRel (.borrowRes ℓ_l) Ω'_l (.borrowRes ℓ_r) Ω'_r

/-- `ReadPlace` with `MatchBranch` preserves `StateRel` (used in `StepEvalStmt.matchSum`). -/
theorem ReadPlace.matchBranch_preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s :=
  hhyp.matchBranch_preserves hΩ_l hrel hread_r hbranch_r

/-- `ReadPlace` + `CopyVal` preserves `StateRel` and produces `ValStateRel`-related copies. -/
theorem ReadPlace.copy_preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r) :
    ∃ v_l v'_l,
      ReadPlace Ω_l .imm p v_l ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValStateRel v'_l Ω_l v'_r Ω_r :=
  hhyp.copy_preserves hΩ_l hrel hread_r hcopy_r

/-- **Lemma C.1a (`EvalOp.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalOp .llbcPlus Ω_r op v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalOp .llbcPlus Ω_l op v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalOp.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .llbcPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalOp .llbcPlus Ω_l op v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  induction op generalizing Ω_l Ω_r Ω'_r v_r with
  | move p =>
    cases heval with
    | move hres_r hlook_r hvalid_r hupd_r hsize_r =>
      exact EvalOp.move_preserves_rel hrel hres_r hlook_r hvalid_r hupd_r hsize_r
  | copy p =>
    cases heval with
    | copy hread_r hcopy_r =>
      obtain ⟨v_l, v'_l, hread_l, hcopy_l, hval_rel⟩ :=
        ReadPlace.copy_preserves_rel hhyp hΩ_l hrel hread_r hcopy_r
      exact ⟨v'_l, Ω_l, .copy hread_l hcopy_l, hval_rel⟩
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨.lit l, Ω_l, .const l, ValStateRel.of_isAnonClearable hrel rfl⟩
  | left op₀ τ₁ ih =>
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hΩ_l hrel heval₀
      exact ⟨.left v_l τ₁, Ω'_l, .sumLeft heval_l, hval_rel.sumLeft τ₁⟩
  | right op₀ τ₀ ih =>
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hΩ_l hrel heval₀
      exact ⟨.right v_l τ₀, Ω'_l, .sumRight heval_l, hval_rel.sumRight τ₀⟩
  | pair op₀ op₁ ih₀ ih₁ =>
    cases heval with
    | @pair _ Ω₁_r Ω₂_r _ _ v₀_r v₁_r heval₀_r heval₁_r hdisj_r =>
      obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := ih₀ hΩ_l hrel heval₀_r
      let k₀ := max Ω₁_l.freshVarShift (max Ω₁_r.freshVarShift (op₁.maxVarLen + 1))
      let y₀ := shiftVar k₀ "_tmp"
      have hy₀_l : Ω₁_l (.var y₀) = none :=
        State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_tmp"
      have hy₀_r : Ω₁_r (.var y₀) = none :=
        State.fresh_of_freshVarShift_le
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) "_tmp"
      have hop₁_y₀ : op₁.containsVar y₀ = Bool.false := by
        apply Operand.containsVar_false_of_maxVarLen_lt
        dsimp [y₀]
        rw [shiftVar_length]
        have hk₀ : op₁.maxVarLen + 1 ≤ k₀ :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        omega
      have havoid_r : ∀ σ, v₁_r.containsSym σ = Bool.true →
          (∀ id u, Ω₁_r id = some u → u.containsSym σ = Bool.false) →
          v₀_r.containsSym σ = Bool.false := by
        intro σ hv₁ hno₁
        cases hv₀ : v₀_r.containsSym σ
        · rfl
        · have hbad := hdisj_r σ hv₀ hno₁
          rw [hv₁] at hbad
          cases hbad
      have heval₁_r_set := heval₁_r.set_of_eq_none hy₀_r havoid_r
      obtain ⟨v₁_l, Ω₂_l', heval₁_l_set, hval₁⟩ :=
        ih₁ ((heval₀_l.preserves_wf hΩ_l).2 (.var y₀) hy₀_l) (hval₀ y₀ hy₀_l hy₀_r) heval₁_r_set
      obtain ⟨Ω₂_l, rfl, hy₀_2_l, heval₁_l, hdisj_l⟩ :=
        EvalOp.of_set_fresh_var heval₁_l_set hy₀_l heval₀_l.canTakeMutBor_true hop₁_y₀
      have hy₀_2_r : Ω'_r (.var y₀) = none :=
        (heval₁_r.id_none_iff (.var y₀)).mpr hy₀_r
      obtain ⟨x₀, hne_x₀y₀, hx₀_l, hx₀_r⟩ := State.exists_fresh_var_ne Ω₂_l Ω'_r y₀
      have hne_y₀x₀ : y₀ ≠ x₀ := hne_x₀y₀.symm
      obtain ⟨y₁, hne_y₁y₀, hy₁_tmp_l, hy₁_tmp_r⟩ :=
        State.exists_fresh_var_ne
          ((Ω₂_l.set (.var y₀) v₀_l).set (.var x₀) .unit)
          ((Ω'_r.set (.var y₀) v₀_r).set (.var x₀) .unit)
          y₀
      have hne_y₁x₀ : y₁ ≠ x₀ := by
        intro heq
        subst heq
        rw [State.set_self] at hy₁_tmp_l
        cases hy₁_tmp_l
      have hy₁_set_l : (Ω₂_l.set (.var y₀) v₀_l) (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_l
        exact hy₁_tmp_l
      have hy₁_set_r : (Ω'_r.set (.var y₀) v₀_r) (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_r
        exact hy₁_tmp_r
      have hy₁_2_l : Ω₂_l (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_l
        exact hy₁_set_l
      have hy₁_2_r : Ω'_r (.var y₁) = none := by
        rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_r
        exact hy₁_set_r
      have hrel_pair_x₀ : StateRel
          (Ω₂_l.set (.var x₀) (.pair v₀_l v₁_l))
          (Ω'_r.set (.var x₀) (.pair v₀_r v₁_r)) :=
        StateRel.double_swap hne_y₀x₀ hne_y₁x₀ hne_y₁y₀
          hx₀_l hx₀_r hy₀_2_l hy₀_2_r hy₁_2_l hy₁_2_r
          (hval₁ y₁ hy₁_set_l hy₁_set_r)
      exact ⟨.pair v₀_l v₁_l, Ω₂_l, .pair heval₀_l heval₁_l hdisj_l,
        ValStateRel.of_set_fresh_var hx₀_l hx₀_r hrel_pair_x₀⟩

/-- `PassArgs` preserves `StateRel` in `.llbcPlus`. -/
theorem PassArgs.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {params : List (Var × Ty)} {args : List Operand}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hpass : PassArgs .llbcPlus Ω_r params args Ω'_r) :
    ∃ Ω'_l, PassArgs .llbcPlus Ω_l params args Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hpass generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω₀_r Ω₁_r Ω₂_r x τ xs op ops v_r hop_r hfresh_r _ hsize_r hdisj ih =>
    obtain ⟨v_l, Ω₁_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_l hrel hop_r
    have hsize_l : v_l.sizeof = τ.sizeof := hval_rel.sizeof_eq.trans hsize_r
    have hfresh_l : Ω₁_l (.var x) = none := by
      cases hx_l : Ω₁_l (.var x) with
      | none => rfl
      | some w_l =>
        obtain ⟨y, _, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω₁_l Ω₁_r x
        have hrel_y := hval_rel y hy_l hy_r
        have hne_xy : Ident.var x ≠ .var y := by
          intro h; exact absurd (Ident.var.inj h).symm ‹y ≠ x›
        have hsome_l : ((Ω₁_l.set (.var y) v_l) (.var x)).isSome := by
          rw [State.set_ne _ _ hne_xy, hx_l]; rfl
        have hsome_r : ((Ω₁_r.set (.var y) v_r) (.var x)).isSome :=
          (hrel_y.inDom_iff x).mp hsome_l
        rw [State.set_ne _ _ hne_xy, hfresh_r] at hsome_r
        cases hsome_r
    have hrel₁ : StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) :=
      hval_rel x hfresh_l hfresh_r
    obtain ⟨Ω₂_l, hrest_l, hrel₂⟩ := ih ((hop_l.preserves_wf hΩ_l).2 (.var x) hfresh_l) hrel₁
    exact ⟨Ω₂_l, .cons hop_l hfresh_l hrest_l hsize_l hdisj, hrel₂⟩

/-! ## Section 4: `EvalRval.preserves_rel` (Lemma C.1b of arXiv:2404.02680) -/

/-- **Lemma C.1b (`EvalRval.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalRval .llbcPlus Ω_r rv v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalRval .llbcPlus Ω_l rv v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalRval.preserves_rel (hhyp : RvalEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {rv : Rval} {v_r : Val}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalRval .llbcPlus Ω_r rv v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalRval .llbcPlus Ω_l rv v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  cases heval with
  | op hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hop_r
    exact ⟨v_l, Ω'_l, .op hop_l, hval_rel⟩
  | mutBorrow hres_r hlook_r hvalid_r hfresh_r hupd_r hsize_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace Ω_l .mut _ _ := hres_r.of_stateRel_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeMutBor = Bool.true := href.2.2.1 hvalid_r
    have hsize_l : v_l.sizeof = _ := href.1.trans hsize_r
    obtain ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, hval_rel⟩ :=
      hhyp.mutBorrow_preserves hΩ_wf hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r
        hfresh_r hupd_r hsize_l hsize_r
    exact ⟨.borrowMut ℓ_l v_l, Ω'_l,
      .mutBorrow hres_l hlook_l hvalid_l hfresh_l hupd_l hsize_l, hval_rel⟩
  | sharedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r _ =>
    obtain ⟨h_l, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, hvalid_l, hloan_l, hupd_l, hval_rel⟩ :=
      hhyp.sharedBorrow_preserves hΩ_wf hrel hres_r hlook_r hvalid_r hloan_r hupd_r
    exact ⟨.borrowShr ℓ_l, Ω'_l,
      .sharedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l (hΩ_wf.allUniqueAbs.uniqueAbsIn h_l), hval_rel⟩
  | reservedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace Ω_l .mut _ _ := hres_r.of_stateRel_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeImmBor = Bool.true := href.2.2.2.1 hvalid_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval_rel⟩ :=
      hhyp.reservedBorrow_preserves hΩ_wf hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r
        hloan_r hupd_r
    exact ⟨.borrowRes ℓ_l, Ω'_l,
      .reservedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l, hval_rel⟩
  | unOpNeg hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.int _, Ω'_l, .unOpNeg hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | unOpNot hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.lit (.bool _), Ω'_l, .unOpNot hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | binOpAdd heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpAdd heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpSub heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpSub heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpMul heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpMul heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpLe heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpLe heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpEq heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpEq heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | unOpNegSym _ hop_r hfresh_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hop_r
    have ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n, rfl, hrel'⟩ := ValStateRel.int_inv_of_sym_int_of_isConcrete hval_rel hv_conc
    refine ⟨.int (-n), Ω'_l, .unOpNeg hop_l, ?_⟩
    exact ValStateRel.toSymbolic hrel' rfl hfresh_r rfl rfl rfl
  | unOpNotSym _ hop_r hfresh_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hop_r
    have ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨b, rfl, hrel'⟩ := ValStateRel.bool_inv_of_sym_bool_of_isConcrete hval_rel hv_conc
    refine ⟨.lit (.bool (!b)), Ω'_l, .unOpNot hop_l, ?_⟩
    exact ValStateRel.toSymbolic hrel' rfl hfresh_r rfl rfl rfl
  | binOpArithSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    have ⟨hv₀_conc, hΩ₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n₀, rfl, hrel₁⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₀ hv₀ hv₀_conc
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    have ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hΩ₁_conc
    obtain ⟨n₁, rfl, hrel₂⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₁ hv₁ hv₁_conc
    exact test_binop_arith_concrete hbop heval₀_l heval₁_l hrel₂ hfresh_r
  | binOpCmpSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel heval₀_r
    have ⟨hv₀_conc, hΩ₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hΩ_l
    obtain ⟨n₀, rfl, hrel₁⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₀ hv₀ hv₀_conc
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hhyp (heval₀_l.preserves_wf hΩ_wf).1 hrel₁ heval₁_r
    have ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hΩ₁_conc
    obtain ⟨n₁, rfl, hrel₂⟩ := ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete hval₁ hv₁ hv₁_conc
    exact test_binop_cmp_concrete hbop heval₀_l heval₁_l hrel₂ hfresh_r

theorem ReorgStar.preserves_wf {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.WF) (h : ReorgStar m Ω Ω') : Ω'.WF := by
  induction h with
  | refl _ => exact hΩ
  | step hhead _ ih => exact ih (hhead.preserves_wf hΩ)

/-! ## Section 5: `StepEvalStmt.preserves_rel_of_reorg` (Theorem C.4 of arXiv:2404.02680) -/

/-- **Theorem C.4 (`StepEvalStmt.preserves_rel_of_reorg`, Appendix C of arXiv:2404.02680)**:
    Parameterized by `Reorg .llbcPlus` preservation (`hreorg_pres`) and `RvalEdgeCaseHyp` (`hhyp`),
    step-indexed statement evaluation `StepEvalStmt .llbcPlus` preserves `StateRel`. -/
theorem StepEvalStmt.preserves_rel_of_reorg
    (hhyp : RvalEdgeCaseHyp)
    (hreorg_pres : ∀ {Ω_l Ω_r Ω'_r : State},
      Ω_l.WF →
      StateRel Ω_l Ω_r → Reorg .llbcPlus Ω_r Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r)
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbcPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmt .llbcPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r := by
  induction heval generalizing Ω_l with
  | zero _ s₀ =>
    exact ⟨.div, .zero Ω_l s₀, .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hreorg_pres hΩ_wf hrel hreorg
    have hΩ₁_l := (hreorg_l.to_llbc_of_isConcrete hΩ_l).1
    have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hΩ₁_l hΩ₁_wf hrel₁
    exact ⟨res_l, .reorg hreorg_l heval_l, hres_rel⟩
  | skip n₀ _ =>
    exact ⟨.done .unit Ω_l, .skip n₀ Ω_l, .done hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hΩ_wf hrel
    cases hrel₀ with
    | done hrel₁ =>
      have hΩ₁_l := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l hs₀_l).1 _ _ rfl
      have hΩ₁_wf := hs₀_l.preserves_wf hΩ_wf
      obtain ⟨res₁_l, hs₁_l, hrel₁'⟩ := ih₁ hΩ₁_l hΩ₁_wf hrel₁
      exact ⟨res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hΩ_wf hrel
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨_, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hΩ_l hΩ_wf hrel
    cases hrel₀ with
    | div =>
      exact ⟨.div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    have hΩ'_l := (hcond_l.to_llbc_of_isConcrete hΩ_l).2.1
    have hΩ'_wf := (hcond_l.preserves_wf hΩ_wf).1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ'_l hΩ'_wf hrel'
    exact ⟨res_l, .ifTrue hcond_l hs_l, hres_rel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hhyp hΩ_wf hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    have hΩ'_l := (hcond_l.to_llbc_of_isConcrete hΩ_l).2.1
    have hΩ'_wf := (hcond_l.preserves_wf hΩ_wf).1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ'_l hΩ'_wf hrel'
    exact ⟨res_l, .ifFalse hcond_l hs_l, hres_rel⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hhyp hΩ_wf hrel hread hbranch
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    exact ⟨res_l, .matchSum hread_l hbranch_l hs_l, hres_rel⟩
  | output hread hcopy =>
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, _⟩ := ReadPlace.copy_preserves_rel hhyp hΩ_wf hrel hread hcopy
    exact ⟨.done .unit Ω_l, .output hread_l hcopy_l, .done hrel⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ := EvalRval.preserves_rel hhyp hΩ_l hΩ_wf hrel hrv
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r hrv.canBeRval_true
    exact ⟨_, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l, .done hrel_out⟩
  | ret n₀ _ =>
    exact ⟨.done .ret Ω_l, .ret n₀ Ω_l, .done hrel⟩
  | panic n₀ _ =>
    exact ⟨.done .panic Ω_l, .panic n₀ Ω_l, .done hrel⟩
  | brk n₀ _ i =>
    exact ⟨.done (.brk i) Ω_l, .brk n₀ Ω_l i, .done hrel⟩
  | cont n₀ _ i =>
    exact ⟨.done (.cont i) Ω_l, .cont n₀ Ω_l i, .done hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁_l, hs₁_l, hrel₁⟩ := ih₁ hΩ_l hΩ_wf hrel
    cases hrel₁ with
    | done hrel₁' =>
      have hΩ₁_l := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l hs₁_l).1 _ _ rfl
      have hΩ₁_wf := hs₁_l.preserves_wf hΩ_wf
      obtain ⟨res₂_l, hs₂_l, hrel₂⟩ := ih₂ hΩ₁_l hΩ₁_wf hrel₁'
      exact ⟨res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hΩ_l hΩ_wf hrel
    cases hres_rel with
    | div =>
      exact ⟨.div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hΩ_wf hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    have hΩ₁_wf := hargs_l.preserves_wf hΩ_wf
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    have hΩ₂_wf := hinit_l.preserves_wf hΩ₁_wf
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hΩ₂_wf hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := hdrop.preserves_rel hrel₃'
      obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := hpop.preserves_rel hrel₄
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨_, .callRet hfd hargs_l hinit_l hbody_l hdrop_l hpop_l, .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hΩ_wf hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    have hΩ₁_wf := hargs_l.preserves_wf hΩ_wf
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    have hΩ₂_wf := hinit_l.preserves_wf hΩ₁_wf
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hΩ₂_wf hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨_, .callPanic hfd hargs_l hinit_l hbody_l, .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hhyp hΩ_wf hrel hargs
    have hΩ₁_l := (hargs_l.to_llbc_of_isConcrete hΩ_l).1
    have hΩ₁_wf := hargs_l.preserves_wf hΩ_wf
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    have hΩ₂_l := hinit_l.isConcrete hΩ₁_l
    have hΩ₂_wf := hinit_l.preserves_wf hΩ₁_wf
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hΩ₂_l hΩ₂_wf hrel₂
    cases hrel₃ with
    | div =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨.div, .callDiv hfd hargs_l hinit_l hbody_l, .div⟩

theorem rvalEdgeCaseHyp_holds : RvalEdgeCaseHyp where
  matchBranch_preserves := fun _ hrel hread hbranch =>
    matchBranch_preserves_holds hrel hread hbranch
  copy_preserves := fun hΩ_l hrel hread hcopy =>
    copy_preserves_holds hΩ_l hrel hread hcopy
  mutBorrow_preserves := fun _ hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r hfresh_r hupd_r hsz_l hsz_r =>
    mutBorrow_preserves_holds hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r hfresh_r hupd_r hsz_l hsz_r
  sharedBorrow_preserves := fun hΩ_l hrel hres_r hlook_r himm_r hloan_r hupd_r =>
    sharedBorrow_preserves_holds hΩ_l hrel hres_r hlook_r himm_r hloan_r hupd_r
  reservedBorrow_preserves := fun hΩ_l hrel hres_l hres_r hlook_l hlook_r himm_l himm_r hloan_r hupd_r =>
    reservedBorrow_preserves_holds hΩ_l hrel hres_l hres_r hlook_l hlook_r himm_l himm_r hloan_r hupd_r

end LeanDev.LLBCSharp
