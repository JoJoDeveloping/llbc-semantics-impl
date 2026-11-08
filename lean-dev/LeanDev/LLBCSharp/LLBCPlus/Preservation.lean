import LeanDev.LLBCSharp.LLBCPlus.Copy
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrow
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.Main
import LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.Reborrow
import LeanDev.LLBCSharp.Reorg.Base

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
  · intro p h₀ h_loan ℓ τ_b v₀ _ hlook hloan ih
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
  | sharedBorrow ℓ τ => exact .sharedBorrow ℓ τ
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
  · intro p h₀ h_loan ℓ τ_b w₀ _ hlook hloan ih hne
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
  | sharedBorrow ℓ τ =>
    exact ⟨.sharedBorrow ℓ τ, fun σ h => by simp [Val.containsSym] at h⟩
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

private def AgreeSetProgVar (y₀ : Var) (hv₀ : HLLC.Val) (ρ ρ_set : HLLCEnv) : Prop :=
  ∀ z, ρ_set.lookup? z = (ρ.set (progVar y₀) hv₀).lookup? z

private theorem CopyValEnv.set_of_not_containsSym {m : SymMode} {S : EnvState} {y₀ : Var}
    {hv₀ : HLLC.Val} {ρ_in ρ' : HLLCEnv} {w v v' : Val}
    (hcopy : CopyValEnv m S v v' ρ')
    (havoid : ∀ σ, v'.containsSym σ = Bool.true →
      (∀ id₀ u, S.Ω id₀ = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false)
    (hagree : AgreeSetProgVar y₀ hv₀ S.ρ ρ_in) :
    ∃ ρ'_out,
      CopyValEnv m { Ω := S.Ω.set (.var y₀) w, ρ := ρ_in } v v' ρ'_out ∧
      AgreeSetProgVar y₀ hv₀ ρ' ρ'_out := by
  induction hcopy generalizing ρ_in with
  | scalar _ l =>
    exact ⟨ρ_in, .scalar _ l, hagree⟩
  | sharedBorrow _ ℓ τ =>
    exact ⟨ρ_in, .sharedBorrow _ ℓ τ, hagree⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ'_out, hcopy', hagree'⟩ := ih havoid hagree
    exact ⟨ρ'_out, .sharedLoan hcopy', hagree'⟩
  | sumLeft _ ih =>
    obtain ⟨ρ'_out, hcopy', hagree'⟩ :=
      ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno) hagree
    exact ⟨ρ'_out, .sumLeft hcopy', hagree'⟩
  | sumRight _ ih =>
    obtain ⟨ρ'_out, hcopy', hagree'⟩ :=
      ih (fun σ hv' hno => havoid σ (by simpa [Val.containsSym] using hv') hno) hagree
    exact ⟨ρ'_out, .sumRight hcopy', hagree'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁_out, h₀, hagree₁⟩ :=
      ih₀ (fun σ hv₀' hno => havoid σ (by simp [Val.containsSym, hv₀']) hno) hagree
    obtain ⟨ρ₂_out, h₁, hagree₂⟩ :=
      ih₁ (fun σ hv₁' hno => havoid σ (by simp [Val.containsSym, hv₁']) hno) hagree₁
    exact ⟨ρ₂_out, .pair h₀ h₁ hdisj, hagree₂⟩
  | @sym S_s σ σ' τ hv hm hfresh hlook_ρ =>
    have hno_env : ∀ id₀ u, S_s.Ω id₀ = some u → u.containsSym σ' = Bool.false := by
      intro id₀ u hid₀
      cases hc : u.containsSym σ'
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨id₀, u, hid₀, hc⟩))
    have hw : w.containsSym σ' = Bool.false :=
      havoid σ' (by simp [Val.containsSym]) hno_env
    have hfresh_set : (S_s.Ω.set (.var y₀) w).FreshSym σ' := by
      rintro (⟨id', u', hlook, hcon⟩ | ⟨A, hA, hcon⟩)
      · simp only [State.set_apply] at hlook
        split at hlook
        · cases hlook; rw [hw] at hcon; contradiction
        · exact hfresh (Or.inl ⟨id', u', hlook, hcon⟩)
      · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
    have hlook_in : ρ_in.lookup? (symVar σ) = some hv := by
      rw [hagree (symVar σ)]; simp [(progVar_ne_symVar y₀ σ).symm, hlook_ρ]
    refine ⟨ρ_in.set (symVar σ') hv,
      .sym (S := { Ω := S_s.Ω.set (.var y₀) w, ρ := ρ_in }) hm hfresh_set hlook_in, ?_⟩
    intro z
    by_cases hz : z = symVar σ'
    · subst hz; simp [(progVar_ne_symVar y₀ σ').symm]
    · simp [hz, hagree z]

private theorem EvalOpEnv.set_of_eq_none {m : SymMode} {S₀ S₁ : EnvState} {op : Operand}
    {v w : Val} {y₀ : Var} {hv₀ : HLLC.Val} {ρ₀_in : HLLCEnv}
    (heval : EvalOpEnv m S₀ op v S₁)
    (hy₀ : S₀ (.var y₀) = none)
    (havoid : ∀ σ, v.containsSym σ = Bool.true →
      (∀ id u, S₀.Ω id = some u → u.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false)
    (hagree : AgreeSetProgVar y₀ hv₀ S₀.ρ ρ₀_in) :
    ∃ ρ₁_out,
      EvalOpEnv m { Ω := S₀.Ω.set (.var y₀) w, ρ := ρ₀_in } op v
        { Ω := S₁.Ω.set (.var y₀) w, ρ := ρ₁_out } ∧
      AgreeSetProgVar y₀ hv₀ S₁.ρ ρ₁_out := by
  induction heval generalizing ρ₀_in with
  | @move S_a Ω_b p h v_m hres hlook hvalid hupd hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hy₀
    have hlook' : (S_a.Ω.set (.var y₀) w).lookup h = some v_m := by
      rw [State.lookup_set_ne_root S_a.Ω w hne]; exact hlook
    have hupd' : (S_a.Ω.set (.var y₀) w).update h (.bot p.ty) = some (Ω_b.set (.var y₀) w) := by
      rw [State.update_set_ne_root S_a.Ω w (.bot p.ty) hne, hupd]; rfl
    exact ⟨ρ₀_in, .move (S := { Ω := S_a.Ω.set (.var y₀) w, ρ := ρ₀_in })
      (hres.set_of_eq_none hy₀ w) hlook' hvalid hupd' hsize, hagree⟩
  | copy hread hcopy =>
    obtain ⟨ρ'_out, hcopy', hagree'⟩ := hcopy.set_of_not_containsSym havoid hagree
    exact ⟨ρ'_out, .copy (hread.set_of_eq_none hy₀ w) hcopy', hagree'⟩
  | const l =>
    exact ⟨ρ₀_in, .const l, hagree⟩
  | sumLeft _ ih =>
    obtain ⟨ρ₁_out, heval', hagree'⟩ :=
      ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno) hagree
    exact ⟨ρ₁_out, .sumLeft heval', hagree'⟩
  | sumRight _ ih =>
    obtain ⟨ρ₁_out, heval', hagree'⟩ :=
      ih hy₀ (fun σ hv hno => havoid σ (by simpa [Val.containsSym] using hv) hno) hagree
    exact ⟨ρ₁_out, .sumRight heval', hagree'⟩
  | @pair S_a S_mid S_b op_a op_b v_a v_b heval_a _ hdisj_ab iha ihb =>
    have hy₀_mid : S_mid (.var y₀) = none :=
      (heval_a.toEvalOp.id_none_iff (.var y₀)).mpr hy₀
    have havoid_a : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, S_a.Ω id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false :=
      fun σ hv_a hno => havoid σ (by simp [Val.containsSym, hv_a]) hno
    have havoid_b : ∀ σ, v_b.containsSym σ = Bool.true →
        (∀ id u, S_mid.Ω id = some u → u.containsSym σ = Bool.false) →
        w.containsSym σ = Bool.false := by
      intro σ hv_b hno_mid
      apply havoid σ (by simp [Val.containsSym, hv_b])
      intro id u hid
      cases hcu : u.containsSym σ
      · rfl
      · rcases heval_a.toEvalOp.env_containsSym_conservation hid hcu with hv_a | ⟨id', u', hmid', hcu'⟩
        · have hbad := hdisj_ab σ hv_a hno_mid; rw [hv_b] at hbad; cases hbad
        · have hbad := hno_mid id' u' hmid'; rw [hcu'] at hbad; cases hbad
    have hdisj_set : ∀ σ, v_a.containsSym σ = Bool.true →
        (∀ id u, (S_mid.Ω.set (.var y₀) w) id = some u → u.containsSym σ = Bool.false) →
        v_b.containsSym σ = Bool.false := by
      intro σ hv_a hno_set
      apply hdisj_ab σ hv_a
      intro id u hmid_id
      have hne_id : id ≠ .var y₀ := by
        intro heq; subst heq; change S_mid.Ω (.var y₀) = none at hy₀_mid; rw [hy₀_mid] at hmid_id; cases hmid_id
      exact hno_set id u (by rw [State.set_ne S_mid.Ω w hne_id, hmid_id])
    obtain ⟨ρ_mid, heval_a', hagree_mid⟩ := iha hy₀ havoid_a hagree
    obtain ⟨ρ₁_out, heval_b', hagree₁⟩ := ihb hy₀_mid havoid_b hagree_mid
    exact ⟨ρ₁_out, .pair heval_a' heval_b' hdisj_set, hagree₁⟩

private theorem CopyValEnv.of_set_fresh_var {m : SymMode} {S : EnvState} {y₀ : Var}
    {hv₀ : HLLC.Val} {ρ_in ρ'_set : HLLCEnv} {v₀ v v' : Val}
    (hy₀ : S (.var y₀) = none)
    (hagree : AgreeSetProgVar y₀ hv₀ S.ρ ρ_in)
    (hcopy : CopyValEnv m { Ω := S.Ω.set (.var y₀) v₀, ρ := ρ_in } v v' ρ'_set) :
    ∃ ρ',
      CopyValEnv m S v v' ρ' ∧
      (∀ σ, v'.containsSym σ = Bool.true → v₀.containsSym σ = Bool.false) ∧
      AgreeSetProgVar y₀ hv₀ ρ' ρ'_set := by
  generalize hS_set : ({ Ω := S.Ω.set (.var y₀) v₀, ρ := ρ_in } : EnvState) = S_set at hcopy
  induction hcopy generalizing S ρ_in with
  | scalar _ l =>
    subst hS_set
    exact ⟨S.ρ, .scalar S l, fun σ h => by simp [Val.containsSym] at h, hagree⟩
  | sharedBorrow _ ℓ τ =>
    subst hS_set
    exact ⟨S.ρ, .sharedBorrow S ℓ τ, fun σ h => by simp [Val.containsSym] at h, hagree⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ', hc, hd, ha⟩ := ih hy₀ hagree hS_set
    exact ⟨ρ', .sharedLoan hc, hd, ha⟩
  | sumLeft _ ih =>
    obtain ⟨ρ', hc, hd, ha⟩ := ih hy₀ hagree hS_set
    exact ⟨ρ', .sumLeft hc, fun σ h => hd σ (by simpa [Val.containsSym] using h), ha⟩
  | sumRight _ ih =>
    obtain ⟨ρ', hc, hd, ha⟩ := ih hy₀ hagree hS_set
    exact ⟨ρ', .sumRight hc, fun σ h => hd σ (by simpa [Val.containsSym] using h), ha⟩
  | @pair S_p v_a v'_a v_b v'_b ρ₁_set ρ₂_set _ _ hdisj ih₀ ih₁ =>
    subst hS_set
    obtain ⟨ρ₁, hc₀, hd₀, ha₁⟩ := ih₀ hy₀ hagree rfl
    obtain ⟨ρ₂, hc₁, hd₁, ha₂⟩ := ih₁ (S := S.stepTo S.Ω ρ₁) hy₀ ha₁ rfl
    refine ⟨ρ₂, .pair hc₀ hc₁ hdisj, ?_, ha₂⟩
    intro σ h
    simp only [Val.containsSym, Bool.or_eq_true] at h
    exact h.elim (hd₀ σ) (hd₁ σ)
  | @sym S_s σ σ' τ hv hm hfresh_set hlook_ρ =>
    subst hS_set
    have hfresh : S.FreshSym σ' := by
      rintro (⟨id, u, hid, hcon⟩ | ⟨A, hA, hcon⟩)
      · have hne : id ≠ .var y₀ := by
          intro heq; subst heq; change S.Ω (.var y₀) = none at hy₀; rw [hy₀] at hid; cases hid
        exact hfresh_set (Or.inl ⟨id, u, by rw [State.set_ne S.Ω v₀ hne, hid], hcon⟩)
      · exact hfresh_set (Or.inr ⟨A, hA, hcon⟩)
    have hlook_S : S.ρ.lookup? (symVar σ) = some hv := by
      rw [hagree (symVar σ)] at hlook_ρ
      simpa [(progVar_ne_symVar y₀ σ).symm] using hlook_ρ
    refine ⟨S.ρ.set (symVar σ') hv, .sym hm hfresh hlook_S, ?_, ?_⟩
    · intro σ₀ hcon
      simp only [Val.containsSym, beq_iff_eq] at hcon; subst hcon
      cases hc : v₀.containsSym σ₀
      · rfl
      · exact False.elim (hfresh_set (Or.inl ⟨.var y₀, v₀, State.set_self S.Ω (.var y₀) v₀, hc⟩))
    · intro z
      by_cases hz : z = symVar σ'
      · subst hz; simp [(progVar_ne_symVar y₀ σ').symm]
      · simp [hz, hagree z]

private theorem EvalOpEnv.of_set_fresh_var {m : SymMode} {S₀ S₁' : EnvState} {y₀ : Var}
    {hv₀ : HLLC.Val} {ρ₀_in : HLLCEnv} {v₀ v : Val} {op : Operand}
    (heval : EvalOpEnv m { Ω := S₀.Ω.set (.var y₀) v₀, ρ := ρ₀_in } op v S₁')
    (hy₀ : S₀ (.var y₀) = none)
    (hv₀_bor : v₀.canTakeMutBor = Bool.true)
    (hop : op.containsVar y₀ = Bool.false)
    (hagree : AgreeSetProgVar y₀ hv₀ S₀.ρ ρ₀_in) :
    ∃ S₁,
      S₁'.Ω = S₁.Ω.set (.var y₀) v₀ ∧
      S₁ (.var y₀) = none ∧
      EvalOpEnv m S₀ op v S₁ ∧
      AgreeSetProgVar y₀ hv₀ S₁.ρ S₁'.ρ ∧
      (∀ σ, v₀.containsSym σ = Bool.true →
        (∀ id w, S₀.Ω id = some w → w.containsSym σ = Bool.false) →
        v.containsSym σ = Bool.false) := by
  induction op generalizing S₀ ρ₀_in S₁' v with
  | move p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | @move _ Ω₁' _ h _ hres hlook hvalid hupd hsize =>
      obtain ⟨hres₀, hroot_ne⟩ := hres.of_set_fresh_var hy₀ hv₀_bor hop
      change (S₀.Ω.set (.var y₀) v₀).lookup h = some v at hlook
      rw [State.lookup_set_ne_root S₀.Ω v₀ hroot_ne] at hlook
      rw [State.update_set_ne_root S₀.Ω v₀ (.bot p.ty) hroot_ne] at hupd
      cases hupd₀ : S₀.Ω.update h (.bot p.ty) with
      | none => simp [hupd₀] at hupd
      | some Ω₁ =>
        simp only [hupd₀, Option.map_some, Option.some.injEq] at hupd; subst hupd
        have hy₀_1 : Ω₁ (.var y₀) = none :=
          (State.update_eq_none_iff hlook hupd₀ (.var y₀)).mpr hy₀
        have hroot_p := (hres₀.root_and_flags_of_ne_imm (by decide)).1
        refine ⟨S₀.stepTo Ω₁ S₀.ρ, rfl, hy₀_1, .move hres₀ hlook hvalid hupd₀ hsize, hagree, ?_⟩
        intro σ _ hno_Ω₀
        cases hcv : v.containsSym σ
        · rfl
        · obtain ⟨u, hu, hcu⟩ := State.env_containsSym_of_lookup_root_id hroot_p hlook hcv
          have hbad := hno_Ω₀ (.var p.rootVar) u hu; rw [hcu] at hbad; cases hbad
  | copy p =>
    simp only [Operand.containsVar, beq_eq_false_iff_ne] at hop
    cases heval with
    | copy hread hcopy =>
      have hread₀ := hread.of_set_fresh_var hy₀ hv₀_bor hop
      obtain ⟨ρ', hcopy₀, hdisj_copy, hagree'⟩ := hcopy.of_set_fresh_var hy₀ hagree
      refine ⟨S₀.stepTo S₀.Ω ρ', rfl, hy₀, .copy hread₀ hcopy₀, hagree', ?_⟩
      intro σ hv₀_sym _
      cases hcv : v.containsSym σ
      · rfl
      · have hbad := hdisj_copy σ hcv; rw [hv₀_sym] at hbad; cases hbad
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨S₀, rfl, hy₀, .const l, hagree, fun _ _ _ => rfl⟩
  | left op₀ τ₁ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨S₁, hΩ₁, hy₀_1, heval₀_un, hagree₁, havoid₀⟩ := ih heval₀ hy₀ hop hagree
      exact ⟨S₁, hΩ₁, hy₀_1, .sumLeft heval₀_un, hagree₁,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | right op₀ τ₀ ih =>
    simp only [Operand.containsVar] at hop
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨S₁, hΩ₁, hy₀_1, heval₀_un, hagree₁, havoid₀⟩ := ih heval₀ hy₀ hop hagree
      exact ⟨S₁, hΩ₁, hy₀_1, .sumRight heval₀_un, hagree₁,
        fun σ hv₀_sym hno => by simpa [Val.containsSym] using havoid₀ σ hv₀_sym hno⟩
  | pair op_a op_b iha ihb =>
    simp only [Operand.containsVar, Bool.or_eq_false_iff] at hop
    cases heval with
    | @pair _ S_mid' _ _ _ v_a v_b heval_a heval_b hdisj_ab =>
      obtain ⟨S_mid, hΩ_mid, hy₀_mid, heval_a₀, hagree_mid, havoid_a⟩ :=
        iha heval_a hy₀ hop.1 hagree
      have heval_b' : EvalOpEnv m { Ω := S_mid.Ω.set (.var y₀) v₀, ρ := S_mid'.ρ } op_b v_b S₁' := by
        cases S_mid'; dsimp at hΩ_mid; subst hΩ_mid; exact heval_b
      obtain ⟨S₁, hΩ₁, hy₀_1, heval_b₀, hagree₁, havoid_b⟩ :=
        ihb heval_b' hy₀_mid hop.2 hagree_mid
      have hdisj_ab₀ : ∀ σ, v_a.containsSym σ = Bool.true →
          (∀ id w, S_mid.Ω id = some w → w.containsSym σ = Bool.false) →
          v_b.containsSym σ = Bool.false := by
        intro σ hv_a hno_mid
        cases hv₀_sym : v₀.containsSym σ
        · apply hdisj_ab σ hv_a
          intro id w hlook
          rw [hΩ_mid] at hlook
          simp only [State.set_apply] at hlook
          split at hlook
          · cases hlook; exact hv₀_sym
          · exact hno_mid id w hlook
        · exact havoid_b σ hv₀_sym hno_mid
      refine ⟨S₁, hΩ₁, hy₀_1, .pair heval_a₀ heval_b₀ hdisj_ab₀, hagree₁, ?_⟩
      intro σ hv₀_sym hno_Ω₀
      have hva_false : v_a.containsSym σ = Bool.false := havoid_a σ hv₀_sym hno_Ω₀
      have hno_mid : ∀ id w, S_mid.Ω id = some w → w.containsSym σ = Bool.false := by
        intro id w hmid_w
        cases hcw : w.containsSym σ
        · rfl
        · obtain ⟨id₀, u₀, hu₀, hcu₀⟩ := heval_a₀.toEvalOp.env_containsSym_subset hmid_w hcw
          have hbad := hno_Ω₀ id₀ u₀ hu₀; rw [hcu₀] at hbad; cases hbad
      have hvb_false : v_b.containsSym σ = Bool.false := havoid_b σ hv₀_sym hno_mid
      simp [Val.containsSym, hva_false, hvb_false]

private theorem EvalOpEnv.wf_set_fresh_var {m : SymMode} {S₀ S₁ : EnvState} {op : Operand}
    {v : Val} {hv : HLLC.Val} {x : Var}
    (hS₀ : S₀.WF) (hop : EvalOpEnv m S₀ op v S₁)
    (hev : EvalVal S₁.Ω S₁.ρ v (some hv)) (hx : S₁ (.var x) = none) :
    (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.set (progVar x) hv)).WF := by
  have hS₁ := hop.preserves_wf hS₀
  have hfresh' : S₁.Ω (.var x) = none := hx
  have hno_shr := (EvalRval.op hop.toEvalOp).no_loanShr_and_clean
  have hf_eq : ∀ ℓ, (S₁.Ω.set (.var x) v).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₁.uniqueLoanShr ℓ)
      (fun _ hw => by cases hfresh'.symm.trans hw) (hno_shr.1 ℓ)
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hS₁.toRhoWF.no_tmp (progVar_ne_tmpVar x) hv },
    (EvalOp.preserves_wf hS₀.wf_Ω hop.toEvalOp).2 (.var x) hfresh',
    fun ℓ => (hS₁.uniqueLoanShr ℓ).of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr.1 ℓ)),
    hS₁.loanShrClean.of_set_zero_general (.var x) hno_shr.2.1,
    EnvState.ValCoherent.set_ident hS₁.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
      ⟨hv, rfl, EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) (some hv)⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar x σ).symm, ↓reduceIte]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv_c | hΩ₁
    · exact (hop.preserves_rhoWF_and_sym_bound hS₀.toRhoWF).2.2 σ hv_c
    · exact hS₁.toRhoWF.sym_bound σ fun hf => hf hΩ₁
  · dsimp only [EnvState.stepTo] at hA ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar x A.absId).symm, ↓reduceIte]
    exact hS₁.toRhoWF.abs_bound A hA

private theorem State.abs_eq_of_update_not_insideAbs_priv {Ω Ω' : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω') : Ω'.abs = Ω.abs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases hlook₀ : Ω.lookup h₀ with
    | none => cases δ <;> simp [State.update, hlook₀] at hupd
    | some v₀ =>
      cases v₀ <;> cases δ <;> simp [State.update, hlook₀] at hupd <;>
        exact ih hnotAbs hupd

private theorem EvalOp.abs_eq_priv {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) : Ω₁.abs = Ω₀.abs := by
  induction heval with
  | move hres _ _ hupd _ =>
    exact State.abs_eq_of_update_not_insideAbs_priv (hres.insideAbs_false_of_ne_imm (by decide)) hupd
  | copy _ _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem EvalOp.freshSym_mono {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val} {σ : SymId}
    (heval : EvalOp m Ω₀ op v Ω₁) (hfresh : Ω₀.FreshSym σ) : Ω₁.FreshSym σ := by
  rintro (⟨id₁, u₁, hlook₁, hcon₁⟩ | ⟨A, hA, hcon⟩)
  · obtain ⟨id₀, u₀, hlook₀, hcon₀⟩ := heval.env_containsSym_subset hlook₁ hcon₁
    exact hfresh (Or.inl ⟨id₀, u₀, hlook₀, hcon₀⟩)
  · exact hfresh (Or.inr ⟨A, heval.abs_eq_priv ▸ hA, hcon⟩)

private theorem EvalOpEnv.lookup?_symVar_of_not_freshSym {m : SymMode} {S₀ S₁ : EnvState}
    {op : Operand} {v : Val} {σ : SymId}
    (heval : EvalOpEnv m S₀ op v S₁) (hnot : ¬ S₁.Ω.FreshSym σ) :
    S₁.ρ.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) := by
  induction heval with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hcopy => exact hcopy.lookup?_unchanged.1 σ hnot
  | sumLeft _ ih | sumRight _ ih => exact ih hnot
  | pair _ heval_b _ iha ihb =>
    exact (ihb hnot).trans (iha (fun hf => hnot (heval_b.toEvalOp.freshSym_mono hf)))

private theorem StateRelEnv.envEquiv_at_bot_right {S : EnvState} {y : Var} {τ : Ty} {ρ₁ : HLLCEnv}
    (hS : S.WF) (hbot : S.Ω (.var y) = some (.bot τ))
    (hlook : ∀ z, z ≠ progVar y → ρ₁.lookup? z = S.ρ.lookup? z) :
    StateRelEnv S (S.stepTo S.Ω ρ₁) := by
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot
      ⟨hv, h, (hlook _ (progVar_ne_symVar y σ).symm).trans h⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA
      ⟨x₀, b₀, x₀, b₀, h, (hlook _ (progVar_ne_backVar y A.absId).symm).trans h, .refl _⟩)
    (fun id w hid hnb => ?_)
    (fun idx => (hlook _ (progVar_ne_tmpVar y idx).symm).symm)
  have hne : identToHLLC id ≠ progVar y := by
    intro heq
    have hid_eq : id = .var y := identToHLLC_inj.mp heq
    subst hid_eq; rw [hbot] at hid; cases hid; simp [Val.isBot] at hnb
  obtain ⟨hv₀, h, hev⟩ := hS.val_coherent id w hid hnb
  exact ⟨hv₀, hv₀, h, (hlook _ hne).trans h, ValLiveAgree.of_evalValWithPrev hev⟩

private theorem StateRelEnv.envEquiv_at_bot_left {S : EnvState} {y : Var} {τ : Ty} {ρ₀ : HLLCEnv}
    (hS : S.WF) (hbot : S.Ω (.var y) = some (.bot τ))
    (hlook : ∀ z, z ≠ progVar y → ρ₀.lookup? z = S.ρ.lookup? z) :
    StateRelEnv (S.stepTo S.Ω ρ₀) S := by
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot
      ⟨hv, (hlook _ (progVar_ne_symVar y σ).symm).trans h, h⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA
      ⟨x₀, b₀, x₀, b₀, (hlook _ (progVar_ne_backVar y A.absId).symm).trans h, h, .refl _⟩)
    (fun id w hid hnb => ?_)
    (fun idx => hlook _ (progVar_ne_tmpVar y idx).symm)
  have hne : identToHLLC id ≠ progVar y := by
    intro heq
    have hid_eq : id = .var y := identToHLLC_inj.mp heq
    subst hid_eq; rw [hbot] at hid; cases hid; simp [Val.isBot] at hnb
  obtain ⟨hv₀, h, hev⟩ := hS.val_coherent id w hid hnb
  exact ⟨hv₀, hv₀, (hlook _ hne).trans h, h, ValLiveAgree.of_evalValWithPrev hev⟩

private theorem StateRelEnv.of_set_var_bot {S_l S_r : EnvState} {x : Var} {τ : Ty}
    (hS_l : S_l.WF)
    (hx_l : S_l (.var x) = none) (hx_r : S_r (.var x) = none)
    (hx_ρ_l : S_l.ρ.lookup? (progVar x) = none) (hx_ρ_r : S_r.ρ.lookup? (progVar x) = none)
    (hrel : StateRelEnv (S_l.set (.var x) (.bot τ)) (S_r.set (.var x) (.bot τ))) :
    StateRelEnv S_l S_r := by
  have hwf_l : (S_l.set (.var x) (.bot τ)).WF := hS_l.set_var_bot hx_l τ
  have hwf_r : (S_r.set (.var x) (.bot τ)).WF := hrel.preserves_wf hwf_l
  have h₁ : StateRelEnv
      (S_l.stepTo (S_l.Ω.set (.var x) (.bot τ)) (S_l.ρ.setOpt (progVar x) (some (Val.bot τ).evalClearable)))
      (S_l.set (.var x) (.bot τ)) :=
    StateRelEnv.envEquiv_at_bot_left hwf_l (State.set_self _ _ _)
      (fun _ hne => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ hne _)
  have h₂ : StateRelEnv
      (S_r.set (.var x) (.bot τ))
      (S_r.stepTo (S_r.Ω.set (.var x) (.bot τ)) (S_r.ρ.setOpt (progVar x) (some (Val.bot τ).evalClearable))) :=
    StateRelEnv.envEquiv_at_bot_right hwf_r (State.set_self _ _ _)
      (fun _ hne => HLLCEnv.lookup?_setOpt_of_ne S_r.ρ hne _)
  exact StateRelEnv.of_set_var_isAnonClearable hS_l hx_l hx_r hx_ρ_l hx_ρ_r rfl
    (h₁.trans (hrel.trans h₂))

private theorem Val.containsLoanShr_false_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canTakeMutBor, Val.containsLoanShr]

private theorem EnvState.WF.set_pair_bot_right {B : EnvState} {x₀ y₀ : Var} {τ₀ τ₁ : Ty}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hB : B.WF)
    (hS_y₀ : (B.stepTo (B.Ω.set (.var y₀) v₀) (B.ρ.set (progVar y₀) hv₀)).WF)
    (hne : y₀ ≠ x₀) (hx₀ : B (.var x₀) = none) (hy₀ : B (.var y₀) = none)
    (hbor : v₀.canTakeMutBor = Bool.true) (hsz : v₀.sizeof = τ₀.sizeof)
    (hev : EvalVal B.Ω B.ρ v₀ (some hv₀)) :
    (B.stepTo (B.Ω.set (.var x₀) (.pair v₀ (.bot τ₁)))
      (B.ρ.set (progVar x₀) (.pair hv₀ (defaultHLLCVal τ₁)))).WF := by
  have hne_id : Ident.var y₀ ≠ .var x₀ := fun h => hne (Ident.var.inj h)
  have hmov : EvalOp .llbcPlus (B.Ω.set (.var y₀) v₀) (.move (.var y₀ τ₀)) v₀
      (B.Ω.set (.var y₀) (.bot τ₀)) :=
    .move (.base (by simp [State.inDom])) (State.set_self _ _ _) hbor
      (by simp [State.update, State.set_set_self]) hsz
  have hwf_yx : ((B.Ω.set (.var y₀) (.bot τ₀)).set (.var x₀) v₀).WF :=
    (hmov.preserves_wf hS_y₀.wf_Ω).2 (.var x₀) (by rw [State.set_ne _ _ hne_id.symm]; exact hx₀)
  have hwf_x₀_v : (B.Ω.set (.var x₀) v₀).WF := by
    have her := hwf_yx.erase (.var y₀) fun w hw _ => by
      rw [State.set_ne _ _ hne_id, State.set_self] at hw; cases hw; exact ⟨rfl, rfl⟩
    rwa [State.erase_set_comm _ v₀ hne_id.symm, State.erase_set_of_none hy₀] at her
  have hwf_Ω : (B.Ω.set (.var x₀) (.pair v₀ (.bot τ₁))).WF :=
    hwf_x₀_v.of_set_eq_counts
      (fun _ => by simp [Val.treeSum, fLoanShr])
      (fun _ => by simp [Val.treeSum, fLoanMut])
      (fun _ => by simp [Val.treeSum, fBorMut])
      (fun _ => by simp [Val.treeSum, fBorShrRes])
      (fun _ => by simp [Val.countSym])
      (fun _ => by simp [Val.countLoanMut])
      (fun _ => by simp [Val.countBorrowMut])
      (by simp [Val.noStackedLoanShr])
      (by simp [Val.isEnvVal])
      (fun _ _ => by simp [Val.badLoanShrTy])
      (fun _ _ => by simp [Val.badBorrowShrResTy])
  have hno_shr : ∀ ℓ, (Val.pair v₀ (.bot τ₁)).containsLoanShr ℓ = Bool.false :=
    fun ℓ => by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hbor ℓ]
  have hf_eq : ∀ ℓ, (B.Ω.set (.var x₀) (.pair v₀ (.bot τ₁))).findSharedLoanVal? ℓ =
      B.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hB.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀.symm.trans hw) (hno_shr ℓ)
  have hbad_z : (Val.pair v₀ (.bot τ₁)).badLoanShrClean = 0 :=
    Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_set hB.toRhoWF.no_tmp (progVar_ne_tmpVar x₀) _ },
    hwf_Ω,
    fun ℓ => (hB.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ)),
    hB.loanShrClean.of_set_zero_general (.var x₀) hbad_z,
    EnvState.ValCoherent.set_ident hB.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
      ⟨_, rfl, .pair (EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) _)
        (.bot τ₁ _)⟩⟩
  · dsimp only [EnvState.stepTo] at hnot ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar x₀ σ).symm, ↓reduceIte]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hp_c | hB_c
    · simp only [Val.containsSym, Bool.or_false] at hp_c
      have hb := hS_y₀.toRhoWF.sym_bound σ
        (fun hf => hf (.inl ⟨.var y₀, v₀, State.set_self _ _ _, hp_c⟩))
      dsimp only [EnvState.stepTo] at hb
      rwa [HLLCEnv.lookup?_set_ne (progVar_ne_symVar y₀ σ).symm] at hb
    · exact hB.toRhoWF.sym_bound σ (fun hf => hf hB_c)
  · dsimp only [EnvState.stepTo] at hA ⊢
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar x₀ A.absId).symm, ↓reduceIte]
    exact hB.toRhoWF.abs_bound A hA

private theorem EvalVal.congr_find_sym_all {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {z : Val}
    {out : Option HLLC.Val} (heval : EvalVal Ω₁ ρ₁ z out)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ z out :=
  heval.congr_find_and_sym hfind (fun σ _ => hsym σ) (fun _ _ σ _ _ => hsym σ)

private theorem StateRelEnv.swap_into_pair_fst {B_l B_r : EnvState} {x₀ y₀ : Var} {τ₀ τ₁ : Ty}
    {v₀_l v₀_r : Val} {hv₀_l hv₀_r : HLLC.Val}
    (hB_l : B_l.WF) (hB_r : B_r.WF)
    (hS_y₀_l : (B_l.stepTo (B_l.Ω.set (.var y₀) v₀_l) (B_l.ρ.set (progVar y₀) hv₀_l)).WF)
    (hne : y₀ ≠ x₀)
    (hx₀_l : B_l (.var x₀) = none) (hx₀_r : B_r (.var x₀) = none)
    (hy₀_l : B_l (.var y₀) = none) (hy₀_r : B_r (.var y₀) = none)
    (hy₀_ρ_l : B_l.ρ.lookup? (progVar y₀) = none) (hy₀_ρ_r : B_r.ρ.lookup? (progVar y₀) = none)
    (hv₀_l_bor : v₀_l.canTakeMutBor = Bool.true) (hv₀_r_bor : v₀_r.canTakeMutBor = Bool.true)
    (hv₀_r_rval : v₀_r.canBeRval = Bool.true)
    (hsz₀_l : v₀_l.sizeof = τ₀.sizeof) (hsz₀_r : v₀_r.sizeof = τ₀.sizeof)
    (hev₀_l : EvalVal B_l.Ω B_l.ρ v₀_l (some hv₀_l))
    (hev₀_r : EvalVal B_r.Ω B_r.ρ v₀_r (some hv₀_r))
    (hrel_y₀ : StateRelEnv
      (B_l.stepTo (B_l.Ω.set (.var y₀) v₀_l) (B_l.ρ.set (progVar y₀) hv₀_l))
      (B_r.stepTo (B_r.Ω.set (.var y₀) v₀_r) (B_r.ρ.set (progVar y₀) hv₀_r))) :
    (B_l.stepTo (B_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
      (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))).WF ∧
    StateRelEnv
      (B_l.stepTo (B_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
        (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁))))
      (B_r.stepTo (B_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁)))
        (B_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))) := by
  have hS_out_l := EnvState.WF.set_pair_bot_right (τ₁ := τ₁) hB_l hS_y₀_l hne hx₀_l hy₀_l hv₀_l_bor hsz₀_l hev₀_l
  refine ⟨hS_out_l, ?_⟩
  have hne_id : Ident.var y₀ ≠ .var x₀ := fun h => hne (Ident.var.inj h)
  have hne_p : progVar y₀ ≠ progVar x₀ := fun h => hne (progVar_inj.mp h)
  let w_init : Val := .pair (.bot τ₀) (.bot τ₁)
  have hx₀_y₀_l : (B_l.stepTo (B_l.Ω.set (.var y₀) v₀_l) (B_l.ρ.set (progVar y₀) hv₀_l)) (.var x₀) = none := by
    dsimp [EnvState.stepTo]; rw [State.set_ne _ _ hne_id.symm]; exact hx₀_l
  have hrel_yx := hrel_y₀.setOpt_var_of_isAnonClearable (x := x₀) (v := w_init)
    (hv? := some w_init.evalClearable) hS_y₀_l hx₀_y₀_l rfl (fun _ => rfl)
  have hS_yx_l := hS_y₀_l.setOpt_var_of_isAnonClearable (hv? := some w_init.evalClearable) hx₀_y₀_l rfl
    (fun _ => ⟨_, rfl, Val.evalValWithPrev_evalClearable _ _ rfl⟩)
  let S₁_l := B_l.stepTo (B_l.Ω.set (.var x₀) w_init) (B_l.ρ.set (progVar x₀) w_init.evalClearable)
  let S₁_r := B_r.stepTo (B_r.Ω.set (.var x₀) w_init) (B_r.ρ.set (progVar x₀) w_init.evalClearable)
  let S_in_l := S₁_l.stepTo (S₁_l.Ω.set (.var y₀) v₀_l) (S₁_l.ρ.setOpt (progVar y₀) (some hv₀_l))
  let S_in_r := S₁_r.stepTo (S₁_r.Ω.set (.var y₀) v₀_r) (S₁_r.ρ.setOpt (progVar y₀) (some hv₀_r))
  have hcomm_l : StateRelEnv
      ((B_l.stepTo (B_l.Ω.set (.var y₀) v₀_l) (B_l.ρ.set (progVar y₀) hv₀_l)).stepTo
        ((B_l.Ω.set (.var y₀) v₀_l).set (.var x₀) w_init)
        ((B_l.ρ.set (progVar y₀) hv₀_l).setOpt (progVar x₀) (some w_init.evalClearable))) S_in_l :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_yx_l
      (State.set_comm_of_ne B_l.Ω hne_id v₀_l w_init)
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hcomm_r : StateRelEnv
      ((B_r.stepTo (B_r.Ω.set (.var y₀) v₀_r) (B_r.ρ.set (progVar y₀) hv₀_r)).stepTo
        ((B_r.Ω.set (.var y₀) v₀_r).set (.var x₀) w_init)
        ((B_r.ρ.set (progVar y₀) hv₀_r).setOpt (progVar x₀) (some w_init.evalClearable))) S_in_r :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq (hrel_yx.preserves_wf hS_yx_l)
      (State.set_comm_of_ne B_r.Ω hne_id v₀_r w_init)
      (fun z => by
        dsimp [S_in_r, S₁_r, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hS_in_l : S_in_l.WF := hcomm_l.preserves_wf hS_yx_l
  have hcomm_l_inv : StateRelEnv S_in_l
      ((B_l.stepTo (B_l.Ω.set (.var y₀) v₀_l) (B_l.ρ.set (progVar y₀) hv₀_l)).stepTo
        ((B_l.Ω.set (.var y₀) v₀_l).set (.var x₀) w_init)
        ((B_l.ρ.set (progVar y₀) hv₀_l).setOpt (progVar x₀) (some w_init.evalClearable))) :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_in_l
      (State.set_comm_of_ne B_l.Ω hne_id v₀_l w_init).symm
      (fun z => by
        dsimp [S_in_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₀ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hrel_in : StateRelEnv S_in_l S_in_r := hcomm_l_inv.trans (hrel_yx.trans hcomm_r)
  let p₁ : Place := .proj (.var x₀ (.pair τ₀ τ₁)) .fst
  let h₁ : Hole := .step (.id (.var x₀)) .fst
  let Ω₂_l := B_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁))
  let Ω₂_r := B_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁))
  obtain ⟨hv_p_r?, hev_vp_r⟩ :=
    EvalHoleOrVal.exists (Ω := S₁_r.Ω) S₁_r.ρ h₁ (.bot τ₀) (fun _ hc => by cases hc)
  have hev_v_r : EvalVal S₁_r.Ω S₁_r.ρ v₀_r (some hv₀_r) :=
    hev₀_r.congr_find_sym_all
      (State.findSharedLoanVal?_set_of_isAnonClearable hB_r.uniqueLoanShr hx₀_r (v := w_init) rfl)
      (fun σ => by dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm])
  have hf_r₁ : ∀ ℓ, Ω₂_r.findSharedLoanVal? ℓ = B_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hB_r.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀_r.symm.trans hw)
      (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ])
  have hu_r₁ : Ω₂_r.UniqueLoanShr := fun ℓ =>
    (hB_r.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ]))
  have hf_r₂ : ∀ ℓ, (Ω₂_r.set (.var y₀) (.bot τ₀)).findSharedLoanVal? ℓ = B_r.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_r₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_r] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_r.symm.trans hw)
      rfl).trans (hf_r₁ ℓ)
  have hprev_r : (S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).lookup? (identToHLLC (.var x₀)) =
      some (.pair (defaultHLLCVal τ₀) (defaultHLLCVal τ₁)) := by
    change (S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).lookup? (progVar x₀) = _
    rw [HLLCEnv.lookup?_setOpt_of_ne _ hne_p.symm]
    simp [S₁_r, EnvState.stepTo, w_init, Val.evalClearable]
  have href_r : RefreshIdentEnv (Ω₂_r.set (.var y₀) (.bot τ₀)) (.var x₀)
      (S₁_r.ρ.setOpt (progVar y₀) hv_p_r?)
      ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x₀))
        (some (.pair hv₀_r (defaultHLLCVal τ₁)))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    rw [hprev_r]
    exact .pair (EvalValWithPrev.of_evalVal_some (hev₀_r.congr_find_sym_all hf_r₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm]) _)
      (.bot τ₁ _)
  have hswap_r : AssignSwapVarEnv y₀ p₁ S_in_r
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₀))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x₀))
          (some (.pair hv₀_r (defaultHLLCVal τ₁))))) :=
    .mk (by dsimp [S₁_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r)
      (.projPairFst (.sub (.base (by simp [S₁_r, EnvState.stepTo, State.inDom]))) (State.set_self _ _ _))
      (by simp [S₁_r, w_init, EnvState.lookup, State.lookup])
      rfl (by simp [S₁_r, Ω₂_r, w_init, State.update, State.lookup, State.set_set_self])
      hev_v_r hev_vp_r href_r (by simp [p₁, Place.ty, Ty.projTy, Val.sizeof])
      (by simpa [p₁, Place.ty, Ty.projTy] using hsz₀_r) (fun h => by cases h)
  obtain ⟨S₃_l, hswap_l, hrel₃⟩ := AssignSwapVarEnv.preserves_rel hS_in_l hrel_in hswap_r
    (fun _ hw => by dsimp [S_in_r, EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact hv₀_r_rval)
  obtain ⟨v_l', v_p_l', S₁_l', h_l, Ω₂_l', _, hv_p_l?', ρ₃_l,
    hS_in_eq, hS₃_eq, hfresh_l', hres_l, hlook_l, _, hupd_l, _, _, href_l, _, _, _⟩ := hswap_l.destruct
  have hΩ₁_l_eq : S₁_l'.Ω = S₁_l.Ω := by
    have her := congrArg (fun S : EnvState => S.Ω.erase (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at her
    have hy₀_S₁_l : S₁_l.Ω (.var y₀) = none := by
      dsimp [S₁_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
    rw [State.erase_set_of_none hy₀_S₁_l, State.erase_set_of_none hfresh_l'] at her
    exact her.symm
  have hv_l_eq : v_l' = v₀_l := by
    have hget := congrArg (fun S : EnvState => S.Ω (.var y₀)) hS_in_eq
    dsimp [S_in_l, EnvState.stepTo] at hget
    rw [State.set_self, State.set_self] at hget; exact (Option.some.inj hget).symm
  subst hv_l_eq
  have hρ₁_l_ne : ∀ z, z ≠ progVar y₀ → S₁_l'.ρ.lookup? z = S₁_l.ρ.lookup? z := fun z hz => by
    have hl := congrArg (fun S : EnvState => S.ρ.lookup? z) hS_in_eq
    dsimp only [S_in_l, EnvState.stepTo] at hl
    rw [HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz] at hl
    exact hl.symm
  have hh_l : h_l = h₁ := by
    rw [hΩ₁_l_eq] at hres_l
    dsimp only [p₁] at hres_l
    cases hres_l with
    | projPairFst hp_l _ =>
      cases hp_l with
      | sub hbase => cases hbase; rfl
  subst hh_l
  change S₁_l'.Ω.lookup h₁ = some v_p_l' at hlook_l
  rw [hΩ₁_l_eq] at hlook_l hupd_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  simp only [S₁_l, h₁, w_init, EnvState.stepTo, State.update, State.lookup, State.set_self, State.set_set_self,
    Option.some.injEq] at hupd_l
  have hΩ₂_l_eq : Ω₂_l' = Ω₂_l := hupd_l.symm; subst hΩ₂_l_eq
  have hf_l₁ : ∀ ℓ, Ω₂_l.findSharedLoanVal? ℓ = B_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hB_l.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀_l.symm.trans hw)
      (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_l_bor ℓ])
  have hu_l₁ : Ω₂_l.UniqueLoanShr := fun ℓ =>
    (hB_l.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_l_bor ℓ]))
  have hf_l₂ : ∀ ℓ, (Ω₂_l.set (.var y₀) (.bot τ₀)).findSharedLoanVal? ℓ = B_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_l₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_l] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₀_l.symm.trans hw)
      rfl).trans (hf_l₁ ℓ)
  have href_l_std : RefreshIdentEnv (Ω₂_l.set (.var y₀) (.bot τ₀)) (.var x₀)
      (S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?')
      ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x₀))
        (some (.pair hv₀_l (defaultHLLCVal τ₁)))) := by
    refine .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl ?_
    have hprev_l : (S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').lookup? (identToHLLC (.var x₀)) =
        some (.pair (defaultHLLCVal τ₀) (defaultHLLCVal τ₁)) := by
      change (S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').lookup? (progVar x₀) = _
      rw [HLLCEnv.lookup?_setOpt_of_ne _ hne_p.symm, hρ₁_l_ne _ hne_p.symm]
      simp [S₁_l, EnvState.stepTo, w_init, Val.evalClearable]
    rw [hprev_l]
    exact .pair (EvalValWithPrev.of_evalVal_some (hev₀_l.congr_find_sym_all hf_l₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₀ σ).symm,
        hρ₁_l_ne _ (progVar_ne_symVar y₀ σ).symm]
      dsimp [S₁_l, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm]) _)
      (.bot τ₁ _)
  cases href_l.det href_l_std
  subst hS₃_eq
  let S_out_l := B_l.stepTo Ω₂_l (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))
  let S_out_r := B_r.stepTo Ω₂_r (B_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))
  have hy₀_out_l : S_out_l (.var y₀) = none := by
    dsimp [S_out_l, Ω₂_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_l
  have hy₀_out_r : S_out_r (.var y₀) = none := by
    dsimp [S_out_r, Ω₂_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₀_r
  have h_eq_l : StateRelEnv (S_out_l.set (.var y₀) (.bot τ₀))
      (S₁_l'.stepTo (Ω₂_l.set (.var y₀) (.bot τ₀))
        ((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').setOpt (identToHLLC (.var x₀))
          (some (.pair hv₀_l (defaultHLLCVal τ₁))))) :=
    StateRelEnv.envEquiv_at_bot_right (hS_out_l.set_var_bot hy₀_out_l τ₀) (State.set_self _ _ _)
      fun z hz => by
        change (((S₁_l'.ρ.setOpt (progVar y₀) hv_p_l?').set (progVar x₀)
          (.pair hv₀_l (defaultHLLCVal τ₁))).lookup? z) =
          (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁))).lookup? z
        by_cases hzx : z = progVar x₀
        · subst hzx; simp
        · rw [HLLCEnv.lookup?_set_ne hzx, HLLCEnv.lookup?_set_ne hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz, hρ₁_l_ne z hz]
          dsimp [S₁_l, EnvState.stepTo]; exact HLLCEnv.lookup?_set_ne hzx
  have hS₃_r_wf := (h_eq_l.trans hrel₃).preserves_wf (hS_out_l.set_var_bot hy₀_out_l τ₀)
  have h_eq_r : StateRelEnv
      (S₁_r.stepTo (Ω₂_r.set (.var y₀) (.bot τ₀))
        ((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).setOpt (identToHLLC (.var x₀))
          (some (.pair hv₀_r (defaultHLLCVal τ₁)))))
      (S_out_r.set (.var y₀) (.bot τ₀)) :=
    StateRelEnv.envEquiv_at_bot_right hS₃_r_wf (State.set_self _ _ _)
      fun z hz => by
        change (B_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁))).lookup? z =
          (((S₁_r.ρ.setOpt (progVar y₀) hv_p_r?).set (progVar x₀)
            (.pair hv₀_r (defaultHLLCVal τ₁))).lookup? z)
        by_cases hzx : z = progVar x₀
        · subst hzx; simp
        · rw [HLLCEnv.lookup?_set_ne hzx, HLLCEnv.lookup?_set_ne hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz]
          dsimp [S₁_r, EnvState.stepTo]; exact (HLLCEnv.lookup?_set_ne hzx).symm
  exact StateRelEnv.of_set_var_bot hS_out_l hy₀_out_l hy₀_out_r
    (by dsimp [S_out_l, EnvState.stepTo]; simp [hne_p, hy₀_ρ_l])
    (by dsimp [S_out_r, EnvState.stepTo]; simp [hne_p, hy₀_ρ_r])
    (h_eq_l.trans (hrel₃.trans h_eq_r))

private theorem StateRelEnv.swap_into_pair_snd {C_l C_r : EnvState} {x₀ y₁ : Var} {τ₀ τ₁ : Ty}
    {v₀_l v₀_r v₁_l v₁_r : Val} {hv₀_l hv₀_r hv₁_l hv₁_r : HLLC.Val}
    (hC_l : C_l.WF) (hC_r : C_r.WF)
    (hS_out_l : (C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l v₁_l))
      (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l))).WF)
    (hS_in_l : ((C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
      (C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))).stepTo
      ((C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁))).set (.var y₁) v₁_l)
      ((C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁))).setOpt (progVar y₁) (some hv₁_l))).WF)
    (hne : y₁ ≠ x₀)
    (hx₀_l : C_l (.var x₀) = none) (hx₀_r : C_r (.var x₀) = none)
    (hy₁_l : C_l (.var y₁) = none) (hy₁_r : C_r (.var y₁) = none)
    (hy₁_ρ_l : C_l.ρ.lookup? (progVar y₁) = none) (hy₁_ρ_r : C_r.ρ.lookup? (progVar y₁) = none)
    (hv₀_l_bor : v₀_l.canTakeMutBor = Bool.true) (hv₀_r_bor : v₀_r.canTakeMutBor = Bool.true)
    (hv₁_l_bor : v₁_l.canTakeMutBor = Bool.true) (hv₁_r_bor : v₁_r.canTakeMutBor = Bool.true)
    (hv₁_r_rval : v₁_r.canBeRval = Bool.true)
    (hsz₀_r : v₀_r.sizeof = τ₀.sizeof) (hsz₁_r : v₁_r.sizeof = τ₁.sizeof)
    (hev₀_l : EvalVal C_l.Ω C_l.ρ v₀_l (some hv₀_l)) (hev₀_r : EvalVal C_r.Ω C_r.ρ v₀_r (some hv₀_r))
    (hev₁_l : EvalVal C_l.Ω C_l.ρ v₁_l (some hv₁_l)) (hev₁_r : EvalVal C_r.Ω C_r.ρ v₁_r (some hv₁_r))
    (hrel_in : StateRelEnv
      ((C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
        (C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))).stepTo
        ((C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁))).set (.var y₁) v₁_l)
        ((C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁))).setOpt (progVar y₁) (some hv₁_l)))
      ((C_r.stepTo (C_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁)))
        (C_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))).stepTo
        ((C_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁))).set (.var y₁) v₁_r)
        ((C_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁))).setOpt (progVar y₁) (some hv₁_r)))) :
    StateRelEnv
      (C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l v₁_l)) (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l)))
      (C_r.stepTo (C_r.Ω.set (.var x₀) (.pair v₀_r v₁_r)) (C_r.ρ.set (progVar x₀) (.pair hv₀_r hv₁_r))) := by
  have hne_id : Ident.var y₁ ≠ .var x₀ := fun h => hne (Ident.var.inj h)
  have hne_p : progVar y₁ ≠ progVar x₀ := fun h => hne (progVar_inj.mp h)
  let S₁_l := C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
    (C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))
  let S₁_r := C_r.stepTo (C_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁)))
    (C_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))
  let S_in_l := S₁_l.stepTo (S₁_l.Ω.set (.var y₁) v₁_l) (S₁_l.ρ.setOpt (progVar y₁) (some hv₁_l))
  let S_in_r := S₁_r.stepTo (S₁_r.Ω.set (.var y₁) v₁_r) (S₁_r.ρ.setOpt (progVar y₁) (some hv₁_r))
  let p₂ : Place := .proj (.var x₀ (.pair τ₀ τ₁)) .snd
  let h₂ : Hole := .step (.id (.var x₀)) .snd
  let Ω₂_l := C_l.Ω.set (.var x₀) (.pair v₀_l v₁_l)
  let Ω₂_r := C_r.Ω.set (.var x₀) (.pair v₀_r v₁_r)
  obtain ⟨hv_p_r?, hev_vp_r⟩ :=
    EvalHoleOrVal.exists (Ω := S₁_r.Ω) S₁_r.ρ h₂ (.bot τ₁) (fun _ hc => by cases hc)
  have hev_v_r : EvalVal S₁_r.Ω S₁_r.ρ v₁_r (some hv₁_r) :=
    hev₁_r.congr_find_sym_all
      (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hC_r.uniqueLoanShr ℓ)
        (fun _ hw => by cases hx₀_r.symm.trans hw)
        (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ]))
      (fun σ => by dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm])
  have hf_r₁ : ∀ ℓ, Ω₂_r.findSharedLoanVal? ℓ = C_r.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hC_r.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀_r.symm.trans hw)
      (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ,
        Val.containsLoanShr_false_of_canTakeMutBor hv₁_r_bor ℓ])
  have hu_r₁ : Ω₂_r.UniqueLoanShr := fun ℓ =>
    (hC_r.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ,
          Val.containsLoanShr_false_of_canTakeMutBor hv₁_r_bor ℓ]))
  have hf_r₂ : ∀ ℓ, (Ω₂_r.set (.var y₁) (.bot τ₁)).findSharedLoanVal? ℓ = C_r.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_r₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_r] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₁_r.symm.trans hw)
      rfl).trans (hf_r₁ ℓ)
  have hsym_r₂ : ∀ {u hv?}, EvalVal C_r.Ω C_r.ρ u hv? →
      EvalVal (Ω₂_r.set (.var y₁) (.bot τ₁)) (S₁_r.ρ.setOpt (progVar y₁) hv_p_r?) u hv? :=
    fun hev => hev.congr_find_sym_all hf_r₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₁ σ).symm]
      dsimp [S₁_r, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm]
  have href_r : RefreshIdentEnv (Ω₂_r.set (.var y₁) (.bot τ₁)) (.var x₀)
      (S₁_r.ρ.setOpt (progVar y₁) hv_p_r?)
      ((S₁_r.ρ.setOpt (progVar y₁) hv_p_r?).setOpt (identToHLLC (.var x₀)) (some (.pair hv₀_r hv₁_r))) :=
    .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl
      (EvalValWithPrev.of_evalVal_some (.pair (hsym_r₂ hev₀_r) (hsym_r₂ hev₁_r)) _)
  have hswap_r : AssignSwapVarEnv y₁ p₂ S_in_r
      (S₁_r.stepTo (Ω₂_r.set (.var y₁) (.bot τ₁))
        ((S₁_r.ρ.setOpt (progVar y₁) hv_p_r?).setOpt (identToHLLC (.var x₀)) (some (.pair hv₀_r hv₁_r)))) :=
    .mk (by dsimp [S₁_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₁_r)
      (.projPairSnd (.sub (.base (by simp [S₁_r, EnvState.stepTo, State.inDom])))
        (State.set_self _ _ _) (by simpa [Place.ty, Ty.fstSize] using hsz₀_r))
      (by simp [S₁_r, EnvState.lookup, State.lookup])
      rfl (by simp [S₁_r, Ω₂_r, State.update, State.lookup, State.set_set_self])
      hev_v_r hev_vp_r href_r (by simp [p₂, Place.ty, Ty.projTy, Val.sizeof])
      (by simpa [p₂, Place.ty, Ty.projTy] using hsz₁_r) (fun h => by cases h)
  obtain ⟨S₃_l, hswap_l, hrel₃⟩ := AssignSwapVarEnv.preserves_rel hS_in_l hrel_in hswap_r
    (fun _ hw => by dsimp [S_in_r, EnvState.stepTo] at hw; rw [State.set_self] at hw; cases hw; exact hv₁_r_rval)
  obtain ⟨v_l', v_p_l', S₁_l', h_l, Ω₂_l', _, hv_p_l?', ρ₃_l,
    hS_in_eq, hS₃_eq, hfresh_l', hres_l, hlook_l, _, hupd_l, _, _, href_l, _, _, _⟩ := hswap_l.destruct
  have hΩ₁_l_eq : S₁_l'.Ω = S₁_l.Ω := by
    have her := congrArg (fun S : EnvState => S.Ω.erase (.var y₁)) hS_in_eq
    dsimp [EnvState.stepTo] at her
    have hy₁_S₁_l : (C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁))) (.var y₁) = none := by
      rw [State.set_ne _ _ hne_id]; exact hy₁_l
    rw [State.erase_set_of_none hy₁_S₁_l, State.erase_set_of_none hfresh_l'] at her
    exact her.symm
  have hv_l_eq : v_l' = v₁_l := by
    have hget := congrArg (fun S : EnvState => S.Ω (.var y₁)) hS_in_eq
    dsimp [EnvState.stepTo] at hget
    rw [State.set_self, State.set_self] at hget; exact (Option.some.inj hget).symm
  subst hv_l_eq
  have hρ₁_l_ne : ∀ z, z ≠ progVar y₁ → S₁_l'.ρ.lookup? z = S₁_l.ρ.lookup? z := fun z hz => by
    have hl := congrArg (fun S : EnvState => S.ρ.lookup? z) hS_in_eq
    dsimp only [EnvState.stepTo] at hl
    rw [HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz] at hl
    exact hl.symm
  have hh_l : h_l = h₂ := by
    rw [hΩ₁_l_eq] at hres_l
    dsimp only [p₂] at hres_l
    cases hres_l with
    | projPairSnd hp_l _ _ =>
      cases hp_l with
      | sub hbase => cases hbase; rfl
  subst hh_l
  change S₁_l'.Ω.lookup h₂ = some v_p_l' at hlook_l
  rw [hΩ₁_l_eq] at hlook_l hupd_l
  simp only [S₁_l, h₂, EnvState.stepTo, State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  simp only [S₁_l, h₂, EnvState.stepTo, State.update, State.lookup, State.set_self, State.set_set_self,
    Option.some.injEq] at hupd_l
  have hΩ₂_l_eq : Ω₂_l' = Ω₂_l := hupd_l.symm; subst hΩ₂_l_eq
  have hf_l₁ : ∀ ℓ, Ω₂_l.findSharedLoanVal? ℓ = C_l.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hC_l.uniqueLoanShr ℓ)
      (fun _ hw => by cases hx₀_l.symm.trans hw)
      (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_l_bor ℓ,
        Val.containsLoanShr_false_of_canTakeMutBor hv₁_l_bor ℓ])
  have hu_l₁ : Ω₂_l.UniqueLoanShr := fun ℓ =>
    (hC_l.uniqueLoanShr ℓ).of_set_zero_general (.var x₀)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false
        (by simp [Val.containsLoanShr, Val.containsLoanShr_false_of_canTakeMutBor hv₀_l_bor ℓ,
          Val.containsLoanShr_false_of_canTakeMutBor hv₁_l_bor ℓ]))
  have hf_l₂ : ∀ ℓ, (Ω₂_l.set (.var y₁) (.bot τ₁)).findSharedLoanVal? ℓ = C_l.Ω.findSharedLoanVal? ℓ :=
    fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hu_l₁ ℓ)
      (fun _ hw => by dsimp [Ω₂_l] at hw; rw [State.set_ne _ _ hne_id] at hw; cases hy₁_l.symm.trans hw)
      rfl).trans (hf_l₁ ℓ)
  have hsym_l₂ : ∀ {u hv?}, EvalVal C_l.Ω C_l.ρ u hv? →
      EvalVal (Ω₂_l.set (.var y₁) (.bot τ₁)) (S₁_l'.ρ.setOpt (progVar y₁) hv_p_l?') u hv? :=
    fun hev => hev.congr_find_sym_all hf_l₂ fun σ => by
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar y₁ σ).symm,
        hρ₁_l_ne _ (progVar_ne_symVar y₁ σ).symm]
      dsimp [S₁_l, EnvState.stepTo]; simp [(progVar_ne_symVar x₀ σ).symm]
  have href_l_std : RefreshIdentEnv (Ω₂_l.set (.var y₁) (.bot τ₁)) (.var x₀)
      (S₁_l'.ρ.setOpt (progVar y₁) hv_p_l?')
      ((S₁_l'.ρ.setOpt (progVar y₁) hv_p_l?').setOpt (identToHLLC (.var x₀)) (some (.pair hv₀_l hv₁_l))) :=
    .active (by rw [State.set_ne _ _ hne_id.symm]; exact State.set_self _ _ _) rfl
      (EvalValWithPrev.of_evalVal_some (.pair (hsym_l₂ hev₀_l) (hsym_l₂ hev₁_l)) _)
  cases href_l.det href_l_std
  subst hS₃_eq
  let S_out_l := C_l.stepTo Ω₂_l (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l))
  let S_out_r := C_r.stepTo Ω₂_r (C_r.ρ.set (progVar x₀) (.pair hv₀_r hv₁_r))
  have hy₁_out_l : S_out_l (.var y₁) = none := by
    dsimp [S_out_l, Ω₂_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₁_l
  have hy₁_out_r : S_out_r (.var y₁) = none := by
    dsimp [S_out_r, Ω₂_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_id]; exact hy₁_r
  have h_eq_l : StateRelEnv (S_out_l.set (.var y₁) (.bot τ₁))
      (S₁_l'.stepTo (Ω₂_l.set (.var y₁) (.bot τ₁))
        ((S₁_l'.ρ.setOpt (progVar y₁) hv_p_l?').setOpt (identToHLLC (.var x₀)) (some (.pair hv₀_l hv₁_l)))) :=
    StateRelEnv.envEquiv_at_bot_right (hS_out_l.set_var_bot hy₁_out_l τ₁) (State.set_self _ _ _)
      fun z hz => by
        change (((S₁_l'.ρ.setOpt (progVar y₁) hv_p_l?').set (progVar x₀) (.pair hv₀_l hv₁_l)).lookup? z) =
          (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l)).lookup? z
        by_cases hzx : z = progVar x₀
        · subst hzx; simp
        · rw [HLLCEnv.lookup?_set_ne hzx, HLLCEnv.lookup?_set_ne hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz, hρ₁_l_ne z hz]
          dsimp [S₁_l, EnvState.stepTo]; exact HLLCEnv.lookup?_set_ne hzx
  have hS₃_r_wf := (h_eq_l.trans hrel₃).preserves_wf (hS_out_l.set_var_bot hy₁_out_l τ₁)
  have h_eq_r : StateRelEnv
      (S₁_r.stepTo (Ω₂_r.set (.var y₁) (.bot τ₁))
        ((S₁_r.ρ.setOpt (progVar y₁) hv_p_r?).setOpt (identToHLLC (.var x₀)) (some (.pair hv₀_r hv₁_r))))
      (S_out_r.set (.var y₁) (.bot τ₁)) :=
    StateRelEnv.envEquiv_at_bot_right hS₃_r_wf (State.set_self _ _ _)
      fun z hz => by
        change (C_r.ρ.set (progVar x₀) (.pair hv₀_r hv₁_r)).lookup? z =
          (((S₁_r.ρ.setOpt (progVar y₁) hv_p_r?).set (progVar x₀) (.pair hv₀_r hv₁_r)).lookup? z)
        by_cases hzx : z = progVar x₀
        · subst hzx; simp
        · rw [HLLCEnv.lookup?_set_ne hzx, HLLCEnv.lookup?_set_ne hzx,
            HLLCEnv.lookup?_setOpt_of_ne _ hz]
          dsimp [S₁_r, EnvState.stepTo]; exact (HLLCEnv.lookup?_set_ne hzx).symm
  exact StateRelEnv.of_set_var_bot hS_out_l hy₁_out_l hy₁_out_r
    (by dsimp [S_out_l, EnvState.stepTo]; simp [hne_p, hy₁_ρ_l])
    (by dsimp [S_out_r, EnvState.stepTo]; simp [hne_p, hy₁_ρ_r])
    (h_eq_l.trans (hrel₃.trans h_eq_r))

private theorem StateRelEnv.double_swap {C_l C_r : EnvState} {x₀ y₀ y₁ : Var} {τ₀ τ₁ : Ty}
    {v₀_l v₀_r v₁_l v₁_r : Val} {hv₀_l hv₀_r hv₁_l hv₁_r : HLLC.Val}
    (hC_l : C_l.WF) (hC_r : C_r.WF)
    (hS_y₁_l : (C_l.stepTo (C_l.Ω.set (.var y₁) v₁_l) (C_l.ρ.set (progVar y₁) hv₁_l)).WF)
    (hS_y₁_r : (C_r.stepTo (C_r.Ω.set (.var y₁) v₁_r) (C_r.ρ.set (progVar y₁) hv₁_r)).WF)
    (hS_both_l : ((C_l.stepTo (C_l.Ω.set (.var y₁) v₁_l) (C_l.ρ.set (progVar y₁) hv₁_l)).stepTo
      ((C_l.Ω.set (.var y₁) v₁_l).set (.var y₀) v₀_l)
      ((C_l.ρ.set (progVar y₁) hv₁_l).set (progVar y₀) hv₀_l)).WF)
    (hS_out_l : (C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l v₁_l))
      (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l))).WF)
    (hne_y₀_x₀ : y₀ ≠ x₀) (hne_y₁_x₀ : y₁ ≠ x₀) (hne_y₀_y₁ : y₀ ≠ y₁)
    (hx₀_l : C_l (.var x₀) = none) (hx₀_r : C_r (.var x₀) = none)
    (hy₀_l : C_l (.var y₀) = none) (hy₀_r : C_r (.var y₀) = none)
    (hy₁_l : C_l (.var y₁) = none) (hy₁_r : C_r (.var y₁) = none)
    (hy₀_ρ_l : C_l.ρ.lookup? (progVar y₀) = none) (hy₀_ρ_r : C_r.ρ.lookup? (progVar y₀) = none)
    (hy₁_ρ_l : C_l.ρ.lookup? (progVar y₁) = none) (hy₁_ρ_r : C_r.ρ.lookup? (progVar y₁) = none)
    (hv₀_l_bor : v₀_l.canTakeMutBor = Bool.true) (hv₀_r_bor : v₀_r.canTakeMutBor = Bool.true)
    (hv₁_l_bor : v₁_l.canTakeMutBor = Bool.true) (hv₁_r_bor : v₁_r.canTakeMutBor = Bool.true)
    (hv₀_r_rval : v₀_r.canBeRval = Bool.true) (hv₁_r_rval : v₁_r.canBeRval = Bool.true)
    (hsz₀_l : v₀_l.sizeof = τ₀.sizeof) (hsz₀_r : v₀_r.sizeof = τ₀.sizeof)
    (hsz₁_r : v₁_r.sizeof = τ₁.sizeof)
    (hev₀_l : EvalVal C_l.Ω C_l.ρ v₀_l (some hv₀_l)) (hev₀_r : EvalVal C_r.Ω C_r.ρ v₀_r (some hv₀_r))
    (hev₁_l : EvalVal C_l.Ω C_l.ρ v₁_l (some hv₁_l)) (hev₁_r : EvalVal C_r.Ω C_r.ρ v₁_r (some hv₁_r))
    (hrel_both : StateRelEnv
      ((C_l.stepTo (C_l.Ω.set (.var y₁) v₁_l) (C_l.ρ.set (progVar y₁) hv₁_l)).stepTo
        ((C_l.Ω.set (.var y₁) v₁_l).set (.var y₀) v₀_l)
        ((C_l.ρ.set (progVar y₁) hv₁_l).set (progVar y₀) hv₀_l))
      ((C_r.stepTo (C_r.Ω.set (.var y₁) v₁_r) (C_r.ρ.set (progVar y₁) hv₁_r)).stepTo
        ((C_r.Ω.set (.var y₁) v₁_r).set (.var y₀) v₀_r)
        ((C_r.ρ.set (progVar y₁) hv₁_r).set (progVar y₀) hv₀_r))) :
    StateRelEnv
      (C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l v₁_l)) (C_l.ρ.set (progVar x₀) (.pair hv₀_l hv₁_l)))
      (C_r.stepTo (C_r.Ω.set (.var x₀) (.pair v₀_r v₁_r)) (C_r.ρ.set (progVar x₀) (.pair hv₀_r hv₁_r))) := by
  have hne_y₁x₀_id : Ident.var y₁ ≠ .var x₀ := fun h => hne_y₁_x₀ (Ident.var.inj h)
  have hne_y₀y₁_id : Ident.var y₀ ≠ .var y₁ := fun h => hne_y₀_y₁ (Ident.var.inj h)
  have hne_y₀y₁_p : progVar y₀ ≠ progVar y₁ := fun h => hne_y₀_y₁ (progVar_inj.mp h)
  let B_l := C_l.stepTo (C_l.Ω.set (.var y₁) v₁_l) (C_l.ρ.set (progVar y₁) hv₁_l)
  let B_r := C_r.stepTo (C_r.Ω.set (.var y₁) v₁_r) (C_r.ρ.set (progVar y₁) hv₁_r)
  have hev₀_B_l : EvalVal B_l.Ω B_l.ρ v₀_l (some hv₀_l) :=
    hev₀_l.congr_find_sym_all
      (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hC_l.uniqueLoanShr ℓ)
        (fun _ hw => by cases hy₁_l.symm.trans hw) (Val.containsLoanShr_false_of_canTakeMutBor hv₁_l_bor ℓ))
      (fun σ => by dsimp [B_l, EnvState.stepTo]; simp [(progVar_ne_symVar y₁ σ).symm])
  have hev₀_B_r : EvalVal B_r.Ω B_r.ρ v₀_r (some hv₀_r) :=
    hev₀_r.congr_find_sym_all
      (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hC_r.uniqueLoanShr ℓ)
        (fun _ hw => by cases hy₁_r.symm.trans hw) (Val.containsLoanShr_false_of_canTakeMutBor hv₁_r_bor ℓ))
      (fun σ => by dsimp [B_r, EnvState.stepTo]; simp [(progVar_ne_symVar y₁ σ).symm])
  obtain ⟨hB_x₀_wf, hrel_B_x₀⟩ := StateRelEnv.swap_into_pair_fst (B_l := B_l) (B_r := B_r)
    (x₀ := x₀) (y₀ := y₀) (τ₀ := τ₀) (τ₁ := τ₁)
    hS_y₁_l hS_y₁_r hS_both_l hne_y₀_x₀
    (by dsimp [B_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_y₁x₀_id.symm]; exact hx₀_l)
    (by dsimp [B_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_y₁x₀_id.symm]; exact hx₀_r)
    (by dsimp [B_l, EnvState.stepTo]; rw [State.set_ne _ _ hne_y₀y₁_id]; exact hy₀_l)
    (by dsimp [B_r, EnvState.stepTo]; rw [State.set_ne _ _ hne_y₀y₁_id]; exact hy₀_r)
    (by dsimp [B_l, EnvState.stepTo]; simp [hne_y₀y₁_p, hy₀_ρ_l])
    (by dsimp [B_r, EnvState.stepTo]; simp [hne_y₀y₁_p, hy₀_ρ_r])
    hv₀_l_bor hv₀_r_bor hv₀_r_rval hsz₀_l hsz₀_r hev₀_B_l hev₀_B_r hrel_both
  let S₁_l := C_l.stepTo (C_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
    (C_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))
  let S₁_r := C_r.stepTo (C_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁)))
    (C_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))
  let S_in2_l := S₁_l.stepTo (S₁_l.Ω.set (.var y₁) v₁_l) (S₁_l.ρ.setOpt (progVar y₁) (some hv₁_l))
  let S_in2_r := S₁_r.stepTo (S₁_r.Ω.set (.var y₁) v₁_r) (S₁_r.ρ.setOpt (progVar y₁) (some hv₁_r))
  have hcomm_l : StateRelEnv
      (B_l.stepTo (B_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
        (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))) S_in2_l :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hB_x₀_wf
      (State.set_comm_of_ne C_l.Ω hne_y₁x₀_id v₁_l _)
      (fun z => by
        dsimp [B_l, S_in2_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        have hne_p : progVar y₁ ≠ progVar x₀ := fun h => hne_y₁_x₀ (progVar_inj.mp h)
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₁ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hcomm_r : StateRelEnv
      (B_r.stepTo (B_r.Ω.set (.var x₀) (.pair v₀_r (.bot τ₁)))
        (B_r.ρ.set (progVar x₀) (.pair hv₀_r (defaultHLLCVal τ₁)))) S_in2_r :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq (hrel_B_x₀.preserves_wf hB_x₀_wf)
      (State.set_comm_of_ne C_r.Ω hne_y₁x₀_id v₁_r _)
      (fun z => by
        dsimp [B_r, S_in2_r, S₁_r, EnvState.stepTo, HLLCEnv.setOpt]
        have hne_p : progVar y₁ ≠ progVar x₀ := fun h => hne_y₁_x₀ (progVar_inj.mp h)
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₁ <;>
          simp_all [HLLCEnv.lookup?_set])
  have hS_in2_l : S_in2_l.WF := hcomm_l.preserves_wf hB_x₀_wf
  have hcomm_l_inv : StateRelEnv S_in2_l
      (B_l.stepTo (B_l.Ω.set (.var x₀) (.pair v₀_l (.bot τ₁)))
        (B_l.ρ.set (progVar x₀) (.pair hv₀_l (defaultHLLCVal τ₁)))) :=
    StateRelEnv.envEquiv_of_wf_lookup?_eq hS_in2_l
      (State.set_comm_of_ne C_l.Ω hne_y₁x₀_id v₁_l _).symm
      (fun z => by
        dsimp [B_l, S_in2_l, S₁_l, EnvState.stepTo, HLLCEnv.setOpt]
        have hne_p : progVar y₁ ≠ progVar x₀ := fun h => hne_y₁_x₀ (progVar_inj.mp h)
        by_cases hz₁ : z = progVar x₀ <;> by_cases hz₂ : z = progVar y₁ <;>
          simp_all [HLLCEnv.lookup?_set])
  exact StateRelEnv.swap_into_pair_snd hC_l hC_r hS_out_l hS_in2_l hne_y₁_x₀
    hx₀_l hx₀_r hy₁_l hy₁_r hy₁_ρ_l hy₁_ρ_r
    hv₀_l_bor hv₀_r_bor hv₁_l_bor hv₁_r_bor hv₁_r_rval
    hsz₀_r hsz₁_r hev₀_l hev₀_r hev₁_l hev₁_r
    (hcomm_l_inv.trans (hrel_B_x₀.trans hcomm_r))

/-! ### Symbolic Rvalue Inversion Helpers -/

private theorem StateRelEnv.set_fresh_symVar_right {S : EnvState} (hS : S.WF) {σ' : SymId}
    (hfresh : S.FreshSym σ') (w : HLLC.Val) :
    StateRelEnv S (S.stepTo S.Ω (S.ρ.set (symVar σ') w)) := by
  refine StateRelEnv.envEquiv
    (fun σ hnot => let ⟨hv, h⟩ := hS.sym_bound σ hnot
      have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hnot (he ▸ hfresh)
      ⟨hv, h, by simp [HLLCEnv.lookup?_set, hne, h]⟩)
    (fun A hA => let ⟨x₀, b₀, h⟩ := hS.abs_bound A hA
      ⟨x₀, b₀, x₀, b₀, h, by simp [HLLCEnv.lookup?_set, (symVar_ne_backVar σ' A.absId).symm, h], .refl _⟩)
    (fun id z hid hnb => let ⟨hv₀, h, hev⟩ := hS.val_coherent id z hid hnb
      ⟨hv₀, hv₀, h, by simp [HLLCEnv.lookup?_set, identToHLLC_ne_symVar id σ', h],
        ValLiveAgree.of_evalValWithPrev hev⟩)
    (fun idx => by simp [HLLCEnv.lookup?_set, (symVar_ne_tmpVar σ' idx).symm])

private theorem ValLiveAgree.eq_of_isPlainVal {w : Val} {hv₀ hv₁ : HLLC.Val}
    (hp : w.isPlainVal = Bool.true) (h : ValLiveAgree w hv₀ hv₁) : hv₀ = hv₁ := by
  induction h with
  | lit _ _ | sym _ _ _ | borrowShr _ _ _ | borrowRes _ _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    rw [ih₀ hp.1, ih₁ hp.2]
  | left _ _ ih | right _ _ ih => rw [ih hp]
  | borrowMut _ _ _ | loanShr _ _ _ | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ =>
    simp [Val.isPlainVal] at hp

private theorem not_isPlainVal_of_update_rootIdent {Ω Ω₁ : State} {h : Hole} {z w_b : Val} {id₀ : Ident}
    (hr : h.rootIdent? = some id₀) (hz : z.isPlainVal = Bool.false)
    (hupd : Ω.update h z = some Ω₁) (hlook : Ω₁ id₀ = some w_b) :
    w_b.isPlainVal = Bool.false := by
  induction h generalizing z Ω₁ with
  | id i =>
    cases hr; simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rw [State.set_self] at hlook; cases hlook; exact hz
  | abs _ _ => cases hr
  | step h' δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;>
      exact ih hr (by simp [Val.isPlainVal, hz]) hupd hlook

private theorem bindValSymsEnv_lookup?_progVar (w : Val) (hw : HLLC.Val) (ρ : HLLCEnv) (x : Var) :
    (bindValSymsEnv w hw ρ).lookup? (progVar x) = ρ.lookup? (progVar x) := by
  induction w generalizing hw ρ with
  | sym σ _ => simp [bindValSymsEnv, progVar_ne_symVar]
  | pair v₀ v₁ ih₀ ih₁ => cases hw <;> simp [bindValSymsEnv, ih₁, ih₀]
  | left v _ ih | right v _ ih => cases hw <;> exact ih _ _
  | borrowMut _ v ih | loanShr _ v ih => exact ih hw ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem ToAbsEnv.lookup?_progVar {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ₁ ρ_out : HLLCEnv} {idx : Nat} (hto : ToAbsEnv e_u w As ρ₁ idx ρ_out) (x : Var) :
    ρ_out.lookup? (progVar x) = ρ₁.lookup? (progVar x) := by
  induction hto with
  | empty _ => rfl
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ =>
    simp [HLLCEnv.lookup?_set, progVar_ne_backVar]
  | sharedLoan a _ _ _ =>
    simp [applyToAbsSharedLoanEnv, HLLCEnv.lookup?_set, progVar_ne_backVar]
  | mutBorrow a _ _ _ _ _ _ =>
    simp [applyToAbsMutBorrowEnv, HLLCEnv.lookup?_set, progVar_ne_backVar]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr => exact ihr.trans ihl

private theorem StateRelEnv.lookup?_progVar_eq_of_isPlainVal {S_a S_b : EnvState}
    (hrel : StateRelEnv S_a S_b) {x : Var} {w_b : Val}
    (hlook_b : S_b.Ω (.var x) = some w_b) (hp_b : w_b.isPlainVal = Bool.true) :
    S_b.ρ.lookup? (progVar x) = S_a.ρ.lookup? (progVar x) := by
  induction hrel generalizing w_b with
  | refl _ => rfl
  | envEquiv _ _ hlive _ =>
    have hnb : w_b.isBot = Bool.false := by
      cases w_b <;> simp_all [Val.isPlainVal, Val.isBot]
    obtain ⟨hv₀, hv₁, hl₀, hl₁, hag⟩ := hlive (.var x) w_b hlook_b hnb
    dsimp [identToHLLC] at hl₀ hl₁ ⊢
    rw [hl₀, hl₁, ValLiveAgree.eq_of_isPlainVal hp_b hag]
  | @trans _ _ _ _ h₁₂ ih₀₁ ih₁₂ =>
    obtain ⟨w₁, hlook₁, href₁⟩ := h₁₂.lookup_refinesAtHole (h := .id (.var x)) rfl rfl hlook_b
    exact (ih₁₂ hlook_b hp_b).trans (ih₀₁ hlook₁ (href₁.2.2.2.2.2.1 hp_b).1)
  | toSymbolic _ _ _ _ _ _ _ =>
    simp [EnvState.stepTo, HLLCEnv.lookup?_set, progVar_ne_symVar]
  | @moveValue _ Ω₁ h v u _ _ _ _ _ _ _ hupd _ _ href _ _ _ =>
    have hlook₁ : Ω₁ (.var x) = some w_b := by
      dsimp [EnvState.stepTo] at hlook_b
      rwa [State.set_ne Ω₁ v (fun hc : Ident.var x = .unnamed u => Ident.noConfusion hc)] at hlook_b
    have hne_root : h.rootIdent? ≠ some (.var x) := fun hr => by
      have hf := not_isPlainVal_of_update_rootIdent hr rfl hupd hlook₁
      rw [hp_b] at hf; cases hf
    cases href with
    | noneRoot _ => simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u)]
    | someRoot hr href_id =>
      have hne_id : identToHLLC _ ≠ progVar x := fun e =>
        hne_root (hr.trans (congrArg some (identToHLLC_inj.mp e)))
      cases href_id <;>
        simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ hne_id.symm,
          HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u)]
  | toAbs _ _ hto _ _ =>
    exact (hto.lookup?_progVar x).trans (by simp [HLLCEnv.lookup?_erase, progVar_ne_anonVar])
  | mergeAbs _ _ _ hm _ _ _ _ _ =>
    cases hm with | mk _ =>
    simp [EnvState.stepTo, applyMergeAbsHLLC, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, progVar_ne_backVar]
  | clearAbs _ _ _ =>
    simp [EnvState.stepTo, HLLCEnv.lookup?_erase, progVar_ne_backVar]
  | @freshMutLoan S_l Ω₁ h v ℓ τ u hv? _ _ _ hupd _ _ href _ _ _ _ =>
    have hlook₁ : Ω₁ (.var x) = some w_b := by
      dsimp [EnvState.stepTo] at hlook_b
      rwa [State.set_ne Ω₁ (.borrowMut ℓ v) (fun hc : Ident.var x = .unnamed u => Ident.noConfusion hc)] at hlook_b
    have hne_root : h.rootIdent? ≠ some (.var x) := fun hr => by
      have hf := not_isPlainVal_of_update_rootIdent hr rfl hupd hlook₁
      rw [hp_b] at hf; cases hf
    have hinit_eq : (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)).lookup? (progVar x) =
        S_l.ρ.lookup? (progVar x) := by
      cases h with
      | id id₀ =>
        have hne_id : identToHLLC id₀ ≠ progVar x := fun e =>
          hne_root (congrArg some (identToHLLC_inj.mp e))
        simp only [initFreshMutLoanRootEnv]
        cases v.isBot <;> simp [HLLCEnv.lookup?_set, hne_id.symm,
          HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u)]
      | abs _ _ | step _ _ =>
        simp [initFreshMutLoanRootEnv, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u)]
    cases href with
    | noneRoot _ => exact hinit_eq
    | someRoot hr href_id =>
      have hne_id : identToHLLC _ ≠ progVar x := fun e =>
        hne_root (hr.trans (congrArg some (identToHLLC_inj.mp e)))
      cases href_id with
      | active _ _ _ => exact (HLLCEnv.lookup?_setOpt_of_ne _ hne_id.symm _).trans hinit_eq
      | inactive _ => exact hinit_eq
  | freshSharedLoan _ _ _ _ _ _ _ | absEndSharedLoan _ _ _ _ _ _ | absEndDupSharedBorrow _ _ _ _
  | absClearValue _ _ _ _ | absDeconstructPair _ _ _ _ _ | absDeconstructSum _ _ _ _ _
  | substLoan _ _ | botCongr _ _ _ _ | borrowCongr _ _ _ _ _ => rfl
  | reborrowMutBorrow _ _ _ _ _ _ _ _ | freshSharedBorrow _ _ _ _ | anonValue _ _ _ =>
    simp [EnvState.stepTo, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x _)]
  | reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp [EnvState.stepTo, bindValSymsOptEnv, HLLCEnv.lookup?_set, progVar_ne_backVar,
      bindValSymsEnv_lookup?_progVar]
  | absPerm _ _ _ =>
    simp [EnvState.permAbsVals, applyAbsPermHLLC, HLLCEnv.lookup?_set, progVar_ne_backVar]

private theorem ValStateRelEnv.of_lit_sym_rel {l : Lit} {σ : SymId} {τ : Ty} {hv_r : HLLC.Val}
    {S_l S_r : EnvState} (hS_l : S_l.WF)
    (hval : ValStateRelEnv (.lit l) S_l (.sym σ τ) S_r)
    (hev_r : EvalVal S_r.Ω S_r.ρ (.sym σ τ) (some hv_r)) :
    S_r.ρ.lookup? (symVar σ) = some (.lit (evalLit l)) ∧ StateRelEnv S_l S_r := by
  have hlook_σ : S_r.ρ.lookup? (symVar σ) = some hv_r := (hev_r.det (.sym σ τ)).symm
  obtain ⟨x, _, hx_l, hx_r, hx_ρ_l, hx_ρ_r⟩ := EnvState.exists_fresh_var_ne S_l S_r ""
  have hrel_x := hval x (some (.lit (evalLit l))) (some hv_r) hx_l hx_r (.lit l) hev_r
  have heq_ρ := StateRelEnv.lookup?_progVar_eq_of_isPlainVal hrel_x (State.set_self _ _ _) rfl
  simp only [EnvState.stepTo, HLLCEnv.setOpt, HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq] at heq_ρ
  have hwf_l : (S_l.stepTo (S_l.Ω.set (.var x) (.lit l)) (S_l.ρ.setOpt (progVar x) (some (.lit (evalLit l))))).WF :=
    hS_l.setOpt_var_of_isAnonClearable hx_l rfl (fun _ => ⟨_, rfl, .lit l _⟩)
  obtain ⟨u, hu_l, hu_r, _, hu_ρ_r, hrel_u⟩ :=
    StateRelEnv.exists_unnamed_of_setOpt_var hx_l hx_r hx_ρ_l hx_ρ_r hwf_l hrel_x
  have h₁ := StateRelEnv.anonValue (S_l := S_l) hu_l (v := .lit l) rfl (.lit l)
  have her := StateRelEnv.erase_unnamed_of_hasNoLoansOrBorrows
    (S := S_r.stepTo (S_r.Ω.set (.unnamed u) (.sym σ τ)) (S_r.ρ.set (anonVar u) hv_r))
    (State.set_self _ _ _) rfl (Or.inr ⟨hv_r, by simp [EnvState.stepTo, HLLCEnv.lookup?_set]⟩)
  have heq : (S_r.stepTo (S_r.Ω.set (.unnamed u) (.sym σ τ)) (S_r.ρ.set (anonVar u) hv_r)).eraseWithHLLC (.unnamed u) = S_r := by
    rcases S_r with ⟨Ω_r, ρ_r⟩
    simp [EnvState.stepTo, EnvState.eraseWithHLLC, State.erase_set_of_none hu_r,
      HLLCEnv.erase_set_of_none hu_ρ_r, identToHLLC]
  rw [heq] at her
  exact ⟨hlook_σ.trans (congrArg some heq_ρ), h₁.trans (hrel_u.trans her)⟩

private theorem ValStateRelEnv.int_inv_of_sym_int_of_isConcrete {v_l : Val} {σ : SymId} {S_l S_r : EnvState}
    (hS_l : S_l.WF) (hval : ValStateRelEnv v_l S_l (.sym σ .int) S_r)
    (hv_conc : v_l.isConcrete = Bool.true)
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r, EvalVal S_r.Ω S_r.ρ (.sym σ .int) (some hv_r)) :
    ∃ n : Int, v_l = .int n ∧ S_r.ρ.lookup? (symVar σ) = some (.lit (.int n)) ∧ StateRelEnv S_l S_r := by
  obtain ⟨hv_r, hev_r⟩ := hev_r
  obtain ⟨hp_l, hty_l⟩ := (hval.refinesAtHole hev_l ⟨_, hev_r⟩).2.2.2.2.2.1 rfl
  rcases Val.eq_int_or_sym_of_isPlainVal_int hp_l hty_l with ⟨n, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨hlook_σ, hrel⟩ := ValStateRelEnv.of_lit_sym_rel hS_l hval hev_r
    exact ⟨n, rfl, hlook_σ, hrel⟩
  · simp [Val.isConcrete] at hv_conc

private theorem ValStateRelEnv.bool_inv_of_sym_bool_of_isConcrete {v_l : Val} {σ : SymId} {S_l S_r : EnvState}
    (hS_l : S_l.WF) (hval : ValStateRelEnv v_l S_l (.sym σ .bool) S_r)
    (hv_conc : v_l.isConcrete = Bool.true)
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r, EvalVal S_r.Ω S_r.ρ (.sym σ .bool) (some hv_r)) :
    ∃ b : Bool, v_l = .lit (.bool b) ∧ S_r.ρ.lookup? (symVar σ) = some (.lit (.bool b)) ∧ StateRelEnv S_l S_r := by
  obtain ⟨hv_r, hev_r⟩ := hev_r
  obtain ⟨hp_l, hty_l⟩ := (hval.refinesAtHole hev_l ⟨_, hev_r⟩).2.2.2.2.2.1 rfl
  rcases Val.eq_bool_or_sym_of_isPlainVal_bool hp_l hty_l with ⟨b, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨hlook_σ, hrel⟩ := ValStateRelEnv.of_lit_sym_rel hS_l hval hev_r
    exact ⟨b, rfl, hlook_σ, hrel⟩
  · simp [Val.isConcrete] at hv_conc

private theorem ValStateRelEnv.int_inv_of_isIntOrSymInt_of_isConcrete {v_l v_r : Val} {S_l S_r : EnvState}
    (hS_l : S_l.WF) (hval : ValStateRelEnv v_l S_l v_r S_r)
    (hv_r : v_r.isIntOrSymInt = Bool.true) (hv_conc : v_l.isConcrete = Bool.true)
    (hev_l : ∃ hv_l?, EvalVal S_l.Ω S_l.ρ v_l hv_l?)
    (hev_r : ∃ hv_r, EvalVal S_r.Ω S_r.ρ v_r (some hv_r)) :
    ∃ n : Int, v_l = .int n ∧ EvalVal S_r.Ω S_r.ρ v_r (some (.lit (.int n))) ∧ StateRelEnv S_l S_r := by
  cases v_r with
  | lit l =>
    cases l with
    | int n =>
      obtain ⟨rfl, hrel⟩ := ValStateRelEnv.lit_inv hS_l hev_l hval
      exact ⟨n, rfl, .lit (.int n), hrel⟩
    | bool _ | unit => simp [Val.isIntOrSymInt] at hv_r
  | sym σ τ =>
    cases τ with
    | int =>
      obtain ⟨n, rfl, hlook_σ, hrel⟩ :=
        ValStateRelEnv.int_inv_of_sym_int_of_isConcrete hS_l hval hv_conc hev_l hev_r
      exact ⟨n, rfl, hlook_σ ▸ .sym σ .int, hrel⟩
    | _ => simp [Val.isIntOrSymInt] at hv_r
  | _ => simp [Val.isIntOrSymInt] at hv_r


/-! ### `EvalOpEnv.preserves_rel` and `PassArgsEnv.preserves_rel` (Lemma C.1a) -/

private theorem EvalOpEnv.lookup?_progVar_eq {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S₀ op v S₁) (y : Var) :
    S₁.ρ.lookup? (progVar y) = S₀.ρ.lookup? (progVar y) := by
  induction heval with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hcopy => exact hcopy.lookup?_unchanged.2 (.var y)
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem evalVal_of_evalValWithPrev_noBot {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? out? : Option HLLC.Val} (hno : v.hasNoBotLoanMutIgnored = Bool.true)
    (hev : EvalValWithPrev Ω ρ v prev? out?) : EvalVal Ω ρ v out? := by
  induction hev with
  | lit l _ => exact .lit l
  | sym σ τ _ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBotLoanMutIgnored, Bool.and_eq_true] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | left τ _ ih => exact .left τ (ih hno)
  | right τ _ ih => exact .right τ (ih hno)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hno)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hno)
  | borrowShr τ _ hf he => exact .borrowShr τ hf he
  | borrowRes τ _ hf he => exact .borrowRes τ hf he
  | bot _ _ | loanMut _ _ _ | ignored _ _ => simp [Val.hasNoBotLoanMutIgnored] at hno

private theorem evalVal_v₀_of_wf_set {S₂ : EnvState} {ρ₂_set : HLLCEnv} {y₀ : Var}
    {v₀ : Val} {hv₀ : HLLC.Val}
    (hS₂ : S₂.WF) (hset_wf : ({ Ω := S₂.Ω.set (.var y₀) v₀, ρ := ρ₂_set } : EnvState).WF)
    (hy₀ : S₂ (.var y₀) = none) (hv₀_bor : v₀.canTakeMutBor = Bool.true)
    (hagree : AgreeSetProgVar y₀ hv₀ S₂.ρ ρ₂_set) :
    EvalVal S₂.Ω S₂.ρ v₀ (some hv₀) := by
  have hno : v₀.hasNoBotLoanMutIgnored = Bool.true :=
    Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hv₀_bor)
  have hnb : v₀.isBot = Bool.false := by cases v₀ <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.isBot]
  obtain ⟨hv', hl', hevp⟩ := hset_wf.val_coherent (.var y₀) v₀ (State.set_self _ _ _) hnb
  have hl_eq : ρ₂_set.lookup? (progVar y₀) = some hv₀ := by
    rw [hagree (progVar y₀)]; simp [HLLCEnv.lookup?_set]
  dsimp [identToHLLC] at hl'
  rw [hl_eq] at hl'; injection hl' with hveq; subst hveq
  exact (evalVal_of_evalValWithPrev_noBot hno hevp).congr_find_sym_all
    (fun ℓ => (State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₂.uniqueLoanShr ℓ)
      (fun _ hw => by cases hy₀.symm.trans hw)
      (Val.containsLoanShr_false_of_canTakeMutBor hv₀_bor ℓ)).symm)
    (fun σ => by rw [hagree (symVar σ)]; simp [(progVar_ne_symVar y₀ σ).symm])

/-- `ReadPlace` with `MatchBranch` preserves `StateRelEnv` (used in `StepEvalStmtEnv.matchSum`). -/
theorem ReadPlace.matchBranch_preserves_rel
    {S_l S_r : EnvState} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (_hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hread_r : ReadPlace S_r.Ω .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace S_l.Ω .imm p v_l ∧ MatchBranch v_l s₀ s₁ s :=
  matchBranch_preserves_holds hrel hread_r hbranch_r

/-- `ReadPlace` + `CopyValEnv` preserves `StateRelEnv` and produces `ValStateRelEnv`-related copies. -/
theorem ReadPlace.copy_preserves_rel
    {S_l S_r : EnvState} {p : Place} {v_r v'_r : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hread_r : ReadPlace S_r.Ω .imm p v_r)
    (hcopy_r : CopyValEnv .llbcPlus S_r v_r v'_r ρ'_r) :
    ∃ v_l v'_l ρ'_l,
      ReadPlace S_l.Ω .imm p v_l ∧
      CopyValEnv .llbcPlus S_l v_l v'_l ρ'_l ∧
      ValStateRelEnv v'_l (S_l.stepTo S_l.Ω ρ'_l) v'_r (S_r.stepTo S_r.Ω ρ'_r) :=
  copy_preserves_holds hS_l hrel hread_r hcopy_r

/-- **Lemma C.1a (`EvalOpEnv.preserves_rel`, arXiv:2404.02680)**:
    If `StateRelEnv S_l S_r` and `EvalOpEnv .llbcPlus S_r op v_r S'_r`, then there exist `v_l, S'_l`
    such that `EvalOpEnv .llbcPlus S_l op v_l S'_l` and `ValStateRelEnv v_l S'_l v_r S'_r`. -/
theorem EvalOpEnv.preserves_rel
    {S_l S_r S'_r : EnvState} {op : Operand} {v_r : Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (heval : EvalOpEnv .llbcPlus S_r op v_r S'_r) :
    ∃ v_l S'_l, EvalOpEnv .llbcPlus S_l op v_l S'_l ∧ ValStateRelEnv v_l S'_l v_r S'_r := by
  induction op generalizing S_l S_r S'_r v_r with
  | move p =>
    cases heval with
    | move hres_r hlook_r hvalid_r hupd_r hsize_r =>
      exact EvalOpEnv.move_preserves_rel hS_l hrel hres_r hlook_r hvalid_r hupd_r hsize_r
  | copy p =>
    cases heval with
    | copy hread_r hcopy_r =>
      obtain ⟨v_l, v'_l, ρ'_l, hread_l, hcopy_l, hval_rel⟩ :=
        ReadPlace.copy_preserves_rel hS_l hrel hread_r hcopy_r
      exact ⟨v'_l, S_l.stepTo S_l.Ω ρ'_l, .copy hread_l hcopy_l, hval_rel⟩
  | lit l =>
    cases heval with
    | const _ =>
      exact ⟨.lit l, S_l, .const l, ValStateRelEnv.of_plain_isAnonClearable hS_l hrel rfl rfl⟩
  | left op₀ τ₁ ih =>
    cases heval with
    | sumLeft heval₀ =>
      obtain ⟨v_l, S'_l, heval_l, hval_rel⟩ := ih hS_l hrel heval₀
      obtain ⟨hS'_l, hv_l, hev_l⟩ := heval_l.evalVal_some hS_l
      obtain ⟨hS'_r, hv_r, hev_r⟩ := heval₀.evalVal_some (hrel.preserves_wf hS_l)
      exact ⟨.left v_l τ₁, S'_l, .sumLeft heval_l,
        ValStateRelEnv.sumLeft τ₁ hS'_l hS'_r hval_rel hev_l hev_r
          heval₀.toEvalOp.canTakeMutBor_true
          (fun _ hy => EvalOpEnv.wf_set_fresh_var hS_l heval_l hev_l hy)⟩
  | right op₀ τ₀ ih =>
    cases heval with
    | sumRight heval₀ =>
      obtain ⟨v_l, S'_l, heval_l, hval_rel⟩ := ih hS_l hrel heval₀
      obtain ⟨hS'_l, hv_l, hev_l⟩ := heval_l.evalVal_some hS_l
      obtain ⟨hS'_r, hv_r, hev_r⟩ := heval₀.evalVal_some (hrel.preserves_wf hS_l)
      exact ⟨.right v_l τ₀, S'_l, .sumRight heval_l,
        ValStateRelEnv.sumRight τ₀ hS'_l hS'_r hval_rel hev_l hev_r
          heval₀.toEvalOp.canTakeMutBor_true
          (fun _ hy => EvalOpEnv.wf_set_fresh_var hS_l heval_l hev_l hy)⟩
  | pair op₀ op₁ ih₀ ih₁ =>
    cases heval with
    | @pair _ S₁_r _ _ _ v₀_r v₁_r heval₀_r heval₁_r hdisj_r =>
      obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := ih₀ hS_l hrel heval₀_r
      obtain ⟨hS₁_l, hv₀_l, hev₀_l⟩ := heval₀_l.evalVal_some hS_l
      obtain ⟨hS₁_r, hv₀_r, hev₀_r⟩ := heval₀_r.evalVal_some (hrel.preserves_wf hS_l)
      let k₀ := max S₁_l.Ω.freshVarShift (max S₁_r.Ω.freshVarShift
        (max (op₁.maxVarLen + 1) (max S₁_l.ρ.maxKeyLen S₁_r.ρ.maxKeyLen)))
      let y₀ := shiftVar k₀ "_tmp"
      have hy₀_l : S₁_l (.var y₀) = none := State.fresh_of_freshVarShift_le (by omega) "_tmp"
      have hy₀_r : S₁_r (.var y₀) = none := State.fresh_of_freshVarShift_le (by omega) "_tmp"
      have hy₀_ρ_l : S₁_l.ρ.lookup? (progVar y₀) = none := by
        apply HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt
        have := shiftVar_length k₀ "_tmp"; simp [progVar, y₀] at *; omega
      have hy₀_ρ_r : S₁_r.ρ.lookup? (progVar y₀) = none := by
        apply HLLCEnv.lookup?_eq_none_of_maxKeyLen_lt
        have := shiftVar_length k₀ "_tmp"; simp [progVar, y₀] at *; omega
      have hop₁_y₀ : op₁.containsVar y₀ = Bool.false := by
        apply Operand.containsVar_false_of_maxVarLen_lt
        dsimp [y₀]; rw [shiftVar_length]; omega
      have havoid_r : ∀ σ, v₁_r.containsSym σ = Bool.true →
          (∀ id u, S₁_r.Ω id = some u → u.containsSym σ = Bool.false) →
          v₀_r.containsSym σ = Bool.false := by
        intro σ hv₁ hno₁
        cases hv₀ : v₀_r.containsSym σ
        · rfl
        · have hbad := hdisj_r σ hv₀ hno₁; rw [hv₁] at hbad; cases hbad
      obtain ⟨ρ'_r_set, heval₁_r_set, hagree_r⟩ :=
        heval₁_r.set_of_eq_none hy₀_r havoid_r (hv₀ := hv₀_r) (fun _ => rfl)
      have hS₁_l_set := EvalOpEnv.wf_set_fresh_var hS_l heval₀_l hev₀_l hy₀_l
      have hrel₁_set := hval₀ y₀ (some hv₀_l) (some hv₀_r) hy₀_l hy₀_r hev₀_l hev₀_r
      obtain ⟨v₁_l, S₂_l_set, heval₁_l_set, hval₁⟩ := ih₁ hS₁_l_set hrel₁_set heval₁_r_set
      obtain ⟨S₂_l, hΩ₂_l_eq, hy₀_2_l, heval₁_l, hagree_l, hdisj_l⟩ :=
        EvalOpEnv.of_set_fresh_var heval₁_l_set hy₀_l heval₀_l.toEvalOp.canTakeMutBor_true
          hop₁_y₀ (hv₀ := hv₀_l) (fun _ => rfl)
      obtain ⟨hS₂_l, hv₁_l, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_l
      obtain ⟨hS'_r, hv₁_r, hev₁_r⟩ := heval₁_r.evalVal_some hS₁_r
      have hy₀_2_r : S'_r (.var y₀) = none := (heval₁_r.toEvalOp.id_none_iff (.var y₀)).mpr hy₀_r
      have hy₀_2_ρ_l : S₂_l.ρ.lookup? (progVar y₀) = none := (heval₁_l.lookup?_progVar_eq y₀).trans hy₀_ρ_l
      have hy₀_2_ρ_r : S'_r.ρ.lookup? (progVar y₀) = none := (heval₁_r.lookup?_progVar_eq y₀).trans hy₀_ρ_r
      have hv₀_l_bor := heval₀_l.toEvalOp.canTakeMutBor_true
      have hv₀_r_bor := heval₀_r.toEvalOp.canTakeMutBor_true
      have hv₁_l_bor := heval₁_l.toEvalOp.canTakeMutBor_true
      have hv₁_r_bor := heval₁_r.toEvalOp.canTakeMutBor_true
      have hS₂_l_set_wf : ({ Ω := S₂_l.Ω.set (.var y₀) v₀_l, ρ := S₂_l_set.ρ } : EnvState).WF := by
        rcases S₂_l_set with ⟨Ω', ρ'⟩; dsimp at hΩ₂_l_eq ⊢; subst hΩ₂_l_eq
        exact heval₁_l_set.preserves_wf hS₁_l_set
      have hS₂_r_set_wf : ({ Ω := S'_r.Ω.set (.var y₀) v₀_r, ρ := ρ'_r_set } : EnvState).WF :=
        heval₁_r_set.preserves_wf (EvalOpEnv.wf_set_fresh_var (hrel.preserves_wf hS_l) heval₀_r hev₀_r hy₀_r)
      have hev₀_2_l := evalVal_v₀_of_wf_set hS₂_l hS₂_l_set_wf hy₀_2_l hv₀_l_bor hagree_l
      have hev₀_2_r := evalVal_v₀_of_wf_set hS'_r hS₂_r_set_wf hy₀_2_r hv₀_r_bor hagree_r
      obtain ⟨x₀, hne_x₀y₀, hx₀_l, hx₀_r, hx₀_ρ_l, hx₀_ρ_r⟩ := EnvState.exists_fresh_var_ne S₂_l S'_r y₀
      have hne_y₀x₀ : y₀ ≠ x₀ := hne_x₀y₀.symm
      obtain ⟨y₁, hne_y₁y₀, hy₁_tmp_l, hy₁_tmp_r, hy₁_2_ρ_l, hy₁_2_ρ_r⟩ :=
        EnvState.exists_fresh_var_ne
          { Ω := (S₂_l.Ω.set (.var y₀) v₀_l).set (.var x₀) .unit, ρ := S₂_l.ρ }
          { Ω := (S'_r.Ω.set (.var y₀) v₀_r).set (.var x₀) .unit, ρ := S'_r.ρ } y₀
      have hne_y₀y₁ : y₀ ≠ y₁ := hne_y₁y₀.symm
      have hne_y₁x₀ : y₁ ≠ x₀ := fun heq => by
        subst heq
        change ((S₂_l.Ω.set (.var y₀) v₀_l).set (.var y₁) .unit) (.var y₁) = none at hy₁_tmp_l
        rw [State.set_self] at hy₁_tmp_l; cases hy₁_tmp_l
      have hy₁_set_l : S₂_l_set (.var y₁) = none := by
        change S₂_l_set.Ω (.var y₁) = none; rw [hΩ₂_l_eq]
        change ((S₂_l.Ω.set (.var y₀) v₀_l).set (.var x₀) .unit) (.var y₁) = none at hy₁_tmp_l
        rwa [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_l
      have hy₁_set_r : ({ Ω := S'_r.Ω.set (.var y₀) v₀_r, ρ := ρ'_r_set } : EnvState) (.var y₁) = none := by
        change ((S'_r.Ω.set (.var y₀) v₀_r).set (.var x₀) .unit) (.var y₁) = none at hy₁_tmp_r
        rwa [State.set_ne _ _ (fun h => hne_y₁x₀ (Ident.var.inj h))] at hy₁_tmp_r
      have hy₁_2_l : S₂_l (.var y₁) = none := by
        change S₂_l_set.Ω (.var y₁) = none at hy₁_set_l
        rwa [hΩ₂_l_eq, State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_l
      have hy₁_2_r : S'_r (.var y₁) = none := by
        change (S'_r.Ω.set (.var y₀) v₀_r) (.var y₁) = none at hy₁_set_r
        rwa [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h))] at hy₁_set_r
      have hev₁_set_l : EvalVal S₂_l_set.Ω S₂_l_set.ρ v₁_l (some hv₁_l) :=
        hev₁_l.congr_find_sym_all
          (fun ℓ => by
            rw [hΩ₂_l_eq]
            exact State.findSharedLoanVal?_eq_of_set_no_loanShr
              (hS₂_l.uniqueLoanShr ℓ) (fun _ hw => by cases hy₀_2_l.symm.trans hw)
              (Val.containsLoanShr_false_of_canTakeMutBor hv₀_l_bor ℓ))
          (fun σ => by rw [hagree_l (symVar σ)]; simp [(progVar_ne_symVar y₀ σ).symm])
      have hev₁_set_r : EvalVal (S'_r.Ω.set (.var y₀) v₀_r) ρ'_r_set v₁_r (some hv₁_r) :=
        hev₁_r.congr_find_sym_all
          (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS'_r.uniqueLoanShr ℓ)
            (fun _ hw => by cases hy₀_2_r.symm.trans hw)
            (Val.containsLoanShr_false_of_canTakeMutBor hv₀_r_bor ℓ))
          (fun σ => by rw [hagree_r (symVar σ)]; simp [(progVar_ne_symVar y₀ σ).symm])
      have hrel_y₁_raw := hval₁ y₁ (some hv₁_l) (some hv₁_r) hy₁_set_l hy₁_set_r hev₁_set_l hev₁_set_r
      have hraw_l_wf := EvalOpEnv.wf_set_fresh_var hS₁_l_set heval₁_l_set hev₁_set_l hy₁_set_l
      have hne_y₁y₀_id : Ident.var y₁ ≠ .var y₀ := fun h => hne_y₁y₀ (Ident.var.inj h)
      have hne_y₁y₀_p : progVar y₁ ≠ progVar y₀ := fun h => hne_y₁y₀ (progVar_inj.mp h)
      have hcomm_l : StateRelEnv
          (S₂_l_set.stepTo (S₂_l_set.Ω.set (.var y₁) v₁_l) (S₂_l_set.ρ.set (progVar y₁) hv₁_l))
          ((S₂_l.stepTo (S₂_l.Ω.set (.var y₁) v₁_l) (S₂_l.ρ.set (progVar y₁) hv₁_l)).stepTo
            ((S₂_l.Ω.set (.var y₁) v₁_l).set (.var y₀) v₀_l)
            ((S₂_l.ρ.set (progVar y₁) hv₁_l).set (progVar y₀) hv₀_l)) :=
        StateRelEnv.envEquiv_of_wf_lookup?_eq hraw_l_wf
          (by dsimp [EnvState.stepTo]; rw [hΩ₂_l_eq]; exact (State.set_comm_of_ne S₂_l.Ω hne_y₁y₀_id v₁_l v₀_l).symm)
          (fun z => by
            dsimp [EnvState.stepTo]
            have hag : ∀ w, S₂_l_set.ρ.lookup? w = (S₂_l.ρ.set (progVar y₀) hv₀_l).lookup? w := hagree_l
            by_cases hz₁ : z = progVar y₁ <;> by_cases hz₀ : z = progVar y₀ <;>
              simp_all [HLLCEnv.lookup?_set])
      have hS_both_l := hcomm_l.preserves_wf hraw_l_wf
      have hcomm_l_inv : StateRelEnv
          ((S₂_l.stepTo (S₂_l.Ω.set (.var y₁) v₁_l) (S₂_l.ρ.set (progVar y₁) hv₁_l)).stepTo
            ((S₂_l.Ω.set (.var y₁) v₁_l).set (.var y₀) v₀_l)
            ((S₂_l.ρ.set (progVar y₁) hv₁_l).set (progVar y₀) hv₀_l))
          (S₂_l_set.stepTo (S₂_l_set.Ω.set (.var y₁) v₁_l) (S₂_l_set.ρ.set (progVar y₁) hv₁_l)) :=
        StateRelEnv.envEquiv_of_wf_lookup?_eq hS_both_l
          (by dsimp [EnvState.stepTo]; rw [hΩ₂_l_eq]; exact State.set_comm_of_ne S₂_l.Ω hne_y₁y₀_id v₁_l v₀_l)
          (fun z => by
            dsimp [EnvState.stepTo]
            have hag : ∀ w, S₂_l_set.ρ.lookup? w = (S₂_l.ρ.set (progVar y₀) hv₀_l).lookup? w := hagree_l
            by_cases hz₁ : z = progVar y₁ <;> by_cases hz₀ : z = progVar y₀ <;>
              simp_all [HLLCEnv.lookup?_set])
      have hcomm_r : StateRelEnv
          (({ Ω := S'_r.Ω.set (.var y₀) v₀_r, ρ := ρ'_r_set } : EnvState).stepTo
            ((S'_r.Ω.set (.var y₀) v₀_r).set (.var y₁) v₁_r) (ρ'_r_set.set (progVar y₁) hv₁_r))
          ((S'_r.stepTo (S'_r.Ω.set (.var y₁) v₁_r) (S'_r.ρ.set (progVar y₁) hv₁_r)).stepTo
            ((S'_r.Ω.set (.var y₁) v₁_r).set (.var y₀) v₀_r)
            ((S'_r.ρ.set (progVar y₁) hv₁_r).set (progVar y₀) hv₀_r)) :=
        StateRelEnv.envEquiv_of_wf_lookup?_eq (hrel_y₁_raw.preserves_wf hraw_l_wf)
          (by dsimp [EnvState.stepTo]; exact (State.set_comm_of_ne S'_r.Ω hne_y₁y₀_id v₁_r v₀_r).symm)
          (fun z => by
            dsimp [EnvState.stepTo]
            have hag : ∀ w, ρ'_r_set.lookup? w = (S'_r.ρ.set (progVar y₀) hv₀_r).lookup? w := hagree_r
            by_cases hz₁ : z = progVar y₁ <;> by_cases hz₀ : z = progVar y₀ <;>
              simp_all [HLLCEnv.lookup?_set])
      have heval_pair_l : EvalOpEnv .llbcPlus S_l (.pair op₀ op₁) (.pair v₀_l v₁_l) S₂_l :=
        .pair heval₀_l heval₁_l hdisj_l
      have hrel_pair_x₀ := StateRelEnv.double_swap hS₂_l hS'_r
        (EvalOpEnv.wf_set_fresh_var hS₁_l heval₁_l hev₁_l hy₁_2_l)
        (EvalOpEnv.wf_set_fresh_var hS₁_r heval₁_r hev₁_r hy₁_2_r)
        hS_both_l
        (EvalOpEnv.wf_set_fresh_var hS_l heval_pair_l (.pair hev₀_2_l hev₁_l) hx₀_l)
        hne_y₀x₀ hne_y₁x₀ hne_y₀y₁
        hx₀_l hx₀_r hy₀_2_l hy₀_2_r hy₁_2_l hy₁_2_r
        hy₀_2_ρ_l hy₀_2_ρ_r hy₁_2_ρ_l hy₁_2_ρ_r
        hv₀_l_bor hv₀_r_bor hv₁_l_bor hv₁_r_bor
        (EvalRval.op heval₀_r.toEvalOp).canBeRval_true
        (EvalRval.op heval₁_r.toEvalOp).canBeRval_true
        ((ValStateRelEnv.sizeof_eq ⟨_, hev₀_l⟩ ⟨_, hev₀_r⟩ hval₀).trans (Val.sizeof_ofSize v₀_r))
        (Val.sizeof_ofSize v₀_r) (Val.sizeof_ofSize v₁_r)
        hev₀_2_l hev₀_2_r hev₁_l hev₁_r
        (hcomm_l_inv.trans (hrel_y₁_raw.trans hcomm_r))
      exact ⟨.pair v₀_l v₁_l, S₂_l, heval_pair_l,
        ValStateRelEnv.of_set_fresh_var hS₂_l hS'_r
          (EvalOpEnv.wf_set_fresh_var hS_l heval_pair_l (.pair hev₀_2_l hev₁_l) hx₀_l)
          hx₀_l hx₀_r hx₀_ρ_l hx₀_ρ_r
          (Bool.and_eq_true_iff.mpr ⟨hv₀_r_bor, hv₁_r_bor⟩)
          (.pair hev₀_2_l hev₁_l) (.pair hev₀_2_r hev₁_r) hrel_pair_x₀⟩

abbrev EvalOp.preserves_rel := @EvalOpEnv.preserves_rel

/-- `PassArgsEnv` preserves `StateRelEnv` in `.llbcPlus`. -/
theorem PassArgsEnv.preserves_rel
    {S_l S_r S'_r : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hpass : PassArgsEnv .llbcPlus S_r params args S'_r) :
    ∃ S'_l, PassArgsEnv .llbcPlus S_l params args S'_l ∧ StateRelEnv S'_l S'_r := by
  induction hpass generalizing S_l with
  | nil _ =>
    exact ⟨S_l, .nil S_l, hrel⟩
  | @cons S₀_r S₁_r S₂_r x τ xs op ops v_r hv_r? hop_r heval_r hfresh_r _ hsize_r hdisj ih =>
    obtain ⟨v_l, S₁_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_l hrel hop_r
    obtain ⟨hS₁_l, hv_l, heval_l⟩ := hop_l.evalVal_some hS_l
    have hsize_l : v_l.sizeof = τ.sizeof :=
      (hval_rel.sizeof_eq ⟨_, heval_l⟩ ⟨_, heval_r⟩).trans hsize_r
    have hfresh_l : S₁_l (.var x) = none := by
      cases hx_l : S₁_l (.var x) with
      | none => rfl
      | some w_l =>
        obtain ⟨y, hne_yx, hy_l, hy_r, _, _⟩ := EnvState.exists_fresh_var_ne S₁_l S₁_r x
        have hrel_y := hval_rel y (some hv_l) hv_r? hy_l hy_r heval_l heval_r
        have hne_xy : Ident.var x ≠ .var y := fun h => hne_yx (Ident.var.inj h).symm
        have hsome_l : ((S₁_l.stepTo (S₁_l.Ω.set (.var y) v_l)
            (S₁_l.ρ.setOpt (progVar y) (some hv_l))) (.var x)).isSome := by
          change ((S₁_l.Ω.set (.var y) v_l) (.var x)).isSome = true
          rw [State.set_ne _ _ hne_xy]; change (S₁_l (.var x)).isSome = true; rw [hx_l]; rfl
        have hsome_r : ((S₁_r.stepTo (S₁_r.Ω.set (.var y) v_r)
            (S₁_r.ρ.setOpt (progVar y) hv_r?)) (.var x)).isSome :=
          (hrel_y.inDom_iff x).mp hsome_l
        change ((S₁_r.Ω.set (.var y) v_r) (.var x)).isSome = true at hsome_r
        rw [State.set_ne _ _ hne_xy] at hsome_r
        change (S₁_r (.var x)).isSome = true at hsome_r
        rw [hfresh_r] at hsome_r
        cases hsome_r
    have hrel₁ := hval_rel x (some hv_l) hv_r? hfresh_l hfresh_r heval_l heval_r
    have hS₁_l_set : (S₁_l.stepTo (S₁_l.Ω.set (.var x) v_l) (S₁_l.ρ.setOpt (progVar x) (some hv_l))).WF :=
      EvalOpEnv.wf_set_fresh_var hS_l hop_l heval_l hfresh_l
    obtain ⟨S₂_l, hrest_l, hrel₂⟩ := ih hS₁_l_set hrel₁
    exact ⟨S₂_l, .cons hop_l heval_l hfresh_l hrest_l hsize_l hdisj, hrel₂⟩

abbrev PassArgs.preserves_rel := @PassArgsEnv.preserves_rel

/-! ## Section 4: `EvalRvalEnv.preserves_rel` (Lemma C.1b of arXiv:2404.02680) -/

/-- **Lemma C.1b (`EvalRvalEnv.preserves_rel`, arXiv:2404.02680)**:
    If `StateRelEnv S_l S_r` and `EvalRvalEnv .llbcPlus S_r rv v_r S'_r`, then there exist `v_l, S'_l`
    such that `EvalRvalEnv .llbcPlus S_l rv v_l S'_l` and `ValStateRelEnv v_l S'_l v_r S'_r`. -/
theorem EvalRvalEnv.preserves_rel
    {S_l S_r S'_r : EnvState} {rv : Rval} {v_r : Val}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (heval : EvalRvalEnv .llbcPlus S_r rv v_r S'_r) :
    ∃ v_l S'_l, EvalRvalEnv .llbcPlus S_l rv v_l S'_l ∧ ValStateRelEnv v_l S'_l v_r S'_r := by
  cases heval with
  | op hop_r =>
    obtain ⟨v_l, S'_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hop_r
    exact ⟨v_l, S'_l, .op hop_l, hval_rel⟩
  | mutBorrow hres_r hlook_r hvalid_r hfresh_r hupd_r hsize_r hty_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace S_l.Ω .mut _ _ := hres_r.of_stateRelEnv_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeMutBor = Bool.true := href.2.2.1 hvalid_r
    have hsize_l : v_l.sizeof = _ := href.1.trans hsize_r
    have hty_l : EqUpToRegions v_l.ty _ := href.eqUpToRegions.trans hty_r
    obtain ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, hval_rel⟩ :=
      mutBorrow_preserves_holds hS_wf hrel hres_l hres_r hlook_l hlook_r hvalid_l hvalid_r
        hfresh_r hupd_r hsize_l hsize_r hty_r
    exact ⟨.borrowMut ℓ_l v_l, S_l.stepTo Ω'_l S_l.ρ,
      .mutBorrow hres_l hlook_l hvalid_l hfresh_l hupd_l hsize_l hty_l, hval_rel⟩
  | sharedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r _ =>
    obtain ⟨h_l, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, hvalid_l, hloan_l, hupd_l, hval_rel⟩ :=
      sharedBorrow_preserves_holds hS_wf hrel hres_r hlook_r hvalid_r hloan_r hupd_r
    exact ⟨.borrowShr ℓ_l v_l.ty, S_l.stepTo Ω'_l S_l.ρ,
      .sharedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l (hS_wf.wf_Ω.allUniqueAbs.uniqueAbsIn h_l), hval_rel⟩
  | reservedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_l : ResolvePlace S_l.Ω .mut _ _ := hres_r.of_stateRelEnv_ne_imm hrel hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_l : v_l.canTakeImmBor = Bool.true := href.2.2.2.1 hvalid_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval_rel⟩ :=
      reservedBorrow_preserves_holds_env hS_wf hrel hres_l hlook_l hvalid_l hlook_r hvalid_r hloan_r hupd_r
    exact ⟨.borrowRes ℓ_l v_l.ty, S_l.stepTo Ω'_l S_l.ρ,
      .reservedBorrow hres_l hlook_l hvalid_l hloan_l hupd_l, hval_rel⟩
  | unOpNeg hop_r =>
    obtain ⟨v_l, S'_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hop_r
    obtain ⟨hS'_wf, hv_l, hev_l⟩ := hop_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
    exact ⟨.int _, S'_l, .unOpNeg hop_l, ValStateRelEnv.of_plain_isAnonClearable hS'_wf hrel' rfl rfl⟩
  | unOpNot hop_r =>
    obtain ⟨v_l, S'_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hop_r
    obtain ⟨hS'_wf, hv_l, hev_l⟩ := hop_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
    exact ⟨.lit (.bool _), S'_l, .unOpNot hop_l, ValStateRelEnv.of_plain_isAnonClearable hS'_wf hrel' rfl rfl⟩
  | binOpAdd heval₀_r heval₁_r =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv hS₁_wf ⟨_, hev₀_l⟩
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv hS₂_wf ⟨_, hev₁_l⟩
    exact ⟨.int _, S₂_l, .binOpAdd heval₀_l heval₁_l,
      ValStateRelEnv.of_plain_isAnonClearable hS₂_wf hrel₂ rfl rfl⟩
  | binOpSub heval₀_r heval₁_r =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv hS₁_wf ⟨_, hev₀_l⟩
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv hS₂_wf ⟨_, hev₁_l⟩
    exact ⟨.int _, S₂_l, .binOpSub heval₀_l heval₁_l,
      ValStateRelEnv.of_plain_isAnonClearable hS₂_wf hrel₂ rfl rfl⟩
  | binOpMul heval₀_r heval₁_r =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv hS₁_wf ⟨_, hev₀_l⟩
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv hS₂_wf ⟨_, hev₁_l⟩
    exact ⟨.int _, S₂_l, .binOpMul heval₀_l heval₁_l,
      ValStateRelEnv.of_plain_isAnonClearable hS₂_wf hrel₂ rfl rfl⟩
  | binOpLe heval₀_r heval₁_r =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv hS₁_wf ⟨_, hev₀_l⟩
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv hS₂_wf ⟨_, hev₁_l⟩
    exact ⟨.lit (.bool _), S₂_l, .binOpLe heval₀_l heval₁_l,
      ValStateRelEnv.of_plain_isAnonClearable hS₂_wf hrel₂ rfl rfl⟩
  | binOpEq heval₀_r heval₁_r =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv hS₁_wf ⟨_, hev₀_l⟩
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv hS₂_wf ⟨_, hev₁_l⟩
    exact ⟨.lit (.bool _), S₂_l, .binOpEq heval₀_l heval₁_l,
      ValStateRelEnv.of_plain_isAnonClearable hS₂_wf hrel₂ rfl rfl⟩
  | unOpNegSym _ hop_r hfresh_r =>
    obtain ⟨v_l, S'_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hop_r
    obtain ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hS_l
    obtain ⟨hS'_wf, hv_l, hev_l⟩ := hop_l.evalVal_some hS_wf
    obtain ⟨hS'_r_wf, hv_r, hev_r⟩ := hop_r.evalVal_some (hrel.preserves_wf hS_wf)
    obtain ⟨n, rfl, hlook_σ, hrel'⟩ :=
      ValStateRelEnv.int_inv_of_sym_int_of_isConcrete hS'_wf hval_rel hv_conc ⟨_, hev_l⟩ ⟨_, hev_r⟩
    refine ⟨.int (-n), S'_l, .unOpNeg hop_l, ?_⟩
    exact ValStateRelEnv.toSymbolic hS'_wf
      (hrel'.trans (StateRelEnv.set_fresh_symVar_right hS'_r_wf hfresh_r _))
      rfl rfl hfresh_r
      (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, hlook_σ, HLLC.evalUnOp, Val.evalClearable, evalLit])
      rfl rfl
  | unOpNotSym _ hop_r hfresh_r =>
    obtain ⟨v_l, S'_l, hop_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hop_r
    obtain ⟨hv_conc, _, _⟩ := hop_l.to_llbc_of_isConcrete hS_l
    obtain ⟨hS'_wf, hv_l, hev_l⟩ := hop_l.evalVal_some hS_wf
    obtain ⟨hS'_r_wf, hv_r, hev_r⟩ := hop_r.evalVal_some (hrel.preserves_wf hS_wf)
    obtain ⟨b, rfl, hlook_σ, hrel'⟩ :=
      ValStateRelEnv.bool_inv_of_sym_bool_of_isConcrete hS'_wf hval_rel hv_conc ⟨_, hev_l⟩ ⟨_, hev_r⟩
    refine ⟨.lit (.bool (!b)), S'_l, .unOpNot hop_l, ?_⟩
    exact ValStateRelEnv.toSymbolic hS'_wf
      (hrel'.trans (StateRelEnv.set_fresh_symVar_right hS'_r_wf hfresh_r _))
      rfl rfl hfresh_r
      (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, hlook_σ, HLLC.evalUnOp, Val.evalClearable, evalLit])
      rfl rfl
  | binOpArithSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r hev₀_r_step hev₁_r_step =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hv₀_conc, hS₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hS_l
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨hS₁_r_wf, _, hev₀_r⟩ := heval₀_r.evalVal_some (hrel.preserves_wf hS_wf)
    obtain ⟨n₀, rfl, hev₀_r_int, hrel₁⟩ :=
      ValStateRelEnv.int_inv_of_isIntOrSymInt_of_isConcrete hS₁_wf hval₀ hv₀ hv₀_conc ⟨_, hev₀_l⟩ ⟨_, hev₀_r⟩
    cases hev₀_r_step.det hev₀_r_int
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hS₁_conc
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨hS₂_r_wf, _, hev₁_r⟩ := heval₁_r.evalVal_some hS₁_r_wf
    obtain ⟨n₁, rfl, hev₁_r_int, hrel₂⟩ :=
      ValStateRelEnv.int_inv_of_isIntOrSymInt_of_isConcrete hS₂_wf hval₁ hv₁ hv₁_conc ⟨_, hev₁_l⟩ ⟨_, hev₁_r⟩
    cases hev₁_r_step.det hev₁_r_int
    have hrel_sym := fun w => hrel₂.trans (StateRelEnv.set_fresh_symVar_right hS₂_r_wf hfresh_r w)
    rcases hbop with rfl | rfl | rfl
    · exact ⟨.int (n₀ + n₁), S₂_l, .binOpAdd heval₀_l heval₁_l,
        ValStateRelEnv.toSymbolic hS₂_wf (hrel_sym _) rfl rfl hfresh_r
          (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, translateBinOp, HLLC.evalBinOp, Val.evalClearable, evalLit]) rfl rfl⟩
    · exact ⟨.int (n₀ - n₁), S₂_l, .binOpSub heval₀_l heval₁_l,
        ValStateRelEnv.toSymbolic hS₂_wf (hrel_sym _) rfl rfl hfresh_r
          (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, translateBinOp, HLLC.evalBinOp, Val.evalClearable, evalLit]) rfl rfl⟩
    · exact ⟨.int (n₀ * n₁), S₂_l, .binOpMul heval₀_l heval₁_l,
        ValStateRelEnv.toSymbolic hS₂_wf (hrel_sym _) rfl rfl hfresh_r
          (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, translateBinOp, HLLC.evalBinOp, Val.evalClearable, evalLit]) rfl rfl⟩
  | binOpCmpSym _ hbop heval₀_r heval₁_r hv₀ hv₁ _ hfresh_r hev₀_r_step hev₁_r_step =>
    obtain ⟨v₀_l, S₁_l, heval₀_l, hval₀⟩ := EvalOpEnv.preserves_rel hS_wf hrel heval₀_r
    obtain ⟨hv₀_conc, hS₁_conc, _⟩ := heval₀_l.to_llbc_of_isConcrete hS_l
    obtain ⟨hS₁_wf, _, hev₀_l⟩ := heval₀_l.evalVal_some hS_wf
    obtain ⟨hS₁_r_wf, _, hev₀_r⟩ := heval₀_r.evalVal_some (hrel.preserves_wf hS_wf)
    obtain ⟨n₀, rfl, hev₀_r_int, hrel₁⟩ :=
      ValStateRelEnv.int_inv_of_isIntOrSymInt_of_isConcrete hS₁_wf hval₀ hv₀ hv₀_conc ⟨_, hev₀_l⟩ ⟨_, hev₀_r⟩
    cases hev₀_r_step.det hev₀_r_int
    obtain ⟨v₁_l, S₂_l, heval₁_l, hval₁⟩ := EvalOpEnv.preserves_rel hS₁_wf hrel₁ heval₁_r
    obtain ⟨hv₁_conc, _, _⟩ := heval₁_l.to_llbc_of_isConcrete hS₁_conc
    obtain ⟨hS₂_wf, _, hev₁_l⟩ := heval₁_l.evalVal_some hS₁_wf
    obtain ⟨hS₂_r_wf, _, hev₁_r⟩ := heval₁_r.evalVal_some hS₁_r_wf
    obtain ⟨n₁, rfl, hev₁_r_int, hrel₂⟩ :=
      ValStateRelEnv.int_inv_of_isIntOrSymInt_of_isConcrete hS₂_wf hval₁ hv₁ hv₁_conc ⟨_, hev₁_l⟩ ⟨_, hev₁_r⟩
    cases hev₁_r_step.det hev₁_r_int
    have hrel_sym := fun w => hrel₂.trans (StateRelEnv.set_fresh_symVar_right hS₂_r_wf hfresh_r w)
    rcases hbop with rfl | rfl
    · exact ⟨.lit (.bool (decide (n₀ ≤ n₁))), S₂_l, .binOpLe heval₀_l heval₁_l,
        ValStateRelEnv.toSymbolic hS₂_wf (hrel_sym _) rfl rfl hfresh_r
          (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, translateBinOp, HLLC.evalBinOp, Val.evalClearable, evalLit]) rfl rfl⟩
    · exact ⟨.lit (.bool (decide (n₀ = n₁))), S₂_l, .binOpEq heval₀_l heval₁_l,
        ValStateRelEnv.toSymbolic hS₂_wf (hrel_sym _) rfl rfl hfresh_r
          (by simp [EnvState.stepTo, HLLCEnv.lookup?_set, translateBinOp, HLLC.evalBinOp, Val.evalClearable, evalLit]) rfl rfl⟩

abbrev EvalRval.preserves_rel := @EvalRvalEnv.preserves_rel

/-! ## Section 5: `StepEvalStmtEnv.preserves_rel_of_reorg` (Theorem C.4 of arXiv:2404.02680) -/

/-- **Theorem C.4 (`StepEvalStmtEnv.preserves_rel_of_reorg`, Appendix C of arXiv:2404.02680)**:
    Parameterized by `ReorgEnv .llbcPlus` preservation (`hreorg_pres`),
    step-indexed statement evaluation `StepEvalStmtEnv .llbcPlus` preserves `StateRelEnv`. -/
theorem StepEvalStmtEnv.preserves_rel_of_reorg
    (hreorg_pres : ∀ {S_l S_r S'_r : EnvState},
      S_l.WF →
      StateRelEnv S_l S_r → ReorgEnv .llbcPlus S_r S'_r →
      ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r)
    {prog : Prog} {n : Nat} {S_l S_r : EnvState} {s : Stmt} {res_r : StepResultEnv}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (heval : StepEvalStmtEnv .llbcPlus prog n S_r s res_r) :
    ∃ res_l, StepEvalStmtEnv .llbcPlus prog n S_l s res_l ∧ StepResultRelEnv res_l res_r := by
  induction heval generalizing S_l with
  | zero _ s₀ =>
    exact ⟨.div, .zero S_l s₀, .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨S₁_l, hreorg_l, hrel₁⟩ := hreorg_pres hS_wf hrel hreorg
    have hS₁_l := (hreorg_l.to_llbc_of_isConcrete hS_l).1
    have hS₁_wf := hreorg_l.preserves_wf hS_wf
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hS₁_l hS₁_wf hrel₁
    exact ⟨res_l, .reorg hreorg_l heval_l, hres_rel⟩
  | postReorg _ hreorg ih =>
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel₁ =>
      have hS₁_wf := heval_l.preserves_wf hS_wf
      obtain ⟨S₂_l, hreorg_l, hrel₂⟩ := hreorg_pres hS₁_wf hrel₁ hreorg
      exact ⟨.done _ S₂_l, .postReorg heval_l hreorg_l, .done hrel₂⟩
  | skip n₀ _ =>
    exact ⟨.done .unit S_l, .skip n₀ S_l, .done hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hS_l hS_wf hrel
    cases hrel₀ with
    | done hrel₁ =>
      have hS₁_l := (StepEvalStmtEnv.to_llbc_of_isConcrete hS_l hs₀_l).1 _ _ rfl
      have hS₁_wf := hs₀_l.preserves_wf hS_wf
      obtain ⟨res₁_l, hs₁_l, hrel₁'⟩ := ih₁ hS₁_l hS₁_wf hrel₁
      exact ⟨res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hS_l hS_wf hrel
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨_, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hS_l hS_wf hrel
    cases hrel₀ with
    | div =>
      exact ⟨.div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨v_l, S'_l, hcond_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hcond
    obtain ⟨hS'_wf, _, hev_l⟩ := hcond_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
    have hS'_l := (hcond_l.to_llbc_of_isConcrete hS_l).2.1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS'_l hS'_wf hrel'
    exact ⟨res_l, .ifTrue hcond_l hs_l, hres_rel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨v_l, S'_l, hcond_l, hval_rel⟩ := EvalOpEnv.preserves_rel hS_wf hrel hcond
    obtain ⟨hS'_wf, _, hev_l⟩ := hcond_l.evalVal_some hS_wf
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
    have hS'_l := (hcond_l.to_llbc_of_isConcrete hS_l).2.1
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS'_l hS'_wf hrel'
    exact ⟨res_l, .ifFalse hcond_l hs_l, hres_rel⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hS_wf hrel hread hbranch
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    exact ⟨res_l, .matchSum hread_l hbranch_l hs_l, hres_rel⟩
  | output hread hcopy =>
    obtain ⟨v_l, v'_l, _, hread_l, hcopy_l, _⟩ := ReadPlace.copy_preserves_rel hS_wf hrel hread hcopy
    exact ⟨.done .unit S_l, .output hread_l hcopy_l, .done hrel⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    obtain ⟨v_l, S'_l, hrv_l, hval_rel⟩ := EvalRvalEnv.preserves_rel hS_l hS_wf hrel hrv
    obtain ⟨hS'_wf, _, hev_l⟩ := hrv_l.evalVal_some hS_wf
    obtain ⟨_, _, hev_r⟩ := hrv.evalVal_some (hrel.preserves_wf hS_wf)
    have hwrite_r : AssignWriteEnv _ _ _ _ :=
      .mk hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor
    obtain ⟨_, hwrite_l, hrel_out⟩ :=
      AssignWriteEnv.preserves_rel hS'_wf hval_rel hwrite_r hrv.toEvalRval.canBeRval_true ⟨_, hev_l⟩ ⟨_, hev_r⟩
    cases hwrite_l with
    | mk hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l' hsize_p_l hsize_v_l hty_bor_l =>
      exact ⟨_, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l' hsize_p_l hsize_v_l hty_bor_l,
        .done hrel_out⟩
  | ret n₀ _ =>
    exact ⟨.done .ret S_l, .ret n₀ S_l, .done hrel⟩
  | panic n₀ _ =>
    exact ⟨.done .panic S_l, .panic n₀ S_l, .done hrel⟩
  | brk n₀ _ i =>
    exact ⟨.done (.brk i) S_l, .brk n₀ S_l i, .done hrel⟩
  | cont n₀ _ i =>
    exact ⟨.done (.cont i) S_l, .cont n₀ S_l i, .done hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁_l, hs₁_l, hrel₁⟩ := ih₁ hS_l hS_wf hrel
    cases hrel₁ with
    | done hrel₁' =>
      have hS₁_l := (StepEvalStmtEnv.to_llbc_of_isConcrete hS_l hs₁_l).1 _ _ rfl
      have hS₁_wf := hs₁_l.preserves_wf hS_wf
      obtain ⟨res₂_l, hs₂_l, hrel₂⟩ := ih₂ hS₁_l hS₁_wf hrel₁'
      exact ⟨res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hS_l hS_wf hrel
    cases hres_rel with
    | div =>
      exact ⟨.div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨S₁_l, hargs_l, hrel₁⟩ := PassArgsEnv.preserves_rel hS_wf hrel hargs
    have hS₁_l := (hargs_l.to_llbc_of_isConcrete hS_l).1
    have hS₁_wf := hargs_l.preserves_wf hS_wf
    obtain ⟨S₂_l, hinit_l, hS₂_wf, hrel₂⟩ := hinit.preserves_rel hS₁_wf hrel₁
    have hS₂_l := hinit_l.isConcrete hS₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hS₂_l hS₂_wf hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      have hS₃_wf := hbody_l.preserves_wf hS₂_wf
      obtain ⟨S₄_l, hdrop_l, hrel₄⟩ := hdrop.preserves_rel hS₃_wf hrel₃'
      have hS₄_wf := hdrop_l.preserves_wf hS₃_wf
      obtain ⟨S₅_l, hpop_l, hrel₅⟩ := hpop.preserves_rel hS₄_wf hrel₄
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨_, .callRet hfd hargs_l hinit_l hbody_l hdrop_l hpop_l, .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨S₁_l, hargs_l, hrel₁⟩ := PassArgsEnv.preserves_rel hS_wf hrel hargs
    have hS₁_l := (hargs_l.to_llbc_of_isConcrete hS_l).1
    have hS₁_wf := hargs_l.preserves_wf hS_wf
    obtain ⟨S₂_l, hinit_l, hS₂_wf, hrel₂⟩ := hinit.preserves_rel hS₁_wf hrel₁
    have hS₂_l := hinit_l.isConcrete hS₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hS₂_l hS₂_wf hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨_, .callPanic hfd hargs_l hinit_l hbody_l, .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨S₁_l, hargs_l, hrel₁⟩ := PassArgsEnv.preserves_rel hS_wf hrel hargs
    have hS₁_l := (hargs_l.to_llbc_of_isConcrete hS_l).1
    have hS₁_wf := hargs_l.preserves_wf hS_wf
    obtain ⟨S₂_l, hinit_l, hS₂_wf, hrel₂⟩ := hinit.preserves_rel hS₁_wf hrel₁
    have hS₂_l := hinit_l.isConcrete hS₁_l
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hS₂_l hS₂_wf hrel₂
    cases hrel₃ with
    | div =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨.div, .callDiv hfd hargs_l hinit_l hbody_l, .div⟩

abbrev StepEvalStmt.preserves_rel_of_reorg := @StepEvalStmtEnv.preserves_rel_of_reorg

end LeanDev.LLBCSharp
