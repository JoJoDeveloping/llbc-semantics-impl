import LeanDev.LLBCSharp.Reborrow.BorrowRewrite

namespace LeanDev.LLBCSharp

/-! ## Section 1: Synchronized Path-Lifting Relations -/

theorem ValHole.step_append_ne_here (vh₀ : ValHole) (δ : ValStep) (vh : ValHole) :
    (vh₀.step δ).append vh ≠ .here := by
  cases vh <;> simp [ValHole.append]

/-- Synchronized path-lifting witness from `vh_f` in `v_f` to `vh_l` in `v` along `SharedReborrowVal`. -/
inductive SharedReborrowSyncFresh (Ω : State) :
    Val → Val → Val → List (Loan × Loan) → ValHole → ValHole → Prop where
  | here {v v_k v_f : Val} {splits : List (Loan × Loan)} :
      SharedReborrowVal Ω v v_k v_f splits →
      SharedReborrowSyncFresh Ω v v_k v_f splits .here .here
  | left {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
        (Hole.ValHole.prepend .left vh_f) (Hole.ValHole.prepend .left vh_l)
  | right {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
        (Hole.ValHole.prepend .right vh_f) (Hole.ValHole.prepend .right vh_l)
  | fst {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω a a_k a_f splits_a vh_f vh_l →
      SharedReborrowVal Ω b b_k b_f splits_b →
      SharedReborrowSyncFresh Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .fst vh_f) (Hole.ValHole.prepend .fst vh_l)
  | snd {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowVal Ω a a_k a_f splits_a →
      SharedReborrowSyncFresh Ω b b_k b_f splits_b vh_f vh_l →
      SharedReborrowSyncFresh Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .snd vh_f) (Hole.ValHole.prepend .snd vh_l)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      vh_f ≠ .here →
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
        vh_f (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)

theorem SharedReborrowSyncFresh.to_pathLift {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l) :
    Val.RPathLift v v_f vh_f vh_l := by
  induction hsync with
  | here _ => exact .here
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | fst _ _ ih => exact .fst ih
  | snd ha _ ih => exact .snd ha.sizeof_fresh.symm ih
  | loanShr_keep hne _ ih => exact .dropLoanShr hne ih
  | loanShr_fresh _ ih => exact .loanShr ih
  | loanShr_split_keep _ ih => exact .loanShr ih
  | loanShr_split_fresh _ ih => exact .loanShr ih

theorem SharedReborrowSyncFresh.via_inner_loanShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l vh₀ vh : ValHole}
    {ℓ_b : Loan} {w_f : Val}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l)
    (heq : vh_f = (vh₀.step .loanShr).append vh)
    (hlook₀ : v_f.lookup vh₀ = some (.loanShr ℓ_b w_f)) :
    ∃ vh₀_l ℓ_l w_l vh₁_l,
      vh_l = (vh₀_l.step .loanShr).append vh₁_l ∧
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.RPathLift w_l w_f vh vh₁_l := by
  induction hsync generalizing vh₀ with
  | here =>
    exact False.elim (ValHole.step_append_ne_here vh₀ .loanShr vh heq.symm)
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .left vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .left vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .right vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .right vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | fst _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .fst vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .fst vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_left _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_b⟩
      · exact Or.inr (List.mem_append_left _ hsp)
  | snd _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .snd vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .snd vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_right _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_b⟩
      · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep _ _ ih =>
    obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq hlook₀
    refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
      (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_, hpl⟩
    rcases hsp with ⟨rfl, hmem_b⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
    · exact Or.inr hsp
  | loanShr_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr hsp
  | loanShr_split_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inr List.mem_cons_self, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

/-- Synchronized path-lifting witness from `vh_k` in `v_k` to `vh_l` in `v` along `SharedReborrowVal`. -/
inductive SharedReborrowSyncKeep (Ω : State) :
    Val → Val → Val → List (Loan × Loan) → ValHole → ValHole → Prop where
  | here {v v_k v_f : Val} {splits : List (Loan × Loan)} :
      SharedReborrowVal Ω v v_k v_f splits →
      SharedReborrowSyncKeep Ω v v_k v_f splits .here .here
  | sym {v : Val} {σ : SymId} {τ : Ty} {vh_k : ValHole} {u_k : Val} :
      v.isPlainVal = Bool.true →
      Ω.FreshSym σ →
      v.sizeof = τ.sizeof →
      v.ty = τ →
      v.lookup vh_k = some u_k →
      SharedReborrowSyncKeep Ω v v (.sym σ τ) [] vh_k vh_k
  | left {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
        (Hole.ValHole.prepend .left vh_k) (Hole.ValHole.prepend .left vh_l)
  | right {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
        (Hole.ValHole.prepend .right vh_k) (Hole.ValHole.prepend .right vh_l)
  | fst {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω a a_k a_f splits_a vh_k vh_l →
      SharedReborrowVal Ω b b_k b_f splits_b →
      SharedReborrowSyncKeep Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .fst vh_k) (Hole.ValHole.prepend .fst vh_l)
  | snd {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowVal Ω a a_k a_f splits_a →
      SharedReborrowSyncKeep Ω b b_k b_f splits_b vh_k vh_l →
      SharedReborrowSyncKeep Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .snd vh_k) (Hole.ValHole.prepend .snd vh_l)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      vh_k ≠ .here →
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
        vh_k (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)

theorem SharedReborrowSyncKeep.to_pathLift {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l) :
    Val.RPathLift v v_k vh_k vh_l := by
  induction hsync with
  | here _ => exact .here
  | sym _ _ _ _ hlook => exact Val.RPathLift.refl hlook
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | fst _ _ ih => exact .fst ih
  | snd ha _ ih => exact .snd ha.sizeof_keep.symm ih
  | loanShr_keep _ ih => exact .loanShr ih
  | loanShr_fresh hne _ ih => exact .dropLoanShr hne ih
  | loanShr_split_keep _ ih => exact .loanShr ih
  | loanShr_split_fresh _ ih => exact .loanShr ih

private theorem Val.isPlainVal_of_lookup_priv {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook
      have hp' := ih hp; simp [Val.isPlainVal] at hp'; exact hp'.1
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook
      have hp' := ih hp; simp [Val.isPlainVal] at hp'; exact hp'.2
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook
      have hp' := ih hp; simpa [Val.isPlainVal] using hp'
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook
      have hp' := ih hp; simpa [Val.isPlainVal] using hp'
    · split at hlook <;> try contradiction
      rename_i ℓ a hp
      have hp' := ih hp; simp [Val.isPlainVal] at hp'
    · split at hlook <;> try contradiction
      rename_i ℓ a hp
      have hp' := ih hp; simp [Val.isPlainVal] at hp'

theorem SharedReborrowSyncKeep.via_inner_loanShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l vh₀ vh : ValHole}
    {ℓ_b : Loan} {w_k : Val}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l)
    (heq : vh_k = (vh₀.step .loanShr).append vh)
    (hlook₀ : v_k.lookup vh₀ = some (.loanShr ℓ_b w_k)) :
    ∃ vh₀_l ℓ_l w_l vh₁_l,
      vh_l = (vh₀_l.step .loanShr).append vh₁_l ∧
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.RPathLift w_l w_k vh vh₁_l := by
  induction hsync generalizing vh₀ with
  | here =>
    exact False.elim (ValHole.step_append_ne_here vh₀ .loanShr vh heq.symm)
  | sym hplain _ _ _ _ =>
    have hbad := Val.isPlainVal_of_lookup_priv hplain hlook₀
    simp [Val.isPlainVal] at hbad
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .left vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .left vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .right vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .right vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | fst _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .fst vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .fst vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_left _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_b⟩
      · exact Or.inr (List.mem_append_left _ hsp)
  | snd _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .snd vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .snd vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_right _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_b⟩
      · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr hsp
  | loanShr_fresh _ _ ih =>
    obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq hlook₀
    refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
      (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_, hpl⟩
    rcases hsp with ⟨rfl, hmem_b⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
    · exact Or.inr hsp
  | loanShr_split_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inr List.mem_cons_self, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

/-! ### Synchronized Reuse & Wrap/Split Theorems -/

private theorem SharedReborrowVal.isLoanShr_left_of_fresh {Ω : State}
    {v v_k : Val} {ℓ_r : Loan} {w_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k (.loanShr ℓ_r w_f) splits) :
    ∃ ℓ w, v = .loanShr ℓ w := by
  generalize hvf : Val.loanShr ℓ_r w_f = vf at h
  cases h with
  | loanShr_keep _ | loanShr_fresh _ | loanShr_split_keep _ | loanShr_split_fresh _ =>
    exact ⟨_, _, rfl⟩
  | _ => cases hvf

private theorem SharedReborrowVal.isLoanShr_left_of_keep {Ω : State}
    {v v_f : Val} {ℓ_r : Loan} {w_k : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v (.loanShr ℓ_r w_k) v_f splits) :
    ∃ ℓ w, v = .loanShr ℓ w := by
  generalize hvk : Val.loanShr ℓ_r w_k = vk at h
  cases h with
  | sym hplain _ _ _ => subst hvk; simp [Val.isPlainVal] at hplain
  | loanShr_keep _ | loanShr_fresh _ | loanShr_split_keep _ | loanShr_split_fresh _ =>
    exact ⟨_, _, rfl⟩
  | _ => cases hvk

theorem SharedReborrowSyncFresh.of_lookup_loanShr {Ω : State}
    {v v_k v_f w_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    (hlook_f : v_f.lookup vh_f = some (.loanShr ℓ_r w_f)) :
    ∃ vh_l ℓ_l w_l,
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) := by
  induction hpart generalizing vh_f with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    cases hEq
  | sym _ _ _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    cases hEq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_f
      exact ⟨Hole.ValHole.prepend .left vh_l, ℓ_l, w_l, .left τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_f
      exact ⟨Hole.ValHole.prepend .right vh_l, ℓ_l, w_l, .right τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | pair ha hb _ iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := iha hns.1 hlook_f
        refine ⟨Hole.ValHole.prepend .fst vh_l, ℓ_l, w_l, .fst hsync hb,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_left _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_r⟩
        · exact Or.inr (List.mem_append_left _ hsp)
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ihb hns.2 hlook_f
        refine ⟨Hole.ValHole.prepend .snd vh_l, ℓ_l, w_l, .snd ha hsync,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_right _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_r⟩
        · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hinner ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    have hne : vh_f ≠ .here := by
      rintro rfl
      simp only [Val.lookup, Option.some.injEq] at hlook_f
      subst hlook_f
      obtain ⟨ℓ', w', hEq⟩ := hinner.isLoanShr_left_of_fresh
      exact Val.outerLoanShr?_isNone_iff.mp hns.1 ℓ' w' hEq
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
    refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_keep hne hsync,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_⟩
    rcases hsp with ⟨rfl, hmem_r⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
    · exact Or.inr hsp
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_fresh hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr hsp
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_keep hinner), rfl,
        List.mem_cons_self, Or.inr List.mem_cons_self⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_fresh hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

theorem SharedReborrowSyncKeep.of_lookup_loanShr {Ω : State}
    {v v_k v_f w_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    (hlook_k : v_k.lookup vh_k = some (.loanShr ℓ_r w_k)) :
    ∃ vh_l ℓ_l w_l,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) := by
  induction hpart generalizing vh_k with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k
    cases hEq
  | sym hplain _ _ _ =>
    have hbad := Val.isPlainVal_of_lookup_priv hplain hlook_k
    simp [Val.isPlainVal] at hbad
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_k
      exact ⟨Hole.ValHole.prepend .left vh_l, ℓ_l, w_l, .left τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_k
      exact ⟨Hole.ValHole.prepend .right vh_l, ℓ_l, w_l, .right τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | pair ha hb _ iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := iha hns.1 hlook_k
        refine ⟨Hole.ValHole.prepend .fst vh_l, ℓ_l, w_l, .fst hsync hb,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_left _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_r⟩
        · exact Or.inr (List.mem_append_left _ hsp)
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ihb hns.2 hlook_k
        refine ⟨Hole.ValHole.prepend .snd vh_l, ℓ_l, w_l, .snd ha hsync,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_right _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_r⟩
        · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_keep hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr hsp
  | loanShr_fresh hinner ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    have hne : vh_k ≠ .here := by
      rintro rfl
      simp only [Val.lookup, Option.some.injEq] at hlook_k
      subst hlook_k
      obtain ⟨ℓ', w', hEq⟩ := hinner.isLoanShr_left_of_keep
      exact Val.outerLoanShr?_isNone_iff.mp hns.1 ℓ' w' hEq
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
    refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_fresh hne hsync,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_⟩
    rcases hsp with ⟨rfl, hmem_r⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
    · exact Or.inr hsp
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_keep hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_fresh hinner), rfl,
        List.mem_cons_self, Or.inr List.mem_cons_self⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

theorem SharedReborrowVal.sync_wrap_or_split_kept_of_lookup_fresh {Ω : State}
    {v v_k v_f u_f v'_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_f : v_f.lookup vh_f = some u_f)
    (hnotLoan_f : ∀ ℓ w, u_f ≠ .loanShr ℓ w)
    (hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f)
    (hupd_f : v_f.update vh_f (.loanShr ℓ_r u_f) = some v'_f) :
    (∃ vh_l u_l v',
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_f ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v_k v'_f splits) ∨
    (∃ vh_l ℓ_a u_l u_k splits_u pre suf,
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  induction hpart generalizing vh_f v'_f with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .lit l, .loanShr ℓ_r (.lit l), .here (.lit l), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.lit l)⟩
  | borrowShr ℓ τ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .borrowShr ℓ τ, .loanShr ℓ_r (.borrowShr ℓ τ), .here (.borrowShr ℓ τ), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.borrowShr ℓ τ)⟩
  | sym hplain hfresh hsize hty =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    refine ⟨.here, _, .loanShr ℓ_r _, .here (.sym hplain hfresh hsize hty), rfl, ?_,
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
      .loanShr_fresh (.sym hplain hfresh hsize hty)⟩
    intro ℓ w hEq; subst hEq; simp [Val.isPlainVal] at hplain
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.left τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.left τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .left h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ, .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .left vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .left τ hsync', .left τ hkept, .left τ hpart'⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.right τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.right τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .right h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ, .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .right vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .right τ hsync', .right τ hkept, .right τ hpart'⟩
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.pair ha hb hdisj), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.pair ha hb hdisj)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨a_f', hupd_fa, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .fst h)
        rcases iha hlook_f hnotStep_f' hupd_fa with
          ⟨vh_l', u_l, a', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart_a'⟩
        · left
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _, .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .fst vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf ++ _,
            .fst hsync' hb, .fst hkept hb hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart_a' hb (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
            exact hdisj σ)
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨b_f', hupd_fb, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .snd h)
        rcases ihb hlook_f hnotStep_f' hupd_fb with
          ⟨vh_l', u_l, b', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart_b'⟩
        · left
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b', .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .snd vh_l', ℓ_a, u_l, u_k, splits_u, _ ++ pre, suf,
            .snd ha hsync', .snd ha hkept hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart_b' (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
            exact hdisj σ)
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      right
      exact ⟨.here, _, _, _, _, [], _, .here (.loanShr_keep hinner),
        .here hinner, .loanShr_split_keep hinner⟩
    · have hne_f : Hole.ValHole.prepend δ₀ vh_f' ≠ .here := Hole.ValHole.prepend_ne_here δ₀ vh_f'
      rcases ih hlook_f hnotStep_f hupd_f with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_f
        left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          .loanShr_keep hne_f hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_keep hne_f hsync', .loanShr_keep hkept, .loanShr_keep hpart'⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_fresh hsync', .loanShr_fresh hkept, .loanShr_fresh hpart'⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_keep hsync', .loanShr_split_keep hkept,
          .loanShr_split_keep hpart'⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_fresh hsync', .loanShr_split_fresh hkept,
          .loanShr_split_fresh hpart'⟩

private theorem SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv {Ω : State} {v u v' : Val}
    {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup .here = some u)
    (hupd : v.update .here (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  simp only [Val.lookup, Option.some.injEq] at hlook
  simp only [Val.update, Option.some.injEq] at hupd
  subst hlook; subst hupd
  refine ⟨.sym base v.ty,
    .loanShr_keep (.sym hv (State.freshSym_of_maxSym_lt hbase) v.sizeof_ty.symm rfl),
    rfl, v.sizeof_ty, rfl, ?_⟩
  intro σ hlt; exact beq_false_of_ne (Nat.ne_of_lt hlt)

private theorem SharedReborrowVal.keep_wrap_of_isPlainVal_priv {Ω : State} {v u v' : Val}
    {vh : ValHole} {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  induction v generalizing vh v' base with
  | lit l =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | sym σ₀ τ₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.left w₀ τ, .left τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.right w₀ τ, .right τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupd_a, rfl⟩ := hupd
        obtain ⟨w_a, hpart_a, hplain_a, hsz_a, hty_a, hno_a⟩ :=
          iha (base + 1) (Nat.lt_succ_of_lt hbase) hv.1 hlook hupd_a
        have hb_part : SharedReborrowVal Ω b b (.sym base b.ty) [] :=
          .sym hv.2 (State.freshSym_of_maxSym_lt hbase) b.sizeof_ty.symm rfl
        refine ⟨.pair w_a (.sym base b.ty), .pair hpart_a hb_part ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inl (hno_a base (Nat.lt_succ_self base))
          · exact Or.inr (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_a]
        · simp [Val.sizeof, hsz_a, b.sizeof_ty]
        · simp [Val.ty, hty_a]
        · intro σ hlt
          simp [Val.containsSym, hno_a σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupd_b, rfl⟩ := hupd
        obtain ⟨w_b, hpart_b, hplain_b, hsz_b, hty_b, hno_b⟩ :=
          ihb (base + 1) (Nat.lt_succ_of_lt hbase) hv.2 hlook hupd_b
        have ha_part : SharedReborrowVal Ω a a (.sym base a.ty) [] :=
          .sym hv.1 (State.freshSym_of_maxSym_lt hbase) a.sizeof_ty.symm rfl
        refine ⟨.pair (.sym base a.ty) w_b, .pair ha_part hpart_b ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inr (hno_b base (Nat.lt_succ_self base))
          · exact Or.inl (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_b]
        · simp [Val.sizeof, hsz_b, a.sizeof_ty]
        · simp [Val.ty, hty_b]
        · intro σ hlt
          simp [Val.containsSym, hno_b σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
  | bot _ | borrowShr _ | borrowMut _ _ | borrowRes _
  | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at hv

private theorem Val.containsSym_false_of_update_sym_priv {u w_sym u' : Val} {vh : ValHole} {σ₀ σ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u')
    (hw : w_sym.containsSym σ = Bool.false)
    (hfalse : u'.containsSym σ = Bool.false) :
    u.containsSym σ = Bool.false := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      exact ih hlook hv₀' hfalse
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨iha hlook ha' hfalse.1, hfalse.2⟩
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨hfalse.1, ihb hlook hb' hfalse.2⟩

private theorem Val.containsSym_true_of_update_sym_priv {u w_sym u' : Val} {vh : ValHole} {σ₀ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u') :
    u'.containsSym σ₀ = Bool.true := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      simpa [Val.containsSym] using ih hlook hv₀'
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, iha hlook ha']
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, ihb hlook hb']

private theorem SharedReborrowVal.sync_wrap_or_split_fresh_of_lookup_keep_aux {Ω : State}
    {v v_k v_f u_k v'_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (base : Nat) (hbase : max Ω.maxSym v_f.maxSym < base)
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_k : v_k.lookup vh_k = some u_k)
    (hnotLoan_k : ∀ ℓ w, u_k ≠ .loanShr ℓ w)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    (∃ vh_l u_l v',
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits) ∨
    (∃ vh_l u_l v' vh_f_sym w_sym σ τ v_f_mid,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f_mid splits ∧
      v_f_mid.lookup vh_f_sym = some w_sym ∧
      v_f_mid.update vh_f_sym (.sym σ τ) = some v_f ∧
      v_f_mid.containsSym σ = Bool.false ∧
      (∀ σ' : SymId, σ' < base → w_sym.containsSym σ' = Bool.false) ∧
      w_sym.isPlainVal = Bool.true ∧
      Ω.FreshSym σ ∧
      w_sym.sizeof = τ.sizeof ∧
      w_sym.ty = τ) ∨
    (∃ vh_l ℓ_a u_l u_f splits_u pre suf,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  induction hpart generalizing vh_k v'_k with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k
    simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
    simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
    left
    exact ⟨.here, .lit l, .loanShr ℓ_r (.lit l), .here (.lit l), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_keep (.lit l)⟩
  | borrowShr ℓ τ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k
    simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
    simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
    left
    exact ⟨.here, .borrowShr ℓ τ, .loanShr ℓ_r (.borrowShr ℓ τ), .here (.borrowShr ℓ τ), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_keep (.borrowShr ℓ τ)⟩
  | @sym v_s σ τ hplain hfresh hsize hty =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      refine ⟨.here, v_s, .loanShr ℓ_r v_s, .here (.sym hplain hfresh hsize hty), rfl, hnotLoan_k,
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.sym hplain hfresh hsize hty)⟩
    · right; left
      have hbase_Ω : Ω.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbase
      have hbase_σ : σ < base := by
        have hle : σ ≤ (Val.sym σ τ).maxSym := Nat.le_refl _
        exact Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.le_max_right _ _)) hbase
      obtain ⟨w_sym, hpart_w, hplain_w, hsz_w, hty_w, hno_w⟩ :=
        SharedReborrowVal.keep_wrap_of_isPlainVal_priv base hbase_Ω hplain hlook_k hupd_k
      refine ⟨Hole.ValHole.prepend δ₀ vh_k', u_k, v'_k, .here, w_sym, σ, τ, w_sym,
        .sym hplain hfresh hsize hty hlook_k,
        hlook_k, hnotLoan_k, hnotStep_k, id, hupd_k,
        hpart_w, rfl, rfl, hno_w σ hbase_σ, hno_w,
        hplain_w, hfresh, hsz_w.trans hsize, hty_w.trans hty⟩
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.left τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.left τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .left h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ, .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ,
          Hole.ValHole.prepend .left vh_f_sym, w_sym, σ, τ_s, .left v_f_mid τ,
          .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_left hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .left vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .left τ hsync', .left τ hfresh_at, .left τ hpart'⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.right τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.right τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .right h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ, .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ,
          Hole.ValHole.prepend .right vh_f_sym, w_sym, σ, τ_s, .right v_f_mid τ,
          .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_right hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .right vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .right τ hsync', .right τ hfresh_at, .right τ hpart'⟩
  | @pair a a_k a_f b b_k b_f splits_a splits_b ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.pair ha hb hdisj), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.pair ha hb hdisj)⟩
    · simp only [Val.maxSym] at hbase
      have hbase_a : max Ω.maxSym a_f.maxSym < base := by omega
      have hbase_b : max Ω.maxSym b_f.maxSym < base := by omega
      have ha_max : a_f.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbase_a
      have hb_max : b_f.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbase_b
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      · rw [Val.update_prepend_eq] at hupd_k
        simp only [Option.map_eq_some_iff] at hupd_k
        obtain ⟨a_k', hupd_ka, rfl⟩ := hupd_k
        have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
          fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .fst h)
        rcases iha hbase_a hlook_k hnotStep_k' hupd_ka with
          ⟨vh_l', u_l, a', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a'⟩ |
          ⟨vh_l', u_l, a', vh_f_sym, w_sym, σ, τ_s, a_f_mid,
            hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a',
            hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
          ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart_a'⟩
        · left
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _, .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb hdisj⟩
        · right; left
          have hdisj_mid : ∀ σ' : SymId, a_f_mid.containsSym σ' = Bool.false ∨ b_f.containsSym σ' = Bool.false := by
            intro σ'
            by_cases hlt : σ' < base
            · rcases hdisj σ' with ha_f | hb_f
              · exact Or.inl (Val.containsSym_false_of_update_sym_priv hlook_sym hupd_sym (hno_w σ' hlt) ha_f)
              · exact Or.inr hb_f
            · exact Or.inr (Val.containsSym_false_of_maxSym_lt (Nat.lt_of_lt_of_le hb_max (Nat.le_of_not_lt hlt)))
          have hb_no_sym : b_f.containsSym σ = Bool.false := by
            rcases hdisj σ with ha_f | hb_f
            · rw [Val.containsSym_true_of_update_sym_priv hlook_sym hupd_sym] at ha_f
              cases ha_f
            · exact hb_f
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _,
            Hole.ValHole.prepend .fst vh_f_sym, w_sym, σ, τ_s, .pair a_f_mid _,
            .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb hdisj_mid,
            by simpa [Val.lookup_prepend_eq] using hlook_sym,
            Val.update_prepend_fst hupd_sym,
            by simp [Val.containsSym, hno_sym, hb_no_sym],
            hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
        · right; right
          refine ⟨Hole.ValHole.prepend .fst vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf ++ _,
            .fst hsync' hb, .fst hfresh_at hb hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart_a' hb hdisj
      · rw [Val.update_prepend_eq] at hupd_k
        simp only [Option.map_eq_some_iff] at hupd_k
        obtain ⟨b_k', hupd_kb, rfl⟩ := hupd_k
        have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
          fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .snd h)
        rcases ihb hbase_b hlook_k hnotStep_k' hupd_kb with
          ⟨vh_l', u_l, b', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b'⟩ |
          ⟨vh_l', u_l, b', vh_f_sym, w_sym, σ, τ_s, b_f_mid,
            hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b',
            hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
          ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart_b'⟩
        · left
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b', .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' hdisj⟩
        · right; left
          have hdisj_mid : ∀ σ' : SymId, a_f.containsSym σ' = Bool.false ∨ b_f_mid.containsSym σ' = Bool.false := by
            intro σ'
            by_cases hlt : σ' < base
            · rcases hdisj σ' with ha_f | hb_f
              · exact Or.inl ha_f
              · exact Or.inr (Val.containsSym_false_of_update_sym_priv hlook_sym hupd_sym (hno_w σ' hlt) hb_f)
            · exact Or.inl (Val.containsSym_false_of_maxSym_lt (Nat.lt_of_lt_of_le ha_max (Nat.le_of_not_lt hlt)))
          have ha_no_sym : a_f.containsSym σ = Bool.false := by
            rcases hdisj σ with ha_f | hb_f
            · exact ha_f
            · rw [Val.containsSym_true_of_update_sym_priv hlook_sym hupd_sym] at hb_f
              cases hb_f
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b',
            Hole.ValHole.prepend .snd vh_f_sym, w_sym, σ, τ_s, .pair _ b_f_mid,
            .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' hdisj_mid,
            by simpa [Val.lookup_prepend_eq] using hlook_sym,
            Val.update_prepend_snd hupd_sym,
            by simp [Val.containsSym, ha_no_sym, hno_sym],
            hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
        · right; right
          refine ⟨Hole.ValHole.prepend .snd vh_l', ℓ_a, u_l, u_f, splits_u, _ ++ pre, suf,
            .snd ha hsync', .snd ha hfresh_at hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart_b' hdisj
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          .loanShr_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .loanShr_keep hsync', .loanShr_keep hfresh_at, .loanShr_keep hpart'⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      right; right
      exact ⟨.here, _, _, _, _, [], _, .here (.loanShr_fresh hinner),
        .here hinner, .loanShr_split_fresh hinner⟩
    · have hne_k : Hole.ValHole.prepend δ₀ vh_k' ≠ .here := Hole.ValHole.prepend_ne_here δ₀ vh_k'
      rcases ih hbase hlook_k hnotStep_k hupd_k with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_k
        left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          .loanShr_fresh hne_k hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_k
        right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_fresh hne_k hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .loanShr_fresh hne_k hsync', .loanShr_fresh hfresh_at, .loanShr_fresh hpart'⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u,
          (_, _) :: pre, suf, .loanShr_split_keep hsync', .loanShr_split_keep hfresh_at,
          .loanShr_split_keep hpart'⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u,
          (_, _) :: pre, suf, .loanShr_split_fresh hsync', .loanShr_split_fresh hfresh_at,
          .loanShr_split_fresh hpart'⟩

theorem SharedReborrowVal.sync_wrap_or_split_fresh_of_lookup_keep {Ω : State}
    {v v_k v_f u_k v'_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_k : v_k.lookup vh_k = some u_k)
    (hnotLoan_k : ∀ ℓ w, u_k ≠ .loanShr ℓ w)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    (∃ vh_l u_l v',
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits) ∨
    (∃ vh_l u_l v' vh_f_sym w_sym σ τ v_f_mid,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f_mid splits ∧
      v_f_mid.lookup vh_f_sym = some w_sym ∧
      v_f_mid.update vh_f_sym (.sym σ τ) = some v_f ∧
      v_f_mid.containsSym σ = Bool.false ∧
      w_sym.isPlainVal = Bool.true ∧
      Ω.FreshSym σ ∧
      w_sym.sizeof = τ.sizeof ∧
      w_sym.ty = τ) ∨
    (∃ vh_l ℓ_a u_l u_f splits_u pre suf,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  rcases hpart.sync_wrap_or_split_fresh_of_lookup_keep_aux (max Ω.maxSym v_f.maxSym + 1)
      (Nat.lt_succ_self _) hlook_k hnotLoan_k hnotStep_k hupd_k with
    h₁ | ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      hsync, hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, _, hpl, hfr, hsz, hty⟩ | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      hsync, hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, hpl, hfr, hsz, hty⟩)
  · exact Or.inr (Or.inr h₃)

theorem SharedReborrowSyncFresh.lookup_ty_eq {Ω : State}
    {v v_k v_f u_l u_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l)
    (hlook_l : v.lookup vh_l = some u_l)
    (hlook_f : v_f.lookup vh_f = some u_f) :
    u_l.ty = u_f.ty := by
  induction hsync with
  | here hpart =>
    simp only [Val.lookup, Option.some.injEq] at hlook_l hlook_f
    subst hlook_l hlook_f
    exact hpart.ty_fresh.symm
  | left _ _ ih | right _ _ ih | fst _ _ ih | snd _ _ ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [Val.lookup_prepend_eq] at hlook_l hlook_f
    exact ih hlook_l hlook_f
  | loanShr_keep _ _ ih =>
    simp only [Val.lookup_prepend_eq] at hlook_l
    exact ih hlook_l hlook_f

theorem SharedReborrowSyncKeep.lookup_ty_eq {Ω : State}
    {v v_k v_f u_l u_k : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l)
    (hlook_l : v.lookup vh_l = some u_l)
    (hlook_k : v_k.lookup vh_k = some u_k) :
    u_l.ty = u_k.ty := by
  induction hsync with
  | here hpart =>
    simp only [Val.lookup, Option.some.injEq] at hlook_l hlook_k
    subst hlook_l hlook_k
    exact hpart.ty_keep.symm
  | sym _ _ _ _ _ =>
    rw [hlook_l] at hlook_k
    injection hlook_k with hEq
    exact congrArg Val.ty hEq
  | left _ _ ih | right _ _ ih | fst _ _ ih | snd _ _ ih
  | loanShr_keep _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [Val.lookup_prepend_eq] at hlook_l hlook_k
    exact ih hlook_l hlook_k
  | loanShr_fresh _ _ ih =>
    simp only [Val.lookup_prepend_eq] at hlook_l
    exact ih hlook_l hlook_k

end LeanDev.LLBCSharp
