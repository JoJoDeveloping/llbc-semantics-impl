import LeanDev.Examples.Utils.ReorgAndStateRel

namespace LeanDev.LLBCSharp

/-! ## Option & List Search Combinators -/

private theorem eq_of_orElse {α : Type} {o₁ o₂ : Option α} {x : α}
    (h : (o₁ <|> o₂) = some x) : o₁ = some x ∨ o₂ = some x := by
  cases ho : o₁ <;> simp only [ho, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
  · exact Or.inr h
  · injection h with hEq; subst hEq; exact Or.inl rfl

private theorem of_findSome? {α β : Type} {xs : List α} {f : α → Option β} {y : β}
    {P : Prop} (h : xs.findSome? f = some y) (hf : ∀ x ∈ xs, f x = some y → P) : P := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hfx : f x <;> rw [hfx] at h
    · exact ih h (fun z hz => hf z (List.mem_cons_of_mem x hz))
    · injection h with hEq; subst hEq; exact hf x List.mem_cons_self hfx

private def listSplits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map fun (pre, y, suf) => (x :: pre, y, suf)

private theorem eq_of_mem_listSplits {α : Type} {xs pre suf : List α} {x : α}
    (h : (pre, x, suf) ∈ listSplits xs) : xs = pre ++ [x] ++ suf := by
  induction xs generalizing pre with
  | nil => contradiction
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with ⟨rfl, rfl, rfl⟩ | hmem
    · rfl
    · obtain ⟨⟨pre', y, suf'⟩, hm, heq⟩ := List.mem_map.mp hmem
      rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp [ih hm]

private def hasLiveShrLoan (Ω : State) (ℓ : Loan) : Bool :=
  match Ω.findSharedLoanHole? ℓ with
  | some h_loan =>
    match Ω.lookup h_loan with
    | some (.loanShr ℓ' _) => ℓ' == ℓ
    | _ => Bool.false
  | none => Bool.false

private theorem exists_loanShr_of_hasLiveShrLoan {Ω : State} {ℓ : Loan}
    (h : hasLiveShrLoan Ω ℓ = Bool.true) :
    ∃ h_loan v_loan, Ω.lookup h_loan = some (.loanShr ℓ v_loan) := by
  simp only [hasLiveShrLoan] at h
  split at h <;> try contradiction
  rename_i h_loan _
  split at h <;> try contradiction
  rename_i ℓ' v_loan hlook
  simp only [beq_iff_eq] at h
  subst h
  exact ⟨h_loan, v_loan, hlook⟩

/-- The loaned value `w` of a live shared loan `loan^s ℓ w` in `Ω`, if any. -/
private def liveShrLoanVal? (Ω : State) (ℓ : Loan) : Option Val :=
  match Ω.findSharedLoanHole? ℓ with
  | some h_loan =>
    match Ω.lookup h_loan with
    | some (.loanShr ℓ' w) => if ℓ' == ℓ then some w else none
    | _ => none
  | none => none

private theorem exists_loanShr_of_liveShrLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (h : liveShrLoanVal? Ω ℓ = some w) :
    ∃ h_loan, Ω.lookup h_loan = some (.loanShr ℓ w) := by
  simp only [liveShrLoanVal?] at h
  split at h <;> try contradiction
  rename_i h_loan _
  split at h <;> try contradiction
  rename_i ℓ' w' hlook
  split at h <;> try contradiction
  rename_i hℓ
  simp only [beq_iff_eq] at hℓ
  subst hℓ
  injection h with hEq
  subst hEq
  exact ⟨h_loan, hlook⟩

/-! ## Computable Value Join (`joinValAuto?`) and State Join (`joinStateAuto?`) -/

def Val.isLoanShr : Val → Bool
  | .loanShr _ _ => Bool.true
  | _ => Bool.false

theorem Val.not_loanShr_of_isLoanShr_false {v : Val} (h : v.isLoanShr = Bool.false) :
    ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by
  cases v <;> simp [Val.isLoanShr] at h ⊢

def Hole.isStepLoanShr : Hole → Bool
  | .step _ .loanShr => Bool.true
  | _ => Bool.false

theorem Hole.not_stepLoanShr_of_isStepLoanShr_false {h : Hole} (hh : h.isStepLoanShr = Bool.false) :
    ∀ h', h ≠ .step h' .loanShr := by
  cases h with
  | id _ | abs _ _ => intro _ hEq; cases hEq
  | step h' δ => cases δ <;> simp [Hole.isStepLoanShr] at hh ⊢

private def joinValLeaf? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) :
    Option (Val × List MarkedRegionAbs) :=
  (if v₀ == v₁ && v₀.isPlainVal then some (v₀, []) else none) <|>
  (match v₀ with
   | .bot τ₀ =>
     withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun nextId =>
     match toAbsAuto? nextId [] v₁ with
     | some (As, _) =>
       if !h.insideBorrowedValue && !v₁.hasOuterLoan &&
          As.all (fun A => !Ω_l.hasAbsId A.absId) &&
          As.all (fun A => !Ω_r.hasAbsId A.absId) &&
          decide (v₁.sizeof = τ₀.sizeof) && decide (EqUpToRegions v₁.ty τ₀) then
         some (.bot τ₀, As.map MarkedRegionAbs.markRight)
       else none
     | none => none
   | _ => none) <|>
  (match v₁ with
   | .bot τ₁ =>
     withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun nextId =>
     match toAbsAuto? nextId [] v₀ with
     | some (As, _) =>
       if !h.insideBorrowedValue && !v₀.hasOuterLoan &&
          As.all (fun A => !Ω_l.hasAbsId A.absId) &&
          As.all (fun A => !Ω_r.hasAbsId A.absId) &&
          decide (v₀.sizeof = τ₁.sizeof) && decide (EqUpToRegions v₀.ty τ₁) then
         some (.bot τ₁, As.map MarkedRegionAbs.markLeft)
       else none
     | none => none
   | _ => none) <|>
  (match v₀, v₁ with
   | .borrowShr ℓ₀ τ_b₀, .borrowShr ℓ₁ τ_b₁ =>
     match Ω_l.findSharedLoanHole? ℓ₀, Ω_r.findSharedLoanHole? ℓ₁ with
     | some h_loan₀, some h_loan₁ =>
       match Ω_l.lookup h_loan₀, Ω_r.lookup h_loan₁ with
       | some (.loanShr ℓ₀' w₀), some (.loanShr ℓ₁' w₁) =>
         withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₂ =>
         withNat Ω_l.nextSym fun σ₀ =>
         withNat Ω_r.nextSym fun σ₁ =>
         withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId₀ =>
         let absId₁ := absId₀ + 1
         let τ₀ := w₀.ty
         let τ₁ := w₁.ty
         if ℓ₀' == ℓ₀ && ℓ₁' == ℓ₁ && w₀.isPlainVal && w₁.isPlainVal &&
            !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
            !Ω_l.hasSym σ₀ && !Ω_r.hasSym σ₁ &&
            !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
            !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
            decide (w₀.sizeof = τ₀.sizeof) && decide (w₁.sizeof = τ₁.sizeof) &&
            decide (h_loan₀.UniqueAbsIn Ω_l) && decide (h_loan₁.UniqueAbsIn Ω_r) &&
            decide (EqUpToRegions τ_b₁ τ_b₀) then
           some (.borrowShr ℓ₂ τ_b₀,
             [{ absId := absId₀, regions := [],
                vals := [MarkedVal.left (.borrowShr ℓ₀ τ₀), MarkedVal.left (.loanShr ℓ₂ (.sym σ₀ τ₀))] },
              { absId := absId₁, regions := [],
                vals := [MarkedVal.right (.borrowShr ℓ₁ τ₁), MarkedVal.right (.loanShr ℓ₂ (.sym σ₁ τ₁))] }])
         else none
       | _, _ => none
     | _, _ => none
   | .loanMut ℓ₀ τ₀, .loanMut ℓ₁ τ₁ =>
     withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₂ =>
     withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId =>
     if τ₀ == τ₁ && !h.insideSharedValue &&
        !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
        !Ω_l.hasAbsId absId && !Ω_r.hasAbsId absId then
       some (.loanMut ℓ₂ τ₀,
         [{ absId := absId, regions := [],
            vals := [MarkedVal.unmarked (.borrowMut ℓ₂ (.ignored τ₀)),
                     MarkedVal.left (.loanMut ℓ₀ τ₀),
                     MarkedVal.right (.loanMut ℓ₁ τ₀)] }])
     else none
   | .loanShr ℓ₀ w₀, .loanShr ℓ₁ w₁ =>
     withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₂ =>
     withNat (max Ω_l.nextSym Ω_r.nextSym) fun σ =>
     withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId =>
     let τ := w₀.ty
     match Ω_l.update h (.loanShr ℓ₂ w₀), Ω_r.update h (.loanShr ℓ₂ w₁) with
     | some Ω'_l, some Ω'_r =>
       if w₀.isPlainVal && w₁.isPlainVal &&
          !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
          !Ω_l.hasSym σ && !Ω_r.hasSym σ &&
          !Ω_l.hasAbsId absId && !Ω_r.hasAbsId absId &&
          !Ω'_l.hasLoanShr ℓ₀ && !Ω'_r.hasLoanShr ℓ₁ &&
          decide (w₀.sizeof = τ.sizeof) && decide (w₁.sizeof = τ.sizeof) &&
          decide (w₁.ty = τ) then
         some (.loanShr ℓ₂ (.sym σ τ),
           [{ absId := absId, regions := [],
              vals := [MarkedVal.unmarked (.borrowShr ℓ₂ τ),
                       MarkedVal.left (.loanShr ℓ₀ w₀),
                       MarkedVal.right (.loanShr ℓ₁ w₁)] }])
       else none
     | _, _ => none
   | _, _ => none) <|>
  (match v₀ with
   | .loanMut ℓ₀ τ =>
     match toAbsAuto? 0 [] v₁ with
     | some (As, _) =>
       withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₁ =>
       withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId₀ =>
       let absId₁ := absId₀ + 1
       if v₁.hasNoBorrowsOrBot && !h.insideSharedValue &&
          !Ω_l.hasLoan ℓ₁ && !Ω_r.hasLoan ℓ₁ &&
          !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
          !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
          decide (v₁.sizeof = τ.sizeof) && decide (v₁.ty = τ) then
         some (.loanMut ℓ₁ τ,
           [{ absId := absId₀, regions := [],
              vals := [MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.left (.loanMut ℓ₀ τ)] },
            { absId := absId₁, regions := [],
              vals := MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)) ::
                (As.flatMap RegionAbs.vals).map MarkedVal.right }])
       else none
     | none => none
   | _ => none) <|>
  (match v₁ with
   | .loanMut ℓ₀ τ =>
     match toAbsAuto? 0 [] v₀ with
     | some (As, _) =>
       withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₁ =>
       withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId₀ =>
       let absId₁ := absId₀ + 1
       if v₀.hasNoBorrowsOrBot && !h.insideSharedValue &&
          !Ω_l.hasLoan ℓ₁ && !Ω_r.hasLoan ℓ₁ &&
          !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
          !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
          decide (v₀.sizeof = τ.sizeof) && decide (v₀.ty = τ) then
         some (.loanMut ℓ₁ τ,
           [{ absId := absId₀, regions := [],
              vals := MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)) ::
                (As.flatMap RegionAbs.vals).map MarkedVal.left },
            { absId := absId₁, regions := [],
              vals := [MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.right (.loanMut ℓ₀ τ)] }])
       else none
     | none => none
   | _ => none) <|>
  (withNat (max Ω_l.nextSym Ω_r.nextSym) fun σ =>
   let τ := v₀.ty
   if v₀.isPlainVal && v₁.isPlainVal &&
      !Ω_l.hasSym σ && !Ω_r.hasSym σ &&
      decide (v₀.sizeof = τ.sizeof) && decide (v₁.sizeof = τ.sizeof) &&
      decide (v₁.ty = τ) then
     some (.sym σ τ, [])
   else none)

private theorem joinVal_of_joinValLeaf? {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val}
    {As : List MarkedRegionAbs}
    (hj : joinValLeaf? Ω_l Ω_r h v₀ v₁ = some (v₂, As)) :
    JoinVal Ω_l Ω_r h v₀ v₁ v₂ As := by
  unfold joinValLeaf? at hj
  simp only [withNat_eq] at hj
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl, hplain⟩
    injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .same Ω_l Ω_r h _ hplain
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    split at hbr <;> try contradiction
    rename_i As_inner _ hto
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hnotBor, hnoOuter⟩, hfl⟩, hfr⟩, hsz⟩, hty⟩
    injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .botLeft _ hnotBor hnoOuter (toAbsAuto?_spec hto).1
      (fun A hA => State.freshAbsId_of_hasAbsId_false (hfl A hA))
      (fun A hA => State.freshAbsId_of_hasAbsId_false (hfr A hA)) hsz (.refl _) hty
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    split at hbr <;> try contradiction
    rename_i As_inner _ hto
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hnotBor, hnoOuter⟩, hfl⟩, hfr⟩, hsz⟩, hty⟩
    injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .botRight _ hnotBor hnoOuter (toAbsAuto?_spec hto).1
      (fun A hA => State.freshAbsId_of_hasAbsId_false (hfl A hA))
      (fun A hA => State.freshAbsId_of_hasAbsId_false (hfr A hA)) hsz hty (.refl _)
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    · split at hbr <;> try contradiction
      split at hbr <;> try contradiction
      rename_i ℓ₀' w₀ ℓ₁' w₁ hlook₀ hlook₁
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hp₀⟩, hp₁⟩, hfl_l⟩, hfl_r⟩, hfs₀⟩, hfs₁⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz₀⟩, hsz₁⟩, hu₀⟩, hu₁⟩, hty_b⟩
      injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact .sharedBorrows _ _ _ _ _ _ _ [] [] hlook₀ hlook₁ hp₀ hp₁
        (State.freshLoan_of_hasLoan_false hfl_l) (State.freshLoan_of_hasLoan_false hfl_r)
        (State.freshSym_of_hasSym_false hfs₀) (State.freshSym_of_hasSym_false hfs₁)
        (State.freshAbsId_of_hasAbsId_false hfa₀_l) (State.freshAbsId_of_hasAbsId_false hfa₀_r)
        (State.freshAbsId_of_hasAbsId_false hfa₁_l) (State.freshAbsId_of_hasAbsId_false hfa₁_r)
        (Nat.ne_of_lt (Nat.lt_succ_self _)) hsz₀ hsz₁ rfl rfl hu₀ hu₁ (.refl _) hty_b
    · split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨rfl, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa_l⟩, hfa_r⟩
      injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact .mutLoans h _ _ _ _ _ []
        (State.freshLoan_of_hasLoan_false hfl_l) (State.freshLoan_of_hasLoan_false hfl_r)
        (State.freshAbsId_of_hasAbsId_false hfa_l) (State.freshAbsId_of_hasAbsId_false hfa_r) hnotShr
    · split at hbr <;> try contradiction
      rename_i Ω'_l Ω'_r hupd_l hupd_r
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp₀, hp₁⟩, hfl_l⟩, hfl_r⟩, hfs_l⟩, hfs_r⟩, hfa_l⟩, hfa_r⟩, hnoShr_l⟩, hnoShr_r⟩, hsz₀⟩, hsz₁⟩, hty₁⟩
      injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      refine .sharedLoans h _ _ _ _ _ _ [] hp₀ hp₁
        (State.freshLoan_of_hasLoan_false hfl_l) (State.freshLoan_of_hasLoan_false hfl_r)
        (State.freshSym_of_hasSym_false hfs_l) (State.freshSym_of_hasSym_false hfs_r)
        (State.freshAbsId_of_hasAbsId_false hfa_l) (State.freshAbsId_of_hasAbsId_false hfa_r)
        (fun Ω' hu => ?_) (fun Ω' hu => ?_) hsz₀ hsz₁ rfl hty₁
      · rw [hupd_l] at hu; injection hu with hEq; subst hEq
        exact State.not_containsLoanShr_of_hasLoanShr_false hnoShr_l
      · rw [hupd_r] at hu; injection hu with hEq; subst hEq
        exact State.not_containsLoanShr_of_hasLoanShr_false hnoShr_r
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    split at hbr <;> try contradiction
    rename_i As_inner _ hto
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoBorBot, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz⟩, hty⟩
    injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .mutLoanLeft h _ _ _ _ _ [] [] hnoBorBot (toAbsAuto?_spec hto).1
      (State.freshLoan_of_hasLoan_false hfl_l) (State.freshLoan_of_hasLoan_false hfl_r)
      (State.freshAbsId_of_hasAbsId_false hfa₀_l) (State.freshAbsId_of_hasAbsId_false hfa₀_r)
      (State.freshAbsId_of_hasAbsId_false hfa₁_l) (State.freshAbsId_of_hasAbsId_false hfa₁_r)
      (Nat.ne_of_lt (Nat.lt_succ_self _)) hsz hty hnotShr
  rcases eq_of_orElse hj with hbr | hj
  · split at hbr <;> try contradiction
    split at hbr <;> try contradiction
    rename_i As_inner _ hto
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoBorBot, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz⟩, hty⟩
    injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .mutLoanRight h _ _ _ _ _ [] [] hnoBorBot (toAbsAuto?_spec hto).1
      (State.freshLoan_of_hasLoan_false hfl_l) (State.freshLoan_of_hasLoan_false hfl_r)
      (State.freshAbsId_of_hasAbsId_false hfa₀_l) (State.freshAbsId_of_hasAbsId_false hfa₀_r)
      (State.freshAbsId_of_hasAbsId_false hfa₁_l) (State.freshAbsId_of_hasAbsId_false hfa₁_r)
      (Nat.ne_of_lt (Nat.lt_succ_self _)) hsz hty hnotShr
  · split at hj <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨hp₀, hp₁⟩, hfs_l⟩, hfs_r⟩, hsz₀⟩, hsz₁⟩, hty₁⟩
    injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact .symbolic h _ _ hp₀ hp₁
      (State.freshSym_of_hasSym_false hfs_l) (State.freshSym_of_hasSym_false hfs_r)
      hsz₀ hsz₁ rfl hty₁

/-- Computable recursive value join `JoinVal Ω_l Ω_r h v₀ v₁ v₂ As`. -/
def joinValAuto? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) (fuel : Nat := 16) :
    Option (Val × List MarkedRegionAbs) :=
  match fuel with
  | 0 => joinValLeaf? Ω_l Ω_r h v₀ v₁
  | fuel' + 1 =>
    joinValLeaf? Ω_l Ω_r h v₀ v₁ <|>
    (match v₀, v₁ with
     | .borrowMut ℓ₀ w₀, .borrowMut ℓ₁ w₁ =>
       if ℓ₀ == ℓ₁ then
         match joinValAuto? Ω_l Ω_r (h.step .borrowMut) w₀ w₁ fuel' with
         | some (w₂, As) => some (.borrowMut ℓ₀ w₂, As)
         | none => none
       else if w₀.canTakeMutBor && w₁.canTakeMutBor then
         match joinValAuto? Ω_l Ω_r (h.step .borrowMut) w₀ w₁ fuel' with
         | some (w₂, As) =>
           match Ω_l.update (h.step .borrowMut) w₂, Ω_r.update (h.step .borrowMut) w₂ with
           | some Ω'_l₀, some Ω'_r₀ =>
             let Ω'_l := Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))
             let Ω'_r := Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))
             withNat (max Ω'_l.nextLoan Ω'_r.nextLoan) fun ℓ₂ =>
             withNat (max Ω'_l.nextAbsId Ω'_r.nextAbsId) fun absId =>
             let τ := w₂.ty
             if !Ω'_l.hasLoan ℓ₂ && !Ω'_r.hasLoan ℓ₂ &&
                !Ω'_l.hasAbsId absId && !Ω'_r.hasAbsId absId &&
                decide (w₂.sizeof = τ.sizeof) then
               some (.borrowMut ℓ₂ w₂,
                 As ++
                 [{ absId := absId, regions := [],
                    vals := [MarkedVal.left (.borrowMut ℓ₀ (.ignored τ)),
                             MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)),
                             MarkedVal.unmarked (.loanMut ℓ₂ τ)] }])
             else none
           | _, _ => none
         | none => none
       else none
     | .pair v₀a v₀b, .pair v₁a v₁b =>
       match joinValAuto? Ω_l Ω_r (h.step .fst) v₀a v₁a fuel' with
       | some (v₂a, As₀) =>
         match Ω_l.update (h.step .fst) v₂a, Ω_r.update (h.step .fst) v₂a with
         | some Ω'_l₀, some Ω'_r₀ =>
           let Ω'_l := Ω'_l₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .left))
           let Ω'_r := Ω'_r₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .right))
           match joinValAuto? Ω'_l Ω'_r (h.step .snd) v₀b v₁b fuel' with
           | some (v₂b, As₁) => some (.pair v₂a v₂b, As₀ ++ As₁)
           | none => none
         | _, _ => none
       | none => none
     | .left w₀ τ_r₀, .left w₁ τ_r₁ =>
       if τ_r₀ == τ_r₁ then
         match joinValAuto? Ω_l Ω_r (h.step .left) w₀ w₁ fuel' with
         | some (w₂, As) => some (.left w₂ τ_r₀, As)
         | none => none
       else none
     | .right w₀ τ_l₀, .right w₁ τ_l₁ =>
       if τ_l₀ == τ_l₁ then
         match joinValAuto? Ω_l Ω_r (h.step .right) w₀ w₁ fuel' with
         | some (w₂, As) => some (.right w₂ τ_l₀, As)
         | none => none
       else none
     | .loanShr ℓ₀ w₀, .loanShr ℓ₁ w₁ =>
       if ℓ₀ == ℓ₁ && w₀.canTakeImmBor && w₁.canTakeImmBor then
         match joinValAuto? Ω_l Ω_r (h.step .loanShr) w₀ w₁ fuel' with
         | some (w₂, As) => some (.loanShr ℓ₀ w₂, As)
         | none => none
       else none
     | _, _ => none) <|>
    (match v₀ with
     | .loanShr ℓ₀ w₀ =>
       withNat Ω_r.nextLoan fun ℓ' =>
       if !v₁.isLoanShr && !h.isStepLoanShr &&
          w₀.canTakeImmBor && v₁.canTakeImmBor && !Ω_r.hasLoan ℓ' then
         match Ω_r.update h (.loanShr ℓ' v₁) with
         | some Ω_r₀ => joinValAuto? Ω_l Ω_r₀ h (.loanShr ℓ₀ w₀) (.loanShr ℓ' v₁) fuel'
         | none => none
       else none
     | _ => none) <|>
    (match v₁ with
     | .loanShr ℓ₁ w₁ =>
       withNat Ω_l.nextLoan fun ℓ' =>
       if !v₀.isLoanShr && !h.isStepLoanShr &&
          v₀.canTakeImmBor && w₁.canTakeImmBor && !Ω_l.hasLoan ℓ' then
         match Ω_l.update h (.loanShr ℓ' v₀) with
         | some Ω_l₀ => joinValAuto? Ω_l₀ Ω_r h (.loanShr ℓ' v₀) (.loanShr ℓ₁ w₁) fuel'
         | none => none
       else none
     | _ => none)

theorem joinVal_of_joinValAuto? {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val}
    {As : List MarkedRegionAbs} {fuel : Nat}
    (hj : joinValAuto? Ω_l Ω_r h v₀ v₁ fuel = some (v₂, As)) :
    JoinVal Ω_l Ω_r h v₀ v₁ v₂ As := by
  induction fuel generalizing Ω_l Ω_r h v₀ v₁ v₂ As with
  | zero => exact joinVal_of_joinValLeaf? hj
  | succ fuel' ih =>
    unfold joinValAuto? at hj
    simp only [withNat_eq] at hj
    rcases eq_of_orElse hj with hbr | hj
    · exact joinVal_of_joinValLeaf? hbr
    rcases eq_of_orElse hj with hbr | hj
    · split at hbr <;> try contradiction
      · split at hbr
        · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
          split at hbr <;> try contradiction
          rename_i w₂ As' hinner
          injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact .sameMutBorrow _ (ih hinner)
        · split at hbr <;> try contradiction
          rename_i hcan; simp only [Bool.and_eq_true] at hcan
          rcases hcan with ⟨hcan₀, hcan₁⟩
          split at hbr <;> try contradiction
          rename_i w₂ As' hinner
          split at hbr <;> try contradiction
          rename_i Ω'_l₀ Ω'_r₀ hupd_l₀ hupd_r₀
          split at hbr <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨hfl₂_l, hfl₂_r⟩, hfa_l⟩, hfa_r⟩, hsz⟩
          injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact .mutBorrows _ _ _ [] hcan₀ hcan₁ (ih hinner) hupd_l₀ hupd_r₀
            (State.freshLoan_of_hasLoan_false hfl₂_l) (State.freshLoan_of_hasLoan_false hfl₂_r)
            (State.freshAbsId_of_hasAbsId_false hfa_l) (State.freshAbsId_of_hasAbsId_false hfa_r) hsz
            (.refl _)
      · split at hbr <;> try contradiction
        rename_i v₂a As₀ hfst
        split at hbr <;> try contradiction
        rename_i Ω'_l₀ Ω'_r₀ hupd_l₀ hupd_r₀
        split at hbr <;> try contradiction
        rename_i v₂b As₁ hsnd
        injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .pair (ih hfst) hupd_l₀ hupd_r₀ (ih hsnd)
      · split at hbr <;> try contradiction
        rename_i hτ; simp only [beq_iff_eq] at hτ; subst hτ
        split at hbr <;> try contradiction
        rename_i w₂ As' hinner
        injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .sumLeft _ (ih hinner)
      · split at hbr <;> try contradiction
        rename_i hτ; simp only [beq_iff_eq] at hτ; subst hτ
        split at hbr <;> try contradiction
        rename_i w₂ As' hinner
        injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .sumRight _ (ih hinner)
      · split at hbr <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, hcan₀⟩, hcan₁⟩
        split at hbr <;> try contradiction
        rename_i w₂ As' hinner
        injection hbr with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .sameSharedLoan _ hcan₀ hcan₁ (ih hinner)
    rcases eq_of_orElse hj with hbr | hj
    · split at hbr <;> try contradiction
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨hnotShr, hnotStep⟩, hcan₀⟩, hcan₁⟩, hfl⟩
      split at hbr <;> try contradiction
      rename_i Ω_r₀ hupd_r₀
      exact .sharedLoanLeft _ _ hcan₀ hcan₁ (State.freshLoan_of_hasLoan_false hfl) hupd_r₀ (ih hbr)
        (Val.not_loanShr_of_isLoanShr_false hnotShr)
        (Hole.not_stepLoanShr_of_isStepLoanShr_false hnotStep)
    · split at hj <;> try contradiction
      split at hj <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨hnotShr, hnotStep⟩, hcan₀⟩, hcan₁⟩, hfl⟩
      split at hj <;> try contradiction
      rename_i Ω_l₀ hupd_l₀
      exact .sharedLoanRight _ _ hcan₀ hcan₁ (State.freshLoan_of_hasLoan_false hfl) hupd_l₀ (ih hj)
        (Val.not_loanShr_of_isLoanShr_false hnotShr)
        (Hole.not_stepLoanShr_of_isStepLoanShr_false hnotStep)

private def pushEmptyAbsList? : List RegionAbs → State → Option State
  | [], Ω => some Ω
  | A :: rest, Ω =>
    if !Ω.hasAbsId A.absId then
      pushEmptyAbsList? rest (Ω.pushAbs { absId := A.absId, regions := A.regions, vals := [] })
    else none

private theorem stateRel_of_pushEmptyAbsList? {As : List RegionAbs} {Ω Ω' : State}
    (h : pushEmptyAbsList? As Ω = some Ω') :
    StateRel Ω Ω' := by
  induction As generalizing Ω with
  | nil => injection h with hEq; subst hEq; exact .refl Ω
  | cons A rest ih =>
    simp only [pushEmptyAbsList?] at h; split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    exact .trans (StateRel.le_intro_empty_abs (State.freshAbsId_of_hasAbsId_false hf)) (ih h)

private theorem joinState_of_pushEmptyAbsRight? {As : List RegionAbs} {Ω_l Ω_r Ω_r' : State}
    {Ω_j : MarkedState} (h : pushEmptyAbsList? As Ω_r = some Ω_r') (hrest : JoinState Ω_l Ω_r' Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction As generalizing Ω_r with
  | nil => injection h with hEq; subst hEq; exact hrest
  | cons A rest ih =>
    simp only [pushEmptyAbsList?] at h; split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    exact .introAbsRight A.absId A.regions (State.freshAbsId_of_hasAbsId_false hf) (ih h)

private theorem joinState_of_pushEmptyAbsLeft? {As : List RegionAbs} {Ω_l Ω_l' Ω_r : State}
    {Ω_j : MarkedState} (h : pushEmptyAbsList? As Ω_l = some Ω_l') (hrest : JoinState Ω_l' Ω_r Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction As generalizing Ω_l with
  | nil => injection h with hEq; subst hEq; exact hrest
  | cons A rest ih =>
    simp only [pushEmptyAbsList?] at h; split at h <;> try contradiction
    rename_i hf; simp only [Bool.not_eq_true'] at hf
    exact .introAbsLeft A.absId A.regions (State.freshAbsId_of_hasAbsId_false hf) (ih h)

private def joinEnvList? : List Ident → List MarkedRegionAbs → State → State → Option MarkedState
  | [], markedAbs, Ω_l, Ω_r =>
    let Ω_j : MarkedState := { env := Ω_l.env, abs := markedAbs }
    if (Ω_j.projMarked .left).stateBeq Ω_l && (Ω_j.projMarked .right).stateBeq Ω_r then
      some Ω_j
    else none
  | id :: rest, markedAbs, Ω_l, Ω_r =>
    match Ω_l id, Ω_r id with
    | some v₀, some v₁ =>
      match joinValAuto? Ω_l Ω_r (.id id) v₀ v₁ with
      | some (v₂, As) =>
        joinEnvList? rest (markedAbs ++ As)
          ((Ω_l.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))
          ((Ω_r.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))
      | none => none
    | _, _ => none

private theorem joinState_of_joinEnvList? {ids : List Ident} {markedAbs : List MarkedRegionAbs}
    {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (h : joinEnvList? ids markedAbs Ω_l Ω_r = some Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction ids generalizing markedAbs Ω_l Ω_r with
  | nil =>
    simp only [joinEnvList?] at h; split at h <;> try contradiction
    rename_i hbeq; simp only [Bool.and_eq_true] at hbeq
    injection h with hEq; subst hEq
    exact .refl Ω_l Ω_r _ (State.eq_of_stateBeq hbeq.1) (State.eq_of_stateBeq hbeq.2)
  | cons id rest ih =>
    simp only [joinEnvList?] at h
    split at h <;> try contradiction
    rename_i v₀ v₁ hl hr
    split at h <;> try contradiction
    rename_i v₂ As hj
    exact .joinEnv id hl hr (joinVal_of_joinValAuto? hj) (ih h)

/-- Computable state join `JoinState Ω_l Ω_r Ω_j`. Shared abstractions present identically in both
    `Ω_l.abs` and `Ω_r.abs` are preserved unmarked. -/
def joinStateAuto? (Ω_l Ω_r : State) : Option MarkedState :=
  let rightMissingInLeft := Ω_r.abs.filter (fun A => !Ω_l.hasAbsId A.absId)
  let leftMissingInRight := Ω_l.abs.filter (fun A => !Ω_r.hasAbsId A.absId)
  match pushEmptyAbsList? rightMissingInLeft Ω_l, pushEmptyAbsList? leftMissingInRight Ω_r with
  | some Ω_l', some Ω_r' =>
    let initMarked := (Ω_l'.abs.zip Ω_r'.abs).map fun (A_l, A_r) =>
      if A_l == A_r then MarkedRegionAbs.unmarked A_l
      else if A_r.vals.isEmpty then MarkedRegionAbs.markLeft A_l
      else MarkedRegionAbs.markRight A_r
    let ids := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l'.env).filter
      (fun (id, v_l) => !(v_l.hasNoLoansOrBorrows && Ω_r' id == some v_l))).map Prod.fst
    joinEnvList? ids initMarked Ω_l' Ω_r'
  | _, _ => none

theorem joinState_of_joinStateAuto? {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (h : joinStateAuto? Ω_l Ω_r = some Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  simp only [joinStateAuto?] at h
  split at h <;> try contradiction
  rename_i Ω_l' Ω_r' hl hr
  exact joinState_of_pushEmptyAbsLeft? hl
    (joinState_of_pushEmptyAbsRight? hr (joinState_of_joinEnvList? h))

/-! ## Computable State Collapse (`collapseStepAuto?`, `collapseStarAuto?`) -/

private theorem any_false_contra {B A : RegionAbs} {p : Val → Bool}
    (hsub : ∀ w ∈ B.vals, w ∈ A.vals)
    (h₁ : B.vals.any p = Bool.true) (h₂ : A.vals.any p = Bool.false) : False := by
  obtain ⟨w, hw, hp⟩ := List.any_eq_true.mp h₁
  exact List.any_eq_false.mp h₂ w (hsub w hw) hp

private theorem projMarked_mem_removed {m : JoinSide} {pre suf : List MarkedVal}
    {mark : Option JoinSide} {u w : Val}
    (hw : w ∈ ((pre ++ [({ mark := mark, val := u } : MarkedVal)] ++ suf).filterMap (MarkedVal.projMarked m))) :
    w ∈ ((pre ++ suf).filterMap (MarkedVal.projMarked m)) ∨ w = u := by
  simp only [List.filterMap_append, List.mem_append] at hw ⊢
  rcases hw with (hpre | hmid) | hsuf
  · exact Or.inl (Or.inl hpre)
  · cases mark with
    | none =>
      simp only [MarkedVal.projMarked, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hmid
      exact Or.inr hmid
    | some s =>
      by_cases hs : s == m <;> simp [MarkedVal.projMarked, hs] at hmid
      exact Or.inr hmid
  · exact Or.inl (Or.inr hsuf)

private def oppositeMarks (mv₀ mv₁ : MarkedVal) : Bool :=
  (mv₀.mark == some .left && mv₁.mark == some .right) ||
  (mv₀.mark == some .right && mv₁.mark == some .left)

private theorem marks_of_oppositeMarks {mv₀ mv₁ : MarkedVal}
    (hop : oppositeMarks mv₀ mv₁ = Bool.true) (heq : mv₀.val = mv₁.val) :
    (mv₀ = MarkedVal.left mv₀.val ∧ mv₁ = MarkedVal.right mv₀.val) ∨
    (mv₀ = MarkedVal.right mv₀.val ∧ mv₁ = MarkedVal.left mv₀.val) := by
  rcases mv₀ with ⟨m₀, u₀⟩
  rcases mv₁ with ⟨m₁, u₁⟩
  dsimp at heq; subst heq
  simp only [oppositeMarks, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private def collapseClearEmpty? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if Ω.findAbs? A.absId == some A && A.vals == [] && decide (Ω.UniqueAbsAt A.absId) then
      some (Ω.removeAbs A.absId)
    else none

private def collapseMergeCancel? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
      if !(Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
           decide (A₀.absId ≠ A₁.absId) &&
           decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
           decide (Ω_rem.FreshAbsId A₀.absId)) then none
      else
        (listSplits A₀.vals).findSome? fun (pre₀, mv₀, suf₀) =>
          (listSplits A₁.vals).findSome? fun (pre₁, mv₁, suf₁) =>
            match mv₀.val with
            | .loanMut ℓ τ =>
              let A_new : MarkedRegionAbs :=
                { absId := A₀.absId, regions := A₀.regions ++ A₁.regions,
                  vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
              if mv₁ == { mark := mv₀.mark, val := .borrowMut ℓ (.ignored τ) } &&
                 !(((Ω.projMarked .left).removeAbs A₀.absId).removeAbs A₁.absId).hasLoan ℓ &&
                 !(((Ω.projMarked .right).removeAbs A₀.absId).removeAbs A₁.absId).hasLoan ℓ &&
                 !(A_new.projMarked .left).containsLoan ℓ &&
                 !(A_new.projMarked .right).containsLoan ℓ then
                some (Ω_rem.pushAbs A_new)
              else none
            | .loanShr ℓ _ =>
              let A_new : MarkedRegionAbs :=
                { absId := A₀.absId, regions := A₀.regions ++ A₁.regions,
                  vals := A₀.vals ++ (pre₁ ++ suf₁) }
              match mv₁.val with
              | .borrowShr ℓ' _ =>
                if ℓ' == ℓ && mv₁.mark == mv₀.mark &&
                   !(((Ω.projMarked .left).removeAbs A₀.absId).removeAbs A₁.absId).hasLoanShr ℓ &&
                   !(((Ω.projMarked .right).removeAbs A₀.absId).removeAbs A₁.absId).hasLoanShr ℓ then
                  some (Ω_rem.pushAbs A_new)
                else none
              | _ => none
            | _ => none

private def collapseMergeUnion? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
      let A : MarkedRegionAbs :=
        { absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
      if !A₀.hasNoMarks && !A₁.hasNoMarks &&
         Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
         decide (A₀.absId ≠ A₁.absId) &&
         decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
         decide (Ω_rem.FreshAbsId A₀.absId) then
        some (Ω_rem.pushAbs A)
      else none

private def collapseDup? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if !(Ω.findAbs? A.absId == some A && decide (Ω.UniqueAbsAt A.absId)) then none
    else
      (listSplits A.vals).findSome? fun (pre, mv₀, rest) =>
        (listSplits rest).findSome? fun (mid, mv₁, suf) =>
          match mv₀.val, mv₁.val with
          | .borrowMut ℓ (.ignored τ), .borrowMut ℓ' (.ignored τ') =>
            if oppositeMarks mv₀ mv₁ && ℓ == ℓ' && τ == τ' then
              some (Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked (.borrowMut ℓ (.ignored τ))] ++ mid ++ suf))
            else none
          | .loanMut ℓ τ, .loanMut ℓ' τ' =>
            if oppositeMarks mv₀ mv₁ && ℓ == ℓ' && τ == τ' then
              some (Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked (.loanMut ℓ τ)] ++ mid ++ suf))
            else none
          | .borrowShr ℓ τ₀, .borrowShr ℓ' τ₁ =>
            let okSide (s : JoinSide) : Bool :=
              !(s.keepsMark mv₀.mark && s.keepsMark mv₁.mark) || hasLiveShrLoan (Ω.projMarked s) ℓ
            if ℓ == ℓ' && okSide .left && okSide .right && decide (EqUpToRegions τ₁ τ₀) then
              some (Ω.updateAbsVals A.absId
                (pre ++ [{ mark := joinMark mv₀.mark mv₁.mark, val := .borrowShr ℓ τ₀ }] ++ mid ++ suf))
            else none
          | .loanShr ℓ u₀, .loanShr ℓ' u₁ =>
            if oppositeMarks mv₀ mv₁ && ℓ == ℓ' then
              if u₀ == u₁ then
                some (Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked (.loanShr ℓ u₀)] ++ mid ++ suf))
              else
                withNat (max (Ω.projMarked .left).nextSym (Ω.projMarked .right).nextSym) fun σ_next =>
                let v_l := if mv₀.mark == some .left then u₀ else u₁
                let v_r := if mv₀.mark == some .left then u₁ else u₀
                let τ := v_l.ty
                if v_l.isPlainVal && v_r.isPlainVal &&
                   !(Ω.projMarked .left).hasSym σ_next && !(Ω.projMarked .right).hasSym σ_next &&
                   decide (v_l.sizeof = τ.sizeof) && decide (v_r.sizeof = τ.sizeof) &&
                   decide (v_r.ty = τ) then
                  some (Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ_next τ))] ++ mid ++ suf))
                else none
            else none
          | _, _ => none

/-- Type side condition of `Collapse.unmarkedSharedLoan`: the loaned value on the side that did not
    hold the marked `borrow^s ℓ τ₀` must have type `τ₀` up to regions. -/
private def unmarkShrTyOk (side : JoinSide) (v_l v_r : Val) (τ₀ : Ty) : Bool :=
  match side with
  | .left => decide (EqUpToRegions v_r.ty τ₀)
  | .right => decide (EqUpToRegions v_l.ty τ₀)

private theorem unmarkShrTyOk_spec {side : JoinSide} {v_l v_r : Val} {τ₀ : Ty}
    (h : unmarkShrTyOk side v_l v_r τ₀ = Bool.true) :
    (side = .right → EqUpToRegions v_l.ty τ₀) ∧ (side = .left → EqUpToRegions v_r.ty τ₀) := by
  cases side <;> simp only [unmarkShrTyOk, decide_eq_true_eq] at h <;> simp [h]

private def collapseUnmarkShr? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if !(Ω.findAbs? A.absId == some A && decide (Ω.UniqueAbsAt A.absId)) then none
    else
      (listSplits A.vals).findSome? fun (pre, mv, suf) =>
        match mv.mark, mv.val with
        | some side, .borrowShr ℓ τ₀ =>
          match liveShrLoanVal? (Ω.projMarked .left) ℓ, liveShrLoanVal? (Ω.projMarked .right) ℓ with
          | some v_l, some v_r =>
            if unmarkShrTyOk side v_l v_r τ₀ then
              some ((Ω.removeAbs A.absId).pushAbs
                { A with vals := pre ++ [MarkedVal.unmarked (.borrowShr ℓ τ₀)] ++ suf })
            else none
          | _, _ => none
        | _, _ => none

private def collapseElimShr? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if !(Ω.findAbs? A.absId == some A && decide (Ω.UniqueAbsAt A.absId)) then none
    else
      (listSplits A.vals).findSome? fun (pre, mv, suf) =>
        match mv.mark, mv.val with
        | some side, .loanShr ℓ v =>
          if v.hasNoLoansOrBorrows && !(Ω.projMarked side).hasBorrowShrRes ℓ &&
             !((Ω.updateAbsVals A.absId (pre ++ suf)).projMarked side).hasLoan ℓ then
            some (Ω.updateAbsVals A.absId (pre ++ suf))
          else none
        | _, _ => none

/-- Single-step computable collapse `Collapse Ω Ω'`. -/
def collapseStepAuto? (Ω : MarkedState) : Option MarkedState :=
  collapseClearEmpty? Ω <|>
  collapseMergeCancel? Ω <|>
  collapseElimShr? Ω <|>
  collapseDup? Ω <|>
  collapseUnmarkShr? Ω <|>
  collapseMergeUnion? Ω

theorem collapse_of_collapseStepAuto? {Ω Ω' : MarkedState}
    (h : collapseStepAuto? Ω = some Ω') :
    Collapse Ω Ω' := by
  unfold collapseStepAuto? at h
  rcases eq_of_orElse h with hbr | h
  -- 1. ClearEmptyAbs
  · unfold collapseClearEmpty? at hbr
    refine of_findSome? hbr fun A _ hbr => ?_
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection hbr with hEq; subst hEq
    exact .clearEmptyAbs hc.1.1 hc.1.2 hc.2
  rcases eq_of_orElse h with hbr | h
  -- 2. MergeAbs (mutCancel / sharedCancel)
  · unfold collapseMergeCancel? at hbr
    refine of_findSome? hbr fun A₀ _ hbr => of_findSome? hbr fun A₁ _ hbr => ?_
    dsimp only at hbr
    split at hbr; · contradiction
    rename_i h_hdr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h_hdr
    rcases h_hdr with ⟨⟨⟨⟨⟨hA₀, hA₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfresh⟩
    refine of_findSome? hbr fun ⟨pre₀, mv₀, suf₀⟩ hsp₀ hbr => ?_
    dsimp only at hbr
    refine of_findSome? hbr fun ⟨pre₁, mv₁, suf₁⟩ hsp₁ hbr => ?_
    dsimp only at hbr
    have hvals₀ := eq_of_mem_listSplits hsp₀
    have hvals₁ := eq_of_mem_listSplits hsp₁
    split at hbr <;> try contradiction
    · rename_i ℓ τ hmv₀
      have hmv₀_eq : mv₀ = { mark := mv₀.mark, val := .loanMut ℓ τ } := by
        cases mv₀; dsimp at hmv₀ ⊢; subst hmv₀; rfl
      rw [hmv₀_eq] at hvals₀
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨rfl, hfl_l⟩, hfl_r⟩, hcon_l⟩, hcon_r⟩
      injection hbr with hEq; subst hEq
      refine .mergeAbs hA₀ hA₁ hne (.mutCancel mv₀.mark hvals₀ hvals₁ (.union _ _ A₀.absId))
        huniq₀ huniq₁ hfresh ?_ ?_
      · intro m ℓ' h₁ h₂
        obtain ⟨w, hw, hp⟩ := List.any_eq_true.mp h₁
        simp only [MarkedRegionAbs.projMarked, hvals₁] at hw
        rcases projMarked_mem_removed hw with hw_rem | rfl
        · exact False.elim (List.any_eq_false.mp h₂ w
            (by dsimp only [MarkedRegionAbs.projMarked]; rw [List.filterMap_append]; exact List.mem_append_right _ hw_rem) hp)
        · simp [Val.containsBorrowShrRes] at hp
      · intro m ℓ' h₁ h₂
        obtain ⟨w, hw, hp⟩ := List.any_eq_true.mp h₁
        simp only [MarkedRegionAbs.projMarked, hvals₀] at hw
        rcases projMarked_mem_removed hw with hw_rem | rfl
        · exact False.elim (List.any_eq_false.mp h₂ w
            (by dsimp only [MarkedRegionAbs.projMarked]; rw [List.filterMap_append]; exact List.mem_append_left _ hw_rem) hp)
        · simp only [Val.containsLoanMut, beq_iff_eq] at hp; subst hp
          cases m
          · exact ⟨State.freshLoan_of_hasLoan_false hfl_l, hcon_l⟩
          · exact ⟨State.freshLoan_of_hasLoan_false hfl_r, hcon_r⟩
    · rename_i ℓ v hmv₀
      have hmv₀_mem : { mark := mv₀.mark, val := .loanShr ℓ v } ∈ A₀.vals := by
        have hmv₀_eq : mv₀ = { mark := mv₀.mark, val := .loanShr ℓ v } := by
          cases mv₀; dsimp at hmv₀ ⊢; subst hmv₀; rfl
        rw [hvals₀, hmv₀_eq]; simp
      split at hbr <;> try contradiction
      rename_i ℓ' τ_b hmv₁
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨hℓ, hmark⟩, hls_l⟩, hls_r⟩
      rw [hℓ] at hmv₁
      injection hbr with hEq; subst hEq
      have hmv₁_eq : mv₁ = { mark := mv₀.mark, val := .borrowShr ℓ τ_b } := by
        cases mv₁; dsimp at hmv₁ hmark ⊢; subst hmv₁ hmark; rfl
      rw [hmv₁_eq] at hvals₁
      refine .mergeAbs hA₀ hA₁ hne (.sharedCancel mv₀.mark hmv₀_mem hvals₁ (.union _ _ A₀.absId))
        huniq₀ huniq₁ hfresh ?_ ?_
      · intro m ℓ' h₁ h₂
        obtain ⟨w, hw, hp⟩ := List.any_eq_true.mp h₁
        simp only [MarkedRegionAbs.projMarked, hvals₁] at hw
        rcases projMarked_mem_removed hw with hw_rem | rfl
        · exact False.elim (List.any_eq_false.mp h₂ w
            (by dsimp only [MarkedRegionAbs.projMarked]; rw [List.filterMap_append]; exact List.mem_append_right _ hw_rem) hp)
        · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hp; subst hp
          cases m
          · exact State.not_containsLoanShr_of_hasLoanShr_false hls_l
          · exact State.not_containsLoanShr_of_hasLoanShr_false hls_r
      · intro m ℓ' h₁ h₂
        exact False.elim (any_false_contra
          (fun w hw => by simp only [MarkedRegionAbs.projMarked, List.filterMap_append, List.mem_append] at hw ⊢; exact Or.inl hw)
          h₁ h₂)
  rcases eq_of_orElse h with hbr | h
  -- 3. ElimSharedLoan
  · unfold collapseElimShr? at hbr
    refine of_findSome? hbr fun A _ hbr => ?_
    split at hbr; · contradiction
    rename_i h_hdr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h_hdr
    rcases h_hdr with ⟨hA, huniq⟩
    refine of_findSome? hbr fun ⟨pre, mv, suf⟩ hsp hbr => ?_
    dsimp only at hbr
    have hvals := eq_of_mem_listSplits hsp
    split at hbr <;> try contradiction
    rename_i side ℓ v hm hv_eq
    split at hbr <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    injection hbr with hEq; subst hEq
    have hmv_eq : mv = { mark := some side, val := .loanShr ℓ v } := by
      cases mv; dsimp at hm hv_eq ⊢; subst hm hv_eq; rfl
    rw [hmv_eq] at hvals
    exact .elimSharedLoan side hA hvals hc.1.1
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hc.1.2)
      (State.freshLoan_of_hasLoan_false hc.2) huniq
  rcases eq_of_orElse h with hbr | h
  -- 4. Dup rules
  · unfold collapseDup? at hbr
    dsimp only at hbr
    refine of_findSome? hbr fun A _ hbr => ?_
    split at hbr; · contradiction
    rename_i h_hdr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h_hdr
    rcases h_hdr with ⟨hA, huniq⟩
    refine of_findSome? hbr fun ⟨pre, mv₀, rest⟩ hsp₀ hbr => ?_
    dsimp only at hbr
    refine of_findSome? hbr fun ⟨mid, mv₁, suf⟩ hsp₁ hbr => ?_
    dsimp only at hbr
    have hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf := by
      simp [eq_of_mem_listSplits hsp₀, eq_of_mem_listSplits hsp₁, List.append_assoc]
    split at hbr <;> try contradiction
    · rename_i ℓ τ ℓ' τ' hv₀ hv₁
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hop, rfl⟩, rfl⟩
      injection hbr with hEq; subst hEq
      have hmarks := marks_of_oppositeMarks hop (hv₀.trans hv₁.symm)
      rw [hv₀] at hmarks
      exact .dupMutBorrow hA hmarks hvals huniq
    · rename_i ℓ τ ℓ' τ' hv₀ hv₁
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hop, rfl⟩, rfl⟩
      injection hbr with hEq; subst hEq
      have hmarks := marks_of_oppositeMarks hop (hv₀.trans hv₁.symm)
      rw [hv₀] at hmarks
      exact .dupMutLoan hA hmarks hvals huniq
    · rename_i ℓ τ₀ ℓ' τ₁ hv₀ hv₁
      split at hbr <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨rfl, hok_l⟩, hok_r⟩, hty₁⟩
      injection hbr with hEq; subst hEq
      have hmv₀_eq : mv₀ = { mark := mv₀.mark, val := .borrowShr ℓ τ₀ } := by
        cases mv₀; dsimp at hv₀ ⊢; subst hv₀; rfl
      have hmv₁_eq : mv₁ = { mark := mv₁.mark, val := .borrowShr ℓ τ₁ } := by
        cases mv₁; dsimp at hv₁ ⊢; subst hv₁; rfl
      rw [hmv₀_eq, hmv₁_eq] at hvals
      refine .dupSharedBorrow mv₀.mark mv₁.mark hA hvals ?_ huniq (.refl _) hty₁
      intro s hs₀ hs₁
      cases s with
      | left =>
        rcases hok_l with hfalse | hlive
        · simp [hs₀, hs₁] at hfalse
        · exact exists_loanShr_of_hasLiveShrLoan hlive
      | right =>
        rcases hok_r with hfalse | hlive
        · simp [hs₀, hs₁] at hfalse
        · exact exists_loanShr_of_hasLiveShrLoan hlive
    · rename_i ℓ u₀ ℓ' u₁ hv₀ hv₁
      split at hbr <;> try contradiction
      rename_i hop_l; simp only [Bool.and_eq_true, beq_iff_eq] at hop_l
      rcases hop_l with ⟨hop, rfl⟩
      split at hbr
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        injection hbr with hEq; subst hEq
        have hmarks := marks_of_oppositeMarks hop (hv₀.trans hv₁.symm)
        rw [hv₀] at hmarks
        exact .dupSharedLoanSame hA hmarks hvals huniq
      · rcases mv₀ with ⟨m₀, w₀⟩; rcases mv₁ with ⟨m₁, w₁⟩
        dsimp at hv₀ hv₁; subst hv₀ hv₁
        simp only [withNat_eq] at hbr
        simp only [oppositeMarks, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
        rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [beq_self_eq_true, ↓reduceIte] at hbr
          split at hbr <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨hp_l, hp_r⟩, hfs_l⟩, hfs_r⟩, hsz_l⟩, hsz_r⟩, hty_r⟩
          injection hbr with hEq; subst hEq
          exact .dupSharedLoanSym _ _ hA (Or.inl ⟨rfl, rfl⟩) hvals hp_l hp_r
            (State.freshSym_of_hasSym_false hfs_l) (State.freshSym_of_hasSym_false hfs_r)
            hsz_l hsz_r rfl hty_r huniq
        · have hnot : (some JoinSide.right == some JoinSide.left) = Bool.false := rfl
          simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hbr
          split at hbr <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨hp_l, hp_r⟩, hfs_l⟩, hfs_r⟩, hsz_l⟩, hsz_r⟩, hty_r⟩
          injection hbr with hEq; subst hEq
          exact .dupSharedLoanSym _ _ hA (Or.inr ⟨rfl, rfl⟩) hvals hp_l hp_r
            (State.freshSym_of_hasSym_false hfs_l) (State.freshSym_of_hasSym_false hfs_r)
            hsz_l hsz_r rfl hty_r huniq
  rcases eq_of_orElse h with hbr | h
  -- 5. UnmarkedSharedLoan
  · unfold collapseUnmarkShr? at hbr
    refine of_findSome? hbr fun A _ hbr => ?_
    split at hbr; · contradiction
    rename_i h_hdr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h_hdr
    rcases h_hdr with ⟨hA, huniq⟩
    refine of_findSome? hbr fun ⟨pre, mv, suf⟩ hsp hbr => ?_
    dsimp only at hbr
    have hvals := eq_of_mem_listSplits hsp
    split at hbr <;> try contradiction
    rename_i side ℓ τ₀ hm hv
    split at hbr <;> try contradiction
    rename_i v_l v_r hlive_l hlive_r
    split at hbr <;> try contradiction
    rename_i hok
    injection hbr with hEq; subst hEq
    have hmv_eq : mv = { mark := some side, val := .borrowShr ℓ τ₀ } := by
      cases mv; dsimp at hm hv ⊢; subst hm hv; rfl
    rw [hmv_eq] at hvals
    obtain ⟨h_l, hloan_l⟩ := exists_loanShr_of_liveShrLoanVal? hlive_l
    obtain ⟨h_r, hloan_r⟩ := exists_loanShr_of_liveShrLoanVal? hlive_r
    refine .unmarkedSharedLoan side hA hvals hloan_l hloan_r huniq (.refl _)
      (unmarkShrTyOk_spec hok).1 (unmarkShrTyOk_spec hok).2
  -- 6. MergeAbs (union)
  · unfold collapseMergeUnion? at h
    refine of_findSome? h fun A₀ _ h => of_findSome? h fun A₁ _ h => ?_
    dsimp only at h
    split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hA₀⟩, hA₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfresh⟩
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.union A₀ A₁ A₀.absId) huniq₀ huniq₁ hfresh
      (fun m _ h₁ h₂ => False.elim (any_false_contra
        (fun w hw => by simp only [MarkedRegionAbs.projMarked, List.filterMap_append, List.mem_append] at hw ⊢; exact Or.inr hw) h₁ h₂))
      (fun m _ h₁ h₂ => False.elim (any_false_contra
        (fun w hw => by simp only [MarkedRegionAbs.projMarked, List.filterMap_append, List.mem_append] at hw ⊢; exact Or.inl hw) h₁ h₂))

/-- Multi-step computable collapse `CollapseStar Ω Ω'`. -/
def collapseStarAuto? : Nat → MarkedState → Option MarkedState
  | 0, Ω => some Ω
  | fuel + 1, Ω =>
    match collapseStepAuto? Ω with
    | some Ω₁ => collapseStarAuto? fuel Ω₁
    | none => some Ω

theorem collapseStar_of_collapseStarAuto? {fuel : Nat} {Ω Ω' : MarkedState}
    (h : collapseStarAuto? fuel Ω = some Ω') :
    CollapseStar Ω Ω' := by
  induction fuel generalizing Ω with
  | zero => injection h with hEq; subst hEq; exact .refl Ω
  | succ fuel ih =>
    simp only [collapseStarAuto?] at h
    split at h
    · rename_i Ω₁ hstep
      exact .step (collapse_of_collapseStepAuto? hstep) (ih h)
    · injection h with hEq; subst hEq; exact .refl Ω

/-- Convert remaining anonymous `.unnamed` variables (containing borrows or loans) in `Ω` into
    region abstractions via `.anonToAbs`. -/
private def normalizeAnonsToAbsList? : List Unnamed → State → Option State
  | [], Ω => some Ω
  | u :: rest, Ω =>
    match runStateRelStep? Ω (.anonToAbs u []) with
    | some Ω₁ => normalizeAnonsToAbsList? rest Ω₁
    | none => normalizeAnonsToAbsList? rest Ω

private theorem stateRel_of_normalizeAnonsToAbsList? {us : List Unnamed}
    {Ω Ω' : State} (h : normalizeAnonsToAbsList? us Ω = some Ω') :
    StateRel Ω Ω' := by
  induction us generalizing Ω with
  | nil => injection h with hEq; subst hEq; exact .refl Ω
  | cons u rest ih =>
    simp only [normalizeAnonsToAbsList?] at h
    split at h
    · rename_i Ω₁ hstep
      exact .trans (stateRel_of_runStateRelStep? hstep) (ih h)
    · exact ih h

/-- Rename region abstraction `oldId` in `Ω` to a fresh `newId` via `le_intro_empty_abs` followed by
    `StateRelStep.mergeUnion`. -/
private def renameAbsId? (Ω : State) (oldId newId : AbsId) : Option State :=
  if !Ω.hasAbsId newId then
    runStateRelStep? (Ω.pushAbs { absId := newId, regions := [], vals := [] }) (.mergeUnion newId oldId newId)
  else none

private theorem stateRel_of_renameAbsId? {Ω Ω' : State} {oldId newId : AbsId}
    (h : renameAbsId? Ω oldId newId = some Ω') :
    StateRel Ω Ω' := by
  simp only [renameAbsId?] at h
  split at h <;> try contradiction
  rename_i hf; simp only [Bool.not_eq_true'] at hf
  exact StateRel.trans (StateRel.le_intro_empty_abs (State.freshAbsId_of_hasAbsId_false hf))
    (stateRel_of_runStateRelStep? h)

/-- Rename any region abstractions in `Ω_r` that are regionless or not identical to an abstraction in `Ω_l.abs`
    (so they move to the end of `Ω_r.abs` with a fresh `AbsId` after any left-only empty abstractions). -/
private def renameRightOnlyAbs? (Ω_l : State) : List RegionAbs → State → Option State
  | [], Ω_r => some Ω_r
  | A :: rest, Ω_r =>
    if A.regions.isEmpty || !Ω_l.abs.contains A then
      withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun newId =>
      match renameAbsId? Ω_r A.absId newId with
      | some Ω_r₁ => renameRightOnlyAbs? Ω_l rest Ω_r₁
      | none => renameRightOnlyAbs? Ω_l rest Ω_r
    else
      renameRightOnlyAbs? Ω_l rest Ω_r

private theorem stateRel_of_renameRightOnlyAbs? {Ω_l : State} {As : List RegionAbs}
    {Ω_r Ω_r' : State} (h : renameRightOnlyAbs? Ω_l As Ω_r = some Ω_r') :
    StateRel Ω_r Ω_r' := by
  induction As generalizing Ω_r with
  | nil => injection h with hEq; subst hEq; exact .refl Ω_r
  | cons A rest ih =>
    simp only [renameRightOnlyAbs?, withNat_eq] at h
    split at h
    · split at h
      · rename_i Ω_r₁ hren
        exact .trans (stateRel_of_renameAbsId? hren) (ih h)
      · exact ih h
    · exact ih h

/-- Normalize two states `Ω₀` and `Ω₁` prior to joining by:
    1. Erasing plain `.unnamed` bindings on both sides;
    2. Converting any remaining `.unnamed` bindings in `Ω₀` into region abstractions;
    3. Renaming any regionless or left-only region abstractions in `Ω₀` to fresh `AbsId`s not in `Ω₁`;
    4. Introducing empty abstractions on `Ω₁` for any regionless or left-only abstractions in `Ω₀`;
    5. Renaming any pre-existing regionless or right-only region abstractions in `Ω₁` to fresh `AbsId`s at the end of `Ω₁.abs`;
    6. Converting any remaining `.unnamed` bindings in `Ω₁` into region abstractions. -/
def prepareStatesForJoin? (Ω₀ Ω₁ : State) : Option (State × State) :=
  match runStateRelStep? Ω₀ .eraseAllAnons, runStateRelStep? Ω₁ .eraseAllAnons with
  | some Ω₀_a, some Ω₁_a =>
    match normalizeAnonsToAbsList? Ω₀_a.allUnnamed Ω₀_a with
    | some Ω₀_b =>
      match renameRightOnlyAbs? Ω₁_a Ω₀_b.abs Ω₀_b with
      | some Ω₀_c =>
        let leftOnly := Ω₀_c.abs.filter (fun A => A.regions.isEmpty || !Ω₁_a.abs.contains A)
        match pushEmptyAbsList? leftOnly Ω₁_a with
        | some Ω₁_b =>
          match renameRightOnlyAbs? Ω₀_c Ω₁_a.abs Ω₁_b with
          | some Ω₁_c =>
            match normalizeAnonsToAbsList? Ω₁_c.allUnnamed Ω₁_c with
            | some Ω₁_d => some (Ω₀_c, Ω₁_d)
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | _, _ => none

theorem stateRel_of_prepareStatesForJoin? {Ω₀ Ω₁ Ω₀' Ω₁' : State}
    (h : prepareStatesForJoin? Ω₀ Ω₁ = some (Ω₀', Ω₁')) :
    StateRel Ω₀ Ω₀' ∧ StateRel Ω₁ Ω₁' := by
  simp only [prepareStatesForJoin?] at h
  split at h <;> try contradiction
  rename_i Ω₀_a Ω₁_a herase₀ herase₁
  split at h <;> try contradiction
  rename_i Ω₀_b hnorm₀
  split at h <;> try contradiction
  rename_i Ω₀_c hren₀
  split at h <;> try contradiction
  rename_i Ω₁_b hpush₁
  split at h <;> try contradiction
  rename_i Ω₁_c hren₁
  split at h <;> try contradiction
  rename_i Ω₁_d hnorm₁
  injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact ⟨StateRel.trans (stateRel_of_runStateRelStep? herase₀)
           (StateRel.trans (stateRel_of_normalizeAnonsToAbsList? hnorm₀)
             (stateRel_of_renameRightOnlyAbs? hren₀)),
         StateRel.trans (stateRel_of_runStateRelStep? herase₁)
           (StateRel.trans (stateRel_of_pushEmptyAbsList? hpush₁)
             (StateRel.trans (stateRel_of_renameRightOnlyAbs? hren₁)
               (stateRel_of_normalizeAnonsToAbsList? hnorm₁)))⟩

/-- Normalize, join, and collapse two states `Ω₀` and `Ω₁` into a single unmarked state `Ω_joined`
    satisfying `StateRel Ω₀ Ω_joined ∧ StateRel Ω₁ Ω_joined` via Theorem 5.1 (`join_collapse_le`). -/
def joinAndCollapse? (Ω₀ Ω₁ : State) (collapseFuel : Nat := 60) : Option State :=
  match prepareStatesForJoin? Ω₀ Ω₁ with
  | some (Ω₀', Ω₁') =>
    match joinStateAuto? Ω₀' Ω₁' with
    | some Ω_j =>
      match collapseStarAuto? collapseFuel Ω_j with
      | some Ω_c =>
        if Ω_c.hasNoMarks then some Ω_c.toState else none
      | none => none
    | none => none
  | none => none

abbrev normalizeAndJoinCollapse? := joinAndCollapse?

theorem stateRel_of_joinAndCollapse? {Ω₀ Ω₁ Ω_joined : State} {collapseFuel : Nat}
    (h : joinAndCollapse? Ω₀ Ω₁ collapseFuel = some Ω_joined) :
    StateRel Ω₀ Ω_joined ∧ StateRel Ω₁ Ω_joined := by
  simp only [joinAndCollapse?] at h
  split at h <;> try contradiction
  rename_i p hprep
  rcases p with ⟨Ω₀', Ω₁'⟩
  split at h <;> try contradiction
  rename_i Ω_j hjoin
  split at h <;> try contradiction
  rename_i Ω_c hcol
  split at h <;> try contradiction
  rename_i hnoMarks
  injection h with hEq; subst hEq
  obtain ⟨hprep₀, hprep₁⟩ := stateRel_of_prepareStatesForJoin? hprep
  have ⟨hrel₀, hrel₁⟩ := join_collapse_le
    (joinState_of_joinStateAuto? hjoin)
    (collapseStar_of_collapseStarAuto? hcol)
    hnoMarks
  exact ⟨StateRel.trans hprep₀ hrel₀, StateRel.trans hprep₁ hrel₁⟩

alias stateRel_of_normalizeAndJoinCollapse? := stateRel_of_joinAndCollapse?

end LeanDev.LLBCSharp
