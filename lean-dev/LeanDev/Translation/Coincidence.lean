import LeanDev.Translation.StackRel

namespace LeanDev.LLBCSharp

/-! ### 3.2 `CopyVal`, `EvalOp`, and `EvalRval` Coincidence -/

theorem CopyVal.to_llbc {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    v.isConcrete = Bool.true ∧ v'.isConcrete = Bool.true ∧
      LeanDev.LLBC.CopyVal (ofSymbolicVal v) (ofSymbolicVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, rfl, .scalar (ofSymbolicLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, rfl, .sharedBorrow ℓ⟩
  | sharedLoan _ ih => exact ⟨ih.1, ih.2.1, .sharedLoan ih.2.2⟩
  | sumLeft _ ih => exact ⟨ih.1, ih.2.1, .sumLeft ih.2.2⟩
  | sumRight _ ih => exact ⟨ih.1, ih.2.1, .sumRight ih.2.2⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.isConcrete, ih₀.1, ih₁.1], by simp [Val.isConcrete, ih₀.2.1, ih₁.2.1],
      .pair ih₀.2.2 ih₁.2.2⟩
  | sym hm => simp at hm

theorem CopyVal.of_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hcopy : LeanDev.LLBC.CopyVal v v') :
    v'.isLLBC = Bool.true ∧ CopyVal .llbc Ω (toSymbolicVal v) (toSymbolicVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, .scalar (toSymbolicLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, .sharedBorrow ℓ⟩
  | ptr _ | loc _ _ => simp [LeanDev.LLBC.Val.isLLBC] at hv
  | sharedLoan _ ih => exact ⟨(ih hv).1, .sharedLoan (ih hv).2⟩
  | sumLeft _ ih => exact ⟨(ih hv).1, .sumLeft (ih hv).2⟩
  | sumRight _ ih => exact ⟨(ih hv).1, .sumRight (ih hv).2⟩
  | pair _ _ ih₀ ih₁ =>
    rename_i v₀ v'₀ v₁ v'₁ _ _
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    refine ⟨by simp [LeanDev.LLBC.Val.isLLBC, (ih₀ hv.1).1, (ih₁ hv.2).1],
      .pair (ih₀ hv.1).2 (ih₁ hv.2).2 ?_⟩
    intro σ hcon
    rw [Val.containsSym_eq_false_of_isConcrete (toSymbolicVal_isConcrete v'₀) σ] at hcon
    contradiction

theorem CopyVal.iff_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hv' : v'.isLLBC = Bool.true) :
    CopyVal .llbc Ω (toSymbolicVal v) (toSymbolicVal v') ↔ LeanDev.LLBC.CopyVal v v' := by
  refine ⟨fun h => ?_, fun h => (CopyVal.of_llbc hv h).2⟩
  simpa [ofSymbolicVal_toSymbolicVal_of_isLLBC hv, ofSymbolicVal_toSymbolicVal_of_isLLBC hv'] using h.to_llbc.2.2

theorem hstage_of_caller_callee {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none) {Ω : LeanDev.LLBC.State} {y : Var} :
    ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some y := by
  intro z _ hphi
  have := hcc ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
  rw [this] at hphi; cases hphi

theorem hstage_op_of_caller_callee {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none) {Ω : LeanDev.LLBC.State} {op : Operand} :
    ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none → op.mentionsVar y = true → φ ⟨-1, z⟩ ≠ some y := by
  intro z y _ _ hphi
  have := hcc ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
  rw [this] at hphi; cases hphi

theorem EvalOp.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {op₀ : Operand} {op : Operand} {v_s : Val} {S' : State}
    (hop : op₀.renameVars (shiftVar k) = op)
    (heval : EvalOp .llbc S op v_s S')
    (hstage : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none → op.mentionsVar y = true → φ ⟨-1, z⟩ ≠ some y) :
    ∃ v_l Ω', v_l.isLLBC = Bool.true ∧ StackRel k φ Ω' S' ∧
      v_s = toSymbolicVal v_l ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op₀) v_l Ω' := by
  generalize hmode : SymMode.llbc = m at heval
  induction heval generalizing k φ Ω op₀ with
  | @move S_cur S_next p_s h_s v_s' hres hlook hvalid hupd hsize =>
    subst hmode
    cases op₀ with
    | move p₀ =>
      simp only [Operand.renameVars, Operand.move.injEq] at hop
      have hstage_p : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p_s.rootVar := by
        intro z hnone
        have hment : (Operand.move p_s).mentionsVar p_s.rootVar = true := by simp [Operand.mentionsVar]
        exact hstage z p_s.rootVar hnone hment
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hop hstage_p
      obtain ⟨v_l, hv_l, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      have hty := ofSymbolicPlace_ty p₀
      have hty_eq : p₀.ty = p_s.ty := by rw [← Place.ty_renameVars (shiftVar k) p₀, hop]
      have h_isLLBC_bot : (LeanDev.LLBC.Val.bot (ofSymbolicTy p₀.ty)).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC]
      have h_toSymb_bot : toSymbolicVal (LeanDev.LLBC.Val.bot (ofSymbolicTy p₀.ty)) = .bot p_s.ty := by
        simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy, hty_eq]
      rw [← h_toSymb_bot] at hupd
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole h_isLLBC_bot hupd
      have hupd_l' : Ω.update h_l (.bot (ofSymbolicPlace p₀).ty) = some Ω' := by rw [hty]; exact hupd_l
      have hvalid_l : LeanDev.LLBC.Val.canMove .llbc v_l = Bool.true := by
        simpa [Val.canMove, LeanDev.LLBC.Val.canMove, toSymbolicVal_canTakeMutBor_of_isLLBC hv_l] using hvalid
      have hsize_l : v_l.sizeof = (ofSymbolicPlace p₀).ty.sizeof := by
        simpa [toSymbolicVal_sizeof_of_isLLBC hv_l, hty_eq] using hsize
      exact ⟨v_l, Ω', hv_l, hrel', rfl, .move hres_l hlook_l hvalid_l hupd_l' hsize_l⟩
    | _ => simp [Operand.renameVars] at hop
  | @copy S_cur p_s v_s v_s' hread hcopy =>
    subst hmode
    cases op₀ with
    | copy p₀ =>
      simp only [Operand.renameVars, Operand.copy.injEq] at hop
      have hstage_p : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p_s.rootVar := by
        intro z hnone
        have hment : (Operand.copy p_s).mentionsVar p_s.rootVar = true := by simp [Operand.mentionsVar]
        exact hstage z p_s.rootVar hnone hment
      obtain ⟨v₀, hv₀, rfl, hread_l⟩ := ReadPlace.to_llbc_stack hrel hop hread hstage_p
      obtain ⟨-, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
      rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_llbc
      refine ⟨ofSymbolicVal v_s', Ω, ofSymbolicVal_isLLBC v_s', hrel,
        (toSymbolicVal_ofSymbolicVal_of_isConcrete hv'_conc).symm,
        .copy hread_l hcopy_llbc⟩
    | _ => simp [Operand.renameVars] at hop
  | const l =>
    subst hmode
    cases op₀ with
    | lit l₀ =>
      simp only [Operand.renameVars, Operand.lit.injEq] at hop
      subst hop
      exact ⟨.lit (ofSymbolicLit l₀), Ω, rfl, hrel, by simp [toSymbolicVal, toSymbolicLit_ofSymbolicLit], .const (ofSymbolicLit l₀)⟩
    | _ => simp [Operand.renameVars] at hop
  | sumLeft _ ih =>
    subst hmode
    cases op₀ with
    | left op₀' τ₁' =>
      simp only [Operand.renameVars, Operand.left.injEq] at hop
      obtain ⟨hop', rfl⟩ := hop
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := ih hrel hop' hstage
      refine ⟨.left v_l (ofSymbolicTy τ₁'), Ω', by simp [LeanDev.LLBC.Val.isLLBC, hv_l], hrel', ?_, .sumLeft hop_l⟩
      simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
    | _ => simp [Operand.renameVars] at hop
  | sumRight _ ih =>
    subst hmode
    cases op₀ with
    | right op₀' τ₀' =>
      simp only [Operand.renameVars, Operand.right.injEq] at hop
      obtain ⟨hop', rfl⟩ := hop
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := ih hrel hop' hstage
      refine ⟨.right v_l (ofSymbolicTy τ₀'), Ω', by simp [LeanDev.LLBC.Val.isLLBC, hv_l], hrel', ?_, .sumRight hop_l⟩
      simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
    | _ => simp [Operand.renameVars] at hop
  | pair _ _ _ ih₀ ih₁ =>
    subst hmode
    cases op₀ with
    | pair op₀' op₁' =>
      simp only [Operand.renameVars, Operand.pair.injEq] at hop
      obtain ⟨hop₀', hop₁'⟩ := hop
      obtain ⟨v₀_l, Ω₁, hv₀_l, hrel₁, rfl, hop₀_l⟩ :=
        ih₀ hrel hop₀' (fun z y hnone hment => hstage z y hnone (by dsimp [Operand.mentionsVar]; rw [hment]; rfl))
      obtain ⟨v₁_l, Ω₂, hv₁_l, hrel₂, rfl, hop₁_l⟩ :=
        ih₁ hrel₁ hop₁' (fun z y hnone₁ hment => hstage z y (fun h => hnone₁ (llbc_evalOp_scoped_none hop₀_l h))
          (by dsimp [Operand.mentionsVar]; rw [hment, Bool.or_true]))
      exact ⟨.pair v₀_l v₁_l, Ω₂, by simp [LeanDev.LLBC.Val.isLLBC, hv₀_l, hv₁_l], hrel₂, rfl, .pair hop₀_l hop₁_l⟩
    | _ => simp [Operand.renameVars] at hop

theorem StackRel.sharedLoanStep_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) {v_s' : Val} {ℓ : Loan} :
    SharedLoanStep S (toSymbolicVal v) v_s' ℓ ↔
      ∃ v', v'.isLLBC = Bool.true ∧ v_s' = toSymbolicVal v' ∧
        LeanDev.LLBC.SharedLoanStep Ω v v' ℓ := by
  constructor
  · rintro (⟨v'', hloan, rfl⟩ | ⟨hne, hfresh, rfl⟩)
    · cases v <;> simp [toSymbolicVal] at hloan
      rcases hloan with ⟨rfl, rfl⟩
      exact ⟨_, hv, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (hrel.freshLoan_iff ℓ).mp hfresh, rfl⟩⟩
      subst hEq; exact hne ℓ₀ (toSymbolicVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨toSymbolicVal v'', rfl, rfl⟩
    · refine Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (hrel.freshLoan_iff ℓ).mpr hfresh, rfl⟩
      cases v <;> simp [toSymbolicVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact hne _ _ rfl

theorem EvalRval.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {rv₀ : Rval} {rv : Rval} {v_s : Val} {S' : State}
    (hrv : rv₀.renameVars (shiftVar k) = rv)
    (heval : EvalRval .llbc S rv v_s S')
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none) :
    ∃ v_l Ω', v_l.isLLBC = Bool.true ∧ StackRel k φ Ω' S' ∧
      v_s = toSymbolicVal v_l ∧
      LeanDev.LLBC.EvalRval .llbc Ω (ofSymbolicRval rv₀) v_l Ω' := by
  cases heval with
  | op hop =>
    cases rv₀ with
    | op op₀ =>
      simp only [Rval.renameVars, Rval.op.injEq] at hrv
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv hop (hstage_op_of_caller_callee hcaller_callee)
      exact ⟨v_l, Ω', hv_l, hrel', rfl, .op hop_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @mutBorrow _ p_s h_s v_s' ℓ τ hres hlook hvalid hfresh hupd hsize =>
    cases rv₀ with
    | mutBorrow p₀ =>
      simp only [Rval.renameVars, Rval.mutBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      have hty_eq := toSymbolicTy_ofSymbolicTy τ
      have h_isLLBC_loan : (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)).isLLBC = Bool.true := by simp [LeanDev.LLBC.Val.isLLBC]
      have h_toSymb_loan : toSymbolicVal (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)) = .loanMut ℓ τ := by simp [toSymbolicVal, hty_eq]
      rw [← h_toSymb_loan] at hupd
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole h_isLLBC_loan hupd
      have hvalid_l : v_llbc.canTakeMutBor = Bool.true := by simpa [toSymbolicVal_canTakeMutBor_of_isLLBC hv_llbc] using hvalid
      have hfresh_l := (hrel.freshLoan_iff ℓ).mp hfresh
      have hsize_l : v_llbc.sizeof = (ofSymbolicTy τ).sizeof := by simpa [toSymbolicVal_sizeof_of_isLLBC hv_llbc] using hsize
      exact ⟨.borrowMut ℓ v_llbc, Ω', hv_llbc, hrel', rfl, .mutBorrow rfl hres_l hlook_l hvalid_l hfresh_l hupd_l hsize_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @sharedBorrow _ p_s h_s v_s' v'_s ℓ hres hlook hvalid hloan hupd =>
    cases rv₀ with
    | sharedBorrow p₀ =>
      simp only [Rval.renameVars, Rval.sharedBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      obtain ⟨v'_llbc, hv'_llbc, rfl, hloan_l⟩ := (hrel.sharedLoanStep_iff hv_llbc).mp hloan
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv'_llbc hupd
      have hvalid_l : v_llbc.canTakeImmBor = Bool.true := by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_llbc] using hvalid
      exact ⟨.borrowShr ℓ, Ω', rfl, hrel', rfl, .sharedBorrow rfl hres_l hlook_l hvalid_l hloan_l hupd_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @reservedBorrow _ p_s h_s v_s' v'_s ℓ hres hlook hvalid hloan hupd =>
    cases rv₀ with
    | reservedBorrow p₀ =>
      simp only [Rval.renameVars, Rval.reservedBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      obtain ⟨v'_llbc, hv'_llbc, rfl, hloan_l⟩ := (hrel.sharedLoanStep_iff hv_llbc).mp hloan
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv'_llbc hupd
      have hvalid_l : v_llbc.canTakeImmBor = Bool.true := by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_llbc] using hvalid
      exact ⟨.borrowRes ℓ, Ω', rfl, hrel', rfl, .reservedBorrow rfl hres_l hlook_l hvalid_l hloan_l hupd_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | unOpNeg hop =>
    cases rv₀ with
    | unop op₀ o₀ =>
      cases op₀ with
      | neg =>
        simp only [Rval.renameVars, Rval.unop.injEq] at hrv
        obtain ⟨v_l, Ω', hv_l, hrel', heq, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv.2 hop (hstage_op_of_caller_callee hcaller_callee)
        have h_eq : v_l = ofSymbolicVal (toSymbolicVal v_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv_l).symm
        rw [← heq] at h_eq
        subst h_eq
        exact ⟨.int (-_), Ω', rfl, hrel', rfl, .unOpNeg hop_l⟩
      | not => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | unOpNot hop =>
    cases rv₀ with
    | unop op₀ o₀ =>
      cases op₀ with
      | not =>
        simp only [Rval.renameVars, Rval.unop.injEq] at hrv
        obtain ⟨v_l, Ω', hv_l, hrel', heq, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv.2 hop (hstage_op_of_caller_callee hcaller_callee)
        have h_eq : v_l = ofSymbolicVal (toSymbolicVal v_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv_l).symm
        rw [← heq] at h_eq
        subst h_eq
        exact ⟨.lit (.bool (!_)), Ω', rfl, hrel', rfl, .unOpNot hop_l⟩
      | neg => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpAdd hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | add =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ + _), Ω₂, rfl, hrel₂, rfl, .binOpAdd hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpSub hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | sub =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ - _), Ω₂, rfl, hrel₂, rfl, .binOpSub hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpMul hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | mul =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ * _), Ω₂, rfl, hrel₂, rfl, .binOpMul hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpLe hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | le =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hrel₂, by simp [toSymbolicVal, toSymbolicLit], .binOpLe hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpEq hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | eq =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hrel₂, by simp [toSymbolicVal, toSymbolicLit], .binOpEq hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm => simp at hm

theorem Reorg.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S S' : State}
    (hrel : StackRel k φ Ω S) (hreorg : Reorg .llbc S S') :
    ∃ Ω', StackRel k φ Ω' S' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hmode : SymMode.llbc = m at hreorg
  induction hreorg generalizing k φ Ω with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize =>
    subst hmode
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    obtain ⟨h_bor_l, v_bor_l, hhole_bor, hv_bor_llbc, hbor_l, heq_bor⟩ := HoleRel.of_lookup hrel hbor
    cases v_bor_l <;> simp [toSymbolicVal] at heq_bor
    obtain ⟨rfl, rfl⟩ := heq_bor
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_bor_llbc
    obtain ⟨Ω₁, hupd₁_l, hrel₁⟩ := HoleRel.update hrel hhole_bor (w := .bot) rfl hupd₁
    obtain ⟨Ω', hupd₂_l, hrel'⟩ := HoleRel.update hrel₁ hhole_loan hv_bor_llbc hupd₂
    refine ⟨Ω', hrel', .endMutBorrow (Or.inl rfl) hloan_l hbor_l ?_ ?_ hupd₁_l hupd₂_l ?_⟩
    · rwa [HoleRel.insideBorrowedValue hhole_bor]
    · simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv_bor_llbc] using hvalid
    · simpa [toSymbolicVal_sizeof_of_isLLBC hv_bor_llbc] using hsize
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hmode
    obtain ⟨h_l, v_l, hhole, hv_llbc, hlook_l, rfl⟩ := HoleRel.of_lookup hrel hlook
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole (w := .bot) rfl hupd
    rcases hv with heq | heq
    · cases v_l <;> simp [toSymbolicVal] at heq; subst heq
      exact ⟨Ω', hrel', .endSharedReservedBorrow (Or.inl rfl) hlook_l (Or.inl rfl) (by rwa [HoleRel.insideBorrowedValue hhole]) hloan_l hupd_l⟩
    · cases v_l <;> simp [toSymbolicVal] at heq; subst heq
      exact ⟨Ω', hrel', .endSharedReservedBorrow (Or.inl rfl) hlook_l (Or.inr rfl) (by rwa [HoleRel.insideBorrowedValue hhole]) hloan_l hupd_l⟩
  | endSharedLoan hlook hnoBor hupd =>
    subst hmode
    obtain ⟨h_l, v_l, hhole, hv_llbc, hlook_l, heq_loan⟩ := HoleRel.of_lookup hrel hlook
    cases v_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_llbc
    obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv_llbc hupd
    have hnoBor_l : ¬ Ω.containsBorrowShrRes _ := mt (hrel.containsBorrowShrRes_iff _).mpr hnoBor
    exact ⟨Ω', hrel', .endSharedLoan (Or.inl rfl) hlook_l hnoBor_l (by simp) hupd_l⟩
  | @activateReserved _ _ _ _ _ _ _ ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hmode
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_loan_llbc
    obtain ⟨h_bor_l, v_bor_l, hhole_bor, hv_bor_llbc, hbor_l, heq_bor⟩ := HoleRel.of_lookup hrel hbor
    cases v_bor_l <;> simp [toSymbolicVal] at heq_bor
    subst heq_bor
    obtain ⟨Ω₁, hclear₁_l, hrel₁⟩ := HoleRel.update hrel hhole_bor (w := .bot) rfl hclear₁
    obtain ⟨Ω₂, hclear₂_l, hrel₂⟩ := HoleRel.update hrel₁ hhole_loan hv_loan_llbc hclear₂
    have hnoLoan_l : Ω₂.FreshLoan ℓ := (hrel₂.freshLoan_iff ℓ).mp hnoLoan
    obtain ⟨Ω₃, hupd₁_l, hrel₃⟩ := HoleRel.update hrel hhole_bor (w := .borrowMut ℓ _) (by simp [LeanDev.LLBC.Val.isLLBC, hv_loan_llbc]) hupd₁
    have hty_eq := toSymbolicTy_ofSymbolicTy τ
    have h_isLLBC_loan : (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)).isLLBC = Bool.true := by simp [LeanDev.LLBC.Val.isLLBC]
    have h_toSymb_loan : toSymbolicVal (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)) = .loanMut ℓ τ := by simp [toSymbolicVal, hty_eq]
    rw [← h_toSymb_loan] at hupd₂
    obtain ⟨Ω', hupd₂_l, hrel'⟩ := HoleRel.update hrel₃ hhole_loan h_isLLBC_loan hupd₂
    refine ⟨Ω', hrel', .activateReserved (Or.inl rfl) hloan_l hbor_l ?_ ?_ hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l ?_⟩
    · simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv_loan_llbc] using hvalid
    · rwa [HoleRel.insideSharedValue hhole_loan]
    · rw [← toSymbolicVal_sizeof_of_isLLBC hv_loan_llbc, ofSymbolicTy_sizeof]; exact hsize
  | expandPair hm | endAbstraction hm => subst hmode; rcases hm with h | h <;> contradiction
  | seq _ _ ih₁ ih₂ =>
    subst hmode
    obtain ⟨Ω₁, hrel₁, hr₁⟩ := ih₁ hrel
    obtain ⟨Ω₂, hrel₂, hr₂⟩ := ih₂ hrel₁
    exact ⟨Ω₂, hrel₂, .seq hr₁ hr₂⟩
  | none _ => subst hmode; exact ⟨Ω, hrel, .none Ω⟩

theorem InitVars.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {xs : List (Var × Ty)}
    (hrel : StackRel k φ Ω S)
    (hinit : InitVars S (xs.map (fun (x, τ) => (shiftVar k x, τ))) S')
    (hactive : ∀ x, φ ⟨0, x⟩ = some (shiftVar k x) := by intro; rfl) :
    ∃ Ω', LeanDev.LLBC.InitVars Ω (xs.map ofSymbolicVarTy) Ω' ∧ StackRel k φ Ω' S' := by
  induction xs generalizing Ω S with
  | nil =>
    simp only [List.map_nil] at hinit
    cases hinit
    exact ⟨Ω, .nil Ω, hrel⟩
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hinit
    cases hinit with
    | cons hfresh hrest =>
      have hphi : φ ⟨0, x⟩ = some (shiftVar k x) := hactive x
      have hfresh_l : Ω (.var x) = none := by
        cases h : Ω (.var x) with
        | none => rfl
        | some v =>
          have hvar := hrel.var_eq ⟨0, x⟩ (shiftVar k x) hphi
          rw [h] at hvar
          simp only [Option.map_some] at hvar
          rw [hfresh] at hvar
          contradiction
      have hbot_llbc : (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)).isLLBC = true := by simp [LeanDev.LLBC.Val.isLLBC]
      have hrel_set := StackRel.set_scoped hrel hphi (w := .bot (ofSymbolicTy τ)) hbot_llbc
      have hbot_eq : toSymbolicVal (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)) = .bot τ := by
        simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
      rw [hbot_eq] at hrel_set
      obtain ⟨Ω', hinit', hrel'⟩ := ih hrel_set hrest
      exact ⟨Ω', .cons hfresh_l hinit', hrel'⟩

theorem DropVars.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {xs : List (Var × Ty)}
    (hrel : StackRel k φ Ω S)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hdrop : DropVars .llbc S (xs.map (fun (x, τ) => (shiftVar k x, τ))) S') :
    ∃ Ω', LeanDev.LLBC.DropVars .llbc Ω (xs.map ofSymbolicVarTy) Ω' ∧ StackRel k φ Ω' S' := by
  induction xs generalizing Ω S with
  | nil =>
    simp only [List.map_nil] at hdrop
    cases hdrop
    exact ⟨Ω, .nil Ω, hrel⟩
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hdrop
    cases hdrop with
    | @cons _ _ _ _ _ _ _ _ u hres hlook hoverwrite hupd hfresh hrest hsize_p =>
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres (p₀ := .var x τ) rfl (hstage_of_caller_callee hcaller_callee)
      cases hres_l with
      | base hdom =>
        obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
        have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
          simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
        have hbot_llbc : (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)).isLLBC = true := by simp [LeanDev.LLBC.Val.isLLBC]
        have hbot_sym : toSymbolicVal (.bot (ofSymbolicTy τ)) = .bot τ := by simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
        rw [← hbot_sym] at hupd
        obtain ⟨Ω₁, hupd_l, hrel₁⟩ := HoleRel.update hrel hhole hbot_llbc hupd
        have hfresh_l : Ω₁ (.unnamed u) = none := by
          have h_unn := hrel₁.unnamed_eq u
          rw [hfresh] at h_unn
          cases h : Ω₁ (.unnamed u) with
          | none => rfl
          | some _ => rw [h] at h_unn; contradiction
        have hrel_unn := StackRel.set_unnamed hrel₁ u hvp_llbc
        cases hhole with
        | id_scoped hphi =>
          have hy := hrel.active_map x _ hphi
          subst hy
          have hrel_erase := StackRel.erase_active_var hrel_unn x hphi
          obtain ⟨Ω₂, hdrop₂, hrel₂⟩ := ih hrel_erase hrest
          refine ⟨Ω₂, .cons (.base hdom) hlook_l hoverwrite_l hupd_l hfresh_l hdrop₂ ?_, hrel₂⟩
          rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, ofSymbolicTy_sizeof]
          exact hsize_p

theorem PopReturn.to_llbc_stack {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {ret_x : Var} {retTy : Ty} {dest : Place}
    (hactive_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x)
    (hcaller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x))
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hcaller_inj : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂)
    (hrel : StackRel k' (pushFrameMap k' φ) Ω S)
    (hpop : PopReturn .llbc S (shiftVar k' ret_x) retTy (dest.renameVars (shiftVar k)) S')
    (hcallee_other_none : ∀ x, x ≠ ret_x → Ω (.scoped ⟨0, x⟩) = none) :
    ∃ Ω', LeanDev.LLBC.PopReturn .llbc Ω ret_x (ofSymbolicTy retTy) (ofSymbolicPlace dest) Ω' ∧ StackRel k φ Ω' S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i u
    obtain ⟨v_ret_l, Ω₁, hv_isLLBC, hrel₁, rfl, hmove_l⟩ :=
      EvalOp.to_llbc_stack hrel (op₀ := .move (.var ret_x retTy)) rfl hmove
        (hstage_op_of_caller_callee (pushFrameMap_callee_none k' φ))
    have hrel_erased := StackRel.erase_active_var hrel₁ ret_x
    have hcallee_erased_l : ∀ x, (Ω₁.erase (.var ret_x)) (.scoped ⟨0, x⟩) = none := by
      intro x
      by_cases hx : x = ret_x
      · subst hx
        exact state_erase_var_scoped_none Ω₁ x
      · rw [LeanDev.LLBC.State.erase_apply]
        have hne : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var ret_x) = false := by
          apply beq_false_of_ne
          intro h
          simp [LeanDev.LLBC.Ident.var] at h
          exact hx h
        rw [hne]
        exact llbc_evalOp_scoped_none hmove_l (hcallee_other_none x hx)
    have hrel_popped := StackRel.popFrame hactive_map hcaller_fresh hcaller_callee hcaller_inj
      hcallee_erased_l
      hrel_erased
    obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel_popped hres (p₀ := dest) rfl
      (hstage_of_caller_callee hcaller_callee)
    obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel_popped hhole hlook
    have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
      simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
    obtain ⟨Ω₂, hupd_l, hrel₂⟩ := HoleRel.update hrel_popped hhole hv_isLLBC hupd
    have hfresh_l : Ω₂ (.unnamed u) = none := by
      have h_unn := hrel₂.unnamed_eq u
      rw [hfresh] at h_unn
      cases h : Ω₂ (.unnamed u) with
      | none => rfl
      | some _ => rw [h] at h_unn; contradiction
    have hrel_unn := StackRel.set_unnamed hrel₂ u hvp_llbc
    have hdest_ty : (ofSymbolicPlace dest).ty.sizeof = (dest.renameVars (shiftVar k)).ty.sizeof := by
      simp [ofSymbolicPlace_ty, ofSymbolicTy_sizeof]
    refine ⟨_, .mk hmove_l hres_l hlook_l hoverwrite_l hupd_l hfresh_l ?_ ?_, hrel_unn⟩
    · rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, hdest_ty]; exact hsize_p
    · rw [← toSymbolicVal_sizeof_of_isLLBC hv_isLLBC, hdest_ty]; exact hsize_v

theorem freshVarShift_fresh_var (S : State) {y : Var} (h : S (.var y) ≠ none) (x : Var) :
    y ≠ shiftVar S.freshVarShift x := by
  rintro rfl
  exact h (S.freshVarShift_fresh x)

def stageFrameMap (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨Int.negSucc 0, x⟩ => some (shiftVar k' x)
  | sv => φ sv

theorem StackRel.to_stage {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S)
    (hcallee_none : ∀ x, S (.var (shiftVar k' x)) = none)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hfresh_k' : ∀ sv y, φ sv = some y → (∀ x, y ≠ shiftVar k' x)) :
    StackRel k (stageFrameMap k' φ) Ω S := by
  refine ⟨hrel.abs_empty,
    hrel.is_llbc,
    fun x => hrel.active_frame x,
    hrel.active_map,
    fun sv x hgt hphi => by
      have : stageFrameMap k' φ sv = φ sv := by
        rcases sv with ⟨f, z⟩
        cases f with
        | ofNat n => rfl
        | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
      rw [this] at hphi
      exact hrel.caller_fresh sv x hgt hphi,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => hrel.unnamed_eq u,
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      cases n with
      | zero => change some (shiftVar k' x) = none at hnone; cases hnone
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = none at hnone
        have hlt' : (Int.negSucc (n + 1) : Int) < 0 := by simp
        exact hrel.callee_none ⟨Int.negSucc (n + 1), x⟩ hlt' hnone
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; change (n : Int) < -1 at hlt; contradiction
    | negSucc n =>
      cases n with
      | zero => exfalso; change (-1 : Int) < -1 at hlt; contradiction
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = none
        exact hrel.stage_none ⟨Int.negSucc (n + 1), x⟩ hlt
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      change φ ⟨Int.ofNat n, x⟩ = none at hnone
      exact hrel.caller_none ⟨Int.ofNat n, x⟩ hgt hnone
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
      cases f₂ with
      | ofNat n₂ =>
        change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
        exact hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁ h₂
      | negSucc n₂ =>
        cases n₂ with
        | zero =>
          change some (shiftVar k' x₂) = some y at h₂; cases h₂
          exfalso; exact hfresh_k' ⟨Int.ofNat n₁, x₁⟩ (shiftVar k' x₂) h₁ x₂ rfl
        | succ n₂ =>
          change φ ⟨Int.negSucc (n₂ + 1), x₂⟩ = some y at h₂
          have := hcaller_callee ⟨Int.negSucc (n₂ + 1), x₂⟩ (by simp)
          rw [this] at h₂; cases h₂
    | negSucc n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁; cases h₁
        cases f₂ with
        | ofNat n₂ =>
          change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
          exfalso; exact hfresh_k' ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₂ x₁ rfl
        | negSucc n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some (shiftVar k' x₁) at h₂
            have := (shiftVar_inj k').mp (Option.some.inj h₂); subst this; rfl
          | succ n₂ =>
            change φ ⟨Int.negSucc (n₂ + 1), x₂⟩ = some (shiftVar k' x₁) at h₂
            have := hcaller_callee ⟨Int.negSucc (n₂ + 1), x₂⟩ (by simp)
            rw [this] at h₂; cases h₂
      | succ n₁ =>
        change φ ⟨Int.negSucc (n₁ + 1), x₁⟩ = some y at h₁
        have := hcaller_callee ⟨Int.negSucc (n₁ + 1), x₁⟩ (by simp)
        rw [this] at h₁; cases h₁
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      change φ ⟨Int.ofNat n, x⟩ = some y at hphi
      exact hrel.var_eq ⟨Int.ofNat n, x⟩ y hphi
    | negSucc n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi; cases hphi
        rw [hcallee_none x]
        have hnone := hcaller_callee ⟨Int.negSucc 0, x⟩ (by simp)
        have h_none_omega := hrel.callee_none ⟨Int.negSucc 0, x⟩ (by simp) hnone
        rw [h_none_omega]
        rfl
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = some y at hphi
        have := hcaller_callee ⟨Int.negSucc (n + 1), x⟩ (by simp)
        rw [this] at hphi; cases hphi
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hsome : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
      exact False.elim (hnone ⟨-1, x⟩ hsome)
    · apply hrel.var_none y
      intro sv hphi
      apply hnone sv
      rcases sv with ⟨f, x⟩
      cases f with
      | ofNat n => exact hphi
      | negSucc n =>
        cases n with
        | zero =>
          have := hcaller_callee ⟨Int.negSucc 0, x⟩ (by simp)
          rw [this] at hphi; cases hphi
        | succ n =>
          have := hcaller_callee ⟨Int.negSucc (n + 1), x⟩ (by simp)
          rw [this] at hphi; cases hphi

theorem StackRel.pushFrame_stage {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k (stageFrameMap k' φ) Ω S)
    (_hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none) :
    StackRel k' (pushFrameMap k' φ) Ω.pushFrame S := by
  have hpop_scoped : ∀ f x, Ω.pushFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f - 1, x⟩) := by
    intro f x; change (Ω.shiftFrame 1) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.pushFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame 1) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame 1,
    fun x _ => rfl,
    fun x y h => by cases h; rfl,
    fun sv x hgt hphi => ?_,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => by rw [hpop_unnamed, hrel.unnamed_eq u],
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, z⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => exfalso; change (0 : Int) > 0 at hgt; contradiction
      | succ n =>
        have h₁ : stageFrameMap k' φ ⟨Int.ofNat n, z⟩ = some (shiftVar k' x) := hphi
        have h₂ : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        have := hrel.injective ⟨Int.ofNat n, z⟩ ⟨-1, x⟩ (shiftVar k' x) h₁ h₂
        cases this
    | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      rw [hpop_scoped]
      have hlt' : (Int.negSucc n : Int) - 1 < 0 := by simp
      have hlt_stage : (Int.negSucc n : Int) - 1 < -1 := by change -(n + 1 : Int) - 1 < -1; omega
      have hnone' : stageFrameMap k' φ ⟨Int.negSucc n - 1, x⟩ = none :=
        hrel.stage_none ⟨Int.negSucc n - 1, x⟩ hlt_stage
      exact hrel.callee_none ⟨Int.negSucc n - 1, x⟩ hlt' hnone'
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; change (n : Int) < -1 at hlt; contradiction
    | negSucc n => rfl
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [h_push] at hnone
        cases n with
        | zero =>
          have h_eq : (Int.ofNat 1 - 1 : Int) = 0 := rfl
          rw [h_eq]
          by_cases h0 : Ω (.scoped ⟨0, x⟩) = none
          · exact h0
          · have h_active := hrel.active_frame x h0
            change stageFrameMap k' φ ⟨0, x⟩ = some _ at h_active
            change φ ⟨0, x⟩ = none at hnone
            have : stageFrameMap k' φ ⟨0, x⟩ = φ ⟨0, x⟩ := rfl
            rw [this] at h_active
            rw [h_active] at hnone
            cases hnone
        | succ n =>
          have h_eq : (Int.ofNat (n + 1 + 1) - 1 : Int) = Int.ofNat (n + 1) := by
            change (n + 1 + 1 : Int) - 1 = (n + 1 : Int); omega
          rw [h_eq]
          have h_stage : stageFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = none := hnone
          exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) h_stage
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁; cases h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            have h_inj : shiftVar k' x₂ = shiftVar k' x₁ := Option.some.inj h₂
            have h_x : x₂ = x₁ := (shiftVar_inj k').mp h_inj
            subst h_x; rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
            have h₁' : stageFrameMap k' φ ⟨-1, x₁⟩ = some (shiftVar k' x₁) := rfl
            have h₂' : stageFrameMap k' φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) := h₂
            have := hrel.injective ⟨-1, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₁' h₂'
            cases this
        | negSucc n₂ => cases h₂
      | succ n₁ =>
        change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some y at h₂; cases h₂
            have h₁' : stageFrameMap k' φ ⟨Int.ofNat n₁, x₁⟩ = some (shiftVar k' x₂) := h₁
            have h₂' : stageFrameMap k' φ ⟨-1, x₂⟩ = some (shiftVar k' x₂) := rfl
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨-1, x₂⟩ (shiftVar k' x₂) h₁' h₂'
            cases this
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
            have h₁' : stageFrameMap k' φ ⟨Int.ofNat n₁, x₁⟩ = some y := h₁
            have h₂' : stageFrameMap k' φ ⟨Int.ofNat n₂, x₂⟩ = some y := h₂
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁' h₂'
            cases this; rfl
        | negSucc n₂ => cases h₂
    | negSucc n₁ => cases h₁
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi; cases hphi
        have h_eq : (Int.ofNat 0 - 1 : Int) = -1 := rfl
        rw [h_eq]
        have hstage : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        exact hrel.var_eq ⟨-1, x⟩ (shiftVar k' x) hstage
      | succ n =>
        change φ ⟨Int.ofNat n, x⟩ = some y at hphi
        have h_eq : (Int.ofNat (n + 1) - 1 : Int) = Int.ofNat n := by
          change (n + 1 : Int) - 1 = (n : Int); omega
        rw [h_eq]
        have hstage : stageFrameMap k' φ ⟨Int.ofNat n, x⟩ = some y := hphi
        exact hrel.var_eq ⟨Int.ofNat n, x⟩ y hstage
    | negSucc n => cases hphi
  · apply hrel.var_none y
    intro sv
    rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = stageFrameMap k' φ ⟨Int.ofNat n, x⟩ := rfl
      intro h_eq; rw [h_eq] at h_push; exact hnone ⟨Int.ofNat (n + 1), x⟩ h_push
    | negSucc n =>
      cases n with
      | zero =>
        have h_push : pushFrameMap k' φ ⟨0, x⟩ = stageFrameMap k' φ ⟨-1, x⟩ := rfl
        intro h_eq
        change stageFrameMap k' φ ⟨-1, x⟩ = some y at h_eq
        rw [← h_push] at h_eq
        exact hnone ⟨0, x⟩ h_eq
      | succ n =>
        have hlt : (Int.negSucc (n + 1) : Int) < -1 := by change -(n + 1 + 1 : Int) < -1; omega
        have := hrel.stage_none ⟨Int.negSucc (n + 1), x⟩ hlt
        intro h_eq; rw [this] at h_eq; cases h_eq

theorem PassArgs.to_llbc_stack {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {params : List (Var × Ty)} {ops : List Operand}
    (hrel : StackRel k (stageFrameMap k' φ) Ω S)
    (hstage : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none →
      ∀ op' ∈ ops.map (Operand.renameVars (shiftVar k)), op'.mentionsVar y = true →
        stageFrameMap k' φ ⟨-1, z⟩ ≠ some y)
    (hargs : PassArgs .llbc S (params.map (fun (x, τ) => (shiftVar k' x, τ))) (ops.map (Operand.renameVars (shiftVar k))) S') :
    ∃ Ω', LeanDev.LLBC.PassArgs .llbc Ω (params.map ofSymbolicVarTy) (ops.map ofSymbolicOperand) Ω' ∧
      StackRel k (stageFrameMap k' φ) Ω' S' := by
  induction params generalizing Ω S ops with
  | nil =>
    cases ops with
    | nil =>
      cases hargs
      exact ⟨Ω, .nil Ω, hrel⟩
    | cons op ops =>
      cases hargs
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hargs
    cases ops with
    | nil => cases hargs
    | cons op ops =>
      simp only [List.map_cons] at hargs
      cases hargs with
      | cons hop hfresh hrest hsize _hdisj =>
        have hstage_op : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none →
            (op.renameVars (shiftVar k)).mentionsVar y = true →
              stageFrameMap k' φ ⟨-1, z⟩ ≠ some y := by
          intro z y hne_z hment
          have hop_mem : op.renameVars (shiftVar k) ∈ (op :: ops).map (Operand.renameVars (shiftVar k)) := by
            simp [List.mem_cons]
          exact hstage z y hne_z (op.renameVars (shiftVar k)) hop_mem hment
        obtain ⟨v_l, Ω₁, hv_llbc, hrel₁, heq_v, hop_l⟩ :=
          EvalOp.to_llbc_stack hrel rfl hop hstage_op
        have hphi_x : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        have hfresh_l : Ω₁ (.calleeVar x) = none := by
          have hvar := hrel₁.var_eq ⟨-1, x⟩ (shiftVar k' x) hphi_x
          rw [hfresh] at hvar
          cases h : Ω₁ (.calleeVar x) with
          | none => rfl
          | some _ => rw [h] at hvar; contradiction
        have hrel_set := StackRel.set_scoped hrel₁ hphi_x (w := v_l) hv_llbc
        rw [← heq_v] at hrel_set
        have hstage_rest : ∀ z y, (Ω₁.set (.calleeVar x) v_l) (.scoped ⟨-1, z⟩) ≠ none →
            ∀ op' ∈ ops.map (Operand.renameVars (shiftVar k)), op'.mentionsVar y = true →
              stageFrameMap k' φ ⟨-1, z⟩ ≠ some y := by
          intro z y hne_z op' hop'_mem hment
          by_cases hzx : z = x
          · rw [hzx]
            intro hphi_eq
            change some (shiftVar k' x) = some y at hphi_eq
            injection hphi_eq with hy
            subst hy
            have hdisj_op := _hdisj op' hop'_mem
            rw [hdisj_op] at hment
            cases hment
          · have hne_id : LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ ≠ LeanDev.LLBC.Ident.calleeVar x := by
              intro h; injection h with h; injection h with _ hz; exact hzx hz
            have hne_beq : (LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ == LeanDev.LLBC.Ident.calleeVar x) = false := by
              simpa using hne_id
            have hne_set : (Ω₁.set (.calleeVar x) v_l) (.scoped ⟨-1, z⟩) = Ω₁ (.scoped ⟨-1, z⟩) := by
              simp [LeanDev.LLBC.State.set_apply, hne_beq]
            rw [hne_set] at hne_z
            have hne_orig : Ω (.scoped ⟨-1, z⟩) ≠ none := by
              intro hnone
              have := llbc_evalOp_scoped_none hop_l hnone
              exact hne_z this
            have hop'_mem_full : op' ∈ (op :: ops).map (Operand.renameVars (shiftVar k)) := by
              simp [List.mem_cons, hop'_mem]
            exact hstage z y hne_orig op' hop'_mem_full hment
        obtain ⟨Ω₂, hpass₂, hrel₂⟩ := ih hrel_set hstage_rest hrest
        refine ⟨Ω₂, .cons hop_l hfresh_l hpass₂ ?_, hrel₂⟩
        rw [← toSymbolicVal_sizeof_of_isLLBC hv_llbc, ← heq_v, ofSymbolicTy_sizeof]
        exact hsize

def restrictCallerMap (Ω : LeanDev.LLBC.State) (φ : LeanDev.LLBC.ScopedVar → Option Var)
    (sv : LeanDev.LLBC.ScopedVar) : Option Var :=
  if (Ω (.scoped sv)).isSome then φ sv else none

theorem restrictCallerMap_fresh_k' {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (sv : LeanDev.LLBC.ScopedVar) (y : Var)
    (hphi : restrictCallerMap Ω φ sv = some y) (x : Var) :
    y ≠ shiftVar S.freshVarShift x := by
  dsimp [restrictCallerMap] at hphi
  split at hphi
  · rename_i hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hvar := hrel.var_eq sv y hphi
    rw [hv] at hvar
    have hsome_S : S (.var y) ≠ none := by rw [hvar]; intro; contradiction
    exact freshVarShift_fresh_var S hsome_S x
  · contradiction

theorem StackRel.restrict {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State} (hrel : StackRel k φ Ω S) :
    StackRel k (restrictCallerMap Ω φ) Ω S := by
  refine ⟨hrel.abs_empty, hrel.is_llbc,
    fun x hx => by
      have hsome : (Ω (.scoped ⟨0, x⟩)).isSome := Option.isSome_iff_ne_none.mpr hx
      dsimp [restrictCallerMap]
      rw [hsome]
      exact hrel.active_frame x hx,
    fun x y h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.active_map x y h
      · contradiction,
    fun sv x hgt h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.caller_fresh sv x hgt h
      · contradiction,
    fun sv hlt hnone => by
      dsimp [restrictCallerMap] at hnone
      split at hnone
      · exact hrel.callee_none sv hlt hnone
      · rename_i h; exact Option.not_isSome_iff_eq_none.mp h,
    fun sv hlt => by
      dsimp [restrictCallerMap]
      have := hrel.stage_none sv hlt
      rw [this]
      split <;> rfl,
    fun sv hge hnone => by
      dsimp [restrictCallerMap] at hnone
      split at hnone
      · exact hrel.caller_none sv hge hnone
      · rename_i h; exact Option.not_isSome_iff_eq_none.mp h,
    fun sv₁ sv₂ y h₁ h₂ => by
      dsimp [restrictCallerMap] at h₁ h₂
      split at h₁ <;> split at h₂ <;> try contradiction
      exact hrel.injective sv₁ sv₂ y h₁ h₂,
    hrel.unnamed_eq,
    fun sv y h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.var_eq sv y h
      · contradiction,
    fun y hy => by
      by_cases hnone : S (.var y) = none
      · exact hnone
      · exfalso
        have hsome : (S (.var y)).isSome := Option.isSome_iff_ne_none.mpr hnone
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hv
        have hvar := hrel.var_eq sv y hphi
        rw [hv] at hvar
        have h_isSome : (Ω (.scoped sv)).isSome := by
          cases h : Ω (.scoped sv) with
          | none => rw [h] at hvar; cases hvar
          | some _ => rfl
        have hres : restrictCallerMap Ω φ sv = some y := by
          dsimp [restrictCallerMap]; rw [h_isSome]; exact hphi
        exact hy sv hres⟩

theorem StackRel.unrestrict {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel₀ : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k (restrictCallerMap Ω₀ φ) Ω S) :
    StackRel k φ Ω S := by
  refine ⟨hrel.abs_empty, hrel.is_llbc,
    fun x hx => by
      have hres := hrel.active_frame x hx
      dsimp [restrictCallerMap] at hres
      split at hres <;> try contradiction
      exact hres,
    hrel₀.active_map,
    hrel₀.caller_fresh,
    fun sv hlt hnone => by
      have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
        dsimp [restrictCallerMap]
        have := hcaller_callee sv hlt
        rw [this]; split <;> rfl
      exact hrel.callee_none sv hlt hnone_res,
    hrel₀.stage_none,
    fun sv hge hnone => by
      have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
        dsimp [restrictCallerMap]
        rw [hnone]; split <;> rfl
      exact hrel.caller_none sv hge hnone_res,
    hrel₀.injective,
    hrel.unnamed_eq,
    fun sv y hphi => by
      by_cases hsome : (Ω₀ (.scoped sv)).isSome
      · have hres : restrictCallerMap Ω₀ φ sv = some y := by
          dsimp [restrictCallerMap]; rw [hsome]; exact hphi
        exact hrel.var_eq sv y hres
      · have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
          dsimp [restrictCallerMap]
          have : (Ω₀ (.scoped sv)).isSome = false := Bool.not_eq_true _ ▸ hsome
          rw [this]; rfl
        by_cases hge : sv.frame ≥ 0
        · have hΩ : Ω (.scoped sv) = none := hrel.caller_none sv hge hnone_res
          have hvar : S (.var y) = none := by
            apply hrel.var_none y
            intro sv' hphi'
            dsimp [restrictCallerMap] at hphi'
            split at hphi'
            · have := hrel₀.injective sv' sv y hphi' hphi; subst this; contradiction
            · contradiction
          rw [hvar, hΩ]; rfl
        · have hlt : sv.frame < 0 := by omega
          have := hcaller_callee sv hlt
          rw [this] at hphi; contradiction,
    fun y hy => by
      apply hrel.var_none y
      intro sv hphi'
      dsimp [restrictCallerMap] at hphi'
      split at hphi'
      · exact hy sv hphi'
      · contradiction⟩

theorem call_setup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {fd : FunDecl} {args : List Operand} {S₁ S₂ : State}
    (hargs : PassArgs .llbc S₀ (fd.shiftVars S₀.freshVarShift).params
      (args.map (Operand.renameVars (shiftVar k))) S₁)
    (hinit : InitVars S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
      (fd.shiftVars S₀.freshVarShift).locals) S₂) :
    ∃ (Ω₁ Ω₂ : LeanDev.LLBC.State),
      LeanDev.LLBC.PassArgs .llbc Ω₀ (ofSymbolicFunDecl fd).params (args.map ofSymbolicOperand) Ω₁ ∧
      LeanDev.LLBC.InitVars Ω₁.pushFrame (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) ::
        (ofSymbolicFunDecl fd).locals) Ω₂ ∧
      StackRel S₀.freshVarShift (pushFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ)) Ω₂ S₂ := by
  have hcaller_callee_res : ∀ sv, sv.frame < 0 → restrictCallerMap Ω₀ φ sv = none := by
    intro sv hlt
    dsimp [restrictCallerMap]
    have := hcaller_callee sv hlt
    rw [this]; split <;> rfl
  have hfresh_k' := fun sv y hphi x => restrictCallerMap_fresh_k' hrel sv y hphi x
  have hshift_params : (fd.shiftVars S₀.freshVarShift).params =
      fd.params.map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
    rw [h]; simp [FunDecl.renameVars]
  have hrel_stage := StackRel.to_stage hrel.restrict (fun x => S₀.freshVarShift_fresh x) hcaller_callee_res hfresh_k'
  rw [hshift_params] at hargs
  have hstage_init : ∀ z y, Ω₀ (.scoped ⟨-1, z⟩) ≠ none →
      ∀ op' ∈ (args.map (Operand.renameVars (shiftVar k))), op'.mentionsVar y = true →
        stageFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ) ⟨-1, z⟩ ≠ some y := by
    intro z y hne_z op' _ _
    exfalso
    have hnone_z := hrel.callee_none ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
      (hcaller_callee ⟨-1, z⟩ (by decide : (-1 : Int) < 0))
    exact hne_z hnone_z
  obtain ⟨Ω₁, hargs_l, hrel₁_stage⟩ := PassArgs.to_llbc_stack hrel_stage hstage_init hargs
  have hrel₁ := StackRel.pushFrame_stage hrel₁_stage hcaller_callee_res
  have hshift_fd : fd.shiftVars S₀.freshVarShift = fd.renameVars (shiftVar S₀.freshVarShift) :=
    FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
  have hlocals : (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) :: (fd.shiftVars S₀.freshVarShift).locals) =
      (((fd.retVar, fd.retTy) :: fd.locals)).map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    rw [hshift_fd]
    simp [FunDecl.renameVars]
  rw [hlocals] at hinit
  obtain ⟨Ω₂, hinit_l, hrel₂⟩ := InitVars.to_llbc_stack hrel₁ hinit
  have hlocals_llbc : ((fd.retVar, fd.retTy) :: fd.locals).map ofSymbolicVarTy =
      (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) :: (ofSymbolicFunDecl fd).locals) := by
    simp [ofSymbolicFunDecl, ofSymbolicVarTy]
  rw [hlocals_llbc] at hinit_l
  have hparams_llbc : fd.params.map ofSymbolicVarTy = (ofSymbolicFunDecl fd).params := by
    simp [ofSymbolicFunDecl]
  rw [hparams_llbc] at hargs_l
  exact ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩

theorem call_teardown {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {fd : FunDecl} {dest : Place} {S₃ S₄ S₅ : State} {Ω₃ : LeanDev.LLBC.State}
    (hrel₃ : StackRel (S₀.freshVarShift) (pushFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ)) Ω₃ S₃)
    (hdrop : DropVars .llbc S₃ ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) S₄)
    (hpop : PopReturn .llbc S₄ (fd.shiftVars S₀.freshVarShift).retVar (fd.shiftVars S₀.freshVarShift).retTy
      (dest.renameVars (shiftVar k)) S₅)
    (hcallee_other_none : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar →
      x ∉ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst →
      Ω₃ (.scoped ⟨0, x⟩) = none) :
    ∃ (Ω₄ Ω₅ : LeanDev.LLBC.State),
      LeanDev.LLBC.DropVars .llbc Ω₃ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals) Ω₄ ∧
      LeanDev.LLBC.PopReturn .llbc Ω₄ (ofSymbolicFunDecl fd).retVar (ofSymbolicFunDecl fd).retTy (ofSymbolicPlace dest) Ω₅ ∧
      StackRel k φ Ω₅ S₅ := by
  have hshift_fd : fd.shiftVars S₀.freshVarShift = fd.renameVars (shiftVar S₀.freshVarShift) :=
    FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
  have hparams_locals : ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) =
      (fd.params ++ fd.locals).map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    rw [hshift_fd]
    simp [FunDecl.renameVars, List.map_append]
  rw [hparams_locals] at hdrop
  obtain ⟨Ω₄, hdrop_l, hrel₄⟩ := DropVars.to_llbc_stack hrel₃
    (pushFrameMap_callee_none S₀.freshVarShift (restrictCallerMap Ω₀ φ)) hdrop
  have hparams_locals_llbc : (fd.params ++ fd.locals).map ofSymbolicVarTy =
      ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals) := by
    simp [ofSymbolicFunDecl, List.map_append]
  rw [hparams_locals_llbc] at hdrop_l
  have hpop' : PopReturn .llbc S₄ (shiftVar S₀.freshVarShift fd.retVar) fd.retTy
      (dest.renameVars (shiftVar k)) S₅ := by
    rw [hshift_fd] at hpop
    exact hpop
  have hcaller_callee_res : ∀ sv, sv.frame < 0 → restrictCallerMap Ω₀ φ sv = none := by
    intro sv hlt
    dsimp [restrictCallerMap]
    have := hcaller_callee sv hlt
    rw [this]; split <;> rfl
  have hrel_res := hrel.restrict
  have hcaller_other_none_4 : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar → Ω₄ (.scoped ⟨0, x⟩) = none := by
    intro x hx_ret
    by_cases hmem : x ∈ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst
    · exact llbc_dropVars_scoped_mem_none hdrop_l hmem
    · exact llbc_dropVars_scoped_none hdrop_l (hcallee_other_none x hx_ret hmem)
  obtain ⟨Ω₅, hpop_l, hrel₅_res⟩ := PopReturn.to_llbc_stack
    hrel_res.active_map hrel_res.caller_fresh hcaller_callee_res hrel_res.injective
    hrel₄ hpop' hcaller_other_none_4
  have hrel₅ := StackRel.unrestrict hrel hcaller_callee hrel₅_res
  exact ⟨Ω₄, Ω₅, hdrop_l, hpop_l, hrel₅⟩

theorem StepEvalStmt.to_llbc_stack {prog : Prog} {n : Nat} {S : State} {s : Stmt} {res_s : StepResult}
    (heval : StepEvalStmt .llbc prog n S s res_s)
    {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {s₀ : Stmt}
    (hrel : StackRel k φ Ω S)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hs : s = s₀.renameVars (shiftVar k)) :
    ∃ res, SimResult k φ res_s res ∧
      LeanDev.LLBC.StepEvalStmt .llbc (ofSymbolicProg prog) n Ω (ofSymbolicStmt s₀) res := by
  induction heval generalizing k φ Ω s₀ with
  | zero _ _ => exact ⟨.div, .div, .zero Ω (ofSymbolicStmt s₀)⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁, hrel₁, hreorg_l⟩ := Reorg.to_llbc_stack hrel hreorg
    obtain ⟨res, hsim, heval_l⟩ := ih hrel₁ hcaller_callee hs
    exact ⟨res, hsim, .reorg hreorg_l heval_l⟩
  | postReorg _ hreorg ih =>
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | panic hΩ' =>
      exact ⟨.done .panic _, .panic hΩ', heval_l⟩
    | done hr_np hrel₁ =>
      obtain ⟨Ω₂, hrel₂, hreorg_l⟩ := Reorg.to_llbc_stack hrel₁ hreorg
      exact ⟨.done _ Ω₂, .done hr_np hrel₂, .postReorg heval_l hreorg_l⟩
  | skip step_n _ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    exact ⟨.done .unit Ω, .done (by decide) hrel, .skip step_n Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀ with
    | done _ hrel₁ =>
      obtain ⟨res₁, hsim₁, heval₁_l⟩ := ih₁ hrel₁ hcaller_callee hs.2
      exact ⟨res₁, hsim₁, .seqUnit heval₀_l heval₁_l⟩
  | seqPropagate hr _ ih₀ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀ with
    | panic hΩ' =>
      exact ⟨.done .panic _, .panic hΩ', .seqPropagate (by decide) heval₀_l⟩
    | done hr_np hrel₁ =>
      refine ⟨.done _ _, .done hr_np hrel₁, .seqPropagate (fun h => ?_) heval₀_l⟩
      cases ‹Outcome› <;> simp [ofSymbolicOutcome] at h <;> try contradiction
  | seqDiv _ ih₀ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀
    exact ⟨.div, .div, .seqDiv heval₀_l⟩
  | ifTrue hcond _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v_l, Ω', hv_l, hrel', hval_eq, hop_l⟩ :=
      EvalOp.to_llbc_stack hrel hs.1.symm hcond (hstage_op_of_caller_callee hcaller_callee)
    have hv_true : v_l = .true := by
      cases v_l with
      | lit l => cases l with | bool b => cases b <;> (try simp [toSymbolicVal, toSymbolicLit] at hval_eq) <;> (try rfl) | _ => simp [toSymbolicVal, toSymbolicLit] at hval_eq
      | _ => simp [toSymbolicVal] at hval_eq
    subst hv_true
    obtain ⟨res, hsim, heval_l⟩ := ih hrel' hcaller_callee hs.2.1
    exact ⟨res, hsim, .ifTrue hop_l heval_l⟩
  | ifFalse hcond _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v_l, Ω', hv_l, hrel', hval_eq, hop_l⟩ :=
      EvalOp.to_llbc_stack hrel hs.1.symm hcond (hstage_op_of_caller_callee hcaller_callee)
    have hv_false : v_l = .false := by
      cases v_l with
      | lit l => cases l with | bool b => cases b <;> (try simp [toSymbolicVal, toSymbolicLit] at hval_eq) <;> (try rfl) | _ => simp [toSymbolicVal, toSymbolicLit] at hval_eq
      | _ => simp [toSymbolicVal] at hval_eq
    subst hv_false
    obtain ⟨res, hsim, heval_l⟩ := ih hrel' hcaller_callee hs.2.2
    exact ⟨res, hsim, .ifFalse hop_l heval_l⟩
  | matchSum hread hbranch _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v₀, hv₀, rfl, hread_l⟩ :=
      ReadPlace.to_llbc_stack hrel hs.1.symm hread (hstage_of_caller_callee hcaller_callee)
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
    · obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs.2.1
      rw [toSymbolicVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [toSymbolicVal] at hstrip
      exact ⟨res, hsim, .matchSum hread_l (Or.inl ⟨_, _, hstrip_eq, rfl⟩) heval_l⟩
    · obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs.2.2
      rw [toSymbolicVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [toSymbolicVal] at hstrip
      exact ⟨res, hsim, .matchSum hread_l (Or.inr ⟨_, _, hstrip_eq, rfl⟩) heval_l⟩
  | output hread hcopy =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v₀, hv₀, rfl, hread_l⟩ :=
      ReadPlace.to_llbc_stack hrel hs.symm hread (hstage_of_caller_callee hcaller_callee)
    obtain ⟨_, _, hcopy_l⟩ := hcopy.to_llbc
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_l
    exact ⟨.done .unit Ω, .done (by decide) hrel, .output hread_l hcopy_l⟩
  | @assign _ _ S' S'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases s₀ with
    | assign p₀ rv₀ =>
      simp [Stmt.renameVars] at hs
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hrv_l⟩ :=
        EvalRval.to_llbc_stack hrel hs.2.symm hrv hcaller_callee
      obtain ⟨h_l, hhole, hres_l⟩ :=
        ResolvePlace.to_llbc_stack hrel' hres hs.1.symm (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel' hhole hlook
      have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
        simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
      obtain ⟨Ω'', hupd_l, hrel''⟩ := HoleRel.update hrel' hhole hv_l hupd
      have hfresh_l : Ω'' (.unnamed u) = none := by
        have h_unn := hrel''.unnamed_eq u
        rw [hfresh] at h_unn
        cases h : Ω'' (.unnamed u) with
        | none => rfl
        | some _ => rw [h] at h_unn; contradiction
      have hrel_unn := StackRel.set_unnamed hrel'' u hvp_llbc
      have hp₀_ty : (ofSymbolicPlace p₀).ty.sizeof = p.ty.sizeof := by
        rw [hs.1]
        simp [ofSymbolicPlace_ty, ofSymbolicTy_sizeof, Place.ty_renameVars]
      refine ⟨.done .unit (Ω''.set (.unnamed u) v_p_l), .done (by decide) hrel_unn,
        .assign hrv_l hres_l hlook_l hoverwrite_l hupd_l hfresh_l ?_ ?_⟩
      · rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, hp₀_ty]; exact hsize_p
      · rw [← toSymbolicVal_sizeof_of_isLLBC hv_l, hp₀_ty]; exact hsize_v
    | _ => simp [Stmt.renameVars] at hs
  | ret step_n _ => cases s₀ <;> simp [Stmt.renameVars] at hs; exact ⟨.done .ret Ω, .done (by decide) hrel, .ret step_n Ω⟩
  | panic step_n _ => cases s₀ <;> simp [Stmt.renameVars] at hs; exact ⟨.done .panic Ω, .panic hrel.is_llbc, .panic step_n Ω⟩
  | brk step_n _ i =>
    cases s₀ with
    | brk i₀ =>
      simp [Stmt.renameVars] at hs; subst hs
      exact ⟨.done (.brk i) Ω, .done (by rintro ⟨⟩) hrel, .brk step_n Ω i⟩
    | _ => simp [Stmt.renameVars] at hs
  | cont step_n _ i =>
    cases s₀ with
    | cont i₀ =>
      simp [Stmt.renameVars] at hs; subst hs
      exact ⟨.done (.cont i) Ω, .done (by rintro ⟨⟩) hrel, .cont step_n Ω i⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopBreakInner _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | done _ hrel' => exact ⟨.done .unit _, .done (by decide) hrel', .loopBreakInner heval_l⟩
  | loopBreakOuter _ ih =>
    rename_i s_inner _ _
    cases s₀ with
    | loop s₀_body =>
      simp [Stmt.renameVars] at hs
      obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
      cases hsim with
      | done _ hrel' => exact ⟨.done (.brk _) _, .done (by rintro ⟨⟩) hrel', .loopBreakOuter heval_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopContinueInner _ _ ih₁ ih₂ =>
    cases s₀ with
    | loop s₀_body =>
      simp only [Stmt.renameVars, Stmt.loop.injEq] at hs
      subst hs
      obtain ⟨res₁, hsim₁, heval₁_l⟩ := ih₁ hrel hcaller_callee rfl
      cases hsim₁ with
      | done _ hrel' =>
        obtain ⟨res₂, hsim₂, heval₂_l⟩ := ih₂ (s₀ := s₀_body.loop) hrel' hcaller_callee rfl
        exact ⟨res₂, hsim₂, .loopContinueInner heval₁_l heval₂_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopContinueOuter _ ih =>
    cases s₀ with
    | loop s₀_body =>
      simp [Stmt.renameVars] at hs
      obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
      cases hsim with
      | done _ hrel' => exact ⟨.done (.cont _) _, .done (by rintro ⟨⟩) hrel', .loopContinueOuter heval_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopPanic _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | panic hΩ' => exact ⟨.done .panic _, .panic hΩ', .loopPanic heval_l⟩
    | done hr _ => exfalso; exact hr rfl
  | loopReturn _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | done _ hrel' => exact ⟨.done .ret _, .done (by decide) hrel', .loopReturn heval_l⟩
  | loopDiv _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim
    exact ⟨.div, .div, .loopDiv heval_l⟩
  | @callRet n S₀ S₁ S₂ S₃ S₄ S₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
    have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
      have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
      rw [h]; rfl
    obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
    cases hsim_b with
    | done hr_ret hrel₃ =>
      rename_i Ω₃
      have hcallee_other_none : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar →
          x ∉ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst →
          Ω₃ (.scoped ⟨0, x⟩) = none := by
        intro x hx_ret hx_pl
        rw [List.map_append, List.mem_append, not_or] at hx_pl
        obtain ⟨hx_params, hx_locals⟩ := hx_pl
        have hlt_neg : (-1 : Int) < 0 := by decide
        have hnone_callee : Ω (.scoped ⟨-1, x⟩) = none :=
          hrel.callee_none ⟨-1, x⟩ hlt_neg (hcaller_callee ⟨-1, x⟩ hlt_neg)
        have hargs_none : Ω₁ (.scoped ⟨-1, x⟩) = none :=
          llbc_passArgs_callee_none hargs_l hx_params hnone_callee
        have hpush_none : (Ω₁.pushFrame) (.scoped ⟨0, x⟩) = none := by
          have hshift := LeanDev.LLBC.State.shiftFrame_apply 1 Ω₁ (.scoped ⟨0, x⟩)
          rw [hshift]
          have hsv : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩).shiftFrame (-1) = LeanDev.LLBC.Ident.scoped ⟨-1, x⟩ := by
            simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
          rw [hsv]
          exact hargs_none
        have hnot_mem_init : x ∉ (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) ::
            (ofSymbolicFunDecl fd).locals).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hx_ret, hx_locals⟩
        have hinit_none : Ω₂ (.scoped ⟨0, x⟩) = none :=
          llbc_initVars_active_none hinit_l hnot_mem_init hpush_none
        exact llbc_stepEvalStmt_done_nonneg_none hbody_l (by decide) (by decide : (0 : Int) ≥ 0) hinit_none
      obtain ⟨Ω₄, Ω₅, hdrop_l, hpop_l, hrel₅⟩ := call_teardown hrel hcaller_callee hrel₃ hdrop hpop hcallee_other_none
      have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
        rw [ofSymbolicProg_findFun?, hfd]; rfl
      have heval_l := LeanDev.LLBC.StepEvalStmt.callRet hfd_l hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨.done .unit Ω₅, .done (by decide) hrel₅, heval_l⟩
  | @callPanic n S₀ S₁ S₂ S₃ dest fnName args fd hfd hargs hinit hbody ih =>
    cases s₀ with
    | call dest₀ fnName₀ args₀ =>
      simp [Stmt.renameVars] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
      have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
        have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
        rw [h]; rfl
      obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
      cases hsim_b with
      | panic hΩ₃ =>
        have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
          rw [ofSymbolicProg_findFun?, hfd]; rfl
        have heval_l := LeanDev.LLBC.StepEvalStmt.callPanic (dest := ofSymbolicPlace dest₀) hfd_l hargs_l hinit_l hbody_l
        exact ⟨.done .panic _, .panic hΩ₃, heval_l⟩
      | done hr _ => exfalso; exact hr rfl
    | _ => simp [Stmt.renameVars] at hs
  | @callDiv n S₀ S₁ S₂ dest fnName args fd hfd hargs hinit hbody ih =>
    cases s₀ with
    | call dest₀ fnName₀ args₀ =>
      simp [Stmt.renameVars] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
      have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
        have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
        rw [h]; rfl
      obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
      cases hsim_b
      have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
        rw [ofSymbolicProg_findFun?, hfd]; rfl
      have heval_l := LeanDev.LLBC.StepEvalStmt.callDiv (dest := ofSymbolicPlace dest₀) hfd_l hargs_l hinit_l hbody_l
      exact ⟨.div, .div, heval_l⟩
    | _ => simp [Stmt.renameVars] at hs

theorem StepEvalStmt.to_llbc {prog : Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : Stmt} {res_s : StepResult}
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (heval : StepEvalStmt .llbc prog n (toSymbolicState Ω) s res_s) :
    ∃ res, (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      (∀ r Ω', r ≠ .panic → res = .done r Ω' → Ω'.isSingleFrame) ∧
      (res_s = .div ↔ res = .div) ∧
      (∀ S', res_s = .done .panic S' → ∃ Ω', res = .done .panic Ω') ∧
      (∀ r_s S', r_s ≠ .panic → res_s = .done r_s S' → res_s = toSymbolicStepResult res) ∧
      LeanDev.LLBC.StepEvalStmt .llbc (ofSymbolicProg prog) n Ω (ofSymbolicStmt s) res := by
  have hrel := StackRel.top Ω hΩ hsingle
  have hs : s = s.renameVars (shiftVar 0) := by
    have h : shiftVar 0 = fun x => x := by funext x; exact shiftVar_zero x
    rw [h, Stmt.renameVars_id]
  obtain ⟨res, hsim, heval_l⟩ := StepEvalStmt.to_llbc_stack heval hrel
    (fun sv hlt => φ_top_of_frame_ne_zero sv (by omega)) hs
  obtain ⟨hllbc, hsingle_out, hdiv_iff, hpanic_ex, hdone_eq⟩ := SimResult.to_llbc hsim
  exact ⟨res, hllbc, hsingle_out, hdiv_iff, hpanic_ex, hdone_eq, heval_l⟩

end LeanDev.LLBCSharp
