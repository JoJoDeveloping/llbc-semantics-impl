/-
  Simulation and Stability Theorems Relating `LLBC#`, `LLBC+`, `LLBCSharp` (`.llbc`),
  and `LeanDev.LLBC` (`.llbc`).

  Contents:
  1. Concrete state invariant (`State.isConcrete`) preservation across lookups, updates, and places.
  2. Mode monotonicity (`SymMode.llbc` → `.llbcPlus` ↔ `.llbcSharp`) for expressions and reorganizations.
  3. Stability of `.llbc` inside `.llbcPlus` (and `.llbcSharp`) on concrete states (`Ω.isConcrete`).
  4. End-to-end composition connecting `LeanDev.LLBC` (`.llbc`) and `LeanDev.LLBCSharp` (`.llbcPlus`).
  5. Refinement (`StateRel`) embedding, symbolic substitution recovery, and `LLBC#` ↔ `LLBC+` ↔ `LLBC`
     simulation theorems.
-/
import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

/-! ## 1. Concrete State Invariant (`State.isConcrete`) Preservation -/

theorem State.isConcrete.empty : State.empty.isConcrete := by
  refine ⟨rfl, ?_⟩
  intro id v h
  simp at h

theorem State.isConcrete.set {Ω : State} (hΩ : Ω.isConcrete) (id : Ident)
    {w : Val} (hw : w.isConcrete = Bool.true) :
    (Ω.set id w).isConcrete := by
  refine ⟨hΩ.1, ?_⟩
  intro id' v h
  simp only [State.set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ.2 id' v h

theorem State.isConcrete.erase {Ω : State} (hΩ : Ω.isConcrete) (id : Ident) :
    (Ω.erase id).isConcrete := by
  refine ⟨hΩ.1, ?_⟩
  intro id' v h
  simp only [State.erase_apply] at h
  split at h
  · contradiction
  · exact hΩ.2 id' v h

theorem State.isConcrete.lookup {Ω : State} (hΩ : Ω.isConcrete)
    {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    h.insideAbs = Bool.false ∧ v.isConcrete = Bool.true := by
  induction h generalizing v with
  | id i =>
    exact ⟨rfl, hΩ.2 i v hlook⟩
  | abs absId idx =>
    simp [State.lookup, State.findAbs?, hΩ.1] at hlook
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨hnotAbs, hp⟩ := ih hpair
      simp [Val.isConcrete] at hp
      exact ⟨hnotAbs, hp.1⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨hnotAbs, hp⟩ := ih hpair
      simp [Val.isConcrete] at hp
      exact ⟨hnotAbs, hp.2⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      obtain ⟨hnotAbs, hl⟩ := ih hleft
      simpa [Val.isConcrete] using ⟨hnotAbs, hl⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      obtain ⟨hnotAbs, hr⟩ := ih hright
      simpa [Val.isConcrete] using ⟨hnotAbs, hr⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      obtain ⟨hnotAbs, hb⟩ := ih hbor
      simpa [Val.isConcrete] using ⟨hnotAbs, hb⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      obtain ⟨hnotAbs, hl⟩ := ih hloan
      simpa [Val.isConcrete] using ⟨hnotAbs, hl⟩

theorem State.isConcrete.update {Ω Ω' : State} (hΩ : Ω.isConcrete)
    {h : Hole} {w : Val} (hw : w.isConcrete = Bool.true)
    (hupd : Ω.update h w = some Ω') :
    Ω'.isConcrete := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact hΩ.set i hw
  | abs absId idx =>
    simp [State.update, State.findAbs?, hΩ.1] at hupd
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := (hΩ.lookup hpair).2
      simp [Val.isConcrete] at hp
      exact ih (by simp [Val.isConcrete, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := (hΩ.lookup hpair).2
      simp [Val.isConcrete] at hp
      exact ih (by simp [Val.isConcrete, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd

theorem ReadPlace.isConcrete {Ω : State} (hΩ : Ω.isConcrete)
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace Ω k p v) :
    v.isConcrete = Bool.true := by
  cases hread with
  | mk _ hlook => exact (hΩ.lookup hlook).2

theorem Val.stripLoans_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) :
    v.stripLoans.isConcrete = Bool.true := by
  induction v with
  | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    exact ih hv
  | _ => exact hv

/-! ## 2. Mode Monotonicity & Equivalence Between `.llbcPlus` and `.llbcSharp` -/

theorem CopyVal.mono_mode {m₁ m₂ : SymMode} {Ω : State} {v v' : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hcopy : CopyVal m₁ Ω v v') :
    CopyVal m₂ Ω v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm₁ hfresh => exact .sym (hm hm₁) hfresh

theorem CopyVal.of_llbc_mode {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    CopyVal m Ω v v' :=
  hcopy.mono_mode (by intro h; simp at h)

theorem CopyVal.llbcPlus_iff_llbcSharp {Ω : State} {v v' : Val} :
    CopyVal .llbcPlus Ω v v' ↔ CopyVal .llbcSharp Ω v v' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalOp.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalOp m₁ Ω op v Ω') :
    EvalOp m₂ Ω op v Ω' := by
  induction heval with
  | move hres hlook hvalid hupd hsize => exact .move hres hlook hvalid hupd hsize
  | copy hread hcopy => exact .copy hread (hcopy.mono_mode hm)
  | const l => exact .const l
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalOp.of_llbc_mode {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp .llbc Ω op v Ω') :
    EvalOp m Ω op v Ω' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalOp.llbcPlus_iff_llbcSharp {Ω Ω' : State} {op : Operand} {v : Val} :
    EvalOp .llbcPlus Ω op v Ω' ↔ EvalOp .llbcSharp Ω op v Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalRval.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalRval m₁ Ω rv v Ω') :
    EvalRval m₂ Ω rv v Ω' := by
  cases heval with
  | op hop => exact .op (hop.mono_mode hm)
  | mutBorrow hres hlook hvalid hfresh hupd hsize => exact .mutBorrow hres hlook hvalid hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq => exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd => exact .reservedBorrow hres hlook hvalid hloan hupd
  | unOpNeg hop => exact .unOpNeg (hop.mono_mode hm)
  | unOpNot hop => exact .unOpNot (hop.mono_mode hm)
  | binOpAdd hop₀ hop₁ => exact .binOpAdd (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpSub hop₀ hop₁ => exact .binOpSub (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpMul hop₀ hop₁ => exact .binOpMul (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpLe hop₀ hop₁ => exact .binOpLe (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpEq hop₀ hop₁ => exact .binOpEq (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | unOpNegSym hm₁ hop hfresh => exact .unOpNegSym (hm hm₁) (hop.mono_mode hm) hfresh
  | unOpNotSym hm₁ hop hfresh => exact .unOpNotSym (hm hm₁) (hop.mono_mode hm) hfresh
  | binOpArithSym hm₁ hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpArithSym (hm hm₁) hbop (hop₀.mono_mode hm) (hop₁.mono_mode hm) hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm₁ hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpCmpSym (hm hm₁) hbop (hop₀.mono_mode hm) (hop₁.mono_mode hm) hv₀ hv₁ hsym hfresh

theorem EvalRval.of_llbc_mode {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval .llbc Ω rv v Ω') :
    EvalRval m Ω rv v Ω' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalRval.llbcPlus_iff_llbcSharp {Ω Ω' : State} {rv : Rval} {v : Val} :
    EvalRval .llbcPlus Ω rv v Ω' ↔ EvalRval .llbcSharp Ω rv v Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩


theorem EvalArgs.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : EvalArgs m₁ Ω ops vs Ω') :
    EvalArgs m₂ Ω ops vs Ω' := by
  induction hargs with
  | nil Ω => exact .nil Ω
  | cons hhead _ ih => exact .cons (hhead.mono_mode hm) ih

theorem EvalArgs.llbcPlus_iff_llbcSharp {Ω Ω' : State} {ops : List Operand} {vs : List Val} :
    EvalArgs .llbcPlus Ω ops vs Ω' ↔ EvalArgs .llbcSharp Ω ops vs Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩


/-! ## 3. Stability of `.llbc` Inside `.llbcPlus` (and `.llbcSharp`) on Concrete States -/

theorem CopyVal.to_llbc_of_isConcrete {m : SymMode} {Ω : State} {v v' : Val}
    (hv : v.isConcrete = Bool.true) (hcopy : CopyVal m Ω v v') :
    v'.isConcrete = Bool.true ∧ CopyVal .llbc Ω v v' := by
  induction hcopy with
  | scalar l => exact ⟨rfl, .scalar l⟩
  | sharedBorrow ℓ τ => exact ⟨rfl, .sharedBorrow ℓ τ⟩
  | sharedLoan _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sharedLoan hc⟩
  | sumLeft _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumLeft hc⟩
  | sumRight _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumRight hc⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv₀', hc₀⟩ := ih₀ hv.1
    obtain ⟨hv₁', hc₁⟩ := ih₁ hv.2
    exact ⟨by simp [Val.isConcrete, hv₀', hv₁'], .pair hc₀ hc₁ hdisj⟩
  | sym _ _ =>
    simp [Val.isConcrete] at hv

theorem CopyVal.llbcPlus_iff_llbc {Ω : State} {v v' : Val}
    (hv : v.isConcrete = Bool.true) :
    CopyVal .llbcPlus Ω v v' ↔ CopyVal .llbc Ω v v' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hv).2, CopyVal.of_llbc_mode⟩

theorem EvalOp.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isConcrete) (heval : EvalOp m Ω op v Ω') :
    v.isConcrete = Bool.true ∧ Ω'.isConcrete ∧ EvalOp .llbc Ω op v Ω' := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hv := (hΩ.lookup hlook).2
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hv, hΩ', .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    have hv₀ := hread.isConcrete hΩ
    obtain ⟨hv', hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv₀
    exact ⟨hv', hΩ, .copy hread hcopy'⟩
  | const l =>
    exact ⟨rfl, hΩ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', hop⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumLeft hop⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', hop⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumRight hop⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, hop₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, hop₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isConcrete, hv₀, hv₁], hΩ₂, .pair hop₀ hop₁ hdisj⟩

theorem EvalOp.llbcPlus_iff_llbc {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isConcrete) :
    EvalOp .llbcPlus Ω op v Ω' ↔ EvalOp .llbc Ω op v Ω' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2.2, EvalOp.of_llbc_mode⟩

theorem EvalRval.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isConcrete) (heval : EvalRval m Ω rv v Ω') :
    v.isConcrete = Bool.true ∧ Ω'.isConcrete ∧ EvalRval .llbc Ω rv v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    have hv₀ := (hΩ.lookup hlook).2
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hv₀, hΩ', .mutBorrow hres hlook hvalid hfresh hupd hsize⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rename_i p h v₀ v' ℓ
    have hv₀ := (hΩ.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := hΩ.update hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ
    have hv₀ := (hΩ.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := hΩ.update hv' hupd
    exact ⟨rfl, hΩ', .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hΩ
    simp [Val.isConcrete] at hv
  | unOpNotSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hΩ
    simp [Val.isConcrete] at hv
  | binOpArithSym _ _ hop₀ hop₁ _ _ hsym _ =>
    obtain ⟨hv₀, hΩ₁, _⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction
  | binOpCmpSym _ _ hop₀ hop₁ _ _ hsym _ =>
    obtain ⟨hv₀, hΩ₁, _⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction

theorem EvalRval.llbcPlus_iff_llbc {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isConcrete) :
    EvalRval .llbcPlus Ω rv v Ω' ↔ EvalRval .llbc Ω rv v Ω' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2.2, EvalRval.of_llbc_mode⟩


/-! ## 4. Refinement (`StateRel`), Symbolic Substitution Recovery, and `LLBC#` ↔ `LLBC+` ↔ `LLBC` Simulation -/

theorem Val.substSym_of_not_containsSym {v : Val} {σ : SymId}
    (hnot : v.containsSym σ = Bool.false) (w : Val) :
    Val.substSym σ w v = v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.containsSym] at hnot
    simp [Val.substSym, ih hnot]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsSym] at hnot
    simp [Val.substSym, ih₀ hnot.1, ih₁ hnot.2]
  | sym σ' τ =>
    simp [Val.containsSym] at hnot
    have hne : (σ' == σ) = Bool.false := beq_false_of_ne (Ne.symm hnot)
    simp [Val.substSym, hne]

theorem Val.containsSym_false_of_isConcrete {v : Val}
    (hv : v.isConcrete = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    simp [Val.containsSym, ih₀ hv.1, ih₁ hv.2]
  | sym _ _ | ignored _ =>
    simp [Val.isConcrete] at hv

theorem State.FreshSym.of_isConcrete {Ω : State}
    (hΩ : Ω.isConcrete) (σ : SymId) :
    Ω.FreshSym σ := by
  rintro (⟨id, v, hlook, hsym⟩ | ⟨A, hA, _⟩)
  · rw [Val.containsSym_false_of_isConcrete (hΩ.2 id v hlook) σ] at hsym
    contradiction
  · rw [hΩ.1] at hA
    contradiction

theorem RegionAbs.substSym_of_not_containsSym {A : RegionAbs} {σ : SymId}
    (hnot : A.containsSym σ = Bool.false) (w : Val) :
    A.substSym σ w = A := by
  cases A with
  | mk absId regions vals =>
    simp only [RegionAbs.containsSym] at hnot
    simp only [RegionAbs.substSym, mk.injEq, true_and]
    induction vals with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
      simp only [List.map_cons, Val.substSym_of_not_containsSym hnot.1 w, ih hnot.2]

theorem List.map_substSym_eq_self {As : List RegionAbs} {σ : SymId} {w : Val}
    (habs : ∀ A ∈ As, A.substSym σ w = A) :
    As.map (RegionAbs.substSym σ w) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hhead : A.substSym σ w = A := habs A (.head As)
    have htail : ∀ A' ∈ As, A'.substSym σ w = A' := fun A' hA' => habs A' (.tail A hA')
    simp only [List.map_cons, hhead, ih htail]

theorem State.substSym_of_freshSym {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (w : Val) :
    Ω.substSym σ w = Ω := by
  apply State.ext
  · intro id
    simp only [State.substSym_apply]
    cases h : Ω id with
    | none => rfl
    | some v =>
      have hnot : v.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
        · exfalso; exact hfresh (Or.inl ⟨id, v, h, htrue⟩)
        · exact hfalse
      simp only [Option.map_some, Val.substSym_of_not_containsSym hnot w]
  · simp only [State.substSym]
    apply List.map_substSym_eq_self
    intro A hA
    have hnot : A.containsSym σ = Bool.false := by
      rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
    exact RegionAbs.substSym_of_not_containsSym hnot w

/-- If `σ` is fresh in `Ω` and we replace the value `v` at environment identifier `id` with `.sym σ τ`
    (as in `StateRel.toSymbolic`), substituting `v` for `σ` recovers `Ω` identically. -/
theorem State.substSym_set_sym_of_freshSym {Ω : State} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : Ω.FreshSym σ) (hlook : Ω id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    ((Ω.set id (.sym σ τ)).substSym σ v) = Ω := by
  apply State.ext
  · intro id'
    simp only [State.substSym_apply, State.set_apply]
    by_cases h : id' == id
    · have hEq : id' = id := eq_of_beq h
      subst hEq
      simp [Val.substSym, hlook, hsize]
    · have hfalse : (id' == id) = Bool.false := Bool.eq_false_iff.mpr h
      rw [hfalse]
      cases hget : Ω id' with
      | none => rfl
      | some v' =>
        have hnot : v'.containsSym σ = Bool.false := by
          rcases Bool.eq_false_or_eq_true (v'.containsSym σ) with htrue | hfalse
          · exfalso; exact hfresh (Or.inl ⟨id', v', hget, htrue⟩)
          · exact hfalse
        simp [Val.substSym_of_not_containsSym hnot v]
  · simp only [State.substSym, State.set_abs]
    apply List.map_substSym_eq_self
    intro A hA
    have hnot : A.containsSym σ = Bool.false := by
      rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
    exact RegionAbs.substSym_of_not_containsSym hnot v


/-! ### Forward Simulation of `CopyVal`, `EvalOp`, and `EvalRval` Across `StateRel.absPerm` -/

theorem State.FreshSym.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {σ : SymId} (hfresh : Ω.FreshSym σ) :
    (Ω.updateAbsVals A.absId vals').FreshSym σ := by
  rintro (⟨id, v, hlook, hsym⟩ | ⟨B', hB', hsym⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hsym⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    by_cases h : B.absId == A.absId
    · simp only [h, ↓reduceIte] at hB'_eq
      subst hB'_eq
      simp only [RegionAbs.containsSym, List.any_eq_true] at hsym
      obtain ⟨v, hv', hvsym⟩ := hsym
      have hv : v ∈ A.vals := hperm.symm.subset hv'
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨v, hv, hvsym⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
      subst hB'_eq
      exact hfresh (Or.inr ⟨B, hB, hsym⟩)

theorem State.FreshLoan.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) :
    (Ω.updateAbsVals A.absId vals').FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hloan⟩ | ⟨B', hB', hloan⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hloan⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    by_cases h : B.absId == A.absId
    · simp only [h, ↓reduceIte] at hB'_eq
      subst hB'_eq
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hloan
      obtain ⟨v, hv', hvloan⟩ := hloan
      have hv : v ∈ A.vals := hperm.symm.subset hv'
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, hvloan⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
      subst hB'_eq
      exact hfresh (Or.inr ⟨B, hB, hloan⟩)

theorem State.FreshAbsId.updateAbsVals {Ω : State} {absId id : AbsId} {vals' : List Val} :
    (Ω.updateAbsVals absId vals').FreshAbsId id ↔ Ω.FreshAbsId id := by
  constructor
  · intro hfresh ⟨B, hB, hEq⟩
    apply hfresh
    refine ⟨if B.absId == absId then { B with vals := vals' } else B, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, rfl⟩
    · cases B.absId == absId <;> exact hEq
  · intro hfresh ⟨B', hB', hEq⟩
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    apply hfresh ⟨B, hB, ?_⟩
    cases h : B.absId == absId <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hEq <;> exact hEq

theorem CopyVal.of_perm_absVals {m : SymMode} {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω.updateAbsVals A.absId vals') v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh => exact .sym hm (hfresh.of_perm_absVals hA hperm)

theorem State.update_updateAbsVals_of_not_insideAbs {Ω Ω₁ : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω₁)
    (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').update h w = some (Ω₁.updateAbsVals absId vals') := by
  induction h generalizing w Ω₁ with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    have hlook_eq := State.lookup_updateAbsVals_of_not_insideAbs hnotAbs absId vals' (Ω := Ω)
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd

/-- Forward simulation of `EvalOp` across `StateRel.absPerm` (`A.vals.Perm vals'`):
    operand evaluation never modifies `Ω.abs`, commutes with `updateAbsVals`,
    and preserves `StateRel.absPerm`. -/
theorem EvalOp.of_perm_absVals {m : SymMode} {Ω Ω₁ : State} {A : RegionAbs} {vals' : List Val}
    {op : Operand} {v : Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalOp m Ω op v Ω₁)
    (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
    Ω₁.abs = Ω.abs ∧
      EvalOp m (Ω.updateAbsVals A.absId vals') op v (Ω₁.updateAbsVals A.absId vals') ∧
      ∀ k_r, StateRelHLLC Ω₁ (Ω₁.updateAbsVals A.absId vals') k_r (synthesizeAbsPermCont A vals' k_r) := by
  induction heval generalizing A vals' with
  | move hres hlook hvalid hupd hsize =>
    rename_i Ω₀ Ω₁' p h v₀
    have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    have habs : Ω₁'.abs = Ω₀.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
    obtain ⟨h', hres', _, _, _, _, hnotAbs_eq, hprop⟩ := hres.of_perm_absVals hA hperm
    have hlook' := (hprop v₀ hlook).1
    rw [hnotAbs_eq hnotAbs] at hres' hlook'
    have hupd' := State.update_updateAbsVals_of_not_insideAbs hnotAbs hupd A.absId vals'
    have hA₁ : Ω₁'.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    have huniq₁ : Ω₁'.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs]; exact huniq
    exact ⟨habs, .move hres' hlook' hvalid hupd' hsize, (fun _ => StateRelHLLC.absPerm hA₁ hperm huniq₁)⟩
  | copy hread hcopy =>
    exact ⟨rfl, .copy (hread.of_perm_absVals hA hperm) (hcopy.of_perm_absVals hA hperm),
      (fun _ => StateRelHLLC.absPerm hA hperm huniq)⟩
  | const l =>
    exact ⟨rfl, .const l, (fun _ => StateRelHLLC.absPerm hA hperm huniq)⟩
  | sumLeft _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumLeft heval', hrel⟩
  | sumRight _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumRight heval', hrel⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    rename_i Ω₀ Ω_mid Ω₂ op₀ op₁ v₀ v₁ _ _
    obtain ⟨habs₀, heval₀', _⟩ := ih₀ hA hperm huniq
    have hA₁ : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, heval₁', hrel₁⟩ := ih₁ hA₁ hperm huniq_mid
    exact ⟨habs₁.trans habs₀, .pair heval₀' heval₁' hdisj, hrel₁⟩

theorem SharedLoanStep.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} {ℓ : Loan} (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω.updateAbsVals A.absId vals') v v' ℓ := by
  rcases hstep with ⟨v'', hv, hv'⟩ | ⟨hnot, hfresh, hv'⟩
  · exact Or.inl ⟨v'', hv, hv'⟩
  · exact Or.inr ⟨hnot, hfresh.of_perm_absVals hA hperm, hv'⟩

/-- Forward simulation of `EvalRval` across `StateRel.absPerm` (`A.vals.Perm vals'`). -/
theorem EvalRval.of_perm_absVals {m : SymMode} {Ω Ω₁ : State} {A : RegionAbs} {vals' : List Val}
    {rv : Rval} {v : Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalRval m Ω rv v Ω₁)
    (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ (A₁ : RegionAbs) (vals₁' : List Val),
      Ω₁.findAbs? A.absId = some A₁ ∧
      A₁.vals.Perm vals₁' ∧
      EvalRval m (Ω.updateAbsVals A.absId vals') rv v (Ω₁.updateAbsVals A.absId vals₁') ∧
      ∀ k_r, StateRelHLLC Ω₁ (Ω₁.updateAbsVals A.absId vals₁') k_r (synthesizeAbsPermCont A₁ vals₁' k_r) := by
  cases heval with
  | op hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .op hop', hrel⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' (.loanMut _ _) Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .mutBorrow hres' hlook' hvalid (hfresh.of_perm_absVals hA hperm) hupd₁ hsize, ?_⟩
    rw [← hId]
    intro k_r; exact StateRelHLLC.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | sharedBorrow hres hlook hvalid hloan hupd huniq_h =>
    obtain ⟨h', hres', habsId, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq_h' : h'.UniqueAbsIn (Ω.updateAbsVals A.absId vals') :=
      (Hole.uniqueAbsIn_updateAbsVals h' Ω A.absId vals').mpr (huniq_h.of_absId?_eq habsId)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .sharedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁ huniq_h', ?_⟩
    rw [← hId]
    intro k_r; exact StateRelHLLC.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | reservedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .reservedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁, ?_⟩
    rw [← hId]
    intro k_r; exact StateRelHLLC.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | unOpNeg hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNeg hop', hrel⟩
  | unOpNot hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNot hop', hrel⟩
  | binOpAdd hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpAdd hop₀' hop₁', hrel₁⟩
  | binOpSub hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpSub hop₀' hop₁', hrel₁⟩
  | binOpMul hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpMul hop₀' hop₁', hrel₁⟩
  | binOpLe hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpLe hop₀' hop₁', hrel₁⟩
  | binOpEq hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpEq hop₀' hop₁', hrel₁⟩
  | unOpNegSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNegSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | unOpNotSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNotSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpArithSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpCmpSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩


/-! ## 5. Bundled `EnvState` and `HLLC` Simulation Theorems -/

/-! ### 5.1 Concrete State Invariant (`EnvState.isConcrete`) Preservation -/

theorem EnvState.isConcrete.empty : EnvState.empty.isConcrete :=
  State.isConcrete.empty

theorem EnvState.isConcrete.set {S : EnvState} (hS : S.isConcrete) (id : Ident)
    {w : Val} (hw : w.isConcrete = Bool.true) :
    (S.set id w).isConcrete :=
  State.isConcrete.set hS id hw

theorem EnvState.isConcrete.erase {S : EnvState} (hS : S.isConcrete) (id : Ident) :
    (S.erase id).isConcrete :=
  State.isConcrete.erase hS id

theorem EnvState.isConcrete.lookup {S : EnvState} (hS : S.isConcrete)
    {h : Hole} {v : Val} (hlook : S.lookup h = some v) :
    h.insideAbs = Bool.false ∧ v.isConcrete = Bool.true :=
  State.isConcrete.lookup hS hlook

theorem EnvState.isConcrete.update {S S' : EnvState} (hS : S.isConcrete)
    {h : Hole} {w : Val} (hw : w.isConcrete = Bool.true)
    (hupd : S.update h w = some S') :
    S'.isConcrete :=
  State.isConcrete.update hS hw (EnvState.update_Ω_eq hupd)

theorem ReadPlace.isConcrete_env {S : EnvState} (hS : S.isConcrete)
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace S.Ω k p v) :
    v.isConcrete = Bool.true :=
  ReadPlace.isConcrete hS hread

/-! ### 5.2 Mode Monotonicity & Equivalence Between `.llbcPlus` and `.llbcSharp` on `EnvState` and `ReorgHLLCM` -/

theorem CopyValEnv.mono_mode {m₁ m₂ : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hcopy : CopyValEnv m₁ S v v' ρ') :
    CopyValEnv m₂ S v v' ρ' := by
  induction hcopy with
  | scalar S l => exact .scalar S l
  | sharedBorrow S ℓ τ => exact .sharedBorrow S ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm₁ hfresh hlook => exact .sym (hm hm₁) hfresh hlook

theorem CopyValEnv.of_llbc_mode {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv .llbc S v v' ρ') :
    CopyValEnv m S v v' ρ' :=
  hcopy.mono_mode (by intro h; simp at h)

theorem CopyValEnv.llbcPlus_iff_llbcSharp {S : EnvState} {v v' : Val} {ρ' : HLLCEnv} :
    CopyValEnv .llbcPlus S v v' ρ' ↔ CopyValEnv .llbcSharp S v v' ρ' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalOpEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalOpEnv m₁ S op v S') :
    EvalOpEnv m₂ S op v S' := by
  induction heval with
  | move hres hlook hvalid hupd hsize => exact .move hres hlook hvalid hupd hsize
  | copy hread hcopy => exact .copy hread (hcopy.mono_mode hm)
  | const l => exact .const l
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalOpEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv .llbc S op v S') :
    EvalOpEnv m S op v S' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalOpEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {op : Operand} {v : Val} :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbcSharp S op v S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalRvalEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalRvalEnv m₁ S rv v S') :
    EvalRvalEnv m₂ S rv v S' := by
  cases heval with
  | op hop => exact .op (hop.mono_mode hm)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    exact .mutBorrow hres hlook hvalid hfresh hupd hsize hty
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact .reservedBorrow hres hlook hvalid hloan hupd
  | unOpNeg hop => exact .unOpNeg (hop.mono_mode hm)
  | unOpNot hop => exact .unOpNot (hop.mono_mode hm)
  | binOpAdd h₀ h₁ => exact .binOpAdd (h₀.mono_mode hm) (h₁.mono_mode hm)
  | binOpSub h₀ h₁ => exact .binOpSub (h₀.mono_mode hm) (h₁.mono_mode hm)
  | binOpMul h₀ h₁ => exact .binOpMul (h₀.mono_mode hm) (h₁.mono_mode hm)
  | binOpLe h₀ h₁ => exact .binOpLe (h₀.mono_mode hm) (h₁.mono_mode hm)
  | binOpEq h₀ h₁ => exact .binOpEq (h₀.mono_mode hm) (h₁.mono_mode hm)
  | unOpNegSym hm₁ hop hfresh => exact .unOpNegSym (hm hm₁) (hop.mono_mode hm) hfresh
  | unOpNotSym hm₁ hop hfresh => exact .unOpNotSym (hm hm₁) (hop.mono_mode hm) hfresh
  | binOpArithSym hm₁ hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    exact .binOpArithSym (hm hm₁) hbop (h₀.mono_mode hm) (h₁.mono_mode hm) hv₀ hv₁ hsym hfresh hev₀ hev₁
  | binOpCmpSym hm₁ hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    exact .binOpCmpSym (hm hm₁) hbop (h₀.mono_mode hm) (h₁.mono_mode hm) hv₀ hv₁ hsym hfresh hev₀ hev₁

theorem EvalRvalEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv .llbc S rv v S') :
    EvalRvalEnv m S rv v S' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalRvalEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {rv : Rval} {v : Val} :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbcSharp S rv v S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem ReorgEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hreorg : ReorgEnv m₁ S S') :
    ReorgEnv m₂ S S' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty
  | expandPair hm₁ hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (hm hm₁) hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm₁ hA hrel happly huniq =>
    exact .endAbstraction (hm hm₁) hA hrel happly huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none

theorem ReorgEnv.of_llbc_mode {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv .llbc S S') :
    ReorgEnv m S S' :=
  hreorg.mono_mode (by intro h; simp at h)

theorem ReorgEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} :
    ReorgEnv .llbcPlus S S' ↔ ReorgEnv .llbcSharp S S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem ReorgHLLCM.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hreorg : ReorgHLLCM m₁ Ω Ω' k e) :
    ReorgHLLCM m₂ Ω Ω' k e := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  | expandPair hm₁ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (hm hm₁) hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm₁ hA hrel hshr huniq =>
    exact .endAbstraction (hm hm₁) hA hrel hshr huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none

theorem ReorgHLLCM.of_llbc_mode {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM .llbc Ω Ω' k e) :
    ReorgHLLCM m Ω Ω' k e :=
  hreorg.mono_mode (by intro h; simp at h)

theorem ReorgHLLCM.llbcPlus_iff_llbcSharp {Ω Ω' : State} {k e : HLLC.Expr} :
    ReorgHLLCM .llbcPlus Ω Ω' k e ↔ ReorgHLLCM .llbcSharp Ω Ω' k e :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalArgsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : EvalArgsEnv m₁ S ops vs S') :
    EvalArgsEnv m₂ S ops vs S' := by
  induction hargs with
  | nil S => exact .nil S
  | cons hhead _ ih => exact .cons (hhead.mono_mode hm) ih

theorem EvalArgsEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {ops : List Operand} {vs : List Val} :
    EvalArgsEnv .llbcPlus S ops vs S' ↔ EvalArgsEnv .llbcSharp S ops vs S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem PassArgsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : PassArgsEnv m₁ S xs ops S') :
    PassArgsEnv m₂ S xs ops S' := by
  induction hargs with
  | nil S => exact .nil S
  | cons hop heval hfresh _ hsize hdisj ih =>
    exact .cons (hop.mono_mode hm) heval hfresh ih hsize hdisj

theorem DropVarsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m₁ S xs S') :
    DropVarsEnv m₂ S xs S' := by
  induction hdrop with
  | nil S => exact .nil S
  | cons hres hlook hoverwrite hupd hfresh heval _ hsize_p ih =>
    exact .cons hres hlook hoverwrite hupd hfresh heval ih hsize_p

theorem PopReturnEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hpop : PopReturnEnv m₁ S retVar retTy dest S') :
    PopReturnEnv m₂ S retVar retTy dest S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    exact .mk (hmove.mono_mode hm) hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor

theorem StepEvalStmtEnv.mono_mode {m₁ m₂ : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : StepEvalStmtEnv m₁ prog n S s res) :
    StepEvalStmtEnv m₂ prog n S s res := by
  induction heval with
  | zero S s => exact .zero S s
  | reorg hreorg _ ih => exact .reorg (hreorg.mono_mode hm) ih
  | postReorg _ hreorg ih => exact .postReorg ih (hreorg.mono_mode hm)
  | skip n S => exact .skip n S
  | seqUnit _ _ ih₀ ih₁ => exact .seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr ih₀
  | seqDiv _ ih₀ => exact .seqDiv ih₀
  | ifTrue hcond _ ih => exact .ifTrue (hcond.mono_mode hm) ih
  | ifFalse hcond _ ih => exact .ifFalse (hcond.mono_mode hm) ih
  | matchSum hread hbranch _ ih => exact .matchSum hread hbranch ih
  | output hread hcopy => exact .output hread (hcopy.mono_mode hm)
  | assign hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    exact .assign (hrv.mono_mode hm) hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor
  | ret n S => exact .ret n S
  | panic n S => exact .panic n S
  | brk n S i => exact .brk n S i
  | cont n S i => exact .cont n S i
  | loopBreakInner _ ih => exact .loopBreakInner ih
  | loopBreakOuter _ ih => exact .loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ => exact .loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih => exact .loopContinueOuter ih
  | loopPanic _ ih => exact .loopPanic ih
  | loopReturn _ ih => exact .loopReturn ih
  | loopDiv _ ih => exact .loopDiv ih
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    exact .callRet hfd (hargs.mono_mode hm) hinit ih hdrop.mono_mode (hpop.mono_mode hm)
  | callPanic hfd hargs hinit _ ih =>
    exact .callPanic hfd (hargs.mono_mode hm) hinit ih
  | callDiv hfd hargs hinit _ ih =>
    exact .callDiv hfd (hargs.mono_mode hm) hinit ih

theorem StepEvalStmtEnv.of_llbc_mode {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv .llbc prog n S s res) :
    StepEvalStmtEnv m prog n S s res :=
  heval.mono_mode (by intro h; simp at h)

/-! ### 5.3 Stability of `.llbc` Inside `.llbcPlus` on Concrete `EnvState`s -/

theorem CopyValEnv.to_llbc_of_isConcrete {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hv : v.isConcrete = Bool.true) (hcopy : CopyValEnv m S v v' ρ') :
    v'.isConcrete = Bool.true ∧ CopyValEnv .llbc S v v' ρ' := by
  induction hcopy with
  | scalar S l => exact ⟨rfl, .scalar S l⟩
  | sharedBorrow S ℓ τ => exact ⟨rfl, .sharedBorrow S ℓ τ⟩
  | sharedLoan _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sharedLoan hc⟩
  | sumLeft _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumLeft hc⟩
  | sumRight _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumRight hc⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv₀', hc₀⟩ := ih₀ hv.1
    obtain ⟨hv₁', hc₁⟩ := ih₁ hv.2
    exact ⟨by simp [Val.isConcrete, hv₀', hv₁'], .pair hc₀ hc₁ hdisj⟩
  | sym _ _ _ =>
    simp [Val.isConcrete] at hv

theorem CopyValEnv.llbcPlus_iff_llbc {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hv : v.isConcrete = Bool.true) :
    CopyValEnv .llbcPlus S v v' ρ' ↔ CopyValEnv .llbc S v v' ρ' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hv).2, CopyValEnv.of_llbc_mode⟩

theorem EvalOpEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) (heval : EvalOpEnv m S op v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalOpEnv .llbc S op v S' := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hv := (hS.lookup hlook).2
    have hΩ' := State.isConcrete.update hS rfl hupd
    exact ⟨hv, hΩ', .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    have hv₀ := hread.isConcrete hS
    obtain ⟨hv', hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv₀
    exact ⟨hv', hS, .copy hread hcopy'⟩
  | const l =>
    exact ⟨rfl, hS, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hS', hop⟩ := ih hS
    exact ⟨hv, hS', .sumLeft hop⟩
  | sumRight _ ih =>
    obtain ⟨hv, hS', hop⟩ := ih hS
    exact ⟨hv, hS', .sumRight hop⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hv₀, hS₁, hop₀⟩ := ih₀ hS
    obtain ⟨hv₁, hS₂, hop₁⟩ := ih₁ hS₁
    exact ⟨by simp [Val.isConcrete, hv₀, hv₁], hS₂, .pair hop₀ hop₁ hdisj⟩

theorem EvalOpEnv.llbcPlus_iff_llbc {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbc S op v S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2.2, EvalOpEnv.of_llbc_mode⟩

theorem EvalRvalEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) (heval : EvalRvalEnv m S rv v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalRvalEnv .llbc S rv v S' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hS', hop'⟩ := hop.to_llbc_of_isConcrete hS
    exact ⟨hv, hS', .op hop'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    have hv₀ := (hS.lookup hlook).2
    have hΩ' := State.isConcrete.update hS rfl hupd
    exact ⟨hv₀, hΩ', .mutBorrow hres hlook hvalid hfresh hupd hsize hty⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rename_i Ω' p h v₀ v' ℓ
    have hv₀ := (hS.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    have hΩ' := State.isConcrete.update hS hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    rename_i Ω' p h v₀ v' ℓ
    have hv₀ := (hS.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    have hΩ' := State.isConcrete.update hS hv' hupd
    exact ⟨rfl, hΩ', .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hS', hop'⟩ := hop.to_llbc_of_isConcrete hS
    exact ⟨rfl, hS', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hS', hop'⟩ := hop.to_llbc_of_isConcrete hS
    exact ⟨rfl, hS', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hS₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨_, hS₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hS₁
    exact ⟨rfl, hS₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hS₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨_, hS₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hS₁
    exact ⟨rfl, hS₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hS₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨_, hS₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hS₁
    exact ⟨rfl, hS₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hS₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨_, hS₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hS₁
    exact ⟨rfl, hS₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hS₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨_, hS₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hS₁
    exact ⟨rfl, hS₂, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hS
    simp [Val.isConcrete] at hv
  | unOpNotSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hS
    simp [Val.isConcrete] at hv
  | binOpArithSym _ _ hop₀ hop₁ _ _ hsym _ _ _ =>
    obtain ⟨hv₀, hS₁, _⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hS₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction
  | binOpCmpSym _ _ hop₀ hop₁ _ _ hsym _ _ _ =>
    obtain ⟨hv₀, hS₁, _⟩ := hop₀.to_llbc_of_isConcrete hS
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hS₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction

theorem EvalRvalEnv.llbcPlus_iff_llbc {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbc S rv v S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2.2, EvalRvalEnv.of_llbc_mode⟩

theorem ReorgEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState}
    (hS : S.isConcrete) (hreorg : ReorgEnv m S S') :
    S'.isConcrete ∧ ReorgEnv .llbc S S' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    have hv := (hS.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := State.isConcrete.update hS rfl hupd₁
    have hΩ' := State.isConcrete.update hΩ₁ hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := State.isConcrete.update hS rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    have hv := (hS.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := State.isConcrete.update hS hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    have hv := (hS.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := State.isConcrete.update hS (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := State.isConcrete.update hΩ₃ rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty⟩
  | expandPair _ hlook _ _ _ _ _ _ =>
    have hv := (hS.lookup hlook).2
    simp [Val.isConcrete] at hv
  | endAbstraction _ hA _ _ _ =>
    simp [EnvState.findAbs?, State.findAbs?, hS.1] at hA
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hS₁, hr₁⟩ := ih₁ hS
    obtain ⟨hS₂, hr₂⟩ := ih₂ hS₁
    exact ⟨hS₂, .seq hr₁ hr₂⟩
  | none =>
    exact ⟨hS, .none⟩

theorem ReorgEnv.llbcPlus_iff_llbc {S S' : EnvState}
    (hS : S.isConcrete) :
    ReorgEnv .llbcPlus S S' ↔ ReorgEnv .llbc S S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2, ReorgEnv.of_llbc_mode⟩

theorem ReorgHLLCM.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.isConcrete) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.isConcrete ∧ ReorgHLLCM .llbc Ω Ω' k e := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    have hv := (hΩ.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := hΩ.update rfl hupd₁
    have hΩ' := hΩ₁.update hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := hΩ.update hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    have hv := (hΩ.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := hΩ.update (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := hΩ₃.update rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty⟩
  | expandPair _ hlook _ _ _ _ _ =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
  | endAbstraction _ hA _ _ _ =>
    simp [State.findAbs?, hΩ.1] at hA
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none =>
    exact ⟨hΩ, .none⟩

theorem ReorgHLLCM.llbcPlus_iff_llbc {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.isConcrete) :
    ReorgHLLCM .llbcPlus Ω Ω' k e ↔ ReorgHLLCM .llbc Ω Ω' k e :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2, ReorgHLLCM.of_llbc_mode⟩

theorem ReorgStarEnv.isConcrete {m : SymMode} {S S' : EnvState}
    (hS : S.isConcrete) (h : ReorgStarEnv m S S') : S'.isConcrete := by
  induction h with
  | refl _ => exact hS
  | step hhead _ ih => exact ih (hhead.to_llbc_of_isConcrete hS).1

theorem InitVarsEnv.isConcrete {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hinit : InitVarsEnv S xs S') :
    S'.isConcrete := by
  induction hinit with
  | nil _ => exact hS
  | @cons _ _ x _ _ _ _ ih => exact ih (hS.set (.var x) rfl)

theorem PassArgsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hS : S.isConcrete) (hargs : PassArgsEnv m S xs ops S') :
    S'.isConcrete ∧ PassArgsEnv .llbc S xs ops S' := by
  induction hargs with
  | nil S => exact ⟨hS, .nil S⟩
  | @cons S₀ S₁ S₂ x τ xs op ops v hv? hop heval hfresh _ hsize hdisj ih =>
    obtain ⟨hv, hS₁, hop'⟩ := hop.to_llbc_of_isConcrete hS
    obtain ⟨hS₂, hrest'⟩ := ih (State.isConcrete.set hS₁ (.var x) hv)
    exact ⟨hS₂, .cons hop' heval hfresh hrest' hsize hdisj⟩

theorem DropVarsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hdrop : DropVarsEnv m S xs S') :
    S'.isConcrete ∧ DropVarsEnv .llbc S xs S' := by
  induction hdrop with
  | nil S => exact ⟨hS, .nil S⟩
  | @cons S₀ S₂ Ω₁ x τ xs h v_p u hv_p? hres hlook hoverwrite hupd hfresh heval _ hsize_p ih =>
    have hvp := (hS.lookup hlook).2
    have hΩ₁ := State.isConcrete.update hS rfl hupd
    obtain ⟨hS₂, hrest'⟩ := ih ((hΩ₁.set (.unnamed u) hvp).erase (.var x))
    exact ⟨hS₂, .cons hres hlook hoverwrite hupd hfresh heval hrest' hsize_p⟩

theorem PopReturnEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS : S.isConcrete) (hpop : PopReturnEnv m S retVar retTy dest S') :
    S'.isConcrete ∧ PopReturnEnv .llbc S retVar retTy dest S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    rename_i S₁ Ω₂ h v_ret v_p u ρ'
    obtain ⟨hv_ret, hS₁, hmove'⟩ := hmove.to_llbc_of_isConcrete hS
    have hΩ₁_erase := State.isConcrete.erase hS₁ (.var retVar)
    have hvp := (hΩ₁_erase.lookup hlook).2
    have hΩ₂ := hΩ₁_erase.update hv_ret hupd
    exact ⟨hΩ₂.set (.unnamed u) hvp, .mk hmove' hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor⟩

theorem StepEvalStmtEnv.to_llbc_of_isConcrete {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) (heval : StepEvalStmtEnv m prog n S s res) :
    (∀ r S', res = .done r S' → S'.isConcrete) ∧
      StepEvalStmtEnv .llbc prog n S s res := by
  induction heval with
  | zero S s =>
    exact ⟨(by intro _ _ h; cases h), .zero S s⟩
  | reorg hreorg _ ih =>
    obtain ⟨hS₁, hreorg'⟩ := hreorg.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | postReorg _ hreorg ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    have hS₁ := hdone _ _ rfl
    obtain ⟨hS', hreorg'⟩ := hreorg.to_llbc_of_isConcrete hS₁
    exact ⟨(by intro _ _ h; cases h; exact hS'), .postReorg heval' hreorg'⟩
  | skip n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .skip n S⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hS
    have hS₁ := hdone₀ .unit _ rfl
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hS₁
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hS
    exact ⟨hdone₀, .seqPropagate hr heval₀'⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, heval₀'⟩ := ih₀ hS
    exact ⟨(by intro _ _ h; cases h), .seqDiv heval₀'⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hS', hcond'⟩ := hcond.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS'
    exact ⟨hdone, .ifTrue hcond' heval'⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hS', hcond'⟩ := hcond.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS'
    exact ⟨hdone, .ifFalse hcond' heval'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨hdone, .matchSum hread hbranch heval'⟩
  | output hread hcopy =>
    have hv := hread.isConcrete hS
    obtain ⟨_, hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv
    exact ⟨(by intro _ _ h; cases h; exact hS), .output hread hcopy'⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    rename_i S₀ S' Ω'' p rv h v v_p u ρ'
    obtain ⟨hv, hS', hrv'⟩ := hrv.to_llbc_of_isConcrete hS
    have hvp := (hS'.lookup hlook).2
    have hΩ'' := State.isConcrete.update hS' hv hupd
    exact ⟨(by intro _ _ h; cases h; exact hΩ''.set (.unnamed u) hvp),
      .assign hrv' hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor⟩
  | ret n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .ret n S⟩
  | panic n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .panic n S⟩
  | brk n S i =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .brk n S i⟩
  | cont n S i =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .cont n S i⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl), .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk _) _ rfl), .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hS
    have hS' := hdone₁ (.cont 0) _ rfl
    obtain ⟨hdone₂, heval₂'⟩ := ih₂ hS'
    exact ⟨hdone₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.cont _) _ rfl), .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone .panic _ rfl), .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone .ret _ rfl), .loopReturn heval'⟩
  | loopDiv _ ih =>
    obtain ⟨_, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h), .loopDiv heval'⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨hdone_body, hbody'⟩ := ih hS₂
    have hS₃ := hdone_body .ret _ rfl
    obtain ⟨hS₄, hdrop'⟩ := hdrop.to_llbc_of_isConcrete hS₃
    obtain ⟨hS₅, hpop'⟩ := hpop.to_llbc_of_isConcrete hS₄
    exact ⟨(by intro _ _ h; cases h; exact hS₅), .callRet hfd hargs' hinit hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨hdone_body, hbody'⟩ := ih hS₂
    have hS₃ := hdone_body .panic _ rfl
    exact ⟨(by intro _ _ h; cases h; exact hS₃), .callPanic hfd hargs' hinit hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨_, hbody'⟩ := ih hS₂
    exact ⟨(by intro _ _ h; cases h), .callDiv hfd hargs' hinit hbody'⟩

theorem stepEvalStmtEnv_llbcPlus_iff_llbc {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) :
    StepEvalStmtEnv .llbcPlus prog n S s res ↔ StepEvalStmtEnv .llbc prog n S s res :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2, StepEvalStmtEnv.of_llbc_mode⟩

theorem divergesEnv_llbcPlus_iff_llbc {prog : Prog} {S : EnvState} {s : Stmt}
    (hS : S.isConcrete) :
    DivergesEnv .llbcPlus prog S s ↔ DivergesEnv .llbc prog S s :=
  ⟨fun h n => (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp (h n),
   fun h n => (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mpr (h n)⟩

/-! ### 5.4 Symbolic Substitution Recovery and Forward Simulation on `EnvState` -/

theorem EnvState.FreshSym.of_isConcrete {S : EnvState}
    (hS : S.isConcrete) (σ : SymId) :
    S.FreshSym σ :=
  State.FreshSym.of_isConcrete hS σ

theorem EnvState.substSym_of_freshSym {S : EnvState} {σ : SymId}
    (hfresh : S.FreshSym σ) (w : Val) :
    S.substSym σ w = S := by
  cases S with
  | mk Ω ρ =>
    simp [EnvState.substSym, State.substSym_of_freshSym hfresh w]

theorem EnvState.substSym_set_sym_of_freshSym {S : EnvState} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : S.FreshSym σ) (hlook : S id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    (S.set id (.sym σ τ)).substSym σ v = S := by
  cases S with
  | mk Ω ρ =>
    simp [EnvState.set, EnvState.substSym, State.substSym_set_sym_of_freshSym hfresh hlook hsize]

theorem EnvState.substSym_Ω_of_freshSym {S : EnvState} {σ : SymId}
    (hfresh : S.FreshSym σ) (w : Val) :
    (S.substSym σ w).Ω = S.Ω :=
  State.substSym_of_freshSym hfresh w

theorem EnvState.substSym_set_sym_Ω_of_freshSym {S : EnvState} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : S.FreshSym σ) (hlook : S id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    ((S.set id (.sym σ τ)).substSym σ v).Ω = S.Ω :=
  State.substSym_set_sym_of_freshSym hfresh hlook hsize


/-! ### 5.4b Branch Safety of `BorrowChecksHLLC` -/

/-- Branch safety for `BorrowChecksHLLC`: every branch `(r, Ω')` produced by a borrow-checked
    function `fd` either panics (`r = .panic`) or returns (`r = .ret`) in a state refining a target
    symbolic state `Ω₁` satisfying `FunBorrowSpec fd Ω₀ Ω' Ω₁` via `StateRelHLLC`. -/
theorem BorrowChecksHLLC.branch_safety {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    ∃ absIds A_ext paramVals Ω₀ S K e_body,
      InitSym fd absIds A_ext paramVals Ω₀ ∧
      SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e_body ∧
      S.length = K.length ∧
      ∀ r Ω', (r, Ω') ∈ S →
        r = .panic ∨
        (r = .ret ∧ ∃ Ω₁ k,
          FunBorrowSpec fd Ω₀ Ω' Ω₁ ∧
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) k) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, _, _, _, _, _, _, hres⟩ := hbc
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, ?_⟩
  intro r Ω' hmem
  obtain ⟨⟨i, hi⟩, hEq⟩ := List.mem_iff_get.mp hmem
  have hget : S[i]'hi = (r, Ω') := hEq
  rcases hres i hi with ⟨Ω'', hpanic, _⟩ | ⟨Ω'', Ω₁, hret, hfinal, hrel⟩
  · rw [hget] at hpanic; injection hpanic with hr _; exact Or.inl hr
  · rw [hget] at hret; injection hret with hr hΩ; subst hΩ
    exact Or.inr ⟨hr, Ω₁, K[i]'(by omega), ⟨hinit, hfinal⟩, hrel⟩

/-! ### 5.5 Forward Simulation of `CopyValEnv`, `EvalOpEnv`, and `EvalRvalEnv` Across `StateRel.absPerm` -/

theorem EnvState.FreshSym.of_perm_absVals {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {σ : SymId} (hfresh : S.FreshSym σ) :
    (S.updateAbsVals A.absId vals').FreshSym σ :=
  State.FreshSym.of_perm_absVals hA hperm hfresh

theorem EnvState.FreshLoan.of_perm_absVals {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {ℓ : Loan} (hfresh : S.FreshLoan ℓ) :
    (S.updateAbsVals A.absId vals').FreshLoan ℓ :=
  State.FreshLoan.of_perm_absVals hA hperm hfresh

theorem EnvState.FreshAbsId.updateAbsVals {S : EnvState} {absId id : AbsId} {vals' : List Val} :
    (S.updateAbsVals absId vals').FreshAbsId id ↔ S.FreshAbsId id :=
  State.FreshAbsId.updateAbsVals

theorem CopyValEnv.of_perm_absVals {m : SymMode} {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} {ρ' : HLLCEnv} (hcopy : CopyValEnv m S v v' ρ') :
    CopyValEnv m (S.updateAbsVals A.absId vals') v v' ρ' := by
  induction hcopy with
  | scalar S₀ l => exact .scalar (S₀.updateAbsVals A.absId vals') l
  | sharedBorrow S₀ ℓ τ => exact .sharedBorrow (S₀.updateAbsVals A.absId vals') ℓ τ
  | sharedLoan _ ih => exact .sharedLoan (ih hA)
  | sumLeft _ ih => exact .sumLeft (ih hA)
  | sumRight _ ih => exact .sumRight (ih hA)
  | pair _ _ hdisj ih₀ ih₁ => exact .pair (ih₀ hA) (ih₁ hA) hdisj
  | sym hm hfresh hlook => exact .sym hm (hfresh.of_perm_absVals hA hperm) hlook

theorem EnvState.update_updateAbsVals_of_not_insideAbs {S S₁ : EnvState} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : S.update h w = some S₁)
    (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').update h w = some (S₁.updateAbsVals absId vals') := by
  have hΩ := State.update_updateAbsVals_of_not_insideAbs hnotAbs (EnvState.update_Ω_eq hupd) absId vals'
  have hρ := EnvState.update_ρ_eq hupd
  cases S with
  | mk Ω ρ =>
    cases S₁ with
    | mk Ω₁ ρ₁ =>
      simp only at hρ
      subst hρ
      simp [EnvState.update, EnvState.updateAbsVals, hΩ]

theorem EnvState.update_updateAbsVals_Ω_of_not_insideAbs {S S₁ : EnvState} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : S.update h w = some S₁)
    (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').Ω.update h w = some (S₁.updateAbsVals absId vals').Ω :=
  State.update_updateAbsVals_of_not_insideAbs hnotAbs (EnvState.update_Ω_eq hupd) absId vals'

theorem EvalOpEnv.of_perm_absVals {m : SymMode} {S S₁ : EnvState} {A : RegionAbs} {vals' : List Val}
    {op : Operand} {v : Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalOpEnv m S op v S₁)
    (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
    S₁.Ω.abs = S.Ω.abs ∧
      EvalOpEnv m (S.updateAbsVals A.absId vals') op v (S₁.updateAbsVals A.absId vals') ∧
      StateRelEnv S₁ (S₁.permAbsVals A vals') := by
  induction heval generalizing A vals' with
  | move hres hlook hvalid hupd hsize =>
    rename_i S₀ Ω₁' p h v₀
    have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    have habs : Ω₁'.abs = S₀.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
    obtain ⟨h', hres', _, _, _, _, hnotAbs_eq, hprop⟩ := hres.of_perm_absVals hA hperm
    have hlook' := (hprop v₀ hlook).1
    rw [hnotAbs_eq hnotAbs] at hres' hlook'
    have hupd' := State.update_updateAbsVals_of_not_insideAbs hnotAbs hupd A.absId vals'
    have hA₁ : (S₀.stepTo Ω₁' S₀.ρ).findAbs? A.absId = some A := by
      simp only [EnvState.findAbs?, State.findAbs?, EnvState.stepTo, habs]; exact hA
    have huniq₁ : (S₀.stepTo Ω₁' S₀.ρ).UniqueAbsAt A.absId := by
      simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, EnvState.stepTo, habs]; exact huniq
    exact ⟨habs, .move hres' hlook' hvalid hupd' hsize, StateRelEnv.absPerm hA₁ hperm huniq₁⟩
  | @copy S₀ _ _ _ ρ' hread hcopy =>
    exact ⟨rfl, .copy (hread.of_perm_absVals hA hperm) (hcopy.of_perm_absVals hA hperm),
      StateRelEnv.absPerm (S_l := S₀.stepTo S₀.Ω ρ') hA hperm huniq⟩
  | const l =>
    exact ⟨rfl, .const l, StateRelEnv.absPerm hA hperm huniq⟩
  | sumLeft _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumLeft heval', hrel⟩
  | sumRight _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumRight heval', hrel⟩
  | @pair S₀ S_mid S₂ op₀ op₁ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨habs₀, heval₀', _⟩ := ih₀ hA hperm huniq
    have hA_mid : S_mid.findAbs? A.absId = some A := by
      simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA
    have huniq_mid : S_mid.UniqueAbsAt A.absId := by
      simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, heval₁', hrel₁⟩ := ih₁ hA_mid hperm huniq_mid
    exact ⟨habs₁.trans habs₀, .pair heval₀' heval₁' hdisj, hrel₁⟩

theorem SharedLoanStepEnv.of_perm_absVals {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} {ℓ : Loan} (hstep : SharedLoanStepEnv S v v' ℓ) :
    SharedLoanStepEnv (S.updateAbsVals A.absId vals') v v' ℓ := by
  rcases hstep with ⟨v'', hv, hv'⟩ | ⟨hnot, hfresh, hv'⟩
  · exact Or.inl ⟨v'', hv, hv'⟩
  · exact Or.inr ⟨hnot, hfresh.of_perm_absVals hA hperm, hv'⟩

private theorem EvalVal.of_isIntOrSymInt_Ω_irrel {Ω₁ Ω₂ : State} {ρ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (hv : v.isIntOrSymInt = Bool.true)
    (hev : EvalVal Ω₁ ρ v hv?) : EvalVal Ω₂ ρ v hv? := by
  cases v with
  | lit l => cases hev; exact .lit l
  | sym σ τ => cases hev; exact .sym σ τ
  | _ => simp [Val.isIntOrSymInt] at hv

private theorem findAbs?_of_abs_eq {S S' : EnvState} {A : RegionAbs}
    (habs : S'.Ω.abs = S.Ω.abs) (hA : S.findAbs? A.absId = some A) :
    S'.findAbs? A.absId = some A := by
  simp only [EnvState.findAbs?, State.findAbs?, habs]; exact hA

private theorem uniqueAbsAt_of_abs_eq {S S' : EnvState} {absId : AbsId}
    (habs : S'.Ω.abs = S.Ω.abs) (huniq : S.UniqueAbsAt absId) :
    S'.UniqueAbsAt absId := by
  simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs]; exact huniq

theorem EvalRvalEnv.of_perm_absVals {m : SymMode} {S S₁ : EnvState} {A : RegionAbs} {vals' : List Val}
    {rv : Rval} {v : Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalRvalEnv m S rv v S₁)
    (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ (A₁ : RegionAbs) (vals₁' : List Val),
      S₁.findAbs? A.absId = some A₁ ∧
      A₁.vals.Perm vals₁' ∧
      EvalRvalEnv m (S.updateAbsVals A.absId vals') rv v (S₁.updateAbsVals A.absId vals₁') ∧
      StateRelEnv S₁ (S₁.permAbsVals A₁ vals₁') := by
  cases heval with
  | op hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : S₁.findAbs? A.absId = some A := by simp only [EnvState.findAbs?, State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .op hop', hrel⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' (.loanMut _ _) _ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : (S.stepTo _ S.ρ).UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    exact ⟨A₁, vals₁', hA₁, hperm₁,
      .mutBorrow hres' hlook' hvalid (hfresh.of_perm_absVals hA hperm) hupd₁ hsize hty,
      StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq_h =>
    obtain ⟨h', hres', habsId, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ _ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq_h' : h'.UniqueAbsIn (S.updateAbsVals A.absId vals').Ω :=
      (Hole.uniqueAbsIn_updateAbsVals h' S.Ω A.absId vals').mpr (huniq_h.of_absId?_eq habsId)
    have huniq₁ : (S.stepTo _ S.ρ).UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    exact ⟨A₁, vals₁', hA₁, hperm₁,
      .sharedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁ huniq_h',
      StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ _ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : (S.stepTo _ S.ρ).UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    exact ⟨A₁, vals₁', hA₁, hperm₁,
      .reservedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁,
      StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁⟩
  | unOpNeg hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs]; exact hA, hperm, .unOpNeg hop', hrel⟩
  | unOpNot hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs]; exact hA, hperm, .unOpNot hop', hrel⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals
      (by simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA) hperm
      (by simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq)
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs₁, habs₀]; exact hA,
      hperm, .binOpAdd hop₀' hop₁', hrel₁⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals
      (by simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA) hperm
      (by simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq)
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs₁, habs₀]; exact hA,
      hperm, .binOpSub hop₀' hop₁', hrel₁⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals
      (by simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA) hperm
      (by simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq)
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs₁, habs₀]; exact hA,
      hperm, .binOpMul hop₀' hop₁', hrel₁⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals
      (by simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA) hperm
      (by simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq)
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs₁, habs₀]; exact hA,
      hperm, .binOpLe hop₀' hop₁', hrel₁⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals
      (by simp only [EnvState.findAbs?, State.findAbs?, habs₀]; exact hA) hperm
      (by simp only [EnvState.UniqueAbsAt, State.UniqueAbsAt, habs₀]; exact huniq)
    exact ⟨A, vals', by simp only [EnvState.findAbs?, State.findAbs?, habs₁, habs₀]; exact hA,
      hperm, .binOpEq hop₀' hop₁', hrel₁⟩
  | unOpNegSym hm hop hfresh =>
    obtain ⟨habs, hop', _⟩ := hop.of_perm_absVals hA hperm huniq
    have hA' := findAbs?_of_abs_eq habs hA
    have huniq' := uniqueAbsAt_of_abs_eq habs huniq
    exact ⟨A, vals', hA', hperm,
      .unOpNegSym hm hop' (hfresh.of_perm_absVals hA' hperm),
      StateRelEnv.absPerm (S_l := EnvState.stepTo _ _ _) hA' hperm huniq'⟩
  | unOpNotSym hm hop hfresh =>
    obtain ⟨habs, hop', _⟩ := hop.of_perm_absVals hA hperm huniq
    have hA' := findAbs?_of_abs_eq habs hA
    have huniq' := uniqueAbsAt_of_abs_eq habs huniq
    exact ⟨A, vals', hA', hperm,
      .unOpNotSym hm hop' (hfresh.of_perm_absVals hA' hperm),
      StateRelEnv.absPerm (S_l := EnvState.stepTo _ _ _) hA' hperm huniq'⟩
  | @binOpArithSym _ _ _ _ _ _ _ _ hv₀? hv₁? hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid := findAbs?_of_abs_eq habs₀ hA
    have huniq_mid := uniqueAbsAt_of_abs_eq habs₀ huniq
    obtain ⟨habs₁, hop₁', _⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₂ := findAbs?_of_abs_eq habs₁ hA_mid
    have huniq₂ := uniqueAbsAt_of_abs_eq habs₁ huniq_mid
    refine ⟨A, vals', hA₂, hperm, ?_,
      StateRelEnv.absPerm (S_l := EnvState.stepTo _ _ _) hA₂ hperm huniq₂⟩
    have hfr' := hfresh.of_perm_absVals hA₂ hperm
    rcases hv₀? with _ | w₀ <;> rcases hv₁? with _ | w₁ <;>
      exact .binOpArithSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym hfr'
        (EvalVal.of_isIntOrSymInt_Ω_irrel hv₀ hev₀) (EvalVal.of_isIntOrSymInt_Ω_irrel hv₁ hev₁)
  | @binOpCmpSym _ _ _ _ _ _ _ _ hv₀? hv₁? hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid := findAbs?_of_abs_eq habs₀ hA
    have huniq_mid := uniqueAbsAt_of_abs_eq habs₀ huniq
    obtain ⟨habs₁, hop₁', _⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₂ := findAbs?_of_abs_eq habs₁ hA_mid
    have huniq₂ := uniqueAbsAt_of_abs_eq habs₁ huniq_mid
    refine ⟨A, vals', hA₂, hperm, ?_,
      StateRelEnv.absPerm (S_l := EnvState.stepTo _ _ _) hA₂ hperm huniq₂⟩
    have hfr' := hfresh.of_perm_absVals hA₂ hperm
    rcases hv₀? with _ | w₀ <;> rcases hv₁? with _ | w₁ <;>
      exact .binOpCmpSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym hfr'
        (EvalVal.of_isIntOrSymInt_Ω_irrel hv₀ hev₀) (EvalVal.of_isIntOrSymInt_Ω_irrel hv₁ hev₁)

end LeanDev.LLBCSharp
