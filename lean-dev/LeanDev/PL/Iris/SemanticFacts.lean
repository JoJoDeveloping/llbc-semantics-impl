/-
  Metatheoretic and Semantic Facts for `PL.Iris`:
  1. Determinacy of `HeadStep`, `PrimStep`, `Step`, and `Steps`.
  2. `PureExec` and `Atomic` instances for Iris Program Logic.
  3. Context-item reduction, multi-step inversion (`Steps`), and divergence (`SmallStepDiverges`) facts.
  4. Call-frame (`allocParams`, `allocLocals`, `initCallFrame`) totality and length facts.
-/
import LeanDev.PL.Iris.Language

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## Section 1: Determinacy of `HeadStep`, `PrimStep`, `Step`, and `Steps` -/

namespace HeadStep

/-- Any `HeadStep` on `Ki.fillItem (.val (.eff eff))` for a bubbling context `Ki` must be `bubbleEff`. -/
theorem step_of_bubbleCtx {Ki : EctxItem} {eff : Effect} {e e' : Expr} {σ σ' : RtState}
    {obs : List Unit} {efs : List Expr}
    (hKi : Ki.isBubbleCtx = true)
    (he : e = Ki.fillItem (.val (.eff eff)))
    (hstep : HeadStep e σ obs e' σ' efs) :
    obs = [] ∧ e' = .val (.eff eff) ∧ σ' = σ ∧ efs = [] := by
  cases hstep with
  | bubbleEff _ he₂ =>
    obtain ⟨rfl, rfl⟩ := EctxItem.fillItem_eff_inj (he.symm.trans he₂)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | callS hargs _ _ =>
    cases Ki <;> simp [EctxItem.fillItem] at he
    exact False.elim (EctxItem.valExprs_ne_append_not_normalVal
      (fun _ h => by injection h with h'; injection h') (hargs.symm.trans he.2))
  | forkDetachedS hargs =>
    cases Ki <;> simp [EctxItem.fillItem] at he
    exact False.elim (EctxItem.valExprs_ne_append_not_normalVal
      (fun _ h => by injection h with h'; injection h') (hargs.symm.trans he.2))
  | forkChanS hargs =>
    cases Ki <;> simp [EctxItem.fillItem] at he
    exact False.elim (EctxItem.valExprs_ne_append_not_normalVal
      (fun _ h => by injection h with h'; injection h') (hargs.symm.trans he.2.2))
  | _ =>
    cases Ki <;> simp [EctxItem.fillItem, EctxItem.isBubbleCtx] at hKi he

/-- `HeadStep` is deterministic. -/
theorem deterministic {e e₁ e₂ : Expr} {σ σ₁ σ₂ : RtState}
    {obs₁ obs₂ : List Unit} {efs₁ efs₂ : List Expr}
    (h₁ : HeadStep e σ obs₁ e₁ σ₁ efs₁)
    (h₂ : HeadStep e σ obs₂ e₂ σ₂ efs₂) :
    obs₁ = obs₂ ∧ e₁ = e₂ ∧ σ₁ = σ₂ ∧ efs₁ = efs₂ := by
  have symm_conj : ∀ {a₁ a₂ : List Unit} {b₁ b₂ : Expr} {c₁ c₂ : RtState} {d₁ d₂ : List Expr},
      (a₂ = a₁ ∧ b₂ = b₁ ∧ c₂ = c₁ ∧ d₂ = d₁) →
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) :=
    fun ⟨ha, hb, hc, hd⟩ => ⟨ha.symm, hb.symm, hc.symm, hd.symm⟩
  cases h₁ with
  | bubbleEff hKi₁ he₁ =>
    exact symm_conj (step_of_bubbleCtx hKi₁ he₁ h₂)
  | projS =>
    cases h₂ with
    | projS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .projS
  | beginLoadS hread₁ =>
    cases h₂ with
    | beginLoadS hread₂ =>
      cases Option.some.inj (hread₁.symm.trans hread₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.beginLoadS hread₁)
  | endLoadS hread₁ =>
    cases h₂ with
    | endLoadS hread₂ =>
      cases Option.some.inj (hread₁.symm.trans hread₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.endLoadS hread₁)
  | splatS =>
    cases h₂ with
    | splatS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .splatS
  | unopS =>
    cases h₂ with
    | unopS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .unopS
  | binopS =>
    cases h₂ with
    | binopS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .binopS
  | ptrAddS hnonneg₁ =>
    cases h₂ with
    | ptrAddS _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.ptrAddS hnonneg₁)
  | beginStoreS hne₁ hwrite₁ =>
    cases h₂ with
    | beginStoreS _ hwrite₂ =>
      cases Option.some.inj (hwrite₁.symm.trans hwrite₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.beginStoreS hne₁ hwrite₁)
  | endStoreS hwrite₁ =>
    cases h₂ with
    | endStoreS hwrite₂ =>
      cases Option.some.inj (hwrite₁.symm.trans hwrite₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.endStoreS hwrite₁)
  | allocS halloc₁ =>
    cases h₂ with
    | allocS halloc₂ =>
      cases halloc₁.symm.trans halloc₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.allocS halloc₁)
  | allocDynS hnonneg₁ halloc₁ =>
    cases h₂ with
    | allocDynS _ halloc₂ =>
      cases halloc₁.symm.trans halloc₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.allocDynS hnonneg₁ halloc₁)
  | freeS hdealloc₁ =>
    cases h₂ with
    | freeS hdealloc₂ =>
      cases Option.some.inj (hdealloc₁.symm.trans hdealloc₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.freeS hdealloc₁)
  | outputS hblk₁ hbound₁ =>
    cases h₂ with
    | outputS _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.outputS hblk₁ hbound₁)
  | seqS =>
    cases h₂ with
    | seqS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .seqS
  | iteTrueS htrue₁ =>
    cases h₂ with
    | iteTrueS _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | iteFalseS => exact False.elim (htrue₁ rfl)
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.iteTrueS htrue₁)
  | iteFalseS =>
    cases h₂ with
    | iteTrueS htrue₂ => exact False.elim (htrue₂ rfl)
    | iteFalseS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .iteFalseS
  | loopBrkZeroS =>
    cases h₂ with
    | loopBrkZeroS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopBrkZeroS
  | loopBrkSuccS =>
    cases h₂ with
    | loopBrkSuccS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopBrkSuccS
  | loopContZeroS =>
    cases h₂ with
    | loopContZeroS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopContZeroS
  | loopContSuccS =>
    cases h₂ with
    | loopContSuccS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopContSuccS
  | loopPanicS =>
    cases h₂ with
    | loopPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopPanicS
  | loopAbortS =>
    cases h₂ with
    | loopAbortS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopAbortS
  | loopRetS =>
    cases h₂ with
    | loopRetS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopRetS
  | callS hargs₁ hfd₁ hinit₁ =>
    cases h₂ with
    | callS hargs₂ hfd₂ hinit₂ =>
      cases EctxItem.valExprs_inj (hargs₁.symm.trans hargs₂)
      cases Option.some.inj (hfd₁.symm.trans hfd₂)
      cases Option.some.inj (hinit₁.symm.trans hinit₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ =>
      exact step_of_bubbleCtx hKi₂ he₂ (.callS hargs₁ hfd₁ hinit₁)
  | callWrapRetS hpop₁ =>
    cases h₂ with
    | callWrapRetS hpop₂ =>
      cases Option.some.inj (hpop₁.symm.trans hpop₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.callWrapRetS hpop₁)
  | callWrapPanicS =>
    cases h₂ with
    | callWrapPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .callWrapPanicS
  | callWrapAbortS =>
    cases h₂ with
    | callWrapAbortS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .callWrapAbortS
  | atomicLoadS hblk₁ hoff₁ hidle₁ =>
    cases h₂ with
    | atomicLoadS hblk₂ hoff₂ _ =>
      cases Option.some.inj (hblk₁.symm.trans hblk₂)
      cases Option.some.inj (hoff₁.symm.trans hoff₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.atomicLoadS hblk₁ hoff₁ hidle₁)
  | atomicStoreS hblk₁ hoff₁ hidle₁ =>
    cases h₂ with
    | atomicStoreS hblk₂ hoff₂ _ =>
      cases Option.some.inj (hblk₁.symm.trans hblk₂)
      cases Option.some.inj (hoff₁.symm.trans hoff₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.atomicStoreS hblk₁ hoff₁ hidle₁)
  | casS hblk₁ hoff₁ hidle₁ =>
    cases h₂ with
    | casS hblk₂ hoff₂ _ =>
      cases Option.some.inj (hblk₁.symm.trans hblk₂)
      cases Option.some.inj (hoff₁.symm.trans hoff₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.casS hblk₁ hoff₁ hidle₁)
  | forkDetachedS hargs₁ =>
    cases h₂ with
    | forkDetachedS hargs₂ =>
      cases EctxItem.valExprs_inj (hargs₁.symm.trans hargs₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.forkDetachedS hargs₁)
  | forkChanS hargs₁ =>
    cases h₂ with
    | forkChanS hargs₂ =>
      cases EctxItem.valExprs_inj (hargs₁.symm.trans hargs₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.forkChanS hargs₁)
  | threadRootValS =>
    cases h₂ with
    | threadRootValS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .threadRootValS
  | threadRootPanicS =>
    cases h₂ with
    | threadRootPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .threadRootPanicS
  | threadRootAbortS =>
    cases h₂ with
    | threadRootAbortS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .threadRootAbortS
  | onUnwindValS =>
    cases h₂ with
    | onUnwindValS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .onUnwindValS
  | onUnwindPanicS =>
    cases h₂ with
    | onUnwindPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | onUnwindBubbleS hne₂ => exact False.elim (hne₂ rfl)
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .onUnwindPanicS
  | onUnwindBubbleS hne₁ =>
    cases h₂ with
    | onUnwindPanicS => exact False.elim (hne₁ rfl)
    | onUnwindBubbleS _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.onUnwindBubbleS hne₁)

end HeadStep

namespace Step

end Step

namespace Steps

end Steps

/-! ## Section 2: `PureExec` and `Atomic` Instances for Iris Program Logic -/

/-- Helper to construct `PureExec φ 1 e₁ e₂` from a pure `HeadStep`. -/
theorem pureExec_of_pureBaseStep {φ : Prop} {e₁ e₂ : Expr}
    (hstep : φ → ∀ σ : RtState, HeadStep e₁ σ [] e₂ σ []) :
    Language.PureExec (State := RtState) (Obs := Unit) φ 1 e₁ e₂ where
  pureExec hφ := by
    refine .tail e₁ (.rfl e₁) ?_
    refine EctxLanguage.purePrimStep_of_pureBaseStep ⟨fun σ => ⟨e₂, σ, [], hstep hφ σ⟩, ?_⟩
    intro σ₁ σ₂ obs e₂' efs h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (hstep hφ σ₁).deterministic h'
    exact ⟨rfl, rfl, rfl, rfl⟩

instance pureExec_proj (addr : Addr) (off : Offset) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.proj (.val (.val [.ptr addr])) off) (Expr.val (.val [.ptr (addr.shift off)])) :=
  pureExec_of_pureBaseStep fun _ _ => .projS

instance pureExec_splat (v₀ v₁ : PLVal) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.splat (.val (.val v₀)) (.val (.val v₁))) (Expr.val (.val (v₀ ++ v₁))) :=
  pureExec_of_pureBaseStep fun _ _ => .splatS

instance pureExec_unop (op : UnOp) (n : Int) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.unop op (.val (.val (.int n)))) (Expr.val (.val (evalUnOp op n))) :=
  pureExec_of_pureBaseStep fun _ _ => .unopS

instance pureExec_binop (op : BinOp) (n₀ n₁ : Int) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.binop op (.val (.val (.int n₀))) (.val (.val (.int n₁))))
      (Expr.val (.val (evalBinOp op n₀ n₁))) :=
  pureExec_of_pureBaseStep fun _ _ => .binopS

instance pureExec_ptr_add (addr : Addr) (n : Int) :
    Language.PureExec (State := RtState) (Obs := Unit) (0 ≤ n) 1
      (Expr.binop .add (.val (.val [.ptr addr])) (.val (.val (.int n))))
      (Expr.val (.val [.ptr (addr.shift n.toNat)])) :=
  pureExec_of_pureBaseStep fun hnonneg _ => .ptrAddS hnonneg

instance pureExec_seq (v : PLVal) (e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.seq (.val (.val v)) e₁) e₁ :=
  pureExec_of_pureBaseStep fun _ _ => .seqS

instance pureExec_ite_true (n : Int) (e₀ e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) (n ≠ 0) 1
      (Expr.ite (.val (.val (.int n))) e₀ e₁) e₀ :=
  pureExec_of_pureBaseStep fun hne _ => .iteTrueS hne

instance (priority := high) pureExec_ite_false (e₀ e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.ite (.val (.val (.int 0))) e₀ e₁) e₁ :=
  pureExec_of_pureBaseStep fun _ _ => .iteFalseS

instance pureExec_loop_brk_zero (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.brk 0))) body) (Expr.val .unit) :=
  pureExec_of_pureBaseStep fun _ _ => .loopBrkZeroS

instance pureExec_loop_brk_succ (i : Nat) (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.brk (i + 1)))) body) (Expr.val (.eff (.brk i))) :=
  pureExec_of_pureBaseStep fun _ _ => .loopBrkSuccS

instance pureExec_loop_cont_zero (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.cont 0))) body) (Expr.loop body body) :=
  pureExec_of_pureBaseStep fun _ _ => .loopContZeroS

instance pureExec_loop_cont_succ (i : Nat) (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.cont (i + 1)))) body) (Expr.val (.eff (.cont i))) :=
  pureExec_of_pureBaseStep fun _ _ => .loopContSuccS

instance pureExec_loop_panic (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff .panic)) body) (Expr.val (.eff .panic)) :=
  pureExec_of_pureBaseStep fun _ _ => .loopPanicS

instance pureExec_loop_abort (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff .abort)) body) (Expr.val (.eff .abort)) :=
  pureExec_of_pureBaseStep fun _ _ => .loopAbortS

instance pureExec_loop_ret (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff .ret)) body) (Expr.val (.eff .ret)) :=
  pureExec_of_pureBaseStep fun _ _ => .loopRetS

instance pureExec_callWrap_panic (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic)))
      (Expr.val (.eff .panic)) :=
  pureExec_of_pureBaseStep fun _ _ => .callWrapPanicS

instance pureExec_callWrap_abort (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort)))
      (Expr.val (.eff .abort)) :=
  pureExec_of_pureBaseStep fun _ _ => .callWrapAbortS

instance pureExec_threadRoot_val (a_chan : Addr) (vs_ret : PLVal) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.threadRoot a_chan (.val (.val vs_ret)))
      (if vs_ret.isEmpty then
        Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)]))
      else
        Expr.seq
          (Expr.store (.val (.val [.ptr (a_chan.shift 1)])) (.val (.val vs_ret)))
          (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)])))) :=
  pureExec_of_pureBaseStep fun _ _ => .threadRootValS

instance pureExec_threadRoot_panic (a_chan : Addr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.threadRoot a_chan (.val (.eff .panic)))
      (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int (-1))]))) :=
  pureExec_of_pureBaseStep fun _ _ => .threadRootPanicS

instance pureExec_threadRoot_abort (a_chan : Addr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.threadRoot a_chan (.val (.eff .abort)))
      (Expr.val (.eff .abort)) :=
  pureExec_of_pureBaseStep fun _ _ => .threadRootAbortS

instance pureExec_onUnwind_val (v : PLVal) (e_unwind : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.onUnwind (.val (.val v)) e_unwind) (Expr.val (.val v)) :=
  pureExec_of_pureBaseStep fun _ _ => .onUnwindValS

instance (priority := high) pureExec_onUnwind_panic (e_unwind : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.onUnwind (.val (.eff .panic)) e_unwind) e_unwind :=
  pureExec_of_pureBaseStep fun _ _ => .onUnwindPanicS

instance pureExec_onUnwind_bubble (eff : Effect) (e_unwind : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) (eff ≠ .panic) 1
      (Expr.onUnwind (.val (.eff eff)) e_unwind) (Expr.val (.eff eff)) :=
  pureExec_of_pureBaseStep fun hne _ => .onUnwindBubbleS hne

instance pureExec_bubbleEff (Ki : EctxItem) (eff : Effect) :
    Language.PureExec (State := RtState) (Obs := Unit) (Ki.isBubbleCtx = true) 1
      (Ki.fillItem (.val (.eff eff))) (Expr.val (.eff eff)) :=
  pureExec_of_pureBaseStep fun hKi _ => .bubbleEff hKi rfl

/-- Atomic instances for intermediate and single-step heap-accessing head redexes
    (`endLoad`, `endStore`, `alloc`, `allocDyn`, `free`, `output`, `callWrapRet`).
    Note that `Expr.load` and `Expr.store` are non-atomic (2-step) and therefore have NO `Atomic` instance. -/
instance atomic_endLoad (addr : Addr) (sz : Nat) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.endLoad addr sz) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | endLoadS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq

instance atomic_endStore (addr : Addr) (v : PLVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.endStore addr v) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | endStoreS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq

instance atomic_alloc (sz : Nat) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.alloc sz) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | allocS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq

instance atomic_allocDyn (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.allocDyn (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | allocDynS _ _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_free (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.free (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | freeS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_output (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.output (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | outputS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_callWrap_val (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat)
    (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a
      (Expr.callWrap localBlocks retBlock retSz (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | callWrapRetS _ => exact ⟨_, rfl⟩
      | callWrapPanicS => exact ⟨_, rfl⟩
      | callWrapAbortS => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    rcases heq with ⟨_, _, _, rfl⟩; rfl

instance atomic_atomicLoad (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.atomicLoad (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | atomicLoadS _ _ _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_atomicStore (v₁ v₂ : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a
      (Expr.atomicStore (.val v₁) (.val v₂)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | atomicStoreS _ _ _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    rcases heq with ⟨rfl, _⟩; rfl
    · rcases heq with ⟨_, rfl⟩; rfl

instance atomic_cas (v₁ v₂ v₃ : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a
      (Expr.cas (.val v₁) (.val v₂) (.val v₃)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | casS _ _ _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    · rcases heq with ⟨rfl, _⟩; rfl
    · rcases heq with ⟨_, rfl, _⟩; rfl
    · rcases heq with ⟨_, _, rfl⟩; rfl

/-! ## Section 3: Context-Item Multi-Step Inversion and Divergence Facts -/

namespace Step

end Step

namespace Steps

end Steps

namespace Step

end Step

namespace SmallStepDiverges

end SmallStepDiverges

/-! ## Section 4: Call-Frame Totality and Length Facts (`allocParams`, `allocLocals`, `initCallFrame`) -/

theorem get?_varMap_insert (vmap : VarMap) (x y : Var) (bi : BlockId) :
    Iris.Std.PartialMap.get? (M := VarMapF)
      (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi) y =
      if y == x then some bi else Iris.Std.PartialMap.get? (M := VarMapF) vmap y := by
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := VarMapF)]
  by_cases h : x = y
  · subst h; simp
  · have hne : (y == x) = false := beq_false_of_ne ( Ne.symm h )
    simp [h, hne]

theorem allocParams_length {vmap vmap' : VarMap} {heap heap' : RtMem}
    {params : List Var} {argVals : List PLVal} {paramBlocks : List BlockId}
    (halloc : allocParams vmap heap params argVals = some (vmap', heap', paramBlocks)) :
    paramBlocks.length = argVals.length := by
  induction params generalizing vmap vmap' heap heap' argVals paramBlocks with
  | nil =>
    cases argVals <;> simp [allocParams] at halloc
    rcases halloc with ⟨_, _, rfl⟩; rfl
  | cons x xs ih =>
    cases argVals with
    | nil => simp [allocParams] at halloc
    | cons v vs =>
      simp only [allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc; simp only [] at halloc
        cases halloc' : allocParams
            (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (RtMem.allocBlock heap v).1)
            (RtMem.allocBlock heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨_, _, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          simp [ih halloc']

theorem allocLocals_length {vmap vmap' : VarMap} {heap heap' : RtMem}
    {vars : List (Var × Nat)} {localBlocks : List BlockId}
    (halloc : allocLocals vmap heap vars = some (vmap', heap', localBlocks)) :
    localBlocks.length = vars.length := by
  induction vars generalizing vmap vmap' heap heap' localBlocks with
  | nil =>
    simp only [allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨_, _, rfl⟩; rfl
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc; simp only [] at halloc
      cases halloc' : allocLocals
          (Iris.Std.PartialMap.insert (M := VarMapF) vmap x
            (RtMem.allocBlock heap (List.replicate sz .bot)).1)
          (RtMem.allocBlock heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨_, _, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        simp [ih halloc']

/-- `allocParams` is total whenever `params.length = argVals.length`
    and `(bs ++ params).Nodup` for the domain `bs` of `vmap`. -/
theorem allocParams_isSome_of_nodup (vmap : VarMap) (heap : RtMem)
    (bs : List Var) (params : List Var) (argVals : List PLVal)
    (hdom : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none ↔ x ∉ bs)
    (hlen : params.length = argVals.length)
    (hnodup : (bs ++ params).Nodup) :
    ∃ vmap' heap' paramBlocks,
      allocParams vmap heap params argVals = some (vmap', heap', paramBlocks) ∧
      paramBlocks.length = params.length ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap' x = none ↔ x ∉ bs ++ params) := by
  induction params generalizing vmap heap bs argVals with
  | nil =>
    cases argVals with
    | nil =>
      refine ⟨vmap, heap, [], rfl, rfl, ?_⟩
      simpa using hdom
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases argVals with
    | nil => simp at hlen
    | cons v vs =>
      have hnodup' : (bs ++ [x] ++ xs).Nodup := by simpa [List.append_assoc] using hnodup
      have hx_not_bs : x ∉ bs := by
        intro hx
        have hsub : (bs ++ x :: xs).Nodup := hnodup
        rw [List.nodup_append] at hsub
        exact hsub.2.2 x hx x (List.mem_cons_self ..) rfl
      have hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
        (hdom x).mpr hx_not_bs
      let bi := (RtMem.allocBlock heap v).1
      let heap₁ := (RtMem.allocBlock heap v).2
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      have hdom₁ : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap₁ y = none ↔ y ∉ bs ++ [x] := by
        intro y
        rw [get?_varMap_insert, List.mem_append, List.mem_singleton, not_or]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, beq_false_of_ne hyx, hdom y]
      obtain ⟨vmap₂, heap₂, bis, halloc', hlen', hdom₂⟩ :=
        ih vmap₁ heap₁ (bs ++ [x]) vs hdom₁ (Nat.succ.inj hlen) hnodup'
      refine ⟨vmap₂, heap₂, bi :: bis, ?_, by simp [hlen'], by simpa [List.append_assoc] using hdom₂⟩
      simp only [allocParams, hget]
      change allocParams vmap₁ heap₁ xs vs = some (vmap₂, heap₂, bis) at halloc'
      rw [halloc']

/-- `allocLocals` is total whenever `(bs ++ vars.map Prod.fst).Nodup`
    for the domain `bs` of `vmap`. -/
theorem allocLocals_isSome_of_nodup (vmap : VarMap) (heap : RtMem)
    (bs : List Var) (vars : List (Var × Nat))
    (hdom : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none ↔ x ∉ bs)
    (hnodup : (bs ++ vars.map Prod.fst).Nodup) :
    ∃ vmap' heap' localBlocks,
      allocLocals vmap heap vars = some (vmap', heap', localBlocks) ∧
      localBlocks.length = vars.length ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap' x = none ↔ x ∉ bs ++ vars.map Prod.fst) := by
  induction vars generalizing vmap heap bs with
  | nil =>
    refine ⟨vmap, heap, [], rfl, rfl, ?_⟩
    simpa using hdom
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [List.map_cons] at hnodup ⊢
    have hnodup' : (bs ++ [x] ++ rest.map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hnodup
    have hx_not_bs : x ∉ bs := by
      intro hx
      have hsub := hnodup
      rw [List.nodup_append] at hsub
      exact hsub.2.2 x hx x (List.mem_cons_self ..) rfl
    have hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
      (hdom x).mpr hx_not_bs
    let bi := (RtMem.allocBlock heap (List.replicate sz .bot)).1
    let heap₁ := (RtMem.allocBlock heap (List.replicate sz .bot)).2
    let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
    have hdom₁ : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap₁ y = none ↔ y ∉ bs ++ [x] := by
      intro y
      rw [get?_varMap_insert, List.mem_append, List.mem_singleton, not_or]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, beq_false_of_ne hyx, hdom y]
    obtain ⟨vmap₂, heap₂, bis, halloc', hlen', hdom₂⟩ :=
      ih vmap₁ heap₁ (bs ++ [x]) hdom₁ hnodup'
    refine ⟨vmap₂, heap₂, bi :: bis, ?_, by simp [hlen'], by simpa [List.append_assoc] using hdom₂⟩
    simp only [allocLocals, hget]
    change allocLocals vmap₁ heap₁ rest = some (vmap₂, heap₂, bis) at halloc'
    rw [halloc']

/-- `initCallFrame` is total whenever `fd.params.length = argVals.length`
    and `(fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup`. -/
theorem initCallFrame_isSome_of_nodup (heap : RtMem) (fd : FunDecl) (argVals : List PLVal)
    (hlen : fd.params.length = argVals.length)
    (hnodup : (fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup) :
    ∃ calleeEnv heap' localBlocks retBlock,
      initCallFrame heap fd argVals = some (calleeEnv, heap', localBlocks, retBlock) := by
  have hdom₀ : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) (∅ : VarMap) x = none ↔ x ∉ ([] : List Var) := by
    intro x
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := VarMapF)]
    simp
  have hnodup_params : ([] ++ fd.params).Nodup := by
    simpa using (List.nodup_append.mp hnodup).1
  obtain ⟨vmap₁, heap₁, paramBlocks, hparams, _, hdom₁⟩ :=
    allocParams_isSome_of_nodup (∅ : VarMap) heap [] fd.params argVals hdom₀ hlen hnodup_params
  simp only [List.nil_append] at hdom₁
  obtain ⟨vmap₂, heap₂, retAndLocals, hlocals, hlen_rl, _⟩ :=
    allocLocals_isSome_of_nodup vmap₁ heap₁ fd.params ((fd.retVar, fd.retSz) :: fd.locals)
      hdom₁ (by simpa using hnodup)
  cases retAndLocals with
  | nil => simp at hlen_rl
  | cons retBlock localBlocks' =>
    refine ⟨fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x,
      heap₂, paramBlocks ++ localBlocks', retBlock, ?_⟩
    simp only [initCallFrame]
    change (do
      let (vmap₁, heap₁, paramBlocks) ← allocParams (∅ : VarMap) heap fd.params argVals
      let (vmap₂, heap₂, retAndLocalBlocks) ← allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals)
      match retAndLocalBlocks with
      | retBlock :: localBlocks =>
        let calleeEnv : VarEnv := fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x
        some (calleeEnv, heap₂, paramBlocks ++ localBlocks, retBlock)
      | [] => none) = _
    simp [hparams, hlocals]

end LeanDev.PL.Iris
