/-
  ITree-Instrumented Operational and Symbolic Semantics (`SemanticsITree`)
  Replaces `Semantics.lean` with `SemEnv E` / `ContITree E R` / native `EraseTuple`
  signatures (`HLLC`-free, zero `tmpVar`/`letTuple`).
-/
import LeanDev.LLBCSharp.Basic.SemanticsBase
import LeanDev.LLBCSharp.Basic.RefinementITree

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## 1. Non-Empty Tuple Codec (`EraseTupleD`, `EraseTuple`, `FnSem E`, `FnLean E`) -/

/-- Native Lean type interpretation of a list of `DataTy`s without trailing `× Unit`. -/
@[reducible] def EraseTupleD : List DataTy → Type
  | [] => Unit
  | [τ] => eraseDataTy τ
  | τ :: τ₁ :: τs => eraseDataTy τ × EraseTupleD (τ₁ :: τs)

/-- Native Lean type interpretation of a list of `Ty`s without trailing `× Unit`. -/
@[reducible] def EraseTuple : List Ty → Type
  | [] => Unit
  | [τ] => eraseTy τ
  | τ :: τ₁ :: τs => eraseTy τ × EraseTuple (τ₁ :: τs)

/-- Encode a native tuple `xs : EraseTupleD τs` into `List DataVal`. -/
def toDataTupleD : (τs : List DataTy) → EraseTupleD τs → List DataVal
  | [], _ => []
  | [τ], x => [toDataValD τ x]
  | τ :: τ₁ :: τs, xs => toDataValD τ xs.1 :: toDataTupleD (τ₁ :: τs) xs.2

/-- Decode a `List DataVal` into `EraseTupleD τs`, returning `none` on length or type mismatch. -/
def ofDataTupleD : (τs : List DataTy) → List DataVal → Option (EraseTupleD τs)
  | [], [] => some ()
  | [τ], [v] => ofDataValD τ v
  | τ :: τ₁ :: τs, v :: vs =>
    match ofDataValD τ v, ofDataTupleD (τ₁ :: τs) vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

/-- Encode a native tuple `xs : EraseTuple τs` into `List DataVal`. -/
def toDataTuple : (τs : List Ty) → EraseTuple τs → List DataVal
  | [], _ => []
  | [τ], x => [toDataVal τ x]
  | τ :: τ₁ :: τs, xs => toDataVal τ xs.1 :: toDataTuple (τ₁ :: τs) xs.2

/-- Decode a `List DataVal` into `EraseTuple τs`, returning `none` on length or type mismatch. -/
def ofDataTuple : (τs : List Ty) → List DataVal → Option (EraseTuple τs)
  | [], [] => some ()
  | [τ], [v] => ofDataVal τ v
  | τ :: τ₁ :: τs, v :: vs =>
    match ofDataVal τ v, ofDataTuple (τ₁ :: τs) vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

@[simp]
theorem toDataTupleD_length (τs : List DataTy) (xs : EraseTupleD τs) :
    (toDataTupleD τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    cases τs with
    | nil => rfl
    | cons τ₁ τs' => simp [toDataTupleD, ih xs.2]

@[simp]
theorem toDataTuple_length (τs : List Ty) (xs : EraseTuple τs) :
    (toDataTuple τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons τ τs ih =>
    cases τs with
    | nil => rfl
    | cons τ₁ τs' => simp [toDataTuple, ih xs.2]

@[simp]
theorem ofDataTupleD_toDataTupleD (τs : List DataTy) (xs : EraseTupleD τs) :
    ofDataTupleD τs (toDataTupleD τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTupleD, ofDataTupleD]
    | cons τ₁ τs' =>
      rcases xs with ⟨x, xs'⟩
      simp [toDataTupleD, ofDataTupleD, ih xs']

@[simp]
theorem ofDataTuple_toDataTuple (τs : List Ty) (xs : EraseTuple τs) :
    ofDataTuple τs (toDataTuple τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTuple, ofDataTuple]
    | cons τ₁ τs' =>
      rcases xs with ⟨x, xs'⟩
      simp [toDataTuple, ofDataTuple, ih xs']

@[simp]
theorem ofDataTupleD_eq_some_iff {τs : List DataTy} {vs : List DataVal} {xs : EraseTupleD τs} :
    ofDataTupleD τs vs = some xs ↔ toDataTupleD τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataTupleD] at h
    | cons τ τs ih =>
      cases τs with
      | nil =>
        cases vs with
        | nil => simp [ofDataTupleD] at h
        | cons v vs' =>
          cases vs' with
          | nil =>
            simp only [ofDataTupleD, ofDataValD_eq_some_iff] at h
            simp [toDataTupleD, h]
          | cons _ _ => simp [ofDataTupleD] at h
      | cons τ₁ τs' =>
        cases vs with
        | nil => simp [ofDataTupleD] at h
        | cons v vs' =>
          simp only [ofDataTupleD] at h
          cases h₀ : ofDataValD τ v <;> cases h₁ : ofDataTupleD (τ₁ :: τs') vs' <;> simp [h₀, h₁] at h
          rcases h with rfl
          simp [toDataTupleD, ofDataValD_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataTupleD_toDataTupleD τs xs

@[simp]
theorem ofDataTuple_eq_some_iff {τs : List Ty} {vs : List DataVal} {xs : EraseTuple τs} :
    ofDataTuple τs vs = some xs ↔ toDataTuple τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataTuple] at h
    | cons τ τs ih =>
      cases τs with
      | nil =>
        cases vs with
        | nil => simp [ofDataTuple] at h
        | cons v vs' =>
          cases vs' with
          | nil =>
            simp only [ofDataTuple, ofDataVal_eq_some_iff] at h
            simp [toDataTuple, h]
          | cons _ _ => simp [ofDataTuple] at h
      | cons τ₁ τs' =>
        cases vs with
        | nil => simp [ofDataTuple] at h
        | cons v vs' =>
          simp only [ofDataTuple] at h
          cases h₀ : ofDataVal τ v <;> cases h₁ : ofDataTuple (τ₁ :: τs') vs' <;> simp [h₀, h₁] at h
          rcases h with rfl
          simp [toDataTuple, ofDataVal_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataTuple_toDataTuple τs xs

/-- Total decoder from `DataVal` into `eraseDataTy τ`, falling back to `defaultEraseDataVal τ`. -/
def fromDataValD (τ : DataTy) (dv : DataVal) : eraseDataTy τ :=
  (ofDataValD τ dv).getD (defaultEraseDataVal τ)

@[simp]
theorem fromDataValD_toDataValD (τ : DataTy) (x : eraseDataTy τ) :
    fromDataValD τ (toDataValD τ x) = x := by
  simp [fromDataValD]

theorem toDataValD_fromDataValD_of_hasTy {τ : DataTy} {dv : DataVal} (h : DataValHasTy dv τ) :
    toDataValD τ (fromDataValD τ dv) = dv := by
  obtain ⟨x, rfl⟩ := exists_of_dataValHasTy h
  simp

/-- Total decoder from `List DataVal` into `EraseTupleD τs`, falling back to defaults. -/
def fromDataTupleD : (τs : List DataTy) → List DataVal → EraseTupleD τs
  | [], _ => ()
  | [τ], dvs => fromDataValD τ (dvs.headD (defaultValOfDataTy τ))
  | τ :: τ₁ :: τs, dvs =>
    (fromDataValD τ (dvs.headD (defaultValOfDataTy τ)),
     fromDataTupleD (τ₁ :: τs) dvs.tail)

@[simp]
theorem fromDataTupleD_toDataTupleD (τs : List DataTy) (x : EraseTupleD τs) :
    fromDataTupleD τs (toDataTupleD τs x) = x := by
  induction τs with
  | nil => cases x; rfl
  | cons τ τs ih =>
    cases τs with
    | nil => simp [toDataTupleD, fromDataTupleD]
    | cons τ₁ τs' =>
      rcases x with ⟨x₀, xs⟩
      simp [toDataTupleD, fromDataTupleD, ih xs]

theorem toDataTupleD_fromDataTupleD_of_forall2 {τs : List DataTy} {dvs : List DataVal}
    (h : List.Forall₂ DataValHasTy dvs τs) :
    toDataTupleD τs (fromDataTupleD τs dvs) = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; rfl
  | cons τ τs ih =>
    cases h with
    | cons hhd htl =>
      cases τs with
      | nil =>
        cases htl
        simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd]
      | cons τ₁ τs' =>
        simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd, ih htl]

/-- Normalize a backward closure's inputs onto the canonical `toDataTupleD inTys` image. -/
def normalizeBackIn {E : Effect} (inTys : List DataTy) (b : BackClosure E) : BackClosure E :=
  fun inVals => b (toDataTupleD inTys (fromDataTupleD inTys inVals))

@[simp]
theorem normalizeBackIn_toDataTupleD {E : Effect} (inTys : List DataTy) (b : BackClosure E)
    (x : EraseTupleD inTys) :
    normalizeBackIn inTys b (toDataTupleD inTys x) = b (toDataTupleD inTys x) := by
  simp [normalizeBackIn]

theorem normalizeBackIn_of_forall2 {E : Effect} {inTys : List DataTy} {inVals : List DataVal}
    (b : BackClosure E) (h : List.Forall₂ DataValHasTy inVals inTys) :
    normalizeBackIn inTys b inVals = b inVals := by
  simp [normalizeBackIn, toDataTupleD_fromDataTupleD_of_forall2 h]

@[simp]
theorem normalizeBackIn_idemp {E : Effect} (inTys : List DataTy) (b : BackClosure E) :
    normalizeBackIn inTys (normalizeBackIn inTys b) = normalizeBackIn inTys b := by
  funext inVals; simp [normalizeBackIn]

/-- Extract the erased `DataTy` pointee types of mutable borrows `&^ρ mut τ` at region `ρ` in `τ`. -/
def Ty.mutBorrowDataTysAt (ρ : RegionVar) : Ty → List DataTy
  | .bool | .int | .unit | .rawPtr _ | .adt _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.mutBorrowDataTysAt ρ ++ τ₁.mutBorrowDataTysAt ρ
  | .ref _ τ | .unsafeCell τ => τ.mutBorrowDataTysAt ρ
  | .refMut ρ' τ =>
    if ρ' == ρ then [eraseTyData τ] ++ τ.mutBorrowDataTysAt ρ
    else τ.mutBorrowDataTysAt ρ

/-- Internal return payload of an ITree function: direct `DataVal` and backward closures. -/
abbrev FnRetData (E : Effect) := DataVal × List (BackClosure E)

/-- Internal semantic signature of a compiled/external LLBC# function. -/
abbrev FnSem (E : Effect) := List DataVal → ITree (BaseE ⊕ₑ E) (FnRetData E)

/-- Semantic function environment mapping `FunName` to `FnSem E`. -/
abbrev FnEnv (E : Effect) := FunName → Option (FnSem E)

/-- Native Lean backward-closure type for `DataTy` input/output lists. -/
@[reducible] def EraseBackClosure (E : Effect) (inTys outTys : List DataTy) : Type :=
  EraseTupleD inTys → ITree (BaseE ⊕ₑ E) (EraseTupleD outTys)

/-- Native Lean tuple of backward closures across a function's region parameters. -/
@[reducible] def EraseBackTuple (E : Effect) (fd : FunDecl) : List RegionVar → Type
  | [] => Unit
  | [ρ] =>
    EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ)
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowDataTysAt ρ))
  | ρ :: ρ₁ :: ρs =>
    EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ)
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowDataTysAt ρ)) ×
    EraseBackTuple E fd (ρ₁ :: ρs)

/-- Native Lean return type of `fd` (pairing direct return with backward closures when `hasMutSignature`). -/
@[reducible] def EraseReturn (E : Effect) (fd : FunDecl) : Type :=
  if fd.hasMutSignature && !fd.regions.isEmpty then
    eraseTy fd.retTy × EraseBackTuple E fd fd.regions
  else
    eraseTy fd.retTy

/-- User-facing native Lean function signature for `fd : FunDecl`. -/
@[reducible] def FnLean (E : Effect) (fd : FunDecl) : Type :=
  EraseTuple (fd.params.map Prod.snd) → ITree (BaseE ⊕ₑ E) (EraseReturn E fd)

/-- Wrap a typed native backward closure `EraseBackClosure` into a total `BackClosure E`
    using canonical `fromDataTupleD` input decoding. -/
def wrapBackClosure {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) : BackClosure E :=
  fun inVals => toDataTupleD outTys <$> b (fromDataTupleD inTys inVals)

/-- Wrap an `EraseBackTuple` into a list of `BackClosure E`s. -/
def wrapBackTuple {E : Effect} (fd : FunDecl) :
    (rs : List RegionVar) → EraseBackTuple E fd rs → List (BackClosure E)
  | [], _ => []
  | [ρ], b =>
    [wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ)
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowDataTysAt ρ)) b]
  | ρ :: ρ₁ :: ρs, bs =>
    wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ)
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowDataTysAt ρ)) bs.1 ::
    wrapBackTuple fd (ρ₁ :: ρs) bs.2

/-- Encode a native `EraseReturn E fd` value as `FnRetData E`. -/
def wrapReturnData {E : Effect} (fd : FunDecl) : EraseReturn E fd → FnRetData E :=
  if h : fd.hasMutSignature && !fd.regions.isEmpty then
    fun res =>
      let res' : eraseTy fd.retTy × EraseBackTuple E fd fd.regions :=
        cast (by simp [EraseReturn, h]) res
      (toDataVal fd.retTy res'.1, wrapBackTuple fd fd.regions res'.2)
  else
    fun res =>
      let res' : eraseTy fd.retTy :=
        cast (by simp [EraseReturn, h]) res
      (toDataVal fd.retTy res', [])

/-- Wrap a native `FnLean E fd` into an internal semantic `FnSem E`. -/
def wrapFnToSem {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd) : FnSem E :=
  fun argVals =>
    match ofDataTuple (fd.params.map Prod.snd) argVals with
    | some argTup => ITree.bind (f_lean argTup) (fun res => .ret (wrapReturnData fd res))
    | none => ITree.panic

@[simp]
theorem wrapBackClosure_toDataTupleD {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) (inTup : EraseTupleD inTys) :
    wrapBackClosure inTys outTys b (toDataTupleD inTys inTup) =
      ITree.bind (b inTup) (fun outTup => .ret (toDataTupleD outTys outTup)) := by
  simp [wrapBackClosure]; rfl

@[simp]
theorem normalizeBackIn_wrapBackClosure {E : Effect} (inTys outTys : List DataTy)
    (b : EraseBackClosure E inTys outTys) :
    normalizeBackIn inTys (wrapBackClosure inTys outTys b) = wrapBackClosure inTys outTys b := by
  funext inVals
  simp [normalizeBackIn, wrapBackClosure]

@[simp]
theorem wrapFnToSem_toDataTuple {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (wrapReturnData fd res)) := by
  simp [wrapFnToSem]

theorem exists_toDataVal_of_dataValHasTy {v : DataVal} {τ : Ty}
    (h : DataValHasTy v (eraseTyData τ)) :
    ∃ x : eraseTy τ, toDataVal τ x = v := by
  induction τ generalizing v with
  | bool => cases h; exact ⟨_, rfl⟩
  | int => cases h; exact ⟨_, rfl⟩
  | unit => cases h; exact ⟨(), rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases h with | pair h₀ h₁ =>
      obtain ⟨x₀, rfl⟩ := ih₀ h₀
      obtain ⟨x₁, rfl⟩ := ih₁ h₁
      exact ⟨(x₀, x₁), rfl⟩
  | sum _ _ ih₀ ih₁ =>
    cases h with
    | inl h₀ => obtain ⟨x₀, rfl⟩ := ih₀ h₀; exact ⟨.inl x₀, rfl⟩
    | inr h₁ => obtain ⟨x₁, rfl⟩ := ih₁ h₁; exact ⟨.inr x₁, rfl⟩
  | ref _ _ ih | refMut _ _ ih => exact ih h
  | rawPtr _ => cases h; exact ⟨⟨_, _⟩, rfl⟩
  | unsafeCell _ => cases h; exact ⟨_, rfl⟩
  | adt s =>
    cases h with
    | @adt n' _ mv _ hname hmodel =>
      subst hname
      obtain ⟨x, hx⟩ := LLBC.exists_of_modelValHasTy hmodel
      exact ⟨x, by simp [toDataVal, hx]⟩

theorem exists_toDataTuple_of_forall2_hasTy {τs : List Ty} {dvs : List DataVal}
    (h : List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) τs dvs) :
    ∃ args : EraseTuple τs, toDataTuple τs args = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; exact ⟨(), rfl⟩
  | cons τ τs ih =>
    cases h with | cons hhead htail =>
      obtain ⟨x, rfl⟩ := exists_toDataVal_of_dataValHasTy hhead
      cases τs with
      | nil => cases htail; exact ⟨x, rfl⟩
      | cons τ₁ τs' =>
        obtain ⟨xs, hxs⟩ := ih htail
        exact ⟨(x, xs), by simp [toDataTuple, hxs]⟩

theorem exists_toDataTupleD_of_forall2_hasTy {τs : List DataTy} {dvs : List DataVal}
    (h : List.Forall₂ (fun τ dv => DataValHasTy dv τ) τs dvs) :
    ∃ args : EraseTupleD τs, toDataTupleD τs args = dvs := by
  induction τs generalizing dvs with
  | nil => cases h; exact ⟨(), rfl⟩
  | cons τ τs ih =>
    cases h with | cons hhead htail =>
      obtain ⟨x, rfl⟩ := exists_of_dataValHasTy hhead
      cases τs with
      | nil => cases htail; exact ⟨x, rfl⟩
      | cons τ₁ τs' =>
        obtain ⟨xs, hxs⟩ := ih htail
        exact ⟨(x, xs), by simp [toDataTupleD, hxs]⟩

/-! ## 2. Bundled `EnvStateITree E` Operational Judgments & `SemWF` Preservation -/

/-- Mode-indexed copy judgment on `EnvStateITree E` (`S ⊢_m copy v = (v', ρ')`),
    explicitly binding any fresh symbolic identifiers introduced in `v'`. -/
inductive CopyValEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Val → Val → SemEnv E → Prop where
  | scalar (S : EnvStateITree E) (l : Lit) :
      CopyValEnvI m S (.lit l) (.lit l) S.ρ
  | rawPtr (S : EnvStateITree E) (bi off : Nat) (τ : Ty) :
      CopyValEnvI m S (.rawPtr bi off τ) (.rawPtr bi off τ) S.ρ
  | sharedBorrow (S : EnvStateITree E) (ℓ : Loan) (τ : Ty) :
      CopyValEnvI m S (.borrowShr ℓ τ) (.borrowShr ℓ τ) S.ρ
  | sharedLoan {S : EnvStateITree E} {ℓ : Loan} {v v' : Val} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.loanShr ℓ v) v' ρ'
  | sumLeft {S : EnvStateITree E} {v v' : Val} {τ₁ : Ty} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.left v τ₁) (.left v' τ₁) ρ'
  | sumRight {S : EnvStateITree E} {v v' : Val} {τ₀ : Ty} {ρ' : SemEnv E}
      (hcopy : CopyValEnvI m S v v' ρ') :
      CopyValEnvI m S (.right v τ₀) (.right v' τ₀) ρ'
  | pair {S : EnvStateITree E} {v₀ v'₀ v₁ v'₁ : Val} {ρ₁ ρ₂ : SemEnv E}
      (hcopy₀ : CopyValEnvI m S v₀ v'₀ ρ₁)
      (hcopy₁ : CopyValEnvI m (S.stepTo S.Ω ρ₁) v₁ v'₁ ρ₂)
      (hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false := by
        intro σ hv₀; simp [Val.containsSym] at hv₀) :
      CopyValEnvI m S (.pair v₀ v₁) (.pair v'₀ v'₁) ρ₂
  | sym {S : EnvStateITree E} {σ σ' : SymId} {τ : Ty} {dv : DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : S.FreshSym σ')
      (hlook_ρ : S.ρ.getVar (.sym σ) = some dv)
      (hcopy : τ.isCopy = Bool.true := by rfl) :
      CopyValEnvI m S (.sym σ τ) (.sym σ' τ) (S.ρ.setVar (.sym σ') dv)

theorem CopyValEnvI.sizeof_eq {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

/-- Mode-indexed operand evaluation on `EnvStateITree E` (`S ⊢_m op ⇓ (v, S')`). -/
inductive EvalOpEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Operand → Val → EnvStateITree E → Prop where
  | move {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace S.Ω .mov p h) (hlook : S.lookup h = some v)
      (hvalid : v.canMove = Bool.true) (hupd : S.Ω.update h (.bot p.ty) = some Ω')
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      EvalOpEnvI m S (.move p) v (S.stepTo Ω' S.ρ)
  | copy {S : EnvStateITree E} {p : Place} {v v' : Val} {ρ' : SemEnv E}
      (hread : ReadPlace S.Ω .imm p v) (hcopy : CopyValEnvI m S v v' ρ') :
      EvalOpEnvI m S (.copy p) v' (S.stepTo S.Ω ρ')
  | const {S : EnvStateITree E} (l : Lit) :
      EvalOpEnvI m S (.lit l) (.lit l) S
  | sumLeft {S S' : EnvStateITree E} {op : Operand} {τ₁ : Ty} {v : Val}
      (heval : EvalOpEnvI m S op v S') :
      EvalOpEnvI m S (.left op τ₁) (.left v τ₁) S'
  | sumRight {S S' : EnvStateITree E} {op : Operand} {τ₀ : Ty} {v : Val}
      (heval : EvalOpEnvI m S op v S') :
      EvalOpEnvI m S (.right op τ₀) (.right v τ₀) S'
  | pair {S₀ S₁ S₂ : EnvStateITree E} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOpEnvI m S₀ op₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ op₁ v₁ S₂)
      (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
        (∀ id w, S₁.Ω id = some w → w.containsSym σ = Bool.false) →
        v₁.containsSym σ = Bool.false := by
          intro σ hv₀ _; simp [Val.containsSym] at hv₀) :
      EvalOpEnvI m S₀ (.pair op₀ op₁) (.pair v₀ v₁) S₂

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow` on `EnvStateITree E`. -/
def SharedLoanStepEnvI {E : Effect} (S : EnvStateITree E) (v v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ S.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

/-- Translate a unary operator to LLBC unary operator. -/
def translateUnOpI : UnOp → LLBC.UnOp
  | .neg => .neg
  | .not => .not

/-- Translate a binary operator to LLBC binary operator. -/
def translateBinOpI : BinOp → LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Mode-indexed assignable rvalue evaluation on `EnvStateITree E` (`S ⊢_m rv ⇓ (v, S')`). -/
inductive EvalRvalEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → Rval → Val → EnvStateITree E → Prop where
  | op {S S' : EnvStateITree E} {o : Operand} {v : Val}
      (heval : EvalOpEnvI m S o v S') : EvalRvalEnvI m S (.op o) v S'
  | mutBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
      (hres : ResolvePlace S.Ω .mut p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true) (hfresh : S.FreshLoan ℓ)
      (hupd : S.Ω.update h (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      EvalRvalEnvI m S (.mutBorrow p) (.borrowMut ℓ v) (S.stepTo Ω' S.ρ)
  | sharedBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .imm p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true) (hloan : SharedLoanStepEnvI S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      EvalRvalEnvI m S (.sharedBorrow p) (.borrowShr ℓ v.ty) (S.stepTo Ω' S.ρ)
  | reservedBorrow {S : EnvStateITree E} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .mut p h) (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true) (hloan : SharedLoanStepEnvI S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') :
      EvalRvalEnvI m S (.reservedBorrow p) (.borrowRes ℓ v.ty) (S.stepTo Ω' S.ρ)
  | unOpNeg {S S' : EnvStateITree E} {o : Operand} {n : Int}
      (heval : EvalOpEnvI m S o (.int n) S') : EvalRvalEnvI m S (.unop .neg o) (.int (-n)) S'
  | unOpNot {S S' : EnvStateITree E} {o : Operand} {b : Bool}
      (heval : EvalOpEnvI m S o (.lit (.bool b)) S') :
      EvalRvalEnvI m S (.unop .not o) (.lit (.bool (!b))) S'
  | binOpAdd {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) S₂
  | binOpSub {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) S₂
  | binOpMul {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) S₂
  | binOpLe {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) S₂
  | binOpEq {S₀ S₁ S₂ : EnvStateITree E} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnvI m S₀ o₀ (.int n₀) S₁) (heval₁ : EvalOpEnvI m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnvI m S₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) S₂
  | unOpNegSym {S S' : EnvStateITree E} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (heval : EvalOpEnvI m S o (.sym σ .int) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnvI m S (.unop .neg o) (.sym σ' .int)
        (S'.stepTo S'.Ω (S'.ρ.setVar (.sym σ')
          (match S'.ρ.getVar (.sym σ) with
           | some w => (evalUnOpData .neg w).getD (defaultDataVal .int)
           | none => defaultDataVal .int)))
  | unOpNotSym {S S' : EnvStateITree E} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (heval : EvalOpEnvI m S o (.sym σ .bool) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnvI m S (.unop .not o) (.sym σ' .bool)
        (S'.stepTo S'.Ω (S'.ρ.setVar (.sym σ')
          (match S'.ρ.getVar (.sym σ) with
           | some w => (evalUnOpData .not w).getD (defaultDataVal .bool)
           | none => defaultDataVal .bool)))
  | binOpArithSym {S₀ S₁ S₂ : EnvStateITree E} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val}
      {σ' : SymId} {dv₀? dv₁? : Option DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
      (heval₀ : EvalOpEnvI m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') (hev₀ : EvalValData S₁.Ω S₁.ρ.vars v₀ dv₀?)
      (hev₁ : EvalValData S₂.Ω S₂.ρ.vars v₁ dv₁?) :
      EvalRvalEnvI m S₀ (.binop bop o₀ o₁) (.sym σ' .int)
        (S₂.stepTo S₂.Ω (S₂.ρ.setVar (.sym σ')
          (match dv₀?, dv₁? with
           | some w₀, some w₁ => (evalBinOpData (translateBinOpI bop) w₀ w₁).getD (defaultDataVal .int)
           | _, _ => defaultDataVal .int)))
  | binOpCmpSym {S₀ S₁ S₂ : EnvStateITree E} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val}
      {σ' : SymId} {dv₀? dv₁? : Option DataVal}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hbop : bop = .le ∨ bop = .eq)
      (heval₀ : EvalOpEnvI m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnvI m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ') (hev₀ : EvalValData S₁.Ω S₁.ρ.vars v₀ dv₀?)
      (hev₁ : EvalValData S₂.Ω S₂.ρ.vars v₁ dv₁?) :
      EvalRvalEnvI m S₀ (.binop bop o₀ o₁) (.sym σ' .bool)
        (S₂.stepTo S₂.Ω (S₂.ρ.setVar (.sym σ')
          (match dv₀?, dv₁? with
           | some w₀, some w₁ => (evalBinOpData (translateBinOpI bop) w₀ w₁).getD (defaultDataVal .bool)
           | _, _ => defaultDataVal .bool)))

/-- Releasing abstraction values updates mutable borrows in `Ω` (with fresh symbolic values)
    and records released `(u, σ, τ)` mutable-borrow and `(u, ℓ, τ)` shared-borrow triples. -/
inductive ReleaseAbsValsI :
    State → List Val → State → List (Unnamed × SymId × Ty) → List (Unnamed × Loan × Ty) → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsI Ω [] Ω [] []
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
      ReleaseAbsValsI Ω (v :: vs) Ω' pairs shrPairs
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {τ : Ty} {vs : List Val} {u : Unnamed}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsI (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs Ω' pairs shrPairs) :
      ReleaseAbsValsI Ω (.borrowShr ℓ τ :: vs) Ω' pairs ((u, ℓ, τ) :: shrPairs)
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsI (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω' pairs shrPairs)
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl) :
      ReleaseAbsValsI Ω (.borrowMut ℓ v' :: vs) Ω' ((u, σ, τ) :: pairs) shrPairs

theorem ReleaseAbsValsI.abs_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) : Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ ih => exact ih

/-- Argument list evaluation on bundled `EnvStateITree E`s. -/
inductive EvalArgsEnvI {E : Effect} (m : SymMode) :
    EnvStateITree E → List Operand → List Val → EnvStateITree E → Prop where
  | nil (S : EnvStateITree E) :
      EvalArgsEnvI m S [] [] S
  | cons {S₀ S₁ S₂ : EnvStateITree E} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val}
      (hhead : EvalOpEnvI m S₀ op v S₁)
      (htail : EvalArgsEnvI m S₁ ops vs S₂) :
      EvalArgsEnvI m S₀ (op :: ops) (v :: vs) S₂

/-- Relational environment update binding `.anon u` for each released `.borrowShr ℓ τ` in `shrPairs`. -/
inductive BindShrReleasesEnvI {E : Effect} (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → SemEnv E → SemEnv E → Prop where
  | nil (ρ : SemEnv E) :
      BindShrReleasesEnvI Ω_rem [] ρ ρ
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {ρ ρ_out : SemEnv E} {dv? : Option DataVal}
      (heval : EvalValData Ω_rem ρ.vars (.borrowShr ℓ τ) dv?)
      (hrest : BindShrReleasesEnvI Ω_rem rest (ρ.setVarOpt (.anon u) dv?) ρ_out) :
      BindShrReleasesEnvI Ω_rem ((u, ℓ, τ) :: rest) ρ ρ_out

theorem CopyValEnvI.sym_bound_and_lookup {E : Effect} {m : SymMode} {S : EnvStateITree E}
    {v v' : Val} {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') :
    (∀ σ, (∃ dv, S.ρ.getVar (.sym σ) = some dv) → (∃ dv', ρ'.getVar (.sym σ) = some dv')) ∧
    (∀ a, ρ'.getBack a = S.ρ.getBack a) ∧
    (∀ σ, v'.containsSym σ = Bool.true → ∃ dv, ρ'.getVar (.sym σ) = some dv) := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ =>
    exact ⟨fun _ h => h, fun _ => rfl, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, ih.2.1, fun σ hc => ih.2.2 σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ h => ih₁.1 σ (ih₀.1 σ h), fun a => (ih₁.2.1 a).trans (ih₀.2.1 a), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact ih₁.1 σ (ih₀.2.2 σ hc₀)
    · exact ih₁.2.2 σ hc₁
  | @sym _ _ σ' _ dv _ _ _ _ =>
    refine ⟨fun σ₁ ⟨dv₁, hlook⟩ => ?_, fun _ => rfl, fun σ₁ hc => ?_⟩
    · by_cases heq : σ₁ = σ'
      · subst heq; exact ⟨dv, by simp⟩
      · exact ⟨dv₁, by simp [heq, hlook]⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
      exact ⟨dv, by simp⟩

theorem EvalOpEnvI.preserves_semWF_and_sym_bound {E : Effect} {m : SymMode}
    {S S' : EnvStateITree E} {op : Operand} {v : Val}
    (h : EvalOpEnvI m S op v S') (hwf : S.SemWF) :
    S'.SemWF ∧
    (∀ σ, (∃ dv, S.ρ.getVar (.sym σ) = some dv) → (∃ dv', S'.ρ.getVar (.sym σ) = some dv')) ∧
    (∀ σ, v.containsSym σ = Bool.true → ∃ dv, S'.ρ.getVar (.sym σ) = some dv) := by
  induction h with
  | move _ hlook _ hupd _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun _ h => h,
      fun σ hc => hwf.sym_bound σ (fun hf => hf (EnvStateITree.containsSym_of_lookup hlook hc))⟩
  | copy _ hcopy =>
    obtain ⟨hmon, hback, hsym⟩ := hcopy.sym_bound_and_lookup
    refine ⟨{ sym_bound := fun σ hnot => hmon σ (hwf.sym_bound σ hnot)
              abs_bound := fun A hA => by dsimp only [EnvStateITree.stepTo]; rw [hback]; exact hwf.abs_bound A hA }, hmon, hsym⟩
  | const _ =>
    exact ⟨hwf, fun _ h => h, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hwf', hmon, hsym⟩ := ih hwf
    exact ⟨hwf', hmon, fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hwf₁, hmon₀, hsym₀⟩ := ih₀ hwf
    obtain ⟨hwf₂, hmon₁, hsym₁⟩ := ih₁ hwf₁
    refine ⟨hwf₂, fun σ h => hmon₁ σ (hmon₀ σ h), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact hmon₁ σ (hsym₀ σ hc₀)
    · exact hsym₁ σ hc₁

theorem EvalOpEnvI.preserves_semWF {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {op : Operand} {v : Val} (h : EvalOpEnvI m S op v S') (hwf : S.SemWF) : S'.SemWF :=
  (h.preserves_semWF_and_sym_bound hwf).1

theorem EvalRvalEnvI.preserves_semWF_and_sym_bound {E : Effect} {m : SymMode}
    {S S' : EnvStateITree E} {rv : Rval} {v : Val}
    (h : EvalRvalEnvI m S rv v S') (hwf : S.SemWF) :
    S'.SemWF ∧ (∀ σ, v.containsSym σ = Bool.true → ∃ dv, S'.ρ.getVar (.sym σ) = some dv) := by
  cases h with
  | op heval =>
    obtain ⟨hwf', _, hsym⟩ := heval.preserves_semWF_and_sym_bound hwf
    exact ⟨hwf', hsym⟩
  | mutBorrow _ hlook _ _ hupd _ _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun σ hc => ?_⟩
    exact hwf.sym_bound σ (fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hc)))
  | sharedBorrow _ hlook _ hloan hupd _ | reservedBorrow _ hlook _ hloan hupd =>
    refine ⟨hwf.of_update hupd (fun σ hc => ?_), fun _ hc => by simp [Val.containsSym] at hc⟩
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hwf.sym_bound σ (fun hf => hf (EnvStateITree.containsSym_of_lookup hlook hc))
    · exact hwf.sym_bound σ (fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hc)))
  | unOpNeg heval | unOpNot heval =>
    exact ⟨heval.preserves_semWF hwf, fun _ hc => by simp [Val.containsSym] at hc⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact ⟨h₁.preserves_semWF (h₀.preserves_semWF hwf), fun _ hc => by simp [Val.containsSym] at hc⟩
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    refine ⟨(heval.preserves_semWF hwf).set_sym _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by simp only [EnvStateITree.ρ_stepTo, SemEnv.getVar_setVar, ↓reduceIte]; rfl⟩
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    refine ⟨(h₁.preserves_semWF (h₀.preserves_semWF hwf)).set_sym _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by simp only [EnvStateITree.ρ_stepTo, SemEnv.getVar_setVar, ↓reduceIte]; rfl⟩

theorem EvalRvalEnvI.preserves_semWF {E : Effect} {m : SymMode} {S S' : EnvStateITree E}
    {rv : Rval} {v : Val} (h : EvalRvalEnvI m S rv v S') (hwf : S.SemWF) : S'.SemWF :=
  (h.preserves_semWF_and_sym_bound hwf).1

theorem CopyValEnvI.toCopyVal {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    {ρ' : SemEnv E} (h : CopyValEnvI m S v v' ρ') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar _ l => exact .scalar l
  | rawPtr _ bi off τ => exact .rawPtr bi off τ
  | sharedBorrow _ ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh _ hcopy => exact .sym hm hfresh hcopy

theorem EvalOpEnvI.toEvalOp {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E} {op : Operand}
    {v : Val} (h : EvalOpEnvI m S₀ op v S₁) : EvalOp m S₀.Ω op v S₁.Ω := by
  induction h with
  | move hres hlook hmove hupd hsize => exact .move hres hlook hmove hupd hsize
  | copy hread hcopy => exact .copy hread hcopy.toCopyVal
  | const c => exact .const c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalRvalEnvI.toEvalRval {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E} {rv : Rval}
    {v : Val} (h : EvalRvalEnvI m S₀ rv v S₁) : EvalRval m S₀.Ω rv v S₁.Ω := by
  cases h with
  | op heval => exact .op heval.toEvalOp
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty => exact .mutBorrow hres hlook hvalid hfresh hupd hsize hty
  | sharedBorrow hres hlook hvalid hloan hupd huniq => exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd => exact .reservedBorrow hres hlook hvalid hloan hupd
  | unOpNeg heval => exact .unOpNeg heval.toEvalOp
  | unOpNot heval => exact .unOpNot heval.toEvalOp
  | binOpAdd h₀ h₁ => exact .binOpAdd h₀.toEvalOp h₁.toEvalOp
  | binOpSub h₀ h₁ => exact .binOpSub h₀.toEvalOp h₁.toEvalOp
  | binOpMul h₀ h₁ => exact .binOpMul h₀.toEvalOp h₁.toEvalOp
  | binOpLe h₀ h₁ => exact .binOpLe h₀.toEvalOp h₁.toEvalOp
  | binOpEq h₀ h₁ => exact .binOpEq h₀.toEvalOp h₁.toEvalOp
  | unOpNegSym hm heval hfresh => exact .unOpNegSym hm heval.toEvalOp hfresh
  | unOpNotSym hm heval hfresh => exact .unOpNotSym hm heval.toEvalOp hfresh
  | binOpArithSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpArithSym hm hbop h₀.toEvalOp h₁.toEvalOp hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpCmpSym hm hbop h₀.toEvalOp h₁.toEvalOp hv₀ hv₁ hsym hfresh

theorem EvalArgsEnvI.toEvalArgs {E : Effect} {m : SymMode} {S₀ S₁ : EnvStateITree E}
    {ops : List Operand} {vs : List Val} (h : EvalArgsEnvI m S₀ ops vs S₁) :
    EvalArgs m S₀.Ω ops vs S₁.Ω := by
  induction h with
  | nil _ => exact .nil _
  | cons hhead _ ih => exact .cons hhead.toEvalOp ih

theorem CopyVal.exists_envI_of_sym {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    (h : CopyVal m S.Ω v v')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ dv, S.ρ.getVar (.sym σ) = some dv) :
    ∃ ρ', CopyValEnvI m S v v' ρ' := by
  generalize hΩ : S.Ω = Ω at h
  induction h generalizing S with
  | scalar l => exact ⟨S.ρ, .scalar S l⟩
  | rawPtr bi off τ => exact ⟨S.ρ, .rawPtr S bi off τ⟩
  | sharedBorrow ℓ τ => exact ⟨S.ρ, .sharedBorrow S ℓ τ⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', .sharedLoan h'⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', by first | exact .sumLeft h' | exact .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, h₀⟩ := ih₀ (fun σ hc => hsym σ (by simp [Val.containsSym, hc])) hΩ
    obtain ⟨ρ₂, h₁⟩ := ih₁ (S := S.stepTo S.Ω ρ₁)
      (fun σ hc => h₀.sym_bound_and_lookup.1 σ (hsym σ (by simp [Val.containsSym, hc]))) hΩ
    exact ⟨ρ₂, .pair h₀ h₁ hdisj⟩
  | @sym σ σ' τ hm hfresh hcopy =>
    subst hΩ
    obtain ⟨dv, hlook_ρ⟩ := hsym σ (by simp [Val.containsSym])
    exact ⟨S.ρ.setVar (.sym σ') dv, .sym hm hfresh hlook_ρ hcopy⟩

theorem CopyVal.exists_envI {E : Effect} {m : SymMode} {S : EnvStateITree E} {v v' : Val}
    (h : CopyVal m S.Ω v v') (hwf : S.SemWF)
    (hcon : ∀ σ, v.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ) :
    ∃ ρ', CopyValEnvI m S v v' ρ' :=
  h.exists_envI_of_sym (fun σ hc => hwf.sym_bound σ (hcon σ hc))

theorem EvalOp.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {op : Operand} {v : Val} (h : EvalOp m S₀.Ω op v Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalOpEnvI m S₀ op v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | move hres hlook hvalid hupd hsize =>
    subst hΩ₀; exact ⟨S₀.ρ, .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    subst hΩ₀
    cases hread with
    | mk hres hlook hsize =>
      obtain ⟨ρ', hcopy'⟩ := hcopy.exists_envI hwf
        (fun _ hc hf => hf (EnvStateITree.containsSym_of_lookup hlook hc))
      exact ⟨ρ', .copy (.mk hres hlook hsize) hcopy'⟩
  | const l =>
    subst hΩ₀; exact ⟨S₀.ρ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumLeft h'⟩
  | sumRight _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, he₀⟩ := ih₀ hwf hΩ₀
    obtain ⟨ρ₂, he₁⟩ := ih₁ (he₀.preserves_semWF hwf) rfl
    exact ⟨ρ₂, .pair he₀ he₁ hdisj⟩

theorem EvalRval.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {rv : Rval} {v : Val} (h : EvalRval m S₀.Ω rv v Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalRvalEnvI m S₀ rv v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  cases h with
  | op hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .op h'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    subst hΩ₀; exact ⟨S₀.ρ, .mutBorrow hres hlook hvalid hfresh hupd hsize hty⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    subst hΩ₀; exact ⟨S₀.ρ, .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    subst hΩ₀; exact ⟨S₀.ρ, .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .unOpNeg h'⟩
  | unOpNot hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_envI hwf; exact ⟨ρ₁, .unOpNot h'⟩
  | binOpAdd h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpAdd e₀ e₁⟩
  | binOpSub h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpSub e₀ e₁⟩
  | binOpMul h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpMul e₀ e₁⟩
  | binOpLe h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpLe e₀ e₁⟩
  | binOpEq h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf); exact ⟨ρ₂, .binOpEq e₀ e₁⟩
  | unOpNegSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_envI hwf; exact ⟨_, .unOpNegSym hm e hfresh⟩
  | unOpNotSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_envI hwf; exact ⟨_, .unOpNotSym hm e hfresh⟩
  | binOpArithSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf)
    obtain ⟨dv₀?, ev₀⟩ := EvalValData.exists_of_isIntOrSymInt ρ₁.vars hv₀
    obtain ⟨dv₁?, ev₁⟩ := EvalValData.exists_of_isIntOrSymInt ρ₂.vars hv₁
    exact ⟨_, .binOpArithSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩
  | binOpCmpSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_envI hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_envI (e₀.preserves_semWF hwf)
    obtain ⟨dv₀?, ev₀⟩ := EvalValData.exists_of_isIntOrSymInt ρ₁.vars hv₀
    obtain ⟨dv₁?, ev₁⟩ := EvalValData.exists_of_isIntOrSymInt ρ₂.vars hv₁
    exact ⟨_, .binOpCmpSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩

theorem EvalArgs.exists_envI {E : Effect} {m : SymMode} {S₀ : EnvStateITree E} {Ω₁ : State}
    {ops : List Operand} {vs : List Val} (h : EvalArgs m S₀.Ω ops vs Ω₁) (hwf : S₀.SemWF) :
    ∃ ρ₁, EvalArgsEnvI m S₀ ops vs (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | nil _ => subst hΩ₀; exact ⟨S₀.ρ, .nil S₀⟩
  | cons hhead _ ih =>
    subst hΩ₀
    obtain ⟨ρ₁, hh⟩ := hhead.exists_envI hwf
    obtain ⟨ρ₂, ht⟩ := ih (hh.preserves_semWF hwf) rfl
    exact ⟨ρ₂, .cons hh ht⟩

/-! ## 3. ITree Translation Helpers & Reorganization (`ReorgITreeM`, `ReorgITree`) -/

/-- Translate a place `p` into a `SemEnv E` computation returning a `DataVal`. -/
def translatePlaceITree {E : Effect} (Ω : State) :
    Place → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .var x _ => fun ρ =>
    match ρ.getVar (.prog x) with
    | some dv => .ret dv
    | none => ITree.panic
  | .deref p => translatePlaceITree Ω p
  | .proj p .fst => fun ρ =>
    ITree.bind (translatePlaceITree Ω p ρ) (fun | .pair a _ => .ret a | _ => ITree.panic)
  | .proj p .snd => fun ρ =>
    ITree.bind (translatePlaceITree Ω p ρ) (fun | .pair _ b => .ret b | _ => ITree.panic)
  | .proj p .left => fun ρ =>
    match readPlace? Ω .imm (.proj p .left) with
    | some v =>
      match v.stripLoans with
      | .sym σ _ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic
      | _ => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inl a => .ret a | _ => ITree.panic)
    | none => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inl a => .ret a | _ => ITree.panic)
  | .proj p .right => fun ρ =>
    match readPlace? Ω .imm (.proj p .right) with
    | some v =>
      match v.stripLoans with
      | .sym σ _ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic
      | _ => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inr b => .ret b | _ => ITree.panic)
    | none => ITree.bind (translatePlaceITree Ω p ρ) (fun | .inr b => .ret b | _ => ITree.panic)

/-- Build the updated `DataVal` reader for the root variable of `p` when assigning `m_v` to `p`. -/
def translatePlaceUpdateITree {E : Effect} (Ω : State) :
    Place → (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) →
      (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
  | .var _ _, m_v => m_v
  | .deref p, m_v => translatePlaceUpdateITree Ω p m_v
  | .proj p .fst, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun v_new =>
        ITree.bind (translatePlaceITree Ω p ρ) fun
          | .pair _ b => .ret (.pair v_new b)
          | _ => ITree.panic)
  | .proj p .snd, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun v_new =>
        ITree.bind (translatePlaceITree Ω p ρ) fun
          | .pair a _ => .ret (.pair a v_new)
          | _ => ITree.panic)
  | .proj p .left, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun dv => .ret (.inl dv))
  | .proj p .right, m_v =>
    translatePlaceUpdateITree Ω p (fun ρ =>
      ITree.bind (m_v ρ) fun dv => .ret (.inr dv))

/-- Translate an operand `op` to a `SemEnv E` computation returning a `DataVal`. -/
def translateOperandITree {E : Effect} (Ω : State) :
    Operand → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .move p => translatePlaceITree Ω p
  | .copy p => translatePlaceITree Ω p
  | .lit l => fun _ => .ret (.lit (evalLitData l))
  | .left op _ => fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun dv => .ret (.inl dv)
  | .right op _ => fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun dv => .ret (.inr dv)
  | .pair op₀ op₁ => fun ρ =>
    ITree.bind (translateOperandITree Ω op₀ ρ) fun dv₀ =>
      ITree.bind (translateOperandITree Ω op₁ ρ) fun dv₁ =>
        .ret (.pair dv₀ dv₁)

/-- Translate an assignable rvalue `rv` to a `SemEnv E` computation returning a `DataVal`,
    emitting `ITree.ub` when pure operator evaluation returns `none`. -/
def translateRvalITree {E : Effect} (Ω : State) :
    Rval → SemEnv E → ITree (BaseE ⊕ₑ E) DataVal
  | .op op => translateOperandITree Ω op
  | .unop uop op => fun ρ =>
    ITree.bind (translateOperandITree Ω op ρ) fun dv =>
      match evalUnOpData (translateUnOpI uop) dv with
      | some dv' => .ret dv'
      | none => ITree.ub
  | .binop bop op₀ op₁ => fun ρ =>
    ITree.bind (translateOperandITree Ω op₀ ρ) fun dv₀ =>
      ITree.bind (translateOperandITree Ω op₁ ρ) fun dv₁ =>
        match evalBinOpData (translateBinOpI bop) dv₀ dv₁ with
        | some dv' => .ret dv'
        | none => ITree.ub
  | .mutBorrow p => translatePlaceITree Ω p
  | .sharedBorrow p => translatePlaceITree Ω p
  | .reservedBorrow p => translatePlaceITree Ω p
  | .rawPtr p => translatePlaceITree Ω p

/-- Continuation transformer for `ReorgITreeM.endMutBorrow` (0 `.later`s). -/
def applyReorgEndMutITree {E : Effect} {R : Type} (Ω : State) (h_loan h_borrow : Hole)
    (k : ContITree E R) : ContITree E R :=
  match holeToITreeState Ω h_borrow with
  | none => k
  | some m_v =>
    match h_loan.root with
    | .abs absId _ =>
      match Ω.findAbs? absId, Ω.lookup h_loan, Ω.lookup h_borrow with
      | some A, some (.loanMut ℓ τ), some (.borrowMut _ v) =>
        match Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
        | some Ω₁ =>
          match Ω₁.update h_loan v with
          | some Ω' =>
            match Ω'.findAbs? absId with
            | some A' =>
              fun ρ =>
                match ρ.getBack absId with
                | some backA =>
                  ITree.bind (m_v ρ) fun dv_v =>
                    let back' : BackClosure E := fun remVals =>
                      let remTable := A'.loansMutData.zip remVals
                      let fullTable := ((ℓ, eraseTyData τ), dv_v) :: remTable
                      let fullArgs := A.loansMutData.map (lookupLoanDataVal fullTable)
                      backA fullArgs
                    k (ρ.setBack absId back')
                | none => ITree.panic
            | none => k
          | none => k
        | none => k
      | _, _, _ => k
    | _ =>
      match holeUpdateITree h_loan m_v with
      | some (id_root, m_upd) =>
        fun ρ => ITree.bind (m_upd ρ) fun dv_upd => k (ρ.setVar (identKey id_root) dv_upd)
      | none => k

/-- Continuation transformer for `ReorgITreeM.endSharedLoan` (no-op on ITree continuations). -/
def applyReorgEndShrLoanITree {E : Effect} {R : Type} (_ : State) (_ : Hole)
    (k : ContITree E R) : ContITree E R := k

/-- Continuation transformer for `ReorgITreeM.expandPair` (`σ ↦ (σ₀, σ₁)` at hole `h`). -/
def applyReorgExpandPairITree {E : Effect} {R : Type} (Ω : State) (h : Hole)
    (σ₀ σ₁ : SymId) (k : ContITree E R) : ContITree E R :=
  let m_h : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
    (holeToITreeState Ω h).getD (fun _ => .ret (.lit .unit))
  fun ρ =>
    ITree.bind (m_h ρ) fun
      | .pair dv₀ dv₁ => k ((ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁)
      | _ => ITree.panic

/-- Relational helper binding `.anon u` for each released `.borrowShr ℓ τ` in `shrPairs`. -/
inductive BindShrReleasesITree {E : Effect} {R : Type} (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → ContITree E R → ContITree E R → Prop where
  | nil (k : ContITree E R) :
      BindShrReleasesITree Ω_rem [] k k
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {k k_rest : ContITree E R} {m_shr : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
      (he : TranslateValITree Ω_rem (.borrowShr ℓ τ) m_shr)
      (hrest : BindShrReleasesITree Ω_rem rest k k_rest) :
      BindShrReleasesITree Ω_rem ((u, ℓ, τ) :: rest) k
        (fun ρ => ITree.bind (m_shr ρ) fun dv => k_rest (ρ.setVar (.anon u) dv))

/-- Bind each released mutable-borrow pair `(u, σ, τ)` at index `j` to `outVals[j]?.getD (defaultDataVal τ)`. -/
def bindEndAbsPairs {E : Effect} (outVals : List DataVal) :
    List (Unnamed × SymId × Ty) → Nat → SemEnv E → SemEnv E
  | [], _, ρ => ρ
  | (u, σ, τ) :: rest, j, ρ =>
    let dv := outVals[j]?.getD (defaultDataVal τ)
    bindEndAbsPairs outVals rest (j + 1) ((ρ.setVar (.sym σ) dv).setVar (.anon u) dv)

/-- Continuation transformer for `ReorgITreeM.endAbstraction` (0 `.later`s):
    calls `backA []` and binds `.sym σ` and `.anon u` to `outVals[j]?.getD (defaultDataVal τ)`
    around `k_shr`. -/
def applyReorgEndAbsITree {E : Effect} {R : Type} (A : RegionAbs)
    (pairs : List (Unnamed × SymId × Ty)) (k_shr : ContITree E R) : ContITree E R :=
  fun ρ =>
    match ρ.getBack A.absId with
    | some backA =>
      ITree.bind (backA []) fun outVals =>
        k_shr (bindEndAbsPairs outVals pairs 0 ρ)
    | none => ITree.panic

/-- Continuation-free core of `ReorgITreeM` over `State` alone. -/
inductive ReorgCoreI (m : SymMode) : State → State → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgCoreI m Ω Ω'
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgCoreI m Ω Ω'
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgCoreI m Ω Ω'
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgCoreI m Ω Ω'
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgCoreI m Ω Ω'
  | endAbstraction {Ω Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgCoreI m Ω Ω'
  | seq {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : ReorgCoreI m Ω₀ Ω₁) (h₂ : ReorgCoreI m Ω₁ Ω₂) :
      ReorgCoreI m Ω₀ Ω₂
  | none {Ω : State} :
      ReorgCoreI m Ω Ω

/-- Mode-indexed state reorganization `ReorgITreeM m Ω Ω' k k_out` with ITree continuation transformation. -/
inductive ReorgITreeM {E : Effect} {R : Type} (m : SymMode) :
    State → State → ContITree E R → ContITree E R → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgITreeM m Ω Ω' k (applyReorgEndMutITree Ω h_loan h_borrow k)
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      {k : ContITree E R}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgITreeM m Ω Ω' k k
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : ContITree E R}
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgITreeM m Ω Ω' k (applyReorgEndShrLoanITree Ω h k)
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : ContITree E R}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgITreeM m Ω Ω' k k
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgITreeM m Ω Ω' k (applyReorgExpandPairITree Ω h σ₀ σ₁ k)
  | endAbstraction {Ω Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {k k_shr : ContITree E R}
      (hm : m = .llbcPlus ∨ m = .llbcSharp) (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgITreeM m Ω Ω' k (applyReorgEndAbsITree A pairs k_shr)
  | seq {Ω₀ Ω₁ Ω₂ : State} {k k₁ k₂ : ContITree E R}
      (h₁ : ReorgITreeM m Ω₀ Ω₁ k₁ k₂) (h₂ : ReorgITreeM m Ω₁ Ω₂ k k₁) :
      ReorgITreeM m Ω₀ Ω₂ k k₂
  | none {Ω : State} {k : ContITree E R} :
      ReorgITreeM m Ω Ω k k
  | congr {Ω₀ Ω₁ : State} {k k_out k_out' : ContITree E R}
      (h : ReorgITreeM m Ω₀ Ω₁ k k_out) (heq : ∀ ρ, k_out' ρ = k_out ρ) :
      ReorgITreeM m Ω₀ Ω₁ k k_out'

/-- `LLBC#` specialization of `ReorgITreeM`. -/
abbrev ReorgITree {E : Effect} {R : Type} :
    State → State → ContITree E R → ContITree E R → Prop :=
  ReorgITreeM .llbcSharp

theorem ReorgITreeM.toCoreI {E : Effect} {R : Type} {m : SymMode} {Ω Ω' : State}
    {k e : ContITree E R} (h : ReorgITreeM m Ω Ω' k e) : ReorgCoreI m Ω Ω' := by
  induction h with
  | endMutBorrow hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty =>
    exact .endMutBorrow hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty
  | endSharedReservedBorrow hlook hv hnb hna hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnb hna hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres huniq
  | activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht =>
    exact .activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht
  | expandPair hm hlook hf₀ hf₁ hne hupd huniq =>
    exact .expandPair hm hlook hf₀ hf₁ hne hupd huniq
  | endAbstraction hm hA hrel _ huniq => exact .endAbstraction hm hA hrel huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none
  | congr _ _ ih => exact ih

/-! ## 4. ITree Statement Evaluation & `BorrowChecksITree` (`SymEvalStmtITree`) -/

private theorem itree_map_eq_bind {E : Effect.{u}} {X Y : Type u} (g : X → Y) (s : ITree E X) :
    (g <$> s) = ITree.bind s (fun y => .ret (g y)) := rfl

theorem loopAux_hom {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, Sum.map g h <$> body₁ a = body₂ (g a))
    (t : ITree E (A₁ ⊕ B₁)) :
    h <$> ITree.loopAux body₁ t = ITree.loopAux body₂ (Sum.map g h <$> t) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r =>
      cases r with
      | inl a' =>
        simp [itree_map_eq_bind, ITree.loop]
        rw [← hstep a']
        simpa [itree_map_eq_bind] using ih (body₁ a')
      | inr b => simp [itree_map_eq_bind]
    | later t' =>
      simp [itree_map_eq_bind]
      simpa [itree_map_eq_bind] using ih t'
    | vis i k =>
      simp [itree_map_eq_bind]
      funext o
      simpa [itree_map_eq_bind] using ih (k o)

theorem loop_hom {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, Sum.map g h <$> body₁ a = body₂ (g a)) (a₀ : A₁) :
    h <$> ITree.loop body₁ a₀ = ITree.loop body₂ (g a₀) := by
  rw [ITree.loop, ITree.loop, loopAux_hom g h body₁ body₂ hstep (body₁ a₀), hstep a₀]

theorem loop_hom_bind {E : Effect.{u}} {A₁ A₂ B₁ B₂ : Type u}
    (g : A₁ → A₂) (h : B₁ → B₂)
    (body₁ : A₁ → ITree E (A₁ ⊕ B₁)) (body₂ : A₂ → ITree E (A₂ ⊕ B₂))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = body₂ (g a)) (a₀ : A₁) :
    ITree.bind (ITree.loop body₁ a₀) (fun b => .ret (h b)) = ITree.loop body₂ (g a₀) :=
  loop_hom g h body₁ body₂ hstep a₀

private theorem DataEnv.lookup?_eq_some_of_unique_mem (ρ : DataEnv) {k : VarKey} {dv : DataVal}
    (hmem : (k, dv) ∈ ρ) (huniq : ∀ dv', (k, dv') ∈ ρ → dv' = dv) :
    ρ.lookup? k = some dv := by
  induction ρ with
  | nil => cases hmem
  | cons hd _ ih =>
    rcases hd with ⟨k', dv'⟩
    simp only [DataEnv.lookup?]
    by_cases he : k' = k
    · subst he; simp [huniq dv' List.mem_cons_self]
    · simp only [he, ↓reduceIte]
      rcases List.mem_cons.mp hmem with ⟨_, _⟩ | htl
      · subst_vars; exact absurd rfl he
      · exact ih htl (fun dv'' h => huniq dv'' (List.mem_cons_of_mem _ h))

private theorem DataEnv.lookup?_eq_none_of_not_mem (ρ : DataEnv) {k : VarKey}
    (hnot : ∀ dv, (k, dv) ∉ ρ) :
    ρ.lookup? k = none := by
  induction ρ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k', dv'⟩
    simp only [DataEnv.lookup?]
    have hne : k' ≠ k := fun he => hnot dv' (he ▸ List.mem_cons_self)
    simp only [hne, ↓reduceIte]
    exact ih (fun dv'' h => hnot dv'' (List.mem_cons_of_mem _ h))

private theorem BackEnv.lookup?_eq_some_of_unique_mem {E : Effect} (β : BackEnv E)
    {a : AbsId} {b : BackClosure E}
    (hmem : (a, b) ∈ β) (huniq : ∀ b', (a, b') ∈ β → b' = b) :
    β.lookup? a = some b := by
  induction β with
  | nil => cases hmem
  | cons hd _ ih =>
    rcases hd with ⟨a', b'⟩
    simp only [BackEnv.lookup?]
    by_cases he : a' = a
    · subst he; simp [huniq b' List.mem_cons_self]
    · simp only [he, ↓reduceIte]
      rcases List.mem_cons.mp hmem with ⟨_, _⟩ | htl
      · subst_vars; exact absurd rfl he
      · exact ih htl (fun b'' h => huniq b'' (List.mem_cons_of_mem _ h))

private theorem BackEnv.lookup?_eq_none_of_not_mem {E : Effect} (β : BackEnv E) {a : AbsId}
    (hnot : ∀ b, (a, b) ∉ β) :
    β.lookup? a = none := by
  induction β with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨a', b'⟩
    simp only [BackEnv.lookup?]
    have hne : a' ≠ a := fun he => hnot b' (he ▸ List.mem_cons_self)
    simp only [hne, ↓reduceIte]
    exact ih (fun b'' h => hnot b'' (List.mem_cons_of_mem _ h))

/-- Canonical live variable/symbolic bindings of `ρ` restricted to state `Ω`. -/
def SemEnv.restrictDataVars {E : Effect} (Ω : State) (ρ : SemEnv E) : DataEnv :=
  ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
    if v.isBot = Bool.false then
      (ρ.getVar (identKey id)).map (fun dv => (identKey id, dv))
    else none) ++
  (Ω.allSymsI.eraseDups.filterMap fun σ =>
    (ρ.getVar (.sym σ)).map (fun dv => (.sym σ, dv)))

/-- Canonical live backward-closure bindings of `ρ` restricted to `Ω.abs`. -/
def SemEnv.restrictBacks {E : Effect} (Ω : State) (ρ : SemEnv E) : BackEnv E :=
  (Ω.abs.map RegionAbs.absId).eraseDups.filterMap fun absId =>
    (ρ.getBack absId).map (fun b => (absId, b))

/-- Canonicalize `ρ : SemEnv E` to the live variables, symbolic IDs, and abstractions of `Ω`. -/
def SemEnv.restrictToState {E : Effect} (Ω : State) (ρ : SemEnv E) : SemEnv E :=
  { vars := SemEnv.restrictDataVars Ω ρ
    backs := SemEnv.restrictBacks Ω ρ }

@[simp]
theorem SemEnv.getVar_restrictToState_ident {E : Effect} (Ω : State) (ρ : SemEnv E)
    {id : Ident} {v : Val} (hid : Ω id = some v) (hnb : v.isBot = Bool.false) :
    (ρ.restrictToState Ω).getVar (identKey id) = ρ.getVar (identKey id) := by
  have hmem_toList : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
  cases hval : ρ.getVar (identKey id) with
  | none =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    apply DataEnv.lookup?_eq_none_of_not_mem
    intro dv hmem
    rcases List.mem_append.mp hmem with h₁ | h₂
    · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
      split at hfm <;> try cases hfm
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨dv₀, hgv, hid', _⟩
      obtain rfl := identKey_inj.mp hid'
      rw [hval] at hgv; cases hgv
    · rcases List.mem_filterMap.mp h₂ with ⟨σ, _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, _, hkey, _⟩
      exact identKey_ne_sym id σ hkey.symm
  | some dv =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    refine DataEnv.lookup?_eq_some_of_unique_mem _ (List.mem_append_left _ ?_) ?_
    · refine List.mem_filterMap.mpr ⟨(id, v), hmem_toList, ?_⟩
      simp [hnb, hval]
    · intro dv' hmem
      rcases List.mem_append.mp hmem with h₁ | h₂
      · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
        split at hfm <;> try cases hfm
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨dv₀, hgv, hid', rfl⟩
        obtain rfl := identKey_inj.mp hid'
        rw [hval] at hgv; exact (Option.some.inj hgv).symm
      · rcases List.mem_filterMap.mp h₂ with ⟨σ, _, hfm⟩
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, hkey, _⟩
        exact absurd hkey.symm (identKey_ne_sym id σ)

@[simp]
theorem SemEnv.getVar_restrictToState_sym {E : Effect} (Ω : State) (ρ : SemEnv E)
    {σ : SymId} (hsym : Ω.containsSym σ) :
    (ρ.restrictToState Ω).getVar (.sym σ) = ρ.getVar (.sym σ) := by
  have hmem : σ ∈ Ω.allSymsI.eraseDups := by
    rw [List.mem_eraseDups]
    exact State.containsSym_iff_mem_allSymsI.mp hsym
  cases hval : ρ.getVar (.sym σ) with
  | none =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    apply DataEnv.lookup?_eq_none_of_not_mem
    intro dv hm
    rcases List.mem_append.mp hm with h₁ | h₂
    · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
      split at hfm <;> try cases hfm
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, _, hkey, _⟩
      exact identKey_ne_sym id' σ hkey
    · rcases List.mem_filterMap.mp h₂ with ⟨σ', _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨dv₀, hgv, hσ', _⟩
      cases hσ'; rw [hval] at hgv; cases hgv
  | some dv =>
    dsimp only [SemEnv.getVar] at hval
    dsimp only [SemEnv.getVar, SemEnv.restrictToState, SemEnv.restrictDataVars]
    refine DataEnv.lookup?_eq_some_of_unique_mem _ (List.mem_append_right _ ?_) ?_
    · refine List.mem_filterMap.mpr ⟨σ, hmem, ?_⟩
      simp [hval]
    · intro dv' hm
      rcases List.mem_append.mp hm with h₁ | h₂
      · rcases List.mem_filterMap.mp h₁ with ⟨⟨id', v'⟩, _, hfm⟩
        split at hfm <;> try cases hfm
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, hkey, _⟩
        exact absurd hkey (identKey_ne_sym id' σ)
      · rcases List.mem_filterMap.mp h₂ with ⟨σ', _, hfm⟩
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
        rcases hfm with ⟨dv₀, hgv, hσ', rfl⟩
        cases hσ'; rw [hval] at hgv; exact (Option.some.inj hgv).symm

@[simp]
theorem SemEnv.getBack_restrictToState {E : Effect} (Ω : State) (ρ : SemEnv E)
    {A : RegionAbs} (hA : A ∈ Ω.abs) :
    (ρ.restrictToState Ω).getBack A.absId = ρ.getBack A.absId := by
  have hmem : A.absId ∈ (Ω.abs.map RegionAbs.absId).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem hA
  cases hval : ρ.getBack A.absId with
  | none =>
    dsimp only [SemEnv.getBack] at hval
    dsimp only [SemEnv.getBack, SemEnv.restrictToState, SemEnv.restrictBacks]
    apply BackEnv.lookup?_eq_none_of_not_mem
    intro b hm
    rcases List.mem_filterMap.mp hm with ⟨a', _, hfm⟩
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
    rcases hfm with ⟨_, hgb, ha', _⟩
    rw [ha', hval] at hgb; cases hgb
  | some b =>
    dsimp only [SemEnv.getBack] at hval
    dsimp only [SemEnv.getBack, SemEnv.restrictToState, SemEnv.restrictBacks]
    refine BackEnv.lookup?_eq_some_of_unique_mem _ ?_ ?_
    · refine List.mem_filterMap.mpr ⟨A.absId, hmem, ?_⟩
      simp [hval]
    · intro b' hm
      rcases List.mem_filterMap.mp hm with ⟨a', _, hfm⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      rcases hfm with ⟨_, hgb, ha', rfl⟩
      rw [ha', hval] at hgb; exact (Option.some.inj hgb).symm

private theorem list_filterMap_congr {α β : Type _} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filterMap_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem SemEnv.restrictToState_eq_of_live_agree {E : Effect} (Ω : State) (ρ₁ ρ₂ : SemEnv E)
    (hvars : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ₁.getVar (identKey id) = ρ₂.getVar (identKey id))
    (hsyms : ∀ σ, Ω.containsSym σ → ρ₁.getVar (.sym σ) = ρ₂.getVar (.sym σ))
    (hbacks : ∀ A ∈ Ω.abs, ρ₁.getBack A.absId = ρ₂.getBack A.absId) :
    ρ₁.restrictToState Ω = ρ₂.restrictToState Ω := by
  dsimp only [SemEnv.restrictToState, SemEnv.restrictDataVars, SemEnv.restrictBacks]
  congr 1
  · congr 1
    · refine list_filterMap_congr _ fun ⟨id, v⟩ hmem => ?_
      have hid : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      by_cases hnb : v.isBot = Bool.false
      · simp [hnb, hvars id v hid hnb]
      · simp [hnb]
    · refine list_filterMap_congr _ fun σ hmem => ?_
      rw [List.mem_eraseDups] at hmem
      have hsym : Ω.containsSym σ := State.containsSym_iff_mem_allSymsI.mpr hmem
      simp [hsyms σ hsym]
  · refine list_filterMap_congr _ fun a hmem => ?_
    rw [List.mem_eraseDups, List.mem_map] at hmem
    rcases hmem with ⟨A, hA, rfl⟩
    simp [hbacks A hA]

@[simp]
theorem SemEnv.restrictToState_idem {E : Effect} (Ω : State) (ρ : SemEnv E) :
    (ρ.restrictToState Ω).restrictToState Ω = ρ.restrictToState Ω :=
  SemEnv.restrictToState_eq_of_live_agree Ω _ _
    (fun _ _ hid hnb => SemEnv.getVar_restrictToState_ident Ω ρ hid hnb)
    (fun _ hsym => SemEnv.getVar_restrictToState_sym Ω ρ hsym)
    (fun _ hA => SemEnv.getBack_restrictToState Ω ρ hA)

/-- Construct the ITree loop continuation transformer: iterates `e_body` via `ITree.loop`,
    then dispatches exit `(j, ρ_exit)` to `K_exit[j]?`. -/
def buildLoopITree {E : Effect} {R : Type}
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R)) : ContITree E R :=
  fun ρ =>
    ITree.bind (ITree.loop e_body ρ) fun
      | (j, ρ_exit) =>
        match K_exit[j]? with
        | some k_j => k_j ρ_exit
        | none => ITree.panic

/-- Continuation transformer for `SymEvalStmtITree.assign` (`p := rv`, saving `v_p` into `.anon u`). -/
def applyAssignITree {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) (k : ContITree E R) : ContITree E R :=
  let k_eval : ContITree E R := fun ρ =>
    ITree.bind (translateRvalITree Ω rv ρ) fun dv_rv =>
      let k_upd : ContITree E R := fun ρ_sym =>
        ITree.bind (translatePlaceUpdateITree Ω p (fun _ => .ret dv_rv) ρ_sym) fun dv_upd =>
          k (ρ_sym.setVar (.prog p.rootVar) dv_upd)
      match rv with
      | .op _ | .unop _ _ | .binop _ _ _ => bindValSymsValITree v dv_rv k_upd ρ
      | _ => k_upd ρ
  if v_p.isBot then k_eval
  else fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun dv_p => k_eval (ρ.setVar (.anon u) dv_p)

/-- Evaluate an operand argument list left-to-right in `SemEnv E` into `List DataVal`. -/
def EvalArgsListITree {E : Effect} (Ω : State) :
    List Operand → SemEnv E → ITree (BaseE ⊕ₑ E) (List DataVal)
  | [], _ => .ret []
  | op :: ops, ρ =>
    ITree.bind (translateOperandITree Ω op ρ) fun dv =>
      ITree.bind (EvalArgsListITree Ω ops ρ) fun dvs =>
        .ret (dv :: dvs)

/-- Bind trivial default backward closures for each region abstraction in `As`
    when the callee has no mutable borrows in its signature. -/
def bindDefaultCallBacks {E : Effect} : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | A :: As, ρ =>
    let back : BackClosure E := fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)
    bindDefaultCallBacks As (ρ.setBack A.absId back)

/-- Bind each returned `BackClosure E` in `backs` to the corresponding region abstraction in `As`. -/
def bindCallBacks {E : Effect} :
    List RegionAbs → List (BackClosure E) → SemEnv E → Option (SemEnv E)
  | [], [], ρ => some ρ
  | A :: As, b :: bs, ρ => bindCallBacks As bs (ρ.setBack A.absId b)
  | _, _, _ => none

/-- Continuation transformer for `SymEvalStmtITree.callSymbolic` (`dest := fnName(args)`),
    introducing exactly one `ITree.later (fnSem argVals)` tick. -/
def applyCallSymbolicITree {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R) :
    ContITree E R :=
  let k_call : ContITree E R := fun ρ =>
    ITree.bind (EvalArgsListITree Ω args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some fnSem =>
        ITree.bind (ITree.later (fnSem argVals)) fun (dv_ret, backs) =>
          let runCont (ρ_backs : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
            bindValSymsValITree (v_out.expandShrLoans As) dv_ret
              (fun ρ_sym =>
                ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                  fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
              ρ_backs
          if fd.hasMutSignature then
            match bindCallBacks As backs ρ with
            | some ρ_backs => runCont ρ_backs
            | none => ITree.panic
          else
            runCont (bindDefaultCallBacks As ρ)
  if v_p.isBot then k_call
  else fun ρ => ITree.bind (translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p)

mutual

/-- Symbolic multi-path statement evaluation `prog; fnEnv ⊢ Ω ⊢ s ⇝ (S, K) ⇓ k`. -/
inductive SymEvalStmtITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, State → Stmt → List (Outcome × State) → List (ContITree E R) → ContITree E R → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀) (heval : SymEvalStmtITree prog fnEnv Ω₁ s S K k₁) :
      SymEvalStmtITree prog fnEnv Ω₀ s S K k₀
  | skip (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .skip [(.unit, Ω)] [k] k
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {R : Type}
      {K₀ K : List (ContITree E R)} {k₀ : ContITree E R}
      (heval₀ : SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ k₀) (hcont : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
      SymEvalStmtITree prog fnEnv Ω (.seq s₀ s₁) S K k₀
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R} (hcond : EvalOp .llbcSharp Ω op .true Ω')
      (heval : SymEvalStmtITree prog fnEnv Ω' s₀ S K k) (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) S K k
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R} (hcond : EvalOp .llbcSharp Ω op .false Ω')
      (heval : SymEvalStmtITree prog fnEnv Ω' s₁ S K k) (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) S K k
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
      (heval₁ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .false) s₁ S₁ K₁ k₁)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) (heval : SymEvalStmtITree prog fnEnv Ω s S K k) :
      SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) S K k
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ k₀)
      (heval₁ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ k₁) :
      SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub)
  | output {Ω : State} {p : Place} {v v' : Val} {R : Type} {k : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmtITree prog fnEnv Ω (.output p) [(.unit, Ω)] [k] k
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) (htys_rv : Ω.envTypesPreserved Ω' = Bool.true := by decide)
      (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω' v_p) = eraseTyData p.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      SymEvalStmtITree prog fnEnv Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (applyAssignITree Ω p rv v v_p u k)
  | ret (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .ret [(.ret, Ω)] [k] k
  | panic (Ω : State) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω .panic [(.panic, Ω)] [k] (fun _ => ITree.panic)
  | brk (Ω : State) (i : Nat) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω (.brk i) [(.brk i, Ω)] [k] k
  | cont (Ω : State) (i : Nat) {R : Type} (k : ContITree E R) : SymEvalStmtITree prog fnEnv Ω (.cont i) [(.cont i, Ω)] [k] k
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {R : Type}
      {K_body K : List (ContITree E R)} {k_body : ContITree E R}
      (hbody : SymEvalStmtITree prog fnEnv Ω s S_body K_body k_body) (hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body) :
      SymEvalStmtITree prog fnEnv Ω (.loop s) S K k_body
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty := by
        intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k) (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ StateRelITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree prog fnEnv Ω s S K k
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))} {R : Type} {K_exit K : List (ContITree E R)}
      {k_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E))} {k_loop : ContITree E R}
      (hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop)
      (hbody : SymEvalStmtITree prog fnEnv Ω_inv s S_body K_body k_body) (hlen_body : S_body.length = K_body.length)
      (hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body) (hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit) :
      SymEvalStmtITree prog fnEnv Ω₀ (.loop s) S K k_loop
  | postReorg {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k) (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ ReorgITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree prog fnEnv Ω s S K k
  | congr {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k k' : ContITree E R}
      (heval : SymEvalStmtITree prog fnEnv Ω s S K k) (heq : ∀ ρ, k' ρ = k ρ) :
      SymEvalStmtITree prog fnEnv Ω s S K k'

/-- Sequential continuation helper for `SymEvalStmtITree`. -/
inductive SymEvalContITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, List (Outcome × State) → Stmt → List (Outcome × State) →
      List (ContITree E R) → List (ContITree E R) → Prop where
  | nil (s₁ : Stmt) {R : Type} :
      SymEvalContITree prog fnEnv (R := R) [] s₁ [] [] []
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K₁ K_rest K₀_rest : List (ContITree E R)} {k_unit : ContITree E R}
      (heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit)
      (hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContITree prog fnEnv ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K_rest K₀_rest : List (ContITree E R)} {k : ContITree E R} (hr : r ≠ .unit)
      (hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContITree prog fnEnv ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest)

/-- Loop continuation helper for `SymEvalStmtITree`. -/
inductive SymEvalLoopContITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) :
    ∀ {R : Type}, List (Outcome × State) → Stmt → List (Outcome × State) →
      List (ContITree E R) → List (ContITree E R) → Prop where
  | nil (s : Stmt) {R : Type} :
      SymEvalLoopContITree prog fnEnv (R := R) [] s [] [] []
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_loop K_rest K_exit_rest : List (ContITree E R)} {k_loop : ContITree E R}
      (hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop)
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) (K_loop ++ K_rest) (k_loop :: K_exit_rest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      (hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContITree prog fnEnv ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)

end

mutual

theorem SymEvalStmtITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E} {Ω : State}
    {s : Stmt} {S : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k : ContITree E R}
    (h : SymEvalStmtITree prog fnEnv Ω s S K k) : S.length = K.length :=
  match h with
  | .reorg _ heval => SymEvalStmtITree.length_eq heval
  | .skip _ _ => rfl
  | .seq _ hcont => (SymEvalContITree.length_eq hcont).2
  | .ifTrue _ heval _ => SymEvalStmtITree.length_eq heval
  | .ifFalse _ heval _ => SymEvalStmtITree.length_eq heval
  | .ifSymbolic _ _ heval₀ heval₁ _ => by
    simp [SymEvalStmtITree.length_eq heval₀, SymEvalStmtITree.length_eq heval₁]
  | .matchSum _ _ heval => SymEvalStmtITree.length_eq heval
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
    simp [SymEvalStmtITree.length_eq heval₀, SymEvalStmtITree.length_eq heval₁]
  | .output _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ => rfl
  | .panic _ _ => rfl
  | .brk _ _ _ => rfl
  | .cont _ _ _ => rfl
  | .loop _ hcont => (SymEvalLoopContITree.length_eq hcont).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .join _ _ hlen _ _ => hlen
  | .loopFixpoint _ _ _ _ _ hcont => (SymEvalLoopContITree.length_eq hcont).2
  | .postReorg _ _ hlen _ _ => hlen
  | .congr heval _ => SymEvalStmtITree.length_eq heval

theorem SymEvalContITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {R : Type} {K K₀ : List (ContITree E R)}
    (h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
    S₀.length = K₀.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit heval₁ hrest =>
    let ih₁ := SymEvalStmtITree.length_eq heval₁
    let ⟨ih_s₀, ih_s⟩ := SymEvalContITree.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih₁, ih_s]⟩
  | .consNonUnit _ hrest =>
    let ⟨ih_s₀, ih_s⟩ := SymEvalContITree.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih_s]⟩

theorem SymEvalLoopContITree.length_eq {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {S_exit S : List (Outcome × State)} {s : Stmt} {R : Type} {K K_exit : List (ContITree E R)}
    (h : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit) :
    S_exit.length = K_exit.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consBreakOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consContinueInner hloop hrest =>
    let ih_loop := SymEvalStmtITree.length_eq hloop
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih_loop, ih₂]⟩
  | .consContinueOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consPanic hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consReturn hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContITree.length_eq hrest; ⟨by simp [ih₁], by simp [ih₂]⟩

end

/-- Wrap a body continuation `k_body` with initial bindings induced by `InitSym`:
    1. Parameter variables `.prog x_i` from `argVals`.
    2. Symbolic variables `.sym σ` inside `(v_param.expandShrLoans As)` from `argVals`.
    3. Identity backward closures for each `absId ∈ absIds`. -/
def initSymWrapITree {E : Effect} (fd : FunDecl) (absIds : List AbsId)
    (paramVals : List Val) (As : List RegionAbs)
    (k_body : ContITree E (FnRetData E)) : FnSem E :=
  fun argVals =>
    let k_withAbs : ContITree E (FnRetData E) := fun ρ =>
      let ρ_abs := absIds.foldl (fun acc absId => acc.setBack absId (fun vals => .ret vals)) ρ
      k_body ρ_abs
    let k_syms : ContITree E (FnRetData E) :=
      (paramVals.zip argVals).foldr (fun (v_param, dv_param) acc =>
        bindValSymsValITree (v_param.expandShrLoans As) dv_param acc) k_withAbs
    let ρ_params : SemEnv E :=
      ((fd.params.map Prod.fst).zip argVals).foldl
        (fun acc (x, dv) => acc.setVar (.prog x) dv) SemEnv.empty
    k_syms ρ_params

/-- Look up the list of `BackClosure E`s for `absIds` in `ρ`, returning `none` if any is unbound. -/
def lookupBacksITree {E : Effect} (ρ : SemEnv E) : List AbsId → Option (List (BackClosure E))
  | [] => some []
  | id :: ids =>
    match ρ.getBack id, lookupBacksITree ρ ids with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Normalize returned backward closures onto each region's `mutBorrowDataTysAt` canonical domain. -/
def normalizeFinalBacks {E : Effect} (fd : FunDecl) (backs : List (BackClosure E)) :
    List (BackClosure E) :=
  if backs.length = fd.regions.length then
    (fd.regions.zip backs).map (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b)
  else
    backs

theorem normalizeFinalBacksAux_wrapBackTuple {E : Effect} (fd : FunDecl)
    (rs : List RegionVar) (bs : EraseBackTuple E fd rs) :
    (rs.zip (wrapBackTuple fd rs bs)).map
      (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b) =
      wrapBackTuple fd rs bs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [wrapBackTuple]
    | cons r₁ rs' =>
      rcases bs with ⟨b, bs'⟩
      simp [wrapBackTuple, ih bs']

@[simp]
theorem normalizeFinalBacks_wrapBackTuple {E : Effect} (fd : FunDecl)
    (bs : EraseBackTuple E fd fd.regions) :
    normalizeFinalBacks fd (wrapBackTuple fd fd.regions bs) = wrapBackTuple fd fd.regions bs := by
  have hlen : (wrapBackTuple fd fd.regions bs).length = fd.regions.length := by
    generalize fd.regions = rs at bs ⊢
    induction rs with
    | nil => rfl
    | cons _ rs ih => cases rs with | nil => rfl | cons _ _ => simp [wrapBackTuple, ih bs.2]
  simp [normalizeFinalBacks, hlen, normalizeFinalBacksAux_wrapBackTuple]

/-- Canonical target return continuation `finalContITree fd absIds` at the final symbolic state `Ω₁`. -/
def finalContITree {E : Effect} (fd : FunDecl) (absIds : List AbsId) :
    ContITree E (FnRetData E) :=
  fun ρ =>
    let getRet : ITree (BaseE ⊕ₑ E) DataVal :=
      if fd.retTy == .unit then .ret (.lit .unit)
      else
        match ρ.getVar (.prog fd.retVar) with
        | some dv => .ret dv
        | none => ITree.panic
    ITree.bind getRet fun dv_ret =>
      if fd.hasMutSignature then
        match lookupBacksITree ρ absIds with
        | some backs => .ret (dv_ret, normalizeFinalBacks fd backs)
        | none => ITree.panic
      else
        .ret (dv_ret, [])

/-- Top-level semantic borrow-checking predicate against an internal `FnSem E`. -/
def BorrowChecksSem {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (fnSem : FnSem E) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtITree prog fnEnv Ω₀ fd.body S K e_body ∧
    ∃ (_ : S.length = K.length),
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) ∧
      (∀ args : EraseTuple (fd.params.map Prod.snd),
        fnSem (toDataTuple (fd.params.map Prod.snd) args) =
          initSymWrapITree fd absIds paramVals Ω₀.abs e_body
            (toDataTuple (fd.params.map Prod.snd) args)) ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω', S[i]'hi = (.panic, Ω') ∧ K[i]'(by omega) = fun _ => ITree.panic) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁ (finalContITree fd absIds) (K[i]'(by omega)))) ∧
      (fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.true →
        Stmt.noEmitBackCalls prog fd.body = Bool.true)

/-- Top-level user-facing borrow-checking predicate against a native Lean function `FnLean E fd`. -/
def BorrowChecksITree {E : Effect} (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (f_lean : FnLean E fd) : Prop :=
  BorrowChecksSem prog fnEnv fd (wrapFnToSem fd f_lean)

end LeanDev.LLBCSharp
