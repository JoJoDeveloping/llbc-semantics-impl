import LeanDev.Examples.Utils.ReorgAndStateRel

namespace LeanDev.LLBCSharp

/-! ## Option & List Search Combinators -/

private def listSplits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map fun (pre, y, suf) => (x :: pre, y, suf)

private def hasLiveShrLoan (Ω : State) (ℓ : Loan) : Bool :=
  match Ω.findSharedLoanHole? ℓ with
  | some h_loan =>
    match Ω.lookup h_loan with
    | some (.loanShr ℓ' _) => ℓ' == ℓ
    | _ => Bool.false
  | none => Bool.false

/-- The loaned value `w` of a live shared loan `loan^s ℓ w` in `Ω`, if any. -/
private def liveShrLoanVal? (Ω : State) (ℓ : Loan) : Option Val :=
  match Ω.findSharedLoanHole? ℓ with
  | some h_loan =>
    match Ω.lookup h_loan with
    | some (.loanShr ℓ' w) => if ℓ' == ℓ then some w else none
    | _ => none
  | none => none

/-! ## Computable Value Join (`joinValAuto?`) and State Join (`joinStateAuto?`) -/

private def Val.isSymB : Val → Bool
  | .symB _ _ => Bool.true
  | _ => Bool.false

/-- Coarsen two compatible borrow-bearing values `(v₀, v₁)` into a fresh `.symB σ_j τ`
    with an unmarked `projLoans σ_j τ [r]` abstraction carrying marked `ToAbs` inputs. -/
private def joinValSymB? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) :
    Option (Val × List MarkedRegionAbs) :=
  let τ := v₀.ty
  if τ.hasBorrows && τ.flatMut &&
     v₀.canMove && v₀.mutBorrowPayloadsPlain &&
     v₁.canMove && v₁.mutBorrowPayloadsPlain &&
     !h.insideBorrowedValue && !h.insideAbs &&
     decide (v₀.sizeof = τ.sizeof) && decide (v₁.sizeof = τ.sizeof) &&
     decide (EqUpToRegions v₁.ty τ) then
    withNat (max Ω_l.nextSym Ω_r.nextSym) fun σ_j =>
    withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId =>
    if !Ω_l.hasSym σ_j && !Ω_r.hasSym σ_j &&
       !Ω_l.hasAbsId absId && !Ω_r.hasAbsId absId then
      match toAbsAuto? (absId + 1) [] v₀, toAbsAuto? (absId + 1) [] v₁ with
      | some (As_l, _), some (As_r, _) =>
        some (.symB σ_j τ,
          [{ absId := absId
             regions := []
             vals := (As_l.flatMap RegionAbs.vals).map MarkedVal.left ++
                     (As_r.flatMap RegionAbs.vals).map MarkedVal.right
             projs := (As_l.flatMap RegionAbs.projs).map MarkedAbsProj.left ++
                      (As_r.flatMap RegionAbs.projs).map MarkedAbsProj.right ++
                      τ.distinctRegions.map (fun r => MarkedAbsProj.unmarked (.projLoans σ_j τ [r])) }])
      | _, _ => none
    else none
  else none

private def joinValLeaf? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) :
    Option (Val × List MarkedRegionAbs) :=
  (if v₀ == v₁ && (v₀.isPlainVal || v₀.isSymB) then some (v₀, []) else none) <|>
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
       if ℓ₀ == ℓ₁ && !h_loan₀.insideAbs && !h_loan₁.insideAbs && decide (EqUpToRegions τ_b₁ τ_b₀) then
         some (.borrowShr ℓ₀ τ_b₀, [])
       else
       match Ω_l.lookup h_loan₀, Ω_r.lookup h_loan₁ with
       | some (.loanShr ℓ₀' w₀), some (.loanShr ℓ₁' w₁) =>
         withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ₂ =>
         withNat Ω_l.nextSym fun σ₀ =>
         withNat Ω_r.nextSym fun σ₁ =>
         withNat (max Ω_l.nextAbsId Ω_r.nextAbsId) fun absId₀ =>
         withNat (absId₀ + 1) fun absId₁ =>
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
         else if ℓ₀' == ℓ₀ && ℓ₁' == ℓ₁ &&
                 w₀.stripLoansShr.isPlainVal && w₁.stripLoansShr.isPlainVal &&
                 w₀.allLoansShr.Nodup && w₁.allLoansShr.Nodup &&
                 checkUniqInnerShr Ω_l h_loan₀ w₀ && checkUniqInnerShr Ω_r h_loan₁ w₁ &&
                 !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
                 !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
                 !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
                 decide (w₀.sizeof = τ₀.sizeof) && decide (w₁.sizeof = τ₁.sizeof) &&
                 decide (h_loan₀.UniqueAbsIn Ω_l) && decide (h_loan₁.UniqueAbsIn Ω_r) &&
                 decide (EqUpToRegions τ_b₁ τ_b₀) then
           let (vf₀, _) := w₀.stripLoansShrAndFreshen σ₀
           let (vf₁, _) := w₁.stripLoansShrAndFreshen σ₁
           some (.borrowShr ℓ₂ τ_b₀,
             [{ absId := absId₀, regions := [],
                vals := [MarkedVal.left (.borrowShr ℓ₀ τ₀), MarkedVal.left (.loanShr ℓ₂ vf₀)] },
              { absId := absId₁, regions := [],
                vals := [MarkedVal.right (.borrowShr ℓ₁ τ₁), MarkedVal.right (.loanShr ℓ₂ vf₁)] }])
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
     if ℓ₀ == ℓ₁ && w₀ == w₁ then
       some (.loanShr ℓ₀ w₀, [])
     else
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
       withNat (absId₀ + 1) fun absId₁ =>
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
       withNat (absId₀ + 1) fun absId₁ =>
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
   else none) <|>
  (if v₀.isSymB || v₁.isSymB then joinValSymB? Ω_l Ω_r h v₀ v₁ else none)

/-- Computable recursive value join candidate generator. -/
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
       else if w₀.canTakeImmBor && w₁.canTakeImmBor then
         match joinValAuto? Ω_l Ω_r (h.step .loanShr) w₀ w₁ fuel' with
         | some (w_joined, As_inner) =>
           let w₀_keep := w₀.stripLoansShr
           let w₁_keep := w₁.stripLoansShr
           match Ω_l.update (h.step .loanShr) w_joined, Ω_r.update (h.step .loanShr) w_joined with
           | some Ω'_l₀, some Ω'_r₀ =>
             let Ω'_l := Ω'_l₀.pushAbsList (As_inner.map (MarkedRegionAbs.projMarked .left))
             let Ω'_r := Ω'_r₀.pushAbsList (As_inner.map (MarkedRegionAbs.projMarked .right))
             withNat (max Ω'_l.nextLoan Ω'_r.nextLoan) fun ℓ₂ =>
             withNat (max Ω'_l.nextAbsId Ω'_r.nextAbsId) fun absId =>
             match Ω'_l.update h (.loanShr ℓ₂ w_joined), Ω'_r.update h (.loanShr ℓ₂ w_joined) with
             | some Ω''_l, some Ω''_r =>
               if w₀_keep.isPlainVal && w₁_keep.isPlainVal &&
                  !Ω'_l.hasLoan ℓ₂ && !Ω'_r.hasLoan ℓ₂ &&
                  !Ω'_l.hasAbsId absId && !Ω'_r.hasAbsId absId &&
                  !Ω''_l.hasLoanShr ℓ₀ && !Ω''_r.hasLoanShr ℓ₁ &&
                  decide (w_joined.sizeof = w₀.ty.sizeof) &&
                  decide (w₀_keep.sizeof = w₀.ty.sizeof) &&
                  decide (w₁_keep.sizeof = w₀.ty.sizeof) &&
                  decide (w_joined.ty = w₀.ty) && decide (w₁.ty = w₀.ty) then
                 some (.loanShr ℓ₂ w_joined,
                   As_inner ++
                   [{ absId := absId, regions := [],
                      vals := [MarkedVal.unmarked (.borrowShr ℓ₂ w_joined.ty),
                               MarkedVal.left (.loanShr ℓ₀ w₀_keep),
                               MarkedVal.right (.loanShr ℓ₁ w₁_keep)] }])
               else none
             | _, _ => none
           | _, _ => none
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
     | _ => none) <|>
    joinValSymB? Ω_l Ω_r h v₀ v₁

private def pushEmptyAbsList? : List RegionAbs → State → Option State
  | [], Ω => some Ω
  | A :: rest, Ω =>
    if !Ω.hasAbsId A.absId then
      pushEmptyAbsList? rest (Ω.pushAbs { absId := A.absId, regions := A.regions, vals := [], projs := [], waitsOn := A.waitsOn, edgeOutTys := A.edgeOutTys, noPureShr := A.noPureShr })
    else none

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

/-- Computable state join candidate generator. Shared abstractions present identically in both
    `Ω_l.abs` and `Ω_r.abs` are preserved unmarked. -/
def joinStateAuto? (Ω_l Ω_r : State) : Option MarkedState :=
  let rightMissingInLeft := Ω_r.abs.filter (fun A => !Ω_l.hasAbsId A.absId)
  let leftMissingInRight := Ω_l.abs.filter (fun A => !Ω_r.hasAbsId A.absId)
  match pushEmptyAbsList? rightMissingInLeft Ω_l, pushEmptyAbsList? leftMissingInRight Ω_r with
  | some Ω_l', some Ω_r' =>
    let initMarked := Ω_l'.abs.filterMap fun A_l =>
      match Ω_r'.findAbs? A_l.absId with
      | some A_r =>
        if A_l == A_r then some (MarkedRegionAbs.unmarked A_l)
        else if A_r.vals.isEmpty && A_r.projs.isEmpty then some (MarkedRegionAbs.markLeft A_l)
        else if A_l.vals.isEmpty && A_l.projs.isEmpty then some (MarkedRegionAbs.markRight A_r)
        else none
      | none => none
    if initMarked.length != Ω_l'.abs.length || initMarked.length != Ω_r'.abs.length then none
    else
      let ids := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_l'.env).filter
        (fun (id, v_l) => !(v_l.hasNoLoansOrBorrows && Ω_r' id == some v_l))).map Prod.fst
      joinEnvList? ids initMarked Ω_l' Ω_r'
  | _, _ => none

/-! ## Computable State Collapse (`collapseStepAuto?`, `collapseStarAuto?`) -/

private def oppositeMarks (mv₀ mv₁ : MarkedVal) : Bool :=
  (mv₀.mark == some .left && mv₁.mark == some .right) ||
  (mv₀.mark == some .right && mv₁.mark == some .left)

private def oppositeMarksProj (mp₀ mp₁ : MarkedAbsProj) : Bool :=
  (mp₀.mark == some .left && mp₁.mark == some .right) ||
  (mp₀.mark == some .right && mp₁.mark == some .left)

private def collapseClearEmpty? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if Ω.findAbs? A.absId == some A && A.vals == [] && A.projs == [] &&
       A.waitsOn.isEmpty && Ω.abs.all (fun C => !C.waitsOn.contains A.absId) &&
       decide (Ω.UniqueAbsAt A.absId) then
      some (Ω.removeAbs A.absId)
    else none

private def mergeMarkedAbs (Ω : MarkedState) (A₀ A₁ : MarkedRegionAbs)
    (vals : List MarkedVal) (projs : List MarkedAbsProj) : Option MarkedState :=
  if A₁.waitsOn.contains A₀.absId then none
  else
    let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
    let isParentChild := A₀.waitsOn.contains A₁.absId
    let waitsOk :=
      if isParentChild then
        Ω.abs.all (fun C => C.absId == A₀.absId || C.absId == A₁.absId || !C.waitsOn.contains A₁.absId) &&
        A₀.waitsOn.all (fun w => w == A₁.absId || !A₁.waitsOn.contains w)
      else
        A₀.waitsOn.all (fun w => !A₁.waitsOn.contains w) &&
        Ω.abs.all (fun C => C.absId == A₀.absId || C.absId == A₁.absId ||
          !(C.waitsOn.contains A₀.absId && C.waitsOn.contains A₁.absId))
    if !waitsOk then none
    else
      let waits₀ := if isParentChild then A₀.waitsOn.erase A₁.absId else A₀.waitsOn
      let waitsOn' := dedupAbsIdsAux [] ((waits₀ ++ A₁.waitsOn).filter
        (fun id => id != A₀.absId && id != A₁.absId))
      let edgeOutTys' := if isParentChild then A₀.edgeOutTys else A₀.edgeOutTys ++ A₁.edgeOutTys
      let noPureShr' := A₀.noPureShr || A₁.noPureShr
      let A_new : MarkedRegionAbs :=
        { absId := A₀.absId
          regions := (A₀.regions ++ A₁.regions).eraseDups
          vals := vals
          projs := projs
          waitsOn := waitsOn'
          edgeOutTys := edgeOutTys'
          noPureShr := noPureShr' }
      let Ω_rew : MarkedState :=
        { Ω_rem with abs := Ω_rem.abs.map fun C =>
            { C with
              waitsOn := dedupAbsIdsAux [] (C.waitsOn.map fun w => if w == A₁.absId then A₀.absId else w)
              edgeOutTys := C.edgeOutTys.map fun (cid, tys) =>
                ((if cid == A₁.absId then A₀.absId else cid), tys) } }
      some (Ω_rew.pushAbs A_new)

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
              let vals' := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁)
              let projs' := A₀.projs ++ A₁.projs
              let A_chk : MarkedRegionAbs :=
                { absId := A₀.absId, regions := (A₀.regions ++ A₁.regions).eraseDups,
                  vals := vals', projs := projs' }
              if mv₁ == { mark := mv₀.mark, val := .borrowMut ℓ (.ignored τ) } &&
                 !(((Ω.projMarked .left).removeAbs A₀.absId).removeAbs A₁.absId).hasLoan ℓ &&
                 !(((Ω.projMarked .right).removeAbs A₀.absId).removeAbs A₁.absId).hasLoan ℓ &&
                 !(A_chk.projMarked .left).containsLoan ℓ &&
                 !(A_chk.projMarked .right).containsLoan ℓ then
                mergeMarkedAbs Ω A₀ A₁ vals' projs'
              else none
            | .loanShr ℓ _ =>
              let vals' := A₀.vals ++ (pre₁ ++ suf₁)
              let projs' := A₀.projs ++ A₁.projs
              match mv₁.val with
              | .borrowShr ℓ' _ =>
                if ℓ' == ℓ && mv₁.mark == mv₀.mark &&
                   !(((Ω.projMarked .left).removeAbs A₀.absId).removeAbs A₁.absId).hasLoanShr ℓ &&
                   !(((Ω.projMarked .right).removeAbs A₀.absId).removeAbs A₁.absId).hasLoanShr ℓ then
                  mergeMarkedAbs Ω A₀ A₁ vals' projs'
                else none
              | _ => none
            | _ => none

private def collapseMergeProjCancel? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
      if !(Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
           decide (A₀.absId ≠ A₁.absId) &&
           decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
           decide (Ω_rem.FreshAbsId A₀.absId)) then none
      else
        (listSplits A₀.projs).findSome? fun (pre₀, mp₀, suf₀) =>
          (listSplits A₁.projs).findSome? fun (pre₁, mp₁, suf₁) =>
            match mp₀.proj, mp₁.proj with
            | .projLoans σ τ R, .projBorrows σ' τ' R' =>
              if σ' == σ && mp₁.mark == mp₀.mark && projMaskMatch τ R τ' R' then
                mergeMarkedAbs Ω A₀ A₁ (A₀.vals ++ A₁.vals) ((pre₀ ++ suf₀) ++ (pre₁ ++ suf₁))
              else none
            | _, _ => none

private def collapseMergeUnion? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
      if !A₀.hasNoMarks && !A₁.hasNoMarks &&
         Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
         decide (A₀.absId ≠ A₁.absId) &&
         decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
         decide (Ω_rem.FreshAbsId A₀.absId) then
        mergeMarkedAbs Ω A₀ A₁ (A₀.vals ++ A₁.vals) (A₀.projs ++ A₁.projs)
      else none

private def JoinSide.keepsMark (m : JoinSide) : Option JoinSide → Bool
  | none => Bool.true
  | some m' => m' == m

private def joinMark (m₀ m₁ : Option JoinSide) : Option JoinSide :=
  if m₀ == m₁ then m₀ else none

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

private def collapseDupProj? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if !(Ω.findAbs? A.absId == some A && decide (Ω.UniqueAbsAt A.absId)) then none
    else
      (listSplits A.projs).findSome? fun (pre, mp₀, rest) =>
        (listSplits rest).findSome? fun (mid, mp₁, suf) =>
          if oppositeMarksProj mp₀ mp₁ && mp₀.proj == mp₁.proj then
            some (Ω.updateAbsProjs A.absId (pre ++ [MarkedAbsProj.unmarked mp₀.proj] ++ mid ++ suf))
          else none

/-- Single-step computable collapse. -/
def collapseStepAuto? (Ω : MarkedState) : Option MarkedState :=
  collapseClearEmpty? Ω <|>
  collapseMergeCancel? Ω <|>
  collapseMergeProjCancel? Ω <|>
  collapseElimShr? Ω <|>
  collapseDup? Ω <|>
  collapseDupProj? Ω <|>
  collapseUnmarkShr? Ω <|>
  collapseMergeUnion? Ω

/-- Multi-step computable collapse `CollapseStar Ω Ω'`. -/
def collapseStarAuto? : Nat → MarkedState → Option MarkedState
  | 0, Ω => some Ω
  | fuel + 1, Ω =>
    match collapseStepAuto? Ω with
    | some Ω₁ => collapseStarAuto? fuel Ω₁
    | none => some Ω

/-- Convert remaining anonymous `.unnamed` variables (containing borrows or loans) in `Ω` into
    region abstractions via `.anonToAbs`. -/
private def normalizeAnonsToAbsList? : List Unnamed → State → Option State
  | [], Ω => some Ω
  | u :: rest, Ω =>
    match runStateRelStep? Ω (.anonToAbs u []) with
    | some Ω₁ => normalizeAnonsToAbsList? rest Ω₁
    | none => normalizeAnonsToAbsList? rest Ω

/-- Rename region abstraction `oldId` in `Ω` to a fresh `newId` via `le_intro_empty_abs` followed by
    `StateRelStep.mergeUnionWaits` / `StateRelStep.mergeUnion`. -/
private def renameAbsId? (Ω : State) (oldId newId : AbsId) : Option State :=
  if !Ω.hasAbsId newId then
    let Ω_p := Ω.pushAbs { absId := newId, regions := [], vals := [], projs := [] }
    if (Ω.findAbs? oldId).any (fun A =>
        !A.waitsOn.isEmpty || A.projs.any AbsProj.isPending || !A.childOutTys.isEmpty ||
        Ω.abs.any (fun C => C.waitsOn.contains oldId)) then
      runStateRelStep? Ω_p (.mergeUnionWaits newId oldId newId)
    else
      runStateRelStep? Ω_p (.mergeUnion newId oldId newId)
  else none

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

/-- Peel matching nested `&mut τ_in` variables (`τ_in.hasBorrows ∧ τ_in.flatMut`, equal outer loan,
    differing inner values without `.symB`) via `StateRelStep.joinNestedMutBor` before `MarkedState`
    join/collapse, returning `(Ω₀', Ω₁', protectedAbs)` where `protectedAbs` holds `(A_outer, A_pipe, id_pipe, σ_pp)`. -/
private def peelNestedMutJoinVars? :
    Nat → State → State → List (RegionAbs × RegionAbs × AbsId × SymId × List RegionVar) →
    Option (State × State × List (RegionAbs × RegionAbs × AbsId × SymId × List RegionVar))
  | 0, Ω₀, Ω₁, acc => some (Ω₀, Ω₁, acc)
  | fuel + 1, Ω₀, Ω₁, acc =>
    let cand? := (Iris.Std.FiniteMap.toList (M := StateF) Ω₀.env).findSome? fun (id, v_l) =>
      match id, v_l, Ω₁ id with
      | .var x, .borrowMut ℓ₀ v₀, some (.borrowMut ℓ₁ v₁) =>
        let τ_in := stateValTy Ω₀ v₀
        if ℓ₀ == ℓ₁ && v₀ != v₁ &&
           v₀.hasNoSymB && v₁.hasNoSymB &&
           v₀.mutBorrowPayloadsPlain && v₁.mutBorrowPayloadsPlain &&
           τ_in.hasBorrows && τ_in.flatMut && τ_in.noRefInRef && τ_in.noRawPtrRegions &&
           decide (v₀.sizeof = τ_in.sizeof) && decide (v₁.sizeof = τ_in.sizeof) &&
           decide (EqUpToRegions (stateValTy Ω₁ v₁) τ_in) then
          some (x, ℓ₀, τ_in)
        else none
      | _, _, _ => none
    match cand? with
    | none => some (Ω₀, Ω₁, acc)
    | some (x, ℓ₀, τ_in) =>
      withNat (max Ω₀.nextLoan Ω₁.nextLoan) fun ℓ_pp =>
      withNat (max Ω₀.nextSym Ω₁.nextSym) fun σ_pp =>
      withNat (max Ω₀.nextAbsId Ω₁.nextAbsId) fun id_outer =>
      withNat (id_outer + 1) fun id_pipe =>
      withNat (id_outer + 2) fun id_main =>
      let step := StateRelStep.joinNestedMutBor (.id (.var x)) ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main []
      match runStateRelStep? Ω₀ step, runStateRelStep? Ω₁ step with
      | some Ω₀', some Ω₁' =>
        match Ω₀'.findAbs? id_outer, Ω₀'.findAbs? id_pipe with
        | some A_outer, some A_pipe =>
          let Ω₀'' := (Ω₀'.removeAbs id_outer).removeAbs id_pipe
          let Ω₁'' := (Ω₁'.removeAbs id_outer).removeAbs id_pipe
          peelNestedMutJoinVars? fuel Ω₀'' Ω₁'' (acc ++ [(A_outer, A_pipe, id_pipe, σ_pp, τ_in.distinctRegions)])
        | _, _ => none
      | _, _ => none

private def restoreNestedMutAbs (Ω : State) :
    List (RegionAbs × RegionAbs × AbsId × SymId × List RegionVar) → State
  | [] => Ω
  | (A_outer, A_pipe, id_pipe, σ_pp, regs) :: rest =>
    let Ω₁ : State :=
      { Ω with abs := Ω.abs.map fun A =>
          if A.projs.any (fun p => p.isProjLoans && p.symId == σ_pp) then
            { A with
              regions := if regs.all (fun r => A.regions.contains r) then regs else A.regions
              waitsOn := if A.waitsOn.contains id_pipe then A.waitsOn else A.waitsOn ++ [id_pipe] }
          else A }
    restoreNestedMutAbs ((Ω₁.pushAbs A_outer).pushAbs A_pipe) rest

private def collapsePreJoinWaits? : Nat → State → State
  | 0, Ω => Ω
  | fuel + 1, Ω =>
    let step? := Ω.abs.findSome? fun A₀ =>
      Ω.abs.findSome? fun A₁ =>
        if A₀.absId != A₁.absId && A₀.waitsOn.contains A₁.absId &&
           !A₀.regions.isEmpty && (A₁.regions.isEmpty || A₁.regions.all (A₀.regions.contains ·)) then
          runStateRelStep? Ω (.mergeParentChild A₀.absId A₁.absId A₀.absId)
        else none
    match step? with
    | some Ω' => collapsePreJoinWaits? fuel Ω'
    | none => Ω

/-- Normalize, join, and collapse two states `Ω₀` and `Ω₁` into a single unmarked candidate state `Ω_joined`. -/
def joinAndCollapse? (Ω₀ Ω₁ : State) (collapseFuel : Nat := 60) : Option State :=
  let Ω₀_w := collapsePreJoinWaits? 16 Ω₀
  let Ω₁_w := collapsePreJoinWaits? 16 Ω₁
  match prepareStatesForJoin? Ω₀_w Ω₁_w with
  | some (Ω₀_pre, Ω₁_pre) =>
    match peelNestedMutJoinVars? 8 Ω₀_pre Ω₁_pre [] with
    | some (Ω₀_peeled, Ω₁_peeled, protectedAbs) =>
      if protectedAbs.isEmpty then
        match joinStateAuto? Ω₀_pre Ω₁_pre with
        | some Ω_j =>
          match collapseStarAuto? collapseFuel Ω_j with
          | some Ω_c =>
            if Ω_c.hasNoMarks then some Ω_c.toState else none
          | none => none
        | none => none
      else
        match prepareStatesForJoin? Ω₀_peeled Ω₁_peeled with
        | some (Ω₀', Ω₁') =>
          match joinStateAuto? Ω₀' Ω₁' with
          | some Ω_j =>
            match collapseStarAuto? collapseFuel Ω_j with
            | some Ω_c =>
              if Ω_c.hasNoMarks then some (restoreNestedMutAbs Ω_c.toState protectedAbs) else none
            | none => none
          | none => none
        | none => none
    | none => none
  | none => none

end LeanDev.LLBCSharp
