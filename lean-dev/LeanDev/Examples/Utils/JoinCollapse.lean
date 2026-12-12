import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.LLBCSharp.Join.MarkedState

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

private def countValLoans : Val → Nat
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ => 1
  | .borrowMut _ v | .loanShr _ v => 1 + countValLoans v
  | .left v _ | .right v _ => countValLoans v
  | .pair v₀ v₁ => countValLoans v₀ + countValLoans v₁
  | _ => 0

private def totalLoanOccurrences (Ω : State) : Nat :=
  let envCnt := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldl (fun acc (_, v) => acc + countValLoans v) 0
  let absCnt := Ω.abs.foldl (fun acc A => acc + A.vals.foldl (fun a v => a + countValLoans v) 0) 0
  envCnt + absCnt

private def valParentBorrowLoans (ℓ_cur : Loan) : Val → List Loan
  | .borrowMut ℓ_outer v =>
    (if v.containsLoanMut ℓ_cur || v.containsLoanShr ℓ_cur then [ℓ_outer] else []) ++
    valParentBorrowLoans ℓ_cur v
  | .loanShr _ v | .left v _ | .right v _ => valParentBorrowLoans ℓ_cur v
  | .pair v₀ v₁ => valParentBorrowLoans ℓ_cur v₀ ++ valParentBorrowLoans ℓ_cur v₁
  | _ => []

private def valAllBorrowLoans : Val → List Loan
  | .borrowMut ℓ v => ℓ :: valAllBorrowLoans v
  | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ]
  | .loanShr _ v | .left v _ | .right v _ => valAllBorrowLoans v
  | .pair v₀ v₁ => valAllBorrowLoans v₀ ++ valAllBorrowLoans v₁
  | _ => []

private def inferLoanRegionAux (Ω : State) :
    Nat → List Loan → List Loan → List RegionVar → Option RegionVar
  | _, [], _, foundRegs =>
    match foundRegs.eraseDups with
    | [ρ] => some ρ
    | _ => none
  | 0, _, _, foundRegs =>
    match foundRegs.eraseDups with
    | [ρ] => some ρ
    | _ => none
  | fuel + 1, frontier, visited, foundRegs =>
    let visited' := visited ++ frontier
    let stepRes := frontier.foldl (fun (regs, nexts) ℓ_cur =>
      let absRegs := Ω.abs.filterMap fun A =>
        match A.regions with
        | [ρ] =>
          if ρ != staticRegion && (A.containsLoanMut ℓ_cur || A.containsLoanShr ℓ_cur) then
            some ρ
          else none
        | _ => none
      if !absRegs.isEmpty then
        (regs ++ absRegs, nexts)
      else
        let envParents := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap
          (fun (_, v) => valParentBorrowLoans ℓ_cur v)
        let absParents := Ω.abs.flatMap fun B =>
          if B.regions.isEmpty && (B.containsLoanMut ℓ_cur || B.containsLoanShr ℓ_cur) then
            B.vals.flatMap valAllBorrowLoans
          else []
        let cand := (envParents ++ absParents).filter (fun ℓ' => !visited'.contains ℓ' && !nexts.contains ℓ')
        (regs, nexts ++ cand.eraseDups)) (foundRegs, ([] : List Loan))
    inferLoanRegionAux Ω fuel stepRes.2.eraseDups visited' stepRes.1

private def inferLoanRegion? (Ω : State) (ℓ : Loan) : Option RegionVar :=
  inferLoanRegionAux Ω (totalLoanOccurrences Ω + 1) [ℓ] [] []

private def inferValTyWithAbs (Ω : State) : Val → Ty
  | .lit (.int _) => .int
  | .lit (.bool _) => .bool
  | .lit .unit => .unit
  | .rawPtr _ _ τ => .rawPtr τ
  | .left v τ₁ => .sum (inferValTyWithAbs Ω v) τ₁
  | .right v τ₀ => .sum τ₀ (inferValTyWithAbs Ω v)
  | .pair v₀ v₁ => .pair (inferValTyWithAbs Ω v₀) (inferValTyWithAbs Ω v₁)
  | .bot τ | .loanMut _ τ | .sym _ τ | .symB _ τ | .ignored τ => τ
  | .borrowMut ℓ v => .refMut ((inferLoanRegion? Ω ℓ).getD 0) (inferValTyWithAbs Ω v)
  | .loanShr _ v => inferValTyWithAbs Ω v
  | .borrowShr ℓ τ => .ref ((inferLoanRegion? Ω ℓ).getD 0) τ
  | .borrowRes ℓ τ => .refMut ((inferLoanRegion? Ω ℓ).getD 0) τ

private def inferValTyWithFallback (Ω : State) : Val → Ty → Ty
  | .borrowMut ℓ v, .refMut ρ_fb τ_fb =>
    .refMut ((inferLoanRegion? Ω ℓ).getD ρ_fb) (inferValTyWithFallback Ω v τ_fb)
  | .borrowShr ℓ τ, .ref ρ_fb _ =>
    .ref ((inferLoanRegion? Ω ℓ).getD ρ_fb) τ
  | .borrowRes ℓ τ, .refMut ρ_fb _ =>
    .refMut ((inferLoanRegion? Ω ℓ).getD ρ_fb) τ
  | .pair a b, .pair τ_a τ_b =>
    .pair (inferValTyWithFallback Ω a τ_a) (inferValTyWithFallback Ω b τ_b)
  | .left v τ_r, .sum τ_a _ =>
    .sum (inferValTyWithFallback Ω v τ_a) τ_r
  | .right v τ_l, .sum _ τ_b =>
    .sum τ_l (inferValTyWithFallback Ω v τ_b)
  | .loanShr _ v, τ_fb => inferValTyWithFallback Ω v τ_fb
  | v, _ => inferValTyWithAbs Ω v

private def mergeInferredValTyAux (Ω_l Ω_r : State) : Nat → Val → Val → Ty
  | 0, v₀, _ => inferValTyWithAbs Ω_l v₀
  | fuel + 1, v₀, v₁ =>
    match v₀, v₁ with
    | .symB _ τ₀, _ => τ₀
    | _, .symB _ τ₁ => τ₁
    | .loanShr _ w₀, .loanShr _ w₁ => mergeInferredValTyAux Ω_l Ω_r fuel w₀ w₁
    | .loanShr _ w₀, _ => mergeInferredValTyAux Ω_l Ω_r fuel w₀ v₁
    | _, .loanShr _ w₁ => mergeInferredValTyAux Ω_l Ω_r fuel v₀ w₁
    | .left w₀ τ_r, .left w₁ _ => .sum (mergeInferredValTyAux Ω_l Ω_r fuel w₀ w₁) τ_r
    | .right w₀ τ_l, .right w₁ _ => .sum τ_l (mergeInferredValTyAux Ω_l Ω_r fuel w₀ w₁)
    | .left w₀ τ_r, .right w₁ τ_l =>
      .sum (inferValTyWithFallback Ω_l w₀ τ_l) (inferValTyWithFallback Ω_r w₁ τ_r)
    | .right w₀ τ_l, .left w₁ τ_r =>
      .sum (inferValTyWithFallback Ω_r w₁ τ_l) (inferValTyWithFallback Ω_l w₀ τ_r)
    | .pair a₀ b₀, .pair a₁ b₁ =>
      .pair (mergeInferredValTyAux Ω_l Ω_r fuel a₀ a₁) (mergeInferredValTyAux Ω_l Ω_r fuel b₀ b₁)
    | .borrowMut ℓ₀ w₀, .borrowMut ℓ₁ w₁ =>
      let r := ((inferLoanRegion? Ω_l ℓ₀).orElse (fun _ => inferLoanRegion? Ω_r ℓ₁)).getD 0
      .refMut r (mergeInferredValTyAux Ω_l Ω_r fuel w₀ w₁)
    | .borrowShr ℓ₀ τ₀, .borrowShr ℓ₁ _ =>
      let r := ((inferLoanRegion? Ω_l ℓ₀).orElse (fun _ => inferLoanRegion? Ω_r ℓ₁)).getD 0
      .ref r τ₀
    | .borrowRes ℓ₀ τ₀, .borrowRes ℓ₁ _ =>
      let r := ((inferLoanRegion? Ω_l ℓ₀).orElse (fun _ => inferLoanRegion? Ω_r ℓ₁)).getD 0
      .refMut r τ₀
    | _, _ => inferValTyWithAbs Ω_l v₀

private def mergeInferredValTy (Ω_l Ω_r : State) (v₀ v₁ : Val) : Ty :=
  mergeInferredValTyAux Ω_l Ω_r 16 v₀ v₁

/-- Coarsen two compatible borrow-bearing values `(v₀, v₁)` into a fresh `.symB σ_j τ`
    with an unmarked `projLoans σ_j τ [r]` abstraction carrying marked `ToAbs` inputs. -/
private def joinValSymB? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) :
    Option (Val × List MarkedRegionAbs) :=
  let τ := mergeInferredValTy Ω_l Ω_r v₀ v₁
  if !τ.containsRegion staticRegion &&
     τ.hasBorrows && τ.flatMut && τ.noRefInRef && τ.noRawPtrRegions &&
     (v₀.isSymB || v₀.hasNoSymB) && (v₁.isSymB || v₁.hasNoSymB) &&
     v₀.canMove && v₀.mutBorrowPayloadsPlain &&
     v₁.canMove && v₁.mutBorrowPayloadsPlain &&
     !h.insideBorrowedValue && !h.insideAbs && h.hasLLBCAddr &&
     decide (v₀.sizeof = τ.sizeof) && decide (v₁.sizeof = τ.sizeof) &&
     (match v₀ with | .symB _ τ₀ => τ₀ == τ | _ => decide (EqUpToRegions v₀.ty τ)) &&
     (match v₁ with | .symB _ τ₁ => τ₁ == τ | _ => decide (EqUpToRegions v₁.ty τ)) then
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
       let sameInsideAbs :=
         match Ω_l.lookup h_loan₀, Ω_r.lookup h_loan₁ with
         | some (.loanShr ℓ₀' w₀), some (.loanShr ℓ₁' w₁) =>
           h_loan₀.insideAbs && h_loan₁.insideAbs &&
           ℓ₀' == ℓ₀ && ℓ₁' == ℓ₁ &&
           (w₀ == w₁ ||
            (w₀.isPlainVal && w₁.isPlainVal &&
             decide (w₀.sizeof = w₀.ty.sizeof) &&
             decide (w₁.sizeof = w₀.ty.sizeof) &&
             decide (w₁.ty = w₀.ty)))
         | _, _ => Bool.false
       if ℓ₀ == ℓ₁ && decide (EqUpToRegions τ_b₁ τ_b₀) &&
          ((!h_loan₀.insideAbs && !h_loan₁.insideAbs) || sameInsideAbs) then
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
private def joinValAuto? (Ω_l Ω_r : State) (h : Hole) (v₀ v₁ : Val) (fuel : Nat := 16) :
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
private def joinStateAuto? (Ω_l Ω_r : State) : Option MarkedState :=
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

private def JoinSide.keepsMark (m : JoinSide) : Option JoinSide → Bool
  | none => Bool.true
  | some m' => m' == m

private def joinMark (m₀ m₁ : Option JoinSide) : Option JoinSide :=
  if m₀ == m₁ then m₀ else none

private def markedMergeSidesOk (A₀ A₁ A_new : MarkedRegionAbs) : Bool :=
  [JoinSide.left, .right].all fun s =>
    let B₀ := A₀.projMarked s
    let B₁ := A₁.projMarked s
    let B_new := A_new.projMarked s
    !(B₀.loansMut.any fun ℓ => B₁.containsBorrowMut ℓ && B_new.containsLoanMut ℓ) &&
    !(B₁.loansMut.any fun ℓ => B₀.containsBorrowMut ℓ && B_new.containsLoanMut ℓ) &&
    !hasUncancProj B₀ B₁ B_new &&
    !hasUncancProj B₁ B₀ B_new

private def hasUncancMarkedShrDir (Ω_rem : MarkedState) (mvs₀ mvs₁ : List MarkedVal) : Bool :=
  mvs₀.any fun mv₀ =>
    match mv₀.val with
    | .loanShr ℓ _ =>
      mvs₁.any fun mv₁ =>
        match mv₁.val with
        | .borrowShr ℓ' _ =>
          ℓ' == ℓ &&
          [JoinSide.left, .right].any fun s =>
            s.keepsMark mv₀.mark && s.keepsMark mv₁.mark && !(Ω_rem.projMarked s).hasLoanShr ℓ
        | _ => Bool.false
    | _ => Bool.false

private def hasUncancMarkedShr (Ω_rem : MarkedState) (mvs₀ mvs₁ : List MarkedVal) : Bool :=
  hasUncancMarkedShrDir Ω_rem mvs₀ mvs₁ || hasUncancMarkedShrDir Ω_rem mvs₁ mvs₀

private def cancelMatchingMarkedProjsStep? (mps₀ mps₁ : List MarkedAbsProj) :
    Option (List MarkedAbsProj × List MarkedAbsProj) :=
  (listSplits mps₀).findSome? fun (pre₀, mp₀, suf₀) =>
    match mp₀.mark, mp₀.proj with
    | some side, .projLoans σ τ R =>
      (listSplits mps₁).findSome? fun (pre₁, mp₁, suf₁) =>
        match mp₁.proj with
        | .projBorrows σ' τ' R' =>
          if mp₁.mark == some side && σ' == σ && projMaskMatch τ R τ' R' && τ.noRawPtrRegions then
            some (pre₀ ++ suf₀, pre₁ ++ suf₁)
          else none
        | _ => none
    | some side, .projBorrows σ' τ' R' =>
      (listSplits mps₁).findSome? fun (pre₁, mp₁, suf₁) =>
        match mp₁.proj with
        | .projLoans σ τ R =>
          if mp₁.mark == some side && σ' == σ && projMaskMatch τ R τ' R' && τ.noRawPtrRegions then
            some (pre₀ ++ suf₀, pre₁ ++ suf₁)
          else none
        | _ => none
    | _, _ => none

private def cancelMatchingMarkedProjsAux :
    Nat → List MarkedAbsProj → List MarkedAbsProj → List MarkedAbsProj × List MarkedAbsProj
  | 0, mps₀, mps₁ => (mps₀, mps₁)
  | fuel + 1, mps₀, mps₁ =>
    match cancelMatchingMarkedProjsStep? mps₀ mps₁ with
    | some (mps₀', mps₁') => cancelMatchingMarkedProjsAux fuel mps₀' mps₁'
    | none => (mps₀, mps₁)

private def cancelMatchingMarkedProjs (mps₀ mps₁ : List MarkedAbsProj) :
    List MarkedAbsProj × List MarkedAbsProj :=
  cancelMatchingMarkedProjsAux mps₀.length mps₀ mps₁

private def cancelMatchingMarkedMutsStep? (Ω_rem : MarkedState) (mps₀ mps₁ : List MarkedAbsProj)
    (mvs₀ mvs₁ : List MarkedVal) : Option (List MarkedVal × List MarkedVal) :=
  (listSplits mvs₀).findSome? fun (pre₀, mv₀, suf₀) =>
    match mv₀.mark, mv₀.val with
    | some side, .loanMut ℓ τ =>
      (listSplits mvs₁).findSome? fun (pre₁, mv₁, suf₁) =>
        if mv₁ == { mark := some side, val := .borrowMut ℓ (.ignored τ) } then
          let mvs₀' := pre₀ ++ suf₀
          let mvs₁' := pre₁ ++ suf₁
          let remSideVals := (mvs₀' ++ mvs₁').filterMap (MarkedVal.projMarked side)
          let remSideProjs := (mps₀ ++ mps₁).filterMap (MarkedAbsProj.projMarked side)
          if !(Ω_rem.projMarked side).hasLoan ℓ &&
             !(remSideVals.any (·.containsLoan ℓ)) &&
             !(remSideProjs.any (·.containsLoan ℓ)) then
            some (mvs₀', mvs₁')
          else none
        else none
    | some side, .borrowMut ℓ (.ignored τ) =>
      (listSplits mvs₁).findSome? fun (pre₁, mv₁, suf₁) =>
        if mv₁ == { mark := some side, val := .loanMut ℓ τ } then
          let mvs₀' := pre₀ ++ suf₀
          let mvs₁' := pre₁ ++ suf₁
          let remSideVals := (mvs₀' ++ mvs₁').filterMap (MarkedVal.projMarked side)
          let remSideProjs := (mps₀ ++ mps₁).filterMap (MarkedAbsProj.projMarked side)
          if !(Ω_rem.projMarked side).hasLoan ℓ &&
             !(remSideVals.any (·.containsLoan ℓ)) &&
             !(remSideProjs.any (·.containsLoan ℓ)) then
            some (mvs₀', mvs₁')
          else none
        else none
    | _, _ => none

private def cancelMatchingMarkedMutsAux (Ω_rem : MarkedState) (mps₀ mps₁ : List MarkedAbsProj) :
    Nat → List MarkedVal → List MarkedVal → List MarkedVal × List MarkedVal
  | 0, mvs₀, mvs₁ => (mvs₀, mvs₁)
  | fuel + 1, mvs₀, mvs₁ =>
    match cancelMatchingMarkedMutsStep? Ω_rem mps₀ mps₁ mvs₀ mvs₁ with
    | some (mvs₀', mvs₁') => cancelMatchingMarkedMutsAux Ω_rem mps₀ mps₁ fuel mvs₀' mvs₁'
    | none => (mvs₀, mvs₁)

private def cancelMatchingMarkedMuts (Ω_rem : MarkedState) (mps₀ mps₁ : List MarkedAbsProj)
    (mvs₀ mvs₁ : List MarkedVal) : List MarkedVal × List MarkedVal :=
  cancelMatchingMarkedMutsAux Ω_rem mps₀ mps₁ mvs₀.length mvs₀ mvs₁

private def cancelMatchingMarkedShrsDirStep? (Ω_rem : MarkedState) (bothRegionless : Bool)
    (mvs₀ mvs₁ : List MarkedVal) : Option (List MarkedVal) :=
  (listSplits mvs₁).findSome? fun (pre₁, mv₁, suf₁) =>
    match mv₁.mark, mv₁.val with
    | some side, .borrowShr ℓ _ =>
      let hasMatchingLoan := mvs₀.any fun mv₀ =>
        match mv₀.val with
        | .loanShr ℓ' _ =>
          ℓ' == ℓ && (mv₀.mark == some side || (mv₀.mark.isNone && bothRegionless))
        | _ => Bool.false
      if hasMatchingLoan && !(Ω_rem.projMarked side).hasLoanShr ℓ then
        some (pre₁ ++ suf₁)
      else none
    | _, _ => none

private def cancelMatchingMarkedShrsStep? (Ω_rem : MarkedState) (bothRegionless : Bool)
    (mvs₀ mvs₁ : List MarkedVal) : Option (List MarkedVal × List MarkedVal) :=
  (match cancelMatchingMarkedShrsDirStep? Ω_rem bothRegionless mvs₀ mvs₁ with
   | some mvs₁' => some (mvs₀, mvs₁')
   | none => none) <|>
  (match cancelMatchingMarkedShrsDirStep? Ω_rem bothRegionless mvs₁ mvs₀ with
   | some mvs₀' => some (mvs₀', mvs₁)
   | none => none)

private def cancelMatchingMarkedShrsAux (Ω_rem : MarkedState) (bothRegionless : Bool) :
    Nat → List MarkedVal → List MarkedVal → List MarkedVal × List MarkedVal
  | 0, mvs₀, mvs₁ => (mvs₀, mvs₁)
  | fuel + 1, mvs₀, mvs₁ =>
    match cancelMatchingMarkedShrsStep? Ω_rem bothRegionless mvs₀ mvs₁ with
    | some (mvs₀', mvs₁') => cancelMatchingMarkedShrsAux Ω_rem bothRegionless fuel mvs₀' mvs₁'
    | none => (mvs₀, mvs₁)

private def cancelMatchingMarkedShrs (Ω_rem : MarkedState) (bothRegionless : Bool)
    (mvs₀ mvs₁ : List MarkedVal) : List MarkedVal × List MarkedVal :=
  cancelMatchingMarkedShrsAux Ω_rem bothRegionless (mvs₀.length + mvs₁.length) mvs₀ mvs₁

/-- Cancel remaining matching marked projector, mutable-loan/borrow, and shared-loan/borrow pairs
    between `A₀` and `A₁`. Note: bidirectional cancellation on the same `JoinSide` is intentionally
    allowed during untrusted `MarkedState` candidate collapse because an earlier collapse step on
    the opposite `JoinSide` can merge the endpoints `M_top` and `M_bot` of an asymmetric 3-chain
    (`M_top → M_bot` on one side vs. `M_top → M_mid → M_bot` on the other side, as in
    `SumBorrowLoops`); every candidate `Ω_joined` returned by `joinAndCollapse?` is independently
    certified via strictly unidirectional `MergeAbs` steps in `solveStateRelSteps` /
    `runStateRelStepITree?`. -/
private def applyMultiCancelMarked (Ω_rem : MarkedState) (bothRegionless : Bool)
    (mvs₀ mvs₁ : List MarkedVal) (mps₀ mps₁ : List MarkedAbsProj) :
    List MarkedVal × List MarkedVal × List MarkedAbsProj × List MarkedAbsProj :=
  let (remP₀, remP₁) := cancelMatchingMarkedProjs mps₀ mps₁
  let (remV₀_mut, remV₁_mut) := cancelMatchingMarkedMuts Ω_rem remP₀ remP₁ mvs₀ mvs₁
  let (remV₀, remV₁) := cancelMatchingMarkedShrs Ω_rem bothRegionless remV₀_mut remV₁_mut
  (remV₀, remV₁, remP₀, remP₁)

private def mergeMarkedAbs (Ω : MarkedState) (A₀ A₁ : MarkedRegionAbs)
    (vals : List MarkedVal) (projs : List MarkedAbsProj) : Option MarkedState :=
  let staticCompat :=
    (!A₀.regions.contains staticRegion && !A₁.regions.contains staticRegion) ||
    (A₀.regions == [staticRegion] && A₁.regions == [staticRegion])
  if A₁.waitsOn.contains A₀.absId || !staticCompat then none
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
      if !markedMergeSidesOk A₀ A₁ A_new then none
      else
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
      let bothRegionless := A₀.regions.isEmpty && A₁.regions.isEmpty
      if !(Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
           decide (A₀.absId ≠ A₁.absId) &&
           decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
           decide (Ω_rem.FreshAbsId A₀.absId)) then none
      else
        (listSplits A₀.vals).findSome? fun (pre₀, mv₀, suf₀) =>
          (listSplits A₁.vals).findSome? fun (pre₁, mv₁, suf₁) =>
            match mv₀.val with
            | .loanMut ℓ τ =>
              if mv₁ == { mark := mv₀.mark, val := .borrowMut ℓ (.ignored τ) } then
                let (remV₀, remV₁, remP₀, remP₁) :=
                  applyMultiCancelMarked Ω_rem bothRegionless (pre₀ ++ suf₀) (pre₁ ++ suf₁) A₀.projs A₁.projs
                let vals' := remV₀ ++ remV₁
                let projs' := remP₀ ++ remP₁
                let A_chk : MarkedRegionAbs :=
                  { absId := A₀.absId, regions := (A₀.regions ++ A₁.regions).eraseDups,
                    vals := vals', projs := projs' }
                let freshOk := [JoinSide.left, .right].all fun s =>
                  !s.keepsMark mv₀.mark ||
                  (!(Ω_rem.projMarked s).hasLoan ℓ && !(A_chk.projMarked s).containsLoan ℓ)
                if freshOk && !hasUncancMarkedShr Ω_rem remV₀ remV₁ then
                  mergeMarkedAbs Ω A₀ A₁ vals' projs'
                else none
              else none
            | .loanShr ℓ _ =>
              match mv₁.val with
              | .borrowShr ℓ' _ =>
                if ℓ' == ℓ &&
                   (mv₀.mark == mv₁.mark || (mv₁.mark.isSome && mv₀.mark.isNone && bothRegionless)) &&
                   ([JoinSide.left, .right].all fun s =>
                     !s.keepsMark mv₁.mark || !(Ω_rem.projMarked s).hasLoanShr ℓ) then
                  let (remV₀, remV₁, remP₀, remP₁) :=
                    applyMultiCancelMarked Ω_rem bothRegionless A₀.vals (pre₁ ++ suf₁) A₀.projs A₁.projs
                  if !hasUncancMarkedShr Ω_rem remV₀ remV₁ then
                    mergeMarkedAbs Ω A₀ A₁ (remV₀ ++ remV₁) (remP₀ ++ remP₁)
                  else none
                else none
              | _ => none
            | _ => none

private def collapseMergeProjCancel? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := (Ω.removeAbs A₀.absId).removeAbs A₁.absId
      let bothRegionless := A₀.regions.isEmpty && A₁.regions.isEmpty
      if !(Ω.findAbs? A₀.absId == some A₀ && Ω.findAbs? A₁.absId == some A₁ &&
           decide (A₀.absId ≠ A₁.absId) &&
           decide (Ω.UniqueAbsAt A₀.absId) && decide (Ω.UniqueAbsAt A₁.absId) &&
           decide (Ω_rem.FreshAbsId A₀.absId)) then none
      else
        (listSplits A₀.projs).findSome? fun (pre₀, mp₀, suf₀) =>
          (listSplits A₁.projs).findSome? fun (pre₁, mp₁, suf₁) =>
            match mp₀.proj, mp₁.proj with
            | .projLoans σ τ R, .projBorrows σ' τ' R' =>
              if σ' == σ && mp₁.mark == mp₀.mark && projMaskMatch τ R τ' R' && τ.noRawPtrRegions then
                let (remV₀, remV₁, remP₀, remP₁) :=
                  applyMultiCancelMarked Ω_rem bothRegionless A₀.vals A₁.vals (pre₀ ++ suf₀) (pre₁ ++ suf₁)
                if !hasUncancMarkedShr Ω_rem remV₀ remV₁ then
                  mergeMarkedAbs Ω A₀ A₁ (remV₀ ++ remV₁) (remP₀ ++ remP₁)
                else none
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
         decide (Ω_rem.FreshAbsId A₀.absId) &&
         !hasUncancMarkedShr Ω_rem A₀.vals A₁.vals then
        mergeMarkedAbs Ω A₀ A₁ (A₀.vals ++ A₁.vals) (A₀.projs ++ A₁.projs)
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

private def collapseElimPlainVal? (Ω : MarkedState) : Option MarkedState :=
  Ω.abs.findSome? fun A =>
    if !(Ω.findAbs? A.absId == some A && decide (Ω.UniqueAbsAt A.absId)) then none
    else
      (listSplits A.vals).findSome? fun (pre, mv, suf) =>
        if mv.mark.isSome && (mv.val.hasNoLoansOrBorrows || mv.val.isSymB) then
          some (Ω.updateAbsVals A.absId (pre ++ suf))
        else none

/-- Single-step computable collapse. -/
private def collapseStepAuto? (Ω : MarkedState) : Option MarkedState :=
  collapseClearEmpty? Ω <|>
  collapseDup? Ω <|>
  collapseDupProj? Ω <|>
  collapseMergeCancel? Ω <|>
  collapseMergeProjCancel? Ω <|>
  collapseElimShr? Ω <|>
  collapseElimPlainVal? Ω <|>
  collapseUnmarkShr? Ω <|>
  collapseMergeUnion? Ω

/-- Multi-step computable collapse `CollapseStar Ω Ω'`. -/
private def collapseStarAuto? : Nat → MarkedState → Option MarkedState
  | 0, Ω => some Ω
  | fuel + 1, Ω =>
    match collapseStepAuto? Ω with
    | some Ω₁ => collapseStarAuto? fuel Ω₁
    | none => some Ω

/-- Drop `'static`-backed leaves on `.unnamed` variables, convert remaining finite borrows into
    region abstractions via `.anonToAbs`, and erase any now-borrow-free `.unnamed` slots. -/
private def normalizeAnonsToAbsListAux : List Unnamed → State → State
  | [], Ω => Ω
  | u :: rest, Ω =>
    let (Ω₁, _) := anonDropStaticAndToAbsSteps Ω [] u []
    let (Ω₂, _) := emitStep Ω₁ [] (.eraseAnon u)
    normalizeAnonsToAbsListAux rest Ω₂

/-- Clean up orphaned `'static` loans/empty abstractions and merge multiple `A_static` entries
    on a single branch into at most one consolidated `A_static`. -/
private def cleanupAndConsolidateStaticAbs : Nat → State → State
  | 0, Ω => Ω
  | fuel + 1, Ω =>
    let dropOrClear? := Ω.abs.findSome? fun A =>
      if !A.isStatic then none
      else if A.vals.isEmpty && A.projs.isEmpty then
        runStateRelStep? Ω (.clearAbs A.absId)
      else
        (List.range A.vals.length).findSome? fun idx =>
          match (A.vals[idx]? : Option Val) with
          | some (.loanMut ℓ _) =>
            if !Ω.hasBorrowMut ℓ then
              runStateRelStep? Ω (.dropStaticLoanMut A.absId idx)
            else none
          | some v@(.loanShr ℓ w) =>
            let innerEnd? :=
              (v.allSubHoles (.abs A.absId idx)).reverse.findSome? fun h =>
                if h.insideSharedValue then
                  match Ω.lookup h with
                  | some (.loanShr ℓ' w_in) =>
                    if !Ω.hasBorrowShrRes ℓ' && !w_in.hasTopBorrowShrRes then
                      runStateRelStep? Ω (.absEndSharedLoan h)
                    else none
                  | _ => none
                else none
            innerEnd?.orElse fun _ =>
              if !Ω.hasBorrowShrRes ℓ && w.isShrDropVal && w.allBorrowShrRes Ω.hasLoanShr then
                runStateRelStep? Ω (.absEndSharedLoanDrop A.absId idx)
              else none
          | _ => none
    match dropOrClear? with
    | some Ω' => cleanupAndConsolidateStaticAbs fuel Ω'
    | none =>
      match Ω.abs.filter RegionAbs.isStatic with
      | A₀ :: A₁ :: _ =>
        match runStateRelStep? Ω (.mergeUnion A₀.absId A₁.absId A₀.absId) with
        | some Ω' => cleanupAndConsolidateStaticAbs fuel Ω'
        | none => Ω
      | _ => Ω

private def normalizeAnonsToAbsList? (us : List Unnamed) (Ω : State) : Option State :=
  let Ω₁ := normalizeAnonsToAbsListAux us Ω
  some (if Ω₁.abs.any RegionAbs.isStatic then cleanupAndConsolidateStaticAbs 16 Ω₁ else Ω₁)

/-- Rename region abstraction `oldId` in `Ω` to a fresh `newId` via `pushEmptyAbs` (preserving
    `A.regions`, including `[staticRegion]`) followed by `mergeUnionWaits` / `mergeUnion`. -/
private def renameAbsId? (Ω : State) (oldId newId : AbsId) : Option State :=
  match Ω.findAbs? oldId with
  | some A =>
    if !Ω.hasAbsId newId then
      match runStateRelStep? Ω (.pushEmptyAbs newId A.regions) with
      | some Ω_p =>
        if !A.waitsOn.isEmpty || A.projs.any AbsProj.isPending || !A.childOutTys.isEmpty ||
           Ω.abs.any (fun C => C.waitsOn.contains oldId) then
          runStateRelStep? Ω_p (.mergeUnionWaits newId oldId newId)
        else
          runStateRelStep? Ω_p (.mergeUnion newId oldId newId)
      | none => none
    else none
  | none => none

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
           !τ_in.containsRegion staticRegion &&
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

/-- Whether `v` contains any `'static`-backed `.borrowMut` or `.borrowShr` leaf in `Ω`. -/
private def valHasStaticBorrow (Ω : State) : Val → Bool
  | .pair a b => valHasStaticBorrow Ω a || valHasStaticBorrow Ω b
  | .left a _ | .right a _ => valHasStaticBorrow Ω a
  | .borrowMut ℓ w => w.isPlainVal && (findStaticLoanMut? Ω ℓ).isSome
  | .borrowShr ℓ _ => (findStaticLoanShrAbs? Ω ℓ).isSome
  | _ => Bool.false

/-- Drop `'static`-backed leaves on top-level variables or sub-holes of `v_self` paired against `.bot τ` in `v_other`. -/
private def dropOneSidedBotStaticAtHole (base : Hole) :
    Val → Val → State → State
  | v_self, .bot τ, Ω_self =>
    if v_self != .bot τ && valHasStaticBorrow Ω_self v_self then
      match base with
      | .id (.var x) =>
        withNat Ω_self.nextUnnamed fun u =>
        let (Ω₁, _) := emitStep Ω_self [] (.moveVarToAnon x τ u)
        let (Ω₂, _) := anonDropStaticAndToAbsSteps Ω₁ [] u []
        (emitStep Ω₂ [] (.eraseAnon u)).1
      | _ =>
        (clearHoleToBotSteps Ω_self [] base τ).1
    else Ω_self
  | .pair a₀ b₀, .pair a₁ b₁, Ω_self =>
    let Ω₁ := dropOneSidedBotStaticAtHole (.step base .fst) a₀ a₁ Ω_self
    dropOneSidedBotStaticAtHole (.step base .snd) b₀ b₁ Ω₁
  | .left a₀ _, .left a₁ _, Ω_self =>
    dropOneSidedBotStaticAtHole (.step base .left) a₀ a₁ Ω_self
  | .right a₀ _, .right a₁ _, Ω_self =>
    dropOneSidedBotStaticAtHole (.step base .right) a₀ a₁ Ω_self
  | _, _, Ω_self => Ω_self

private def dropOneSidedBotStaticVars (Ω_self Ω_other : State) : State :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω_other.env).foldl (fun Ω (id, v_other) =>
    match id with
    | .var x =>
      match Ω (.var x) with
      | some v_self => dropOneSidedBotStaticAtHole (.id (.var x)) v_self v_other Ω
      | none => Ω
    | .unnamed _ => Ω) Ω_self

/-- Check that every `.borrowShr ℓ_l _` in `v_l` sits at a sub-hole where `v_r` holds `.borrowShr ℓ_r _`
    and vice-versa, and neither `.borrowRes ℓ_l` nor `.borrowRes ℓ_r` occurs. -/
private def valShrLoansStrictlyPaired (ℓ_l ℓ_r : Loan) : Val → Val → Bool
  | .borrowShr ℓ₀ τ₀, .borrowShr ℓ₁ τ₁ =>
    if ℓ₀ == ℓ_l || ℓ₁ == ℓ_r then ℓ₀ == ℓ_l && ℓ₁ == ℓ_r && τ₀ == τ₁
    else Bool.true
  | .pair a₀ b₀, .pair a₁ b₁ =>
    valShrLoansStrictlyPaired ℓ_l ℓ_r a₀ a₁ && valShrLoansStrictlyPaired ℓ_l ℓ_r b₀ b₁
  | .left a₀ _, .left a₁ _ | .right a₀ _, .right a₁ _
  | .borrowMut _ a₀, .borrowMut _ a₁ | .loanShr _ a₀, .loanShr _ a₁ =>
    valShrLoansStrictlyPaired ℓ_l ℓ_r a₀ a₁
  | v₀, v₁ => !v₀.containsBorrowShrRes ℓ_l && !v₁.containsBorrowShrRes ℓ_r

private def shrLoansStrictlyPairedInStates (Ω_l Ω_r : State) (ℓ_l ℓ_r : Loan) : Bool :=
  !Ω_r.hasLoan ℓ_l && !Ω_l.hasLoan ℓ_r &&
  !(Ω_l.abs.any (fun A => A.containsBorrowShrRes ℓ_l)) &&
  !(Ω_r.abs.any (fun A => A.containsBorrowShrRes ℓ_r)) &&
  (Iris.Std.FiniteMap.toList (M := StateF) Ω_l.env).all (fun (id, v_l) =>
    match Ω_r id with
    | some v_r => valShrLoansStrictlyPaired ℓ_l ℓ_r v_l v_r
    | none => !v_l.containsBorrowShrRes ℓ_l) &&
  (Iris.Std.FiniteMap.toList (M := StateF) Ω_r.env).all (fun (id, v_r) =>
    match Ω_l id with
    | some _ => Bool.true
    | none => !v_r.containsBorrowShrRes ℓ_r)

/-- Align matching `'static` `.borrowMut` / `.borrowShr` leaves under `base` across `(Ω_l, Ω_r)`. -/
private def alignStaticEnvAtHole (base : Hole) :
    Val → Val → State × State → State × State
  | .pair a₀ b₀, .pair a₁ b₁, (Ω_l, Ω_r) =>
    let s₁ := alignStaticEnvAtHole (.step base .fst) a₀ a₁ (Ω_l, Ω_r)
    alignStaticEnvAtHole (.step base .snd) b₀ b₁ s₁
  | .left a₀ _, .left a₁ _, s =>
    alignStaticEnvAtHole (.step base .left) a₀ a₁ s
  | .right a₀ _, .right a₁ _, s =>
    alignStaticEnvAtHole (.step base .right) a₀ a₁ s
  | .borrowMut _ _, .borrowMut _ _, (Ω_l, Ω_r) =>
    match Ω_l.lookup base, Ω_r.lookup base with
    | some (.borrowMut ℓ_l w_l), some (.borrowMut ℓ_r w_r) =>
      if !base.insideBorrowedValue && !base.insideAbs &&
         (findStaticLoanMut? Ω_l ℓ_l).isSome && (findStaticLoanMut? Ω_r ℓ_r).isSome then
        let (Ω_l₁, Ω_r₁) :=
          if w_l != w_r && w_l.isPlainVal && w_r.isPlainVal && w_l.ty == w_r.ty then
            withNat (max Ω_l.nextSym Ω_r.nextSym) fun σ =>
            ((emitStep Ω_l [] (.toSym (.step base .borrowMut) σ w_l.ty)).1,
             (emitStep Ω_r [] (.toSym (.step base .borrowMut) σ w_l.ty)).1)
          else (Ω_l, Ω_r)
        if ℓ_l != ℓ_r && !Ω_r₁.hasLoan ℓ_l && !Ω_l₁.hasLoan ℓ_r &&
           Ω_l₁.validSubstLoanAnyBool ℓ_l && Ω_r₁.validSubstLoanAnyBool ℓ_r then
          withNat (max Ω_l₁.nextLoan Ω_r₁.nextLoan) fun ℓ_fresh =>
          ((emitStep Ω_l₁ [] (.substLoan ℓ_fresh ℓ_l)).1,
           (emitStep Ω_r₁ [] (.substLoan ℓ_fresh ℓ_r)).1)
        else (Ω_l₁, Ω_r₁)
      else (Ω_l, Ω_r)
    | _, _ => (Ω_l, Ω_r)
  | .borrowShr _ _, .borrowShr _ _, (Ω_l, Ω_r) =>
    match Ω_l.lookup base, Ω_r.lookup base with
    | some (.borrowShr ℓ_l τ_l), some (.borrowShr ℓ_r τ_r) =>
      if !base.insideBorrowedValue && !base.insideAbs && τ_l == τ_r && ℓ_l != ℓ_r &&
         (findStaticLoanShrAbs? Ω_l ℓ_l).isSome && (findStaticLoanShrAbs? Ω_r ℓ_r).isSome &&
         shrLoansStrictlyPairedInStates Ω_l Ω_r ℓ_l ℓ_r &&
         Ω_l.validSubstLoanAnyBool ℓ_l && Ω_r.validSubstLoanAnyBool ℓ_r then
        withNat (max Ω_l.nextLoan Ω_r.nextLoan) fun ℓ_fresh =>
        ((emitStep Ω_l [] (.substLoan ℓ_fresh ℓ_l)).1,
         (emitStep Ω_r [] (.substLoan ℓ_fresh ℓ_r)).1)
      else (Ω_l, Ω_r)
    | _, _ => (Ω_l, Ω_r)
  | _, _, s => s

private def staticValSortKey : Val → Nat × Nat
  | .loanMut ℓ _ => (0, ℓ)
  | .loanShr ℓ _ => (1, ℓ)
  | _ => (2, 0)

private def sortStaticAbsVals (Ω : State) : State :=
  match Ω.abs.find? RegionAbs.isStatic with
  | some A =>
    let sorted := A.vals.mergeSort fun a b =>
      let ka := staticValSortKey a
      let kb := staticValSortKey b
      ka.1 < kb.1 || (ka.1 == kb.1 && ka.2 <= kb.2)
    if sorted != A.vals then (emitStep Ω [] (.absPerm A.absId sorted)).1 else Ω
  | none => Ω

/-- Pre-join `'static` normalizer run at the entry of `joinAndCollapse?` before `prepareStatesForJoin?`. -/
private def prepareStaticForJoin (Ω_l₀ Ω_r₀ : State) : State × State :=
  if !(Ω_l₀.abs.any RegionAbs.isStatic || Ω_r₀.abs.any RegionAbs.isStatic) then
    (Ω_l₀, Ω_r₀)
  else
    -- 1. Drop `'static` leaves on dead `.unnamed` slots and one-sided `.bot`-paired variables
    let dropAnons (Ω : State) : State :=
      let Ω₁ := Ω.allUnnamed.foldl (fun s u => (dropStaticLeavesAtHoleSteps s [] (.id (.unnamed u))).1) Ω
      (emitStep Ω₁ [] .eraseAllAnons).1
    let Ω_l₁ := dropAnons Ω_l₀
    let Ω_r₁ := dropAnons Ω_r₀
    let Ω_l₂ := dropOneSidedBotStaticVars Ω_l₁ Ω_r₁
    let Ω_r₂ := dropOneSidedBotStaticVars Ω_r₁ Ω_l₂
    -- Immediately clean up orphaned `'static` loans/abstractions & consolidate `A_static` per branch
    let Ω_l₃ := cleanupAndConsolidateStaticAbs 32 Ω_l₂
    let Ω_r₃ := cleanupAndConsolidateStaticAbs 32 Ω_r₂
    -- Align `A_static.absId` across both branches when both still hold `A_static`
    let (Ω_l₄, Ω_r₄) :=
      match Ω_l₃.abs.find? RegionAbs.isStatic, Ω_r₃.abs.find? RegionAbs.isStatic with
      | some A_l, some A_r =>
        if A_l.absId == A_r.absId then (Ω_l₃, Ω_r₃)
        else if !Ω_r₃.hasAbsId A_l.absId then
          (Ω_l₃, (renameAbsId? Ω_r₃ A_r.absId A_l.absId).getD Ω_r₃)
        else if !Ω_l₃.hasAbsId A_r.absId then
          ((renameAbsId? Ω_l₃ A_l.absId A_r.absId).getD Ω_l₃, Ω_r₃)
        else
          withNat (max Ω_l₃.nextAbsId Ω_r₃.nextAbsId) fun sid =>
          ((renameAbsId? Ω_l₃ A_l.absId sid).getD Ω_l₃,
           (renameAbsId? Ω_r₃ A_r.absId sid).getD Ω_r₃)
      | _, _ => (Ω_l₃, Ω_r₃)
    -- 2. Scan matching environment holes `h` to coarsen differing `.borrowMut` payloads and unify branch-local `'static` loan IDs
    let (Ω_l₅, Ω_r₅) :=
      (Iris.Std.FiniteMap.toList (M := StateF) Ω_l₄.env).foldl (fun (s_l, s_r) (id, _) =>
        match id with
        | .var x =>
          match s_l (.var x), s_r (.var x) with
          | some v_l, some v_r => alignStaticEnvAtHole (.id (.var x)) v_l v_r (s_l, s_r)
          | _, _ => (s_l, s_r)
        | .unnamed _ => (s_l, s_r)) (Ω_l₄, Ω_r₄)
    -- Coarsen differing plain payloads on all same-ID `.loanShr ℓ` pairs in aligned `A_static` (even when `ℓ_l == ℓ_r`)
    let sharedShrLoans : List Loan :=
      match Ω_l₅.abs.find? RegionAbs.isStatic with
      | some A_l => (A_l.vals.flatMap Val.allLoansShr).eraseDups
      | none => []
    let (Ω_l₆, Ω_r₆) :=
      sharedShrLoans.foldl (fun (s_l, s_r) ℓ =>
        match s_l.findSharedLoanHole? ℓ, s_r.findSharedLoanHole? ℓ with
        | some h_l, some h_r =>
          if h_l.insideStaticAbs s_l && h_r.insideStaticAbs s_r then
            match s_l.lookup h_l, s_r.lookup h_r with
            | some (.loanShr _ w_l), some (.loanShr _ w_r) =>
              if w_l != w_r && w_l.isPlainVal && w_r.isPlainVal && w_l.ty == w_r.ty then
                withNat (max s_l.nextSym s_r.nextSym) fun σ =>
                ((emitStep s_l [] (.toSym (.step h_l .loanShr) σ w_l.ty)).1,
                 (emitStep s_r [] (.toSym (.step h_r .loanShr) σ w_l.ty)).1)
              else (s_l, s_r)
            | _, _ => (s_l, s_r)
          else (s_l, s_r)
        | _, _ => (s_l, s_r)) (Ω_l₅, Ω_r₅)
    -- Sort `A_static.vals` into canonical loan-ID order via `absPerm`
    (sortStaticAbsVals Ω_l₆, sortStaticAbsVals Ω_r₆)

/-- Normalize, join, and collapse two states `Ω₀` and `Ω₁` into a single unmarked candidate state `Ω_joined`. -/
def joinAndCollapse? (Ω₀ Ω₁ : State) (collapseFuel : Nat := 60) : Option State :=
  let Ω₀_w := collapsePreJoinWaits? 16 Ω₀
  let Ω₁_w := collapsePreJoinWaits? 16 Ω₁
  let (Ω₀_s, Ω₁_s) := prepareStaticForJoin Ω₀_w Ω₁_w
  match prepareStatesForJoin? Ω₀_s Ω₁_s with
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
