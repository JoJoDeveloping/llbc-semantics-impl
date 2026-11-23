import LeanDev.LLBCSharp.Basic.EnvStateITree

/-!
# ITree-Backed LLBC# Environment & Value Layer (`EnvState`)

Compatibility wrapper re-exporting `LeanDev.LLBCSharp.Basic.EnvStateITree`
without any `LeanDev.HLLC` dependency.
-/

namespace LeanDev.LLBCSharp

abbrev EvalVal := EvalValData
abbrev EvalValDefault := EvalValDefaultData
abbrev ValLiveAgree := ValLiveAgreeData
abbrev EnvState := EnvStateITree
abbrev pairDataValOpt := pairDataOpt

abbrev Val.activeLoansMut := Val.activeLoansMutI
abbrev Val.activeBorrowsMut := Val.activeBorrowsMutI
abbrev RegionAbs.loansMut := RegionAbs.loansMutI
abbrev RegionAbs.borrowsMut := RegionAbs.borrowsMutI
abbrev RegionAbs.numLoansMut := RegionAbs.numLoansMutI
abbrev RegionAbs.numBorrowsMut := RegionAbs.numBorrowsMutI
abbrev RegionAbs.allSyms := RegionAbs.allSymsI
abbrev State.allSyms := State.allSymsI
abbrev RegionAbs.allLoansShr := RegionAbs.allLoansShrI
abbrev State.allLoansShr := State.allLoansShrI

end LeanDev.LLBCSharp
