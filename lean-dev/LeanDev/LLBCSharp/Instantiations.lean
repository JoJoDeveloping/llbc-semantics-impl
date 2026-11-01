import LeanDev.LLBCSharp.CallFraming
import LeanDev.LLBCSharp.ReorgEdge_EndAbstraction
import LeanDev.LLBCSharp.ReorgEdge_EndSharedLoan
import LeanDev.LLBCSharp.ReorgEdge_EndShrResBorrow
import LeanDev.LLBCSharp.ReorgEdge_EndMutBorrow
import LeanDev.LLBCSharp.ReorgEdge_ExpandPair

namespace LeanDev.LLBCSharp

/-- Complete instantiation of `ReorgEdgeCaseHyp` from the proven reorganization edge-case theorems. -/
theorem reorgEdgeCaseHyp_holds : ReorgEdgeCaseHyp where
  endAbstraction_toSymbolic_in_abs := fun _hΩ_l => Reorg.endAbstraction_toSymbolic_in_abs_holds
  endAbstraction_toAbs_mem := fun _hΩ_l => Reorg.endAbstraction_toAbs_mem_holds
  endAbstraction_edge := Reorg.endAbstraction_edge_holds
  endSharedLoan_not_insideAbs_edge := fun _hΩ_l => Reorg.endSharedLoan_not_insideAbs_edge_holds
  endSharedReservedBorrow_edge := Reorg.endSharedReservedBorrow_edge_holds
  activateReserved_edge := fun _hΩ_l => Reorg.activateReserved_edge_holds
  endMutBorrow_edge := Reorg.endMutBorrow_edge_holds
  expandPair_edge := Reorg.expandPair_edge_holds

/-- Complete instantiation of `SimPreservationHyp prog` for any symbolic program `prog`. -/
theorem simPreservationHyp_holds {prog : Prog} : SimPreservationHyp prog :=
  simPreservationHyp_of_edges reorgEdgeCaseHyp_holds rvalEdgeCaseHyp_holds

end LeanDev.LLBCSharp
