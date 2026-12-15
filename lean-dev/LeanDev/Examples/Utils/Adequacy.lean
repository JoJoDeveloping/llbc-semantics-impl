import LeanDev.Translation.Syntax
import LeanDev.Adequacy

namespace LeanDev.LLBCSharp

/-! ## Direct Iris Adequacy Helpers for Borrow-Checked Programs -/

export LeanDev (initPLRtState PLCallPostPlain adequate_mono plCallPostPlain_eq_lit
  pl_adequate_of_itree_wpWith pl_safe_allow_unwind_abort_of_itree_wp pl_adequate_abort_of_itree_wp
  pl_safe_allow_unwind_abort_unit_of_itree_wp pl_safe_allow_unwind_abort_int_of_itree_wp
  pl_adequate_abort_unit_of_itree_wp pl_adequate_abort_int_of_itree_wp
  pl_adequate_of_itree_wp
  pl_adequate_lit_of_itree_wp pl_adequate_unit_of_itree_wp pl_adequate_int_of_itree_wp)

end LeanDev.LLBCSharp
