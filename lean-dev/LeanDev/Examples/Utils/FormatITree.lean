import LeanDev.LLBC.Syntax
import LeanDev.PL.Compilation
import LeanDev.Examples.Utils.FormatLLBC
import LeanDev.Examples.Utils.FormatPL

namespace LeanDev.LLBC

/-- Print the LLBC source program and its compiled PL target program (HLLC-free). -/
def printExample (name : String) (prog : Prog) : IO Unit := do
  IO.println s!"=== {name} ==="
  IO.println s!"LLBC:\n{Prog.toStr prog}\n"
  IO.println s!"Compiled PL:\n{PL.Prog.toStr (PL.compileProg prog)}\n"

end LeanDev.LLBC
