import Lean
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

namespace LeanDev.ITree.Format

open Lean Elab Command Meta

private def printITreeCore (id : Ident) (showLater : Bool) : CommandElabM Unit := do
  let declName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo declName
  let tyFmt ← liftTermElabM <| withOptions (fun o => o.setBool `pp.itree.later showLater) do
    ppExpr info.type
  match info.value? with
  | some val =>
    let valFmt ← liftTermElabM <| withOptions (fun o => o.setBool `pp.itree.later showLater) do
      ppExpr val
    logInfo m!"def {declName} : {tyFmt} :=\n{valFmt}"
  | none =>
    logInfo m!"{declName} : {tyFmt}"

/-- Pretty-prints an `ITree` definition using the registered `ITree` delaborators. -/
syntax (name := printITreeCmd) "#print_itree " ident : command

/-- Pretty-prints an `ITree` definition with `pp.itree.later` disabled for compact inspection. -/
syntax (name := printITreeNoLaterCmd) "#print_itree! " ident : command

@[command_elab printITreeCmd]
def elabPrintITreeCmd : CommandElab := fun stx => do
  let `(command| #print_itree $id:ident) := stx | throwUnsupportedSyntax
  printITreeCore id true

@[command_elab printITreeNoLaterCmd]
def elabPrintITreeNoLaterCmd : CommandElab := fun stx => do
  let `(command| #print_itree! $id:ident) := stx | throwUnsupportedSyntax
  printITreeCore id false

end LeanDev.ITree.Format
