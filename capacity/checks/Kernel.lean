import Capacity
import LeanExport.Basic
import Lean.Util.CollectAxioms

/-! Audit tooling, compiled after the proofs. No mathematical file imports
this script. Enumerate the actual module table, including private names. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut names := #[]
  for m in env.header.moduleNames, mod in env.header.moduleData do
    if (`Capacity).isPrefixOf m then
      for c in mod.constants do
        let kind := if c.isAxiom then "assumption" else if c.isUnsafe then "compiler"
          else if c.isPartial then "partial" else if c.isTheorem then "thm" else "data"
        let ax ← collectAxioms c.name
        IO.println s!"{m}\t{kind}\t{c.name}\t{String.intercalate "," (ax.toList.map toString)}"
        if !c.isUnsafe && !c.isPartial then names := names.push c.name
  if names.isEmpty then throwError "No local declarations"
  if let some path ← IO.getEnv "CAPACITY_EXPORT" then
    let h ← IO.FS.Handle.mk path .write
    IO.withStdout (IO.FS.Stream.ofHandle h) (LeanExport.dumpEnv env (some names.toList))

