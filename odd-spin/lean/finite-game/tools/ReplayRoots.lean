import Lean4Lean.Replay

open Lean Lean4Lean.Replay

/-- Single-root CLI for Lean4Lean v4.34's public fresh replay API. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [modName, rootName] := args
    | throw <| IO.userError "Expected two arguments, a module name and a theorem name"
  let n ← replayFromFresh modName.toName (decl := some rootName.toName)
  if n == 0 then throw <| IO.userError "No declarations checked"
  IO.println s!"Lean4Lean fresh replay of {rootName} passed, {n} declarations"
