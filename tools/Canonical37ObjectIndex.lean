import Lean

open Lean

/-- Streaming direct imports from real rc2 object files, not source descriptors. -/
unsafe def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path := line.trimAsciiEnd.toString
    let (data, _) ← readModuleData path
    if data.isModule then throw (IO.userError s!"split object: {path}")
    output.putStrLn (Json.compress (Json.mkObj [
      ("path", toJson path),
      ("imports", toJson (data.imports.map fun i => i.module.toString)),
      ("declarations", toJson data.constants.size)]))
    output.flush
