import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["index", objects] =>
    let paths := (← IO.FS.readFile objects).splitOn "\n"
    for path in paths do
      if !path.isEmpty then
        let (data, _) ← readModuleData path
        IO.println <| Json.compress <| Json.mkObj [
          ("path", toJson path), ("imports", toJson (data.imports.map fun i => i.module.toString)),
          ("declarations", toJson data.constants.size)]
  | _ => throw (IO.userError "usage: index objects")
