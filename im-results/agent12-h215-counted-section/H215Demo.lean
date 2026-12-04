import H215Evaluator
open H215 H215.Compressed
def main : IO Unit := do
  match walk 32925 cursorSeed with
  | none => IO.println "none"
  | some d => IO.println (repr d)
