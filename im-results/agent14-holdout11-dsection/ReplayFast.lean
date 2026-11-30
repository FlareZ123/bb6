import D0CertifiedReplay
open BB6.Agent14Holdout11

def main (args : List String) : IO Unit := do
  let n := (args.headD "5000").toNat!
  IO.println (replayReport 100000 n)
