import Box11E4Lift

open BB6.Agent48Box11E4Lift

def e4ResidualMass (xs : List (Array Nat)) : Nat :=
  (xs.map BB6.Agent48Box11Lift.mass).sum

#eval do
  let before := residualE4BaseAt4261
  let after := residualE4At4261
  let rows := BB6.Agent48Box11.b1Codes.map fun b =>
    let beforeB := before.filter (fun cs => cs[3]! == b)
    let afterB := after.filter (fun cs => cs[3]! == b)
    s!"{b},{beforeB.length},{e4ResidualMass beforeB},{afterB.length},{e4ResidualMass afterB}"
  let total := s!"TOTAL,{before.length},{e4ResidualMass before},{after.length},{e4ResidualMass after}"
  let header := "B1,before_cylinders,before_mass,after_cylinders,after_mass"
  let content := String.intercalate "\n" (header :: total :: rows) ++ "\n"
  IO.FS.writeFile "e4-residual-summary.csv" content
