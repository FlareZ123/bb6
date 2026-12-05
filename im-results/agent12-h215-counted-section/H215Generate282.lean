import H215WalkJoin
open H215 H215.Compressed
def segStr (s : Seg) : String :=
  s!"⟨{repr s.word},{s.phase},{s.len}⟩"
def wordStr (w : Word) : String := "[" ++ String.intercalate "," (w.map segStr) ++ "]"
def curStr (c : Cursor) : String :=
  s!"⟨{c.time},{c.sections},⟨{repr c.cfg.q},{c.cfg.b},{wordStr c.cfg.l},{wordStr c.cfg.r}⟩⟩"
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let mut c := cursorSeed
  let mut data := "import H215WalkJoin\nnamespace H215.Compressed\n"
  for i in [:330] do
    let n := if i=329 then 25 else 100
    match walk n c with
    | none => throw (IO.userError "halt")
    | some d =>
      data := data ++ s!"def cp{i+1} : Cursor := {curStr d}\n"
      c := d
  data := data ++ "end H215.Compressed\n"
  IO.FS.writeFile (dir ++ "/H215Checkpoints.lean") data
  for k in [:33] do
    let mut block := "import H215Checkpoints\nnamespace H215.Compressed\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
    for j in [:10] do
      let i := 10*k+j+1
      let n := if i=330 then 25 else 100
      let prev := if i=1 then "cursorSeed" else s!"cp{i-1}"
      block := block ++ s!"theorem step{i} : walk {n} {prev} = some cp{i} := by decide\n"
      if j>0 then
        let first := if k=0 then "cursorSeed" else s!"cp{10*k}"
        let p := if j=1 then s!"step{i-1}" else s!"join{i-1}"
        let total := 100*j+n
        block := block ++ s!"theorem join{i} : walk {total} {first} = some cp{i} := walk_join {p} step{i}\n"
    block := block ++ s!"#print axioms join{10*k+10}\nend H215.Compressed\n"
    IO.FS.writeFile (dir ++ s!"/H215Block{k}.lean") block
  let mut final := "import H215EvaluatorTransport\nimport H215Root282Post\n"
  for k in [:33] do final := final ++ s!"import H215Block{k}\n"
  final := final ++ "namespace H215.Compressed\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nattribute [local irreducible] walk\n"
  for k in [1:33] do
    let p := if k=1 then "join10" else s!"total{k-1}"
    let n := if k=32 then 32925 else 1000*(k+1)
    let a := 1000*k
    let b := if k=32 then 925 else 1000
    final := final ++ s!"theorem total{k} : walk {n} cursorSeed = some cp{10*(k+1)} := @walk_join {a} {b} cursorSeed cp{10*k} cp{10*(k+1)} {p} join{10*(k+1)}\n"
  final := final ++ "theorem certified282 : H215.run 130177570855276769999 (A0 blank blank) = some (sem cp330.cfg) := @walk_seed_sound 32925 cp330 total32\n"
  final := final ++ "theorem exact_endpoint : cp330 = ⟨130177570855276769999,282,⟨Q.A,false,[⟨[true,true],0,2⟩,⟨[false,true],0,1746239⟩,⟨[true],3,402975⟩,⟨[false,true],3,19342877⟩,⟨[true,true,true],0,4835716⟩],[⟨[true,false,true],1746239,1⟩]⟩⟩ := rfl\n"
  final := final ++ "theorem certified282_original {c : BB6Coverage.Config} (hc : H215.relative c = A0 blank blank) : ∃ e, BB6Coverage.run H215.table 130177570855276769999 c = some e ∧ H215.relative e = sem cp330.cfg := @lift_walk 32925 cp330 c total32 hc\n"
  final := final ++ "theorem certified282_marked : ∃ n c, 130177570855276769999<n ∧ H215.run n (A0 blank blank)=some c ∧ MarkedOutcome 26327808 c := by\n  apply root282_to_marked\n  have he := certified282\n  rw [exact_endpoint] at he\n  exact he\n"
  final := final ++ "#print axioms certified282_marked\n#print axioms total32\n#print axioms certified282\n#print axioms certified282_original\nend H215.Compressed\n"
  IO.FS.writeFile (dir ++ "/H215Certified282.lean") final
