import G16Rules
open G16

def emitList (f : α → String) (l : List α) : String := "[" ++ String.intercalate "," (l.map f) ++ "]"
def emitSignal : Signal → String
  | .active u => s!".active {u}"
  | .passive v => s!".passive {v}"
def emitWord (w : SparseWord) : String := s!"⟨{emitList (fun (g,s) => s!"({g},{emitSignal s})") w.events},{w.tail}⟩"
def emitRWord (w : RWord) : String := emitList (fun (w,n) => s!"({emitWord w},{n})") w

partial def gen (h : IO.FS.Handle) (fuel rf tf : Nat) (xs : List Nat) (w : RWord) (idx : Nat) : IO Nat := do
  if fuel = 0 then throw (IO.userError "fuel")
  h.putStrLn s!"def w{idx} : RWord := {emitRWord w}"
  h.putStrLn s!"def xs{idx} : List Nat := {xs}"
  match xs with
  | [] => throw (IO.userError "empty")
  | [x] =>
    match rSeek w with
    | none =>
      h.putStrLn s!"theorem safe{idx} : Safe xs{idx} (rDense w{idx}) := safe_end_cert {x} w{idx} (by rfl)"
      return idx
    | some (m,u,r) =>
      let p := x+m+u
      let some ys := topSafe tf p | throw (IO.userError "hit")
      let last ← gen h (fuel-1) rf tf ys r (idx+1)
      h.putStrLn s!"theorem safe{idx} : Safe xs{idx} (rDense w{idx}) := safe_top_cert {tf} {x} {m} {u} xs{idx+1} w{idx} w{idx+1} (by rfl) (by rfl) safe{idx+1}"
      return last
  | x::y::ys =>
    let some (z,o) := runRWordFast rf x w | throw (IO.userError "replay fuel")
    let last ← gen h (fuel-1) rf tf (y::ys) o (idx+1)
    h.putStrLn s!"theorem safe{idx} : Safe xs{idx} (rDense w{idx}) := safe_inner_cert {rf} {x} {z} xs{idx+1} w{idx} w{idx+1} (by rfl) safe{idx+1}"
    return last

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let h ← IO.FS.Handle.mk args[1]! .write
  h.putStrLn "import G16Rules\nopen G16\nnamespace G16.Generated\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0"
  let last ← gen h 512 64 128 [9,10] (initialWord n) 0
  h.putStrLn s!"theorem certificate : ∀ k < {n}, ∀ p, topP (orbit [9,10] k) = some p → ¬PowHit p := by\n  apply safe_source {n} [9,10] ⟨9,10,[],rfl⟩\n  rw [←initialWord_dense]\n  exact safe0\n#print axioms certificate\nend G16.Generated"
  IO.println s!"generated {last+1} stages"
