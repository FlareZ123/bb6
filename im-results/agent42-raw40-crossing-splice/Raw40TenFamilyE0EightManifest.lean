import Raw40TenFamilyE0EightCount

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace BB6.Agent42Raw40TenFamilyE0EightManifest

open BB6Coverage
open BB6.Agent42Raw40TenFamilyE0EightCount

def encodeState (q : Fin 6) : String :=
  match q.val with
  | 0 => "A"
  | 1 => "B"
  | 2 => "C"
  | 3 => "D"
  | 4 => "E"
  | _ => "F"

def encodeMove (mv : Move) : String :=
  (if mv.write then "1" else "0") ++
  (if mv.right then "R" else "L") ++ encodeState mv.next

/-- Unknown slots are `---`; assigned halts are `HALT`; ordinary moves
    use the standard six-state table code such as `1RB`. -/
def encodeTransition : Option (Option Move) → String
  | none => "---"
  | some none => "HALT"
  | some (some mv) => encodeMove mv

def encodeTable (p : PartialMachine) : String :=
  String.intercalate "_" ((List.finRange 6).map fun q =>
    encodeTransition (p (q, false)) ++ encodeTransition (p (q, true)))

def encodeAddress (address : List Move) : String :=
  String.intercalate "/" (address.map encodeMove)

/-- Exact branch-address/table export of the 66 E0Eight residual cylinders. -/
def manifest : List (String × String) :=
  remaining.map fun entry => (encodeAddress entry.1, encodeTable entry.2)

theorem manifest_count : manifest.length = 66 := by
  simpa [manifest] using count

#print axioms manifest_count

def manifestTSV : String :=
  "address\ttable\n" ++
    String.intercalate "\n" (manifest.map fun (address, table) => address ++ "\t" ++ table) ++ "\n"

#eval do
  IO.FS.writeFile "im-results/agent42-raw40-crossing-splice/E0Eight-66.tsv" manifestTSV
  IO.println "BEGIN_RAW40_E0_EIGHT_66"
  for (address, table) in manifest do
    IO.println (address ++ "\t" ++ table)
  IO.println "END_RAW40_E0_EIGHT_66"

end BB6.Agent42Raw40TenFamilyE0EightManifest
