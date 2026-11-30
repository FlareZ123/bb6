import FastBiDFA
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LB16170
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none
def leftGraph : Graph := ⟨#[0,1,4,2,3,16,14,10,14,5,6,8,7,5,29,24,9,12,14,10,6,11,9,12,13,18,19,15,29,24,6,11,17,16,14,15,20,16,29,24,14,21,6,22,9,12,6,22,25,27,26,0,0,0,28,16,14,10,0,0], #[[(false,0)],[(true,0)],[(true,1)],[(false,2)],[(false,1)],[(true,4),(true,6)],[(false,5),(false,10),(false,15),(false,21)],[(false,6)],[(true,5)],[(false,8),(false,11),(false,22)],[(true,3),(true,9),(true,28)],[(true,10),(true,15)],[(true,8),(true,11),(true,22)],[(false,12)],[(false,3),(false,4),(false,9),(false,17),(false,20),(false,28)],[(true,13),(true,17)],[(true,2),(true,16),(true,18),(true,27)],[(false,16)],[(true,12)],[(false,13)],[(false,18)],[(true,20)],[(true,21)],[],[(true,7),(true,14),(true,19)],[(false,24)],[(false,25)],[(true,24)],[(false,27)],[(false,7),(false,14),(false,19)] ]⟩
def rightGraph : Graph := ⟨#[0,1,11,2,24,3,4,5,7,6,11,17,11,17,9,8,11,17,9,10,11,17,13,12,0,0,15,14,0,0,0,16,0,0,24,18,19,20,7,21,11,17,11,17,23,20,7,6,13,25,0,0], #[[(false,0)],[(true,0)],[(true,1)],[(true,2)],[(false,3)],[(true,3)],[(true,4)],[(false,4),(false,19)],[(true,7)],[(false,7),(false,9)],[(true,9)],[(false,1),(false,5),(false,6),(false,8),(false,10),(false,20),(false,21)],[(true,11)],[(false,11),(false,24)],[(true,13)],[(false,13)],[(true,15)],[(true,5),(true,6),(true,8),(true,10),(true,20),(true,21)],[(true,17)],[(false,18)],[(true,18)],[(true,19)],[],[],[(false,2),(false,17)],[(true,24)] ]⟩
open Lean in
partial def trieSyntax (mask : Nat) : MacroM (TSyntax `term) := do
  if mask == 0 then `(.empty) else if mask == 1 then `(.leaf) else do
    let even := (List.range (mask.log2+1)).foldl (fun r i => if i % 2 == 0 && mask.testBit i then r + 2^(i/2) else r) 0
    let odd := (List.range (mask.log2+1)).foldl (fun r i => if i % 2 == 1 && mask.testBit i then r + 2^(i/2) else r) 0
    let e ← trieSyntax even
    let o ← trieSyntax odd
    `(.branch $e $o)
macro "trieMask" n:num : term => trieSyntax n.getNat
def row0 : Array Trie := #[trieMask 1345,trieMask 83200,trieMask 83200,trieMask 17313424,trieMask 525976,trieMask 2184514,trieMask 788121,trieMask 262152,trieMask 3229026,trieMask 20721659,trieMask 2184514,trieMask 3229026,trieMask 87296,trieMask 17575577,trieMask 262152,trieMask 2184514,trieMask 83200,trieMask 17313424,trieMask 83200,trieMask 262152,trieMask 20459506,trieMask 2184514,trieMask 3229026,trieMask 0,trieMask 2098498,trieMask 0,trieMask 0,trieMask 83200,trieMask 788121,trieMask 0]
def row1 : Array Trie := #[trieMask 2098528,trieMask 3147104,trieMask 3147104,trieMask 35673408,trieMask 35673408,trieMask 37098860,trieMask 36853094,trieMask 1280,trieMask 3540332,trieMask 35673408,trieMask 37098860,trieMask 3540332,trieMask 3147104,trieMask 35804484,trieMask 1280,trieMask 37098860,trieMask 3147104,trieMask 35673408,trieMask 3147104,trieMask 1280,trieMask 35673408,trieMask 37098860,trieMask 3540332,trieMask 0,trieMask 2098496,trieMask 3147106,trieMask 0,trieMask 3147104,trieMask 35673408,trieMask 0]
def row2 : Array Trie := #[trieMask 16,trieMask 524305,trieMask 524304,trieMask 0,trieMask 0,trieMask 787097,trieMask 0,trieMask 0,trieMask 17304209,trieMask 0,trieMask 20844543,trieMask 17304209,trieMask 524304,trieMask 0,trieMask 0,trieMask 20844543,trieMask 524304,trieMask 0,trieMask 524304,trieMask 0,trieMask 0,trieMask 20844542,trieMask 17304209,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 524304,trieMask 0,trieMask 0]
def row3 : Array Trie := #[trieMask 0,trieMask 656,trieMask 41600,trieMask 524304,trieMask 524304,trieMask 131588,trieMask 524304,trieMask 0,trieMask 567953,trieMask 524304,trieMask 918173,trieMask 567953,trieMask 828057,trieMask 524304,trieMask 0,trieMask 131588,trieMask 41600,trieMask 524304,trieMask 43648,trieMask 0,trieMask 524304,trieMask 787097,trieMask 567953,trieMask 0,trieMask 131076,trieMask 0,trieMask 0,trieMask 524945,trieMask 524304,trieMask 0]
def row4 : Array Trie := #[trieMask 0,trieMask 8,trieMask 262153,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 787097,trieMask 0,trieMask 0,trieMask 4065279,trieMask 4065279,trieMask 0,trieMask 0,trieMask 0,trieMask 262152,trieMask 0,trieMask 262152,trieMask 0,trieMask 0,trieMask 0,trieMask 4065278,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0]
def row5 : Array Trie := #[trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 131076,trieMask 0,trieMask 0,trieMask 4065279,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 4065279,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0]
def row6 : Array Trie := #[trieMask 0,trieMask 0,trieMask 2,trieMask 1,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 3147106,trieMask 787097,trieMask 0,trieMask 3147106,trieMask 3147106,trieMask 787097,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 3147106,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0]
def row7 : Array Trie := #[trieMask 0,trieMask 4,trieMask 0,trieMask 131076,trieMask 4,trieMask 131076,trieMask 0,trieMask 0,trieMask 131076,trieMask 4065279,trieMask 131076,trieMask 131076,trieMask 0,trieMask 4065279,trieMask 0,trieMask 131076,trieMask 0,trieMask 131076,trieMask 0,trieMask 0,trieMask 131076,trieMask 131076,trieMask 131076,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0]
def row8 : Array Trie := #[trieMask 656,trieMask 524952,trieMask 787096,trieMask 41600,trieMask 41600,trieMask 17312400,trieMask 567953,trieMask 512,trieMask 20844542,trieMask 828057,trieMask 17312400,trieMask 20844542,trieMask 4065278,trieMask 43648,trieMask 512,trieMask 17312400,trieMask 787096,trieMask 41600,trieMask 787096,trieMask 512,trieMask 41600,trieMask 17312400,trieMask 20844542,trieMask 0,trieMask 640,trieMask 524945,trieMask 0,trieMask 524944,trieMask 41600,trieMask 0]
def row9 : Array Trie := #[trieMask 8,trieMask 0,trieMask 0,trieMask 262152,trieMask 262152,trieMask 262152,trieMask 262152,trieMask 0,trieMask 0,trieMask 4065279,trieMask 262152,trieMask 0,trieMask 0,trieMask 262152,trieMask 0,trieMask 262152,trieMask 0,trieMask 262152,trieMask 0,trieMask 0,trieMask 262152,trieMask 262152,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 262152,trieMask 0]
def row10 : Array Trie := #[trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 0]
def row11 : Array Trie := #[trieMask 524952,trieMask 0,trieMask 0,trieMask 787096,trieMask 787096,trieMask 0,trieMask 20844542,trieMask 20721659,trieMask 0,trieMask 4065278,trieMask 0,trieMask 0,trieMask 0,trieMask 787096,trieMask 17312400,trieMask 0,trieMask 0,trieMask 787096,trieMask 0,trieMask 20459506,trieMask 787096,trieMask 0,trieMask 0,trieMask 0,trieMask 0,trieMask 524944,trieMask 787097,trieMask 0,trieMask 787096,trieMask 640]
def cert : BB6.Agent32FastBiDFA.Cert := ⟨leftGraph,rightGraph,#[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]⟩
theorem checked0 : rowCheck table cert 0 false = true := by decide
theorem checked1 : rowCheck table cert 0 true = true := by decide
theorem checked2 : rowCheck table cert 1 false = true := by decide
theorem checked3 : rowCheck table cert 1 true = true := by decide
theorem checked4 : rowCheck table cert 2 false = true := by decide
theorem checked5 : rowCheck table cert 2 true = true := by decide
theorem checked6 : rowCheck table cert 3 false = true := by decide
theorem checked7 : rowCheck table cert 3 true = true := by decide
theorem checked8 : rowCheck table cert 4 false = true := by decide
theorem checked9 : rowCheck table cert 4 true = true := by decide
theorem checked10 : rowCheck table cert 5 false = true := by decide
theorem checked11 : rowCheck table cert 5 true = true := by decide
theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by
  apply BB6.Agent32FastBiDFA.check_of_rows
  · decide
  · decide
  · decide
  · intro q a
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32FastBiDFA.never table cert checked m hm
#print axioms never
end BB6.Agent11Raw56.LB16170
