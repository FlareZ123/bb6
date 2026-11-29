import Agent46AutoPump
import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent5Extra6Growth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto BB6.Agent13BlankDelay

def bits (s : String) : List Bool := s.toList.map (· == '1')
def family : PZ := ⟨3,(.lit []),(.periodic (bits "100100100100") (bits "100100100100100100100100100100100100100100") (.lit (bits "10")))⟩
def ops (v : Bool) : List Action :=
  List.replicate 1 Action.step ++
  [.right (bits "1") (bits "00100100100") (bits "100100100100100100100100100100100100100100") (bits "100100100100100100100100100100100100100100") (.lit (bits "1")) (.lit (bits "10")) 42] ++
  List.replicate (if v then 23 else 21) Action.step ++
  [.left (bits "00100100100100") (bits "11") (bits "100100100100100100100100100100100100100100") (bits "100100100100100100100100100100100100100100") (.lit (bits "1")) (.lit (bits "10")) 154] ++
  List.replicate (if v then 104 else 102) Action.step ++
  [.right (bits "1") (bits "00100100100100") (bits "100100100100100100100100100100100100100100") (bits "100100100100100100100100100100100100100100") (.lit (bits "100101001")) (.lit (bits "10")) 42] ++
  List.replicate (if v then 41 else 39) Action.step ++
  [.left (bits "00100100100100") (bits "0") (bits "100100100100100100100100100100100100100100") (bits "010010010010010010010010010010010010010010") (.lit (bits "100101001")) (.lit (bits "010010")) 154] ++
  List.replicate (if v then 89 else 87) Action.step ++
  [.right (bits "0") (bits "10010010010010") (bits "010010010010010010010010010010010010010010") (bits "001001001001001001001001001001001001001001") (.lit (bits "001001011")) (.lit (bits "010010")) 42] ++
  List.replicate (if v then 55 else 53) Action.step ++
  [.left (bits "01001001001001") (bits "101") (bits "001001001001001001001001001001001001001001") (bits "100100100100100100100100100100100100100100") (.lit (bits "001001011")) (.lit (bits "10010010")) 154] ++
  List.replicate (if v then 249 else 245) Action.step ++
  [.right (bits "1") (bits "00100100100100") (bits "100100100100100100100100100100100100100100") (bits "100100100100100100100100100100100100100100") (.lit (bits "100100101001001001001001")) (.lit (bits "10010010")) 42] ++
  List.replicate (if v then 69 else 67) Action.step ++
  [.left (bits "00100100100100") (bits "0") (bits "100100100100100100100100100100100100100100") (bits "010010010010010010010010010010010010010010") (.lit (bits "100100101001001001001001")) (.lit (bits "010010010010")) 154] ++
  List.replicate 195 Action.step

namespace L51
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | _,_ => none

def cert : Cert := ⟨80,family,1,ops false,784,810⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (784*n+810) (family.eval n) = some (family.eval (n+1)) := by
  simpa [cert,Nat.add_comm] using check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ fun m hm => weighted_never B m (never m hm)
#print axioms cover
#print axioms checked
#print axioms growth
#print axioms never
end L51
namespace L52
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,false,1⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | _,_ => none

def cert : Cert := ⟨82,family,1,ops true,784,826⟩
theorem checked : check table cert = true := by decide +kernel
theorem growth (n : Nat) : run0 table (784*n+826) (family.eval n) = some (family.eval (n+1)) := by
  simpa [cert,Nat.add_comm] using check_growth table cert checked n
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ fun m hm => weighted_never B m (never m hm)
#print axioms cover
#print axioms checked
#print axioms growth
#print axioms never
end L52
end BB6.Agent5Extra6Growth
