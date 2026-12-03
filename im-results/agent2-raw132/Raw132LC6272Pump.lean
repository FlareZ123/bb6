import Agent46AutoPump
import Agent46CanonicalCut
import FARCheck

namespace BB6.Agent46Raw132LC6272
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact D1=1LE, F0-hole literal; do not identify with neighboring leaves. -/
def table : PartialMachine := FAR.fromCodes [7,19,11,6,13,20,17,18,10,3,24,4]

def family : PZ := ⟨0,(.periodic [false,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true]))),(.lit [false,false,true,true,true])⟩
def ops : List Action :=
  List.replicate 30 Action.step ++
  [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,true,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 38 Action.step ++
  List.replicate 7 Action.step ++
  [.right [true] [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,true,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 36 Action.step ++
  List.replicate 4 Action.step ++
  [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 38 Action.step ++
  List.replicate 7 Action.step ++
  [.right [true] [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 36 Action.step ++
  List.replicate 4 Action.step ++
  [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 38 Action.step ++
  List.replicate 7 Action.step ++
  [.right [true] [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,true,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 36 Action.step ++
  List.replicate 4 Action.step ++
  [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 38 Action.step ++
  List.replicate 7 Action.step ++
  [.right [true] [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true,true,true] [true,true,true,true,true,true] (.periodic [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [true,true,true,true] (.lit [false,true,true,true,true])) (.lit [false,false,false,false,true,true,true,false,true,true,true,true]) 6] ++
  List.replicate 36 Action.step ++
  List.replicate 5 Action.step ++
  List.replicate 15 Action.step ++
  List.replicate 33 Action.step ++
  List.replicate 19 Action.step ++
  List.replicate 17 Action.step ++
  List.replicate 19 Action.step ++
  List.replicate 8 Action.step ++
  List.replicate 11 Action.step ++
  List.replicate 29 Action.step ++
  List.replicate 15 Action.step ++
  List.replicate 13 Action.step

def cert : Cert := ⟨22391,family,1,ops,48,550⟩

theorem checked : Auto.check table cert = true := by decide

theorem growth (n : Nat) : run0 table (48*n+550) (family.eval n) = some (family.eval (1+n)) :=
  Auto.check_growth table cert checked n

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Auto.check_never table cert checked m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never m hm)

#print axioms checked
#print axioms growth
#print axioms cover
end BB6.Agent46Raw132LC6272
