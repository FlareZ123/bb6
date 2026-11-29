import Raw40AnyStateCrossing
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent42Raw40E11LFSplice
open BB6Coverage Agent42Crossing Agent42AnyStateCrossing

namespace M1430
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 2 table
def cert : Certificate := witnessFrom oriented (initialZ 2) 31 79 [(1,6)]
theorem checkedCert : checkedFrom oriented cert (initialZ 2) 31 (-3) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 2 table cert 31 (-3) checkedCert m hm
#print axioms never
end M1430
end BB6Coverage.Agent42Raw40E11LFSplice
