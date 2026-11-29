import Raw40AnyStateCrossing
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent42Raw40A1REE10LCSplice
open BB6Coverage Agent42Crossing Agent42AnyStateCrossing

namespace M52
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 101 176 [(2,8)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 101 (-3) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 101 (-3) checkedCert m hm
#print axioms never
end M52
end BB6Coverage.Agent42Raw40A1REE10LCSplice
