import Raw40AnyStateCrossing
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent42Raw40A1REE10LASplice
open BB6Coverage Agent42Crossing Agent42AnyStateCrossing

namespace M163
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial true 5 table
def cert : Certificate := witnessFrom oriented (initialZ 5) 829 458 [(1,9),(25,27)]
theorem checkedCert : checkedFrom oriented cert (initialZ 5) 829 (-23) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented true 5 table cert 829 (-23) checkedCert m hm
#print axioms never
end M163
end BB6Coverage.Agent42Raw40A1REE10LASplice
