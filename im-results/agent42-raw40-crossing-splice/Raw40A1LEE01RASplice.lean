import CrossingGenerate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent42Raw40A1LEE01RASplice
open BB6Coverage Agent42Crossing

namespace M357
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none
def cert : Certificate := witness table 54 121 [(1,9)]
theorem checkedCert : checked table cert 54 (-4) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Agent42Crossing.never table cert 54 (-4) checkedCert m hm
#print axioms never
end M357

namespace M1091
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def cert : Certificate := witness table 55 151 [(0,12)]
theorem checkedCert : checked table cert 55 (-5) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Agent42Crossing.never table cert 55 (-5) checkedCert m hm
#print axioms never
end M1091

namespace M1337
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
def cert : Certificate := witness table 34 34 [(1,6)]
theorem checkedCert : checked table cert 34 (-4) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Agent42Crossing.never table cert 34 (-4) checkedCert m hm
#print axioms never
end M1337

namespace M1338
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def cert : Certificate := witness table 12 24 [(0,5)]
theorem checkedCert : checked table cert 12 (-2) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Agent42Crossing.never table cert 12 (-2) checkedCert m hm
#print axioms never
end M1338

namespace M1354
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
def cert : Certificate := witness table 12 22 [(0,5)]
theorem checkedCert : checked table cert 12 (-2) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  Agent42Crossing.never table cert 12 (-2) checkedCert m hm
#print axioms never
end M1354
end BB6Coverage.Agent42Raw40A1LEE01RASplice
