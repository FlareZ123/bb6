import Raw40AnyStateCrossing
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent42Raw40A1REE10LDSplice
open BB6Coverage Agent42Crossing Agent42AnyStateCrossing

namespace M355
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 879 426 [(11,14),(23,28)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 879 (-19) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 879 (-19) checkedCert m hm
#print axioms never
end M355

namespace M356
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 55 80 [(2,6)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 55 (-3) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 55 (-3) checkedCert m hm
#print axioms never
end M356

namespace M436
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial true 5 table
def cert : Certificate := witnessFrom oriented (initialZ 5) 113 112 [(2,6)]
theorem checkedCert : checkedFrom oriented cert (initialZ 5) 113 (-5) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented true 5 table cert 113 (-5) checkedCert m hm
#print axioms never
end M436

namespace M887
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 1338 208 [(7,11)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 1338 (-20) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 1338 (-20) checkedCert m hm
#print axioms never
end M887

namespace M888
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 1152 126 [(7,11)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 1152 (-20) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 1152 (-20) checkedCert m hm
#print axioms never
end M888

namespace M889
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial true 2 table
def cert : Certificate := witnessFrom oriented (initialZ 2) 122 94 [(1,5)]
theorem checkedCert : checkedFrom oriented cert (initialZ 2) 122 (-14) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented true 2 table cert 122 (-14) checkedCert m hm
#print axioms never
end M889

namespace M896
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 319 86 [(6,11)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 319 (-9) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 319 (-9) checkedCert m hm
#print axioms never
end M896

namespace M901
def table : PartialMachine := fun slot => match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | _,_ => none
def oriented : PartialMachine := orientPartial false 0 table
def cert : Certificate := witnessFrom oriented (initialZ 0) 1186 128 [(7,11)]
theorem checkedCert : checkedFrom oriented cert (initialZ 0) 1186 (-20) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_oriented false 0 table cert 1186 (-20) checkedCert m hm
#print axioms never
end M901
end BB6Coverage.Agent42Raw40A1REE10LDSplice
