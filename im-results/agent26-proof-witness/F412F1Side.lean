import F412Partition
import ZipAuditCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Side
open BB6Coverage BB6.Agent26F412Graft BB6Coverage.Agent10ZipAudit

namespace Case0
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,true,4⟩) (0,true) (some ⟨false,true,3⟩)) (4,true) (some ⟨true,true,5⟩)) (5,false) (some ⟨false,true,0⟩)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  zipCycle_sound p 236 81 true (8) (by decide) (by decide) m hm
#print axioms never
end Case0

namespace Case1
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,false,4⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨true,true,0⟩)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  zipCycle_sound p 98 65 false (4) (by decide) (by decide) m hm
#print axioms never
end Case1

namespace Case2
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,2⟩) (0,true) (some ⟨false,true,4⟩)) (1,true) (some ⟨false,false,2⟩)) (5,false) (some ⟨true,true,0⟩)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  zipCycle_sound p 235 281 false (11) (by decide) (by decide) m hm
#print axioms never
end Case2

namespace Case3
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,0⟩)) (1,true) (some ⟨false,true,3⟩)) (5,false) (some ⟨false,true,0⟩)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  zipCycle_sound p 50 91 true (-4) (by decide) (by decide) m hm
#print axioms never
end Case3

namespace Case4
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,5⟩) (0,true) (some ⟨true,true,4⟩)) (1,true) (some ⟨false,false,0⟩)) (5,false) (some ⟨true,true,0⟩)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  zipCycle_sound p 69 51 false (3) (by decide) (by decide) m hm
#print axioms never
end Case4

end BB6.Agent26F412F1Side
