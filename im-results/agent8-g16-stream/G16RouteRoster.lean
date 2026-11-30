import G16LiteralRoutes
import HardRootParents

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace G16RouteRoster
open G16LiteralRoutes BB6.Agent19HardRoot
theorem parent2_roster : (addr2,parent2) ∈ roster :=
  member_of_check _ _ (by decide +kernel)
#print axioms parent2_roster
theorem parent8_roster : (addr8,parent8) ∈ roster :=
  member_of_check _ _ (by decide +kernel)
#print axioms parent8_roster
theorem parent9_roster : (addr9,parent9) ∈ roster :=
  member_of_check _ _ (by decide +kernel)
#print axioms parent9_roster
theorem parent10_roster : (addr10,parent10) ∈ roster :=
  member_of_check _ _ (by decide +kernel)
#print axioms parent10_roster
theorem parent140_roster : (addr140,parent140) ∈ roster :=
  member_of_check _ _ (by decide +kernel)
#print axioms parent140_roster
end G16RouteRoster
