import RouteMembership
open BB6.Agent32Route
set_option maxHeartbeats 50000000

/-- The authentic I9 section is outside the particular 108-layer terminal
route DAG. This is not a nonhalting theorem. -/
theorem i9_route_excluded :
    routeTest (smallParameter 9 108) [] graph = false := by decide

#print axioms i9_route_excluded
