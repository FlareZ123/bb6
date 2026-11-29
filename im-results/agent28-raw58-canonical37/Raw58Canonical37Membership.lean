import Raw47Canonical37ConditionalAfterRaw112
import Raw58Exact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Exact membership gate for the source-accepted Raw58 E1=0RA parent in the
current Canonical37 residual roster. This file intentionally does not assume
membership: the three `decide` checks must compile against the authenticated
Canonical40/38/37 predecessor objects before any global graft is claimed.
-/

namespace BB6.Agent28Raw58Canonical37Membership

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p58 : PartialMachine := BB6.Agent4Raw58SharpComposition.p58
noncomputable abbrev roster40 := BB6.Agent31Canonical40Extra57.roster40
noncomputable abbrev roster38 := BB6.Agent10Raw112Canonical38AfterRaw39.roster38
noncomputable abbrev roster37 := BB6.Agent29Raw47AfterRaw112Conditional.roster37

theorem p58_root :
    p58 initialSlot = some (some ⟨true,true,1⟩) := by
  decide

theorem p58_count40 :
    (roster40.filter (fun e => sameTable e.2 p58)).length = 1 := by
  decide

theorem p58_count38 :
    (roster38.filter (fun e => sameTable e.2 p58)).length = 1 := by
  decide

theorem p58_count37 :
    (roster37.filter (fun e => sameTable e.2 p58)).length = 1 := by
  decide

theorem p58_distinct_raw47 :
    sameTable p58 BB6.Agent29Raw47AfterRaw112Conditional.p47 = false := by
  decide

#print axioms p58_root
#print axioms p58_count40
#print axioms p58_count38
#print axioms p58_count37
#print axioms p58_distinct_raw47

end BB6.Agent28Raw58Canonical37Membership
