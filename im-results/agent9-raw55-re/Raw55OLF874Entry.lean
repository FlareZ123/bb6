import Raw55OLF874EntryPhase0
import Raw55OLF874EntryPhase1
import Raw55OLF874EntryPhase2
import Raw55OLF874EntryPhase3
import Raw55OLF874EntryPhase4
import Raw55OLF874EntryPhase5
import Raw55OLF874EntryPhase6
import Raw55OLF874EntryPhase7
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF874Cycle
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous
theorem blankEntryPadded : run0 table 751371 ⟨0, List.replicate 296 false, List.replicate 1071 false⟩ = some ecfg213 := by
  have h := entryStart
  have h := join0 h entryGroup0
  have h := join0 h entryGroup1
  have h := join0 h entryGroup2
  have h := join0 h entryGroup3
  have h := join0 h entryGroup4
  have h := join0 h entryGroup5
  have h := join0 h entryGroup6
  have h := join0 h entryGroup7
  exact h

#print axioms blankEntryPadded

end BB6.Agent9Raw55OLF874Cycle
