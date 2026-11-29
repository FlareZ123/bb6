import TM23LocalDeps
import BusyBeaver.Bridge
import BusyBeaver.BB6.NonHalt.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC
import CryptidsTapeAdapter

open BusyBeaver
open BB6Coverage

#print axioms BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.is_not_halt
#print axioms BusyBeaver.IsNotHalt.of_reachesPlus_invariant
#print axioms ConjectureMachines.isNotHalt_toBB_iff_not_halts
#print axioms BB6.ConjectureBridge.reachable_live_implies_never
#print axioms BB6.ConjectureBridge.not_halts_to_agent8

namespace BB6.Agent6TM23AxiomProbe

def source : ConjectureMachines.Machine 6 2 :=
  BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.machine

def original : Machine := BB6.ConjectureBridge.toAgent8 source

theorem original_never : NeverHalts original :=
  BB6.ConjectureBridge.not_halts_to_agent8 source
    ((ConjectureMachines.isNotHalt_toBB_iff_not_halts source).mp
      (by simpa [source] using
        BusyBeaver.M_1RB0LA_1RC0RB_1LD1RB_0LA0LE_HHH1LF_1LA1LC.is_not_halt))

#print axioms original_never

end BB6.Agent6TM23AxiomProbe
