#!/usr/bin/env python3
"""Compose all source-checked F344 phases using compressed bridge and entry proofs."""
import argparse,re
from pathlib import Path

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);a=p.parse_args();d=a.source
 paths=[]
 for i in range(4):
  x=re.findall(r'^#print axioms (p\d+)$',(d/f'Phase{i}Calls.lean').read_text(),re.M);assert len(x)==1,(i,x);paths.append(f'Phase{i}.{x[0]}')
 s=f'''import CroppedBridge0Endpoint
import Bridge1Endpoint
import Bridge2Endpoint
import CompressedPumpEntryInterface
import HierPumpAccepted
import PhasePrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

def frontier0 : Z0 := ent B 6 (sixes 9 ++ false::Phase0.initialBits) []
def entryPumpTail : List Bool := compressedEntryTail

theorem frontier_to_phase0_preEvent : EqExec frontier0 (phase0_preEvent Phase0.finalBits) :=
  exec_eq (phase0_prefix _ _ ({paths[0]} []))
theorem frontier_to_phase1_preEvent : EqExec frontier0 (phase1_preEvent_bridge Phase1.finalBits) :=
  eqExec_compose (eqExec_compose frontier_to_phase0_preEvent bridge0_entry)
    (exec_eq (phase1_prefix _ _ ({paths[1]} [])))
theorem frontier_to_phase2_preEvent : EqExec frontier0 (phase2_preEvent_bridge Phase2.finalBits) :=
  eqExec_compose (eqExec_compose frontier_to_phase1_preEvent bridge1_entry)
    (exec_eq (phase2_prefix _ _ ({paths[2]} [])))
theorem frontier_to_phase3_preEvent : EqExec frontier0 (compressedPhase3Event Phase3.finalBits) :=
  eqExec_compose (eqExec_compose frontier_to_phase2_preEvent bridge2_entry)
    (exec_eq (phase3_prefix _ _ ({paths[3]} [])))
theorem frontier_to_pump : EqExec frontier0 (pumpFamily 1 pumpWindow pumpWord entryPumpTail 0) :=
  eqExec_compose frontier_to_phase3_preEvent compressed_pump_entry
theorem f344_never_from_frontier (h : EqExec ⟨0,[],[]⟩ frontier0)
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  f344_never_of_entry entryPumpTail (eqExec_compose h frontier_to_pump) m hm

#print axioms frontier_to_phase0_preEvent
#print axioms frontier_to_phase1_preEvent
#print axioms frontier_to_phase2_preEvent
#print axioms frontier_to_phase3_preEvent
#print axioms frontier_to_pump
#print axioms f344_never_from_frontier
end BB6.Agent50F344Finite
'''
 a.output.write_text(s)
if __name__=='__main__':main()
