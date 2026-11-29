#!/usr/bin/env python3
"""Independently check the literal phase-3 event to pump interface.

The main theorem in CompressedPumpEntryInterface.lean imports Phase3Calls.
This optional exact literal copy avoids recompiling that already accepted
large source when working with the 4 GiB local checker. Full composition
must still import the actual Phase3Calls theorem.
"""
import argparse,re
from pathlib import Path
def main():
 p=argparse.ArgumentParser();p.add_argument('directory',type=Path);a=p.parse_args();d=a.directory
 phase=(d/'Phase3Calls.lean').read_text();match=re.findall(r'^def finalBlocks : List Nat := (\[[^\n]+\])$',phase,re.M);assert len(match)==1
 assert 'def finalBits : List Bool := tailBits finalBlocks []' in phase
 s=(d/'CompressedPumpEntryInterface.lean').read_text();assert s.count('import Phase3Calls\n')==1 and s.count('Phase3.finalBits')==2
 s=s.replace('import Phase3Calls\n','').replace('def compressedPhase3Event',f'def literalPhase3Blocks : List Nat := {match[0]}\ndef literalPhase3Bits : List Bool := tailBits literalPhase3Blocks []\ndef compressedPhase3Event').replace('Phase3.finalBits','literalPhase3Bits').replace('compressed_pump_entry :','compressed_pump_entry_literal :').replace('#print axioms compressed_pump_entry\n','#print axioms compressed_pump_entry_literal\n')
 (d/'CompressedPumpEntryLiteral.lean').write_text(s)
if __name__=='__main__':main()
