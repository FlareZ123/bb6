#!/usr/bin/env python3
"""Emit exact-key closure of the 187-row symbolic complement.

Requires prior symbolic, stack, return, three late-query, and SixBlock
source modules. Every conversion and exact roster inclusion is checked.
"""
from pathlib import Path
import sys
from Raw54OneRDFARBankGen import codes, partial

STACK=[25,48,70,75,78,79,80,81,95,96,102,107,145,179]
RET=[56,126,177,178,180,181]
LATE={69:0,58:1,66:2}
B=100000

def emit(roster,out):
    tables=roster.read_text().splitlines()
    assert len(tables)==187 and len(set(tables))==187
    assert all(t.count('---')==1 for t in tables)
    mod='Raw54SymbolicJoin'
    lines=['import Raw54KeyJoin\nimport Raw54SymbolicBankPartAll\n',
           ''.join(f'import Raw54Stack{i}\n' for i in STACK),
           ''.join(f'import Raw54Return{i}\n' for i in RET),
           ''.join(f'import Raw54OneRDZipLate{i}\n' for i in LATE.values()),
           'import Raw54OneRDSixBlockParent\n',
           'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n',
           'namespace BB6.Agent8Raw54.SymbolicJoin\n',
           'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.KeyJoin\n',
           'open BB6Coverage.SymbolicSweep.Bank\n',
           'def sweepKeys : List (List (Option Transition)) := All.records.map (fun r => key (decode r.codes))\n',
           f'theorem sweepCovered : CoveredKeys {B} sweepKeys := by\n',
           '  intro k hk\n  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk\n',
           f'  simpa only [fromKey_key] using All.covers {B} r hr\n']
    # Transport every separately named proof to its literal roster table.
    for i in STACK+RET+list(LATE)+[170]:
        lines.append(f'def p{i} : PartialMachine := {partial(codes(tables[i]))}\n')
        if i in STACK:
            ns=f'BB6.Agent8Raw54.StackBank.Case{i}'
            proof=f'transportCover (by decide) (by decide +kernel) ({ns}.cover {B})'
        elif i in RET:
            ns=f'BB6.Agent8Raw54.Returns.Case{i}'
            proof=f'transportCover (by decide) (by decide +kernel) ({ns}.cover {B})'
        elif i in LATE:
            ns=f'BB6.Agent8Raw54.OneRDZipLate{LATE[i]}'
            proof=f'transportCover (by decide) (by decide +kernel) {ns}.cover'
        else:
            proof='restrictCover (by decide) (by decide +kernel) BB6.Agent8Raw54.SixBlock.cover'
        lines.append(f'theorem cover{i} : Cover (WeightedBound {B}) p{i} := {proof}\n')
    ids=sorted(STACK+RET+list(LATE)+[170]); assert len(ids)==24
    lines+=['def otherKeys : List (List (Option Transition)) := ['+','.join(f'key p{i}' for i in ids)+']\n',
            f'theorem otherCovered : CoveredKeys {B} otherKeys :=\n  '+''.join(f'consCovered cover{i} (' for i in ids)+f'emptyCovered {B}'+')'*len(ids)+'\n',
            'def provedKeys := sweepKeys ++ otherKeys\n',
            f'theorem proved : CoveredKeys {B} provedKeys := appendCovered sweepCovered otherCovered\n',
            'def keys : List (List (Option Transition)) := ['+','.join('key ('+partial(codes(t))+')' for t in tables)+']\n',
            'theorem count : keys.length = 187 := by decide +kernel\n',
            'theorem includedAll : included keys provedKeys = true := by decide +kernel\n',
            f'theorem covered : CoveredKeys {B} keys := checkedSubset includedAll proved\n',
            '#print axioms covered\nend BB6.Agent8Raw54.SymbolicJoin\n']
    out.mkdir(parents=True,exist_ok=True)
    (out/(mod+'.lean')).write_text(''.join(lines))

if __name__=='__main__': emit(Path(sys.argv[1]),Path(sys.argv[2]))
