#!/usr/bin/env python3
"""Join the exact 0LB prefix receipts to the factored numeric residual bank."""
import json,subprocess,sys
from pathlib import Path
from compose_lc import join
from lb_prefix import HEAVY,PARENT,D

def main():
    work=Path(sys.argv[1]).resolve()
    runs=json.loads(sys.argv[2])
    tree=Path(sys.argv[3]).resolve()
    assert set(runs)=={'residual',*(str(i) for i in HEAVY)}
    generated=work.parent/(work.name+'-generated')
    subprocess.run([sys.executable,str(Path(__file__).with_name('lb_prefix.py')),'root',str(tree),str(D/'oneRD_leancert_bank.txt'),str(generated)],check=True)
    specifications=[]
    for i in HEAVY:
        mod=f'Raw54LBChoiceBranch{i:02d}'
        specifications.append((int(runs[str(i)]),f'raw54-zerolb-choice-{i}',None,mod,f'lb-prefix ({i})',f'BB6.Agent8Raw54.LBChoiceBranches.{mod}.coverWith'))
    specifications.append((int(runs['residual']),'raw54-zerolb-code-ledger',None,'Raw54LBResidualClosed','lb-ledger','BB6.Agent8Raw54.LBResidualClosed.coveredCodes'))
    sources=[D/'Raw54SortedSubset.lean',D/'Raw54CodeCovered.lean',generated/'Raw54LBChoiceRoot.lean']
    sources += [generated/f'Raw54LBChoiceRootJoin{i:02d}.lean' for i in HEAVY]
    sources += [generated/'Raw54LBChoiceRootClosed.lean']
    join(work,specifications,sources,'BB6.Agent8Raw54.LBChoiceRootClosed.cover','raw54-zerolb-choice-closed',PARENT,bound=2000000)

if __name__=='__main__':
    main()
