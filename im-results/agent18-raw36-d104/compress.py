"""Convert structured parameters to smaller replayable two-sided DFAs."""
import json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'agent7-raw36-b1le'),str(ROOT/'agent4-two-sided-automata')]
from stack_candidates import replay
from quotient import compress
seen=set()
with open(sys.argv[-1],'w') as out:
    for src in sys.argv[1:-1]:
        for line in Path(src).read_text().splitlines():
            t,s=line.split('\t')
            if t in seen: continue
            seen.add(t)
            flat=t.replace('_','')
            p=tuple(flat[i:i+3] for i in range(0,36,3))
            _,n,E,S,D,T=compress(p,replay(p,json.loads(s)))
            ds=[[D[d].get((k,b),0) for k in range(len(T[d])) for b in (0,1)] for d in range(2)]
            v=['d',*ds]
            replay(p,v)
            out.write(t+'\t'+json.dumps(v)+'\n')
