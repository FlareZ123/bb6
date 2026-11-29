#!/usr/bin/env python3
"""Replay the exact 1575 frozen 0LB symbolic-sweep witnesses."""
import base64,hashlib,itertools,json,lzma,struct,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'symbolic-bank'))
from synth import decode,step,patterns,Prover

def replay(table,t0,base,slope):
    p=decode(table); t1=t0+base; t2=t1+base+slope
    trace=[(0,(),())]
    for _ in range(t2):
        z=step(p,trace[-1])
        assert z is not None
        trace.append(z)
    q,l0,r0=trace[t0];q1,l1,r1=trace[t1];q2,l2,r2=trace[t2]
    assert q==q1==q2
    for L,R in itertools.product(patterns(l0,l1,l2,True),patterns(r0,r1,r2,True)):
        initial=(q,L,R)
        phases=Prover(p).prove(initial,t0,t1,t2,trace)
        if phases is not None:
            return dict(table=table,entry=t0,base=base,slope=slope,initial=initial,phases=phases)
    raise ValueError((table,t0,base,slope))

def load(roster):
    raw=Path(roster).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d'
    tables=raw.decode().splitlines()
    assert len(tables)==len(set(tables))==2576
    data=lzma.decompress(base64.b64decode((HERE/'zero-lb-sweep-anchors.xz.b64').read_text()))
    assert hashlib.sha256(data).hexdigest()=='df71aeeb7c74df43e7731f1573e271069e77df9d7eebf0da4a85925d950ba287'
    n=1575
    assert len(data)==n*8
    v=struct.unpack('<'+str(n*4)+'H',data)
    index=0
    for i in range(n):
        index+=v[i]
        yield dict(id=index,**replay(tables[index],v[i+n],v[i+2*n],v[i+3*n]))

if __name__=='__main__':
    for row in load(sys.argv[1]):
        print(json.dumps(row,separators=(',',':')),flush=True)
