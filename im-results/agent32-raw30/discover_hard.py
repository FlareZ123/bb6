"""Untrusted Raw30 frontier discovery: first missing queries and aligned block witnesses.
Usage: python3 discover_hard.py prefix
No claim of a kernel checked Cover is made by this script.
"""
import json,sys
from pathlib import Path
from block_pair_cert import discover

prefix=sys.argv[1]
# Longer late first-query test only for the new exact 1RE roster.
query_limit=int(sys.argv[2]) if len(sys.argv)>2 else 20000
def first_query(table, limit=20000):
    a=[table[i:i+3] for i in range(0,36,3)]
    tape=bytearray(2*limit+3)
    h=limit+1;q=0
    for i in range(limit+1):
        m=a[2*q+tape[h]]
        if m=='---':return i
        tape[h]=int(m[0]);h+=1 if m[1]=='R' else -1;q=ord(m[2])-65
    return None

hard=[line.split()[-1] for line in Path(prefix+'.final').read_text().splitlines() if line.strip()]
counts={'nodes':sum(1 for _ in open(prefix+'.tsv')),'open':sum(1 for _ in open(prefix+'.open')),
        'ngram':sum(1 for _ in open(prefix+'.ngram')),'runs':sum(1 for _ in open(prefix+'.run')),'hard':len(hard)}
print(json.dumps(counts),flush=True)
rows=[]
for i,t in enumerate(hard):
    n=first_query(t,query_limit)
    row={'i':i,'table':t,'query':n,'holes':t.count('---')}
    rows.append(row)
    print(i,t,'-' if n is None else n,flush=True)
Path(prefix+'-hard.json').write_text(json.dumps({'counts':counts,'rows':rows},indent=2))
# Exact same finite-closure generator used by the source certificates.
# Smaller successful certificates are favored; each candidate is tried from blank.
params=[]
for w in range(2,8):
    for ld in range(1,5):
        for rd in range(1,5):params.append((w*(ld+rd),w,ld,rd))
for w in range(2,7):
    for mode in (0,1):
        for k in range(2,5):
            for t in (1,2,3):
                for m in (1,2,3):
                    a=(mode,k,t,m);params.append((2*w*k*(t+m),w,a,a))
params.sort(key=lambda x:x[0])
for row in rows:
    if row['query'] is not None:continue
    for _,w,l,r in params:
        try:
            states,edges,_,n=discover(row['table'],w,l,r,3500)
            row['certificate']={'w':w,'ld':l,'rd':r,'joint':n,'states':[len(s) for s in states]}
            break
        except ValueError:pass
    print(json.dumps(row),flush=True)
    Path(prefix+'-hard.json').write_text(json.dumps({'counts':counts,'rows':rows},indent=2))
