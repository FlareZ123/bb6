"""Validate discovery identities and patch only explicitly listed late queries.

The preparation step is untrusted; Lean checks every generated Cut node and
certificate. Candidate IDs are stable original scanner open-list indices.
"""
from collections import Counter
from pathlib import Path
import json,sys

root=Path(sys.argv[1])
cfg=json.loads((root/'config.json').read_text())
tag=cfg['tag']
p=Path(tag+'.tsv')
rows=[s.split() for s in p.read_text().splitlines()]
assert Counter(int(r[2]) for r in rows)=={int(k):v for k,v in cfg['counts'].items()}
inp=Path(tag+'-input.txt')
inputs=[s.split() for s in inp.read_text().splitlines()]
assert len(inputs)==cfg['counts']['0']
by_id=dict(inputs)
assert len(by_id)==len(inputs)
expected=dict(s.split() for s in (root/'hard-leaves.tsv').read_text().splitlines())
assert all(by_id[i]==t for i,t in expected.items())
assert dict(s.split() for s in Path(tag+'.remaining').read_text().splitlines())==dict(s.split() for s in (root/'ngram-misses.tsv').read_text().splitlines())
assert dict(s.split() for s in Path(tag+'.final').read_text().splitlines())==expected
late=set()
for q in cfg['lateQueries']:
    i=str(q['id']); t=expected[i]; slot=q['slot']; n=q['step']
    assert i not in late and t.count('---')==1 and t[3*slot:3*slot+3]=='---'
    assert n+1<cfg['bound']
    found=[r for r in rows if r[0]==t]
    assert len(found)==1 and found[0][1:]==['6','0','0','0','0','0','0','0']
    found[0][2:]=['1',str(n),str(slot),'0','0','0','0']
    late.add(i)
p.write_text(''.join(' '.join(r)+'\n' for r in rows))
inp.write_text(''.join(' '.join(r)+'\n' for r in inputs if r[0] not in late))
extra=(root/'extended-run.tsv').read_text()
assert {r.split()[0] for r in extra.splitlines()}==set(expected)-late
ng=Path(tag+'.ngram').read_text()
run=Path(tag+'.run').read_text()
assert len(ng.splitlines())==cfg['ngram'] and len(run.splitlines())==cfg['ordinaryRun']
Path(tag+'.all-ngram').write_text(ng)
Path(tag+'.all-run').write_text(run+extra)
ids=[r.split()[0] for r in (ng+run+extra).splitlines()]
assert len(ids)==len(set(ids)) and set(ids)==set(by_id)-late
print('Validated candidate identities:',len(ids),'nonhalting witnesses,',len(late),'late-query candidates')
