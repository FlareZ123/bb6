"""Check the exact discovery census and replace one open leaf by a late last-hole query.

This is untrusted preparation. The original packed Lean checker must validate
every node, including the late query, and the concrete DFA witnesses.
"""
from collections import Counter
from pathlib import Path
import sys
root=Path(sys.argv[1])
tag='F0-1LD'
p=Path(tag+'.tsv')
rows=[s.split() for s in p.read_text().splitlines()]
assert Counter(int(r[2]) for r in rows)=={0:4197,1:41993,2:162628,4:9079}
inp=Path(tag+'-input.txt')
inputs=[s.split() for s in inp.read_text().splitlines()]
assert len(inputs)==4197
by_id=dict(inputs)
expected=dict(s.split() for s in (root/'hard-leaves.tsv').read_text().splitlines())
assert len(expected)==6 and all(by_id[i]==t for i,t in expected.items())
assert dict(s.split() for s in Path(tag+'.remaining').read_text().splitlines())==dict(s.split() for s in (root/'ngram-misses.tsv').read_text().splitlines())
assert dict(s.split() for s in Path(tag+'.final').read_text().splitlines())==expected
late=expected['2069']
assert late.count('---')==1 and late.endswith('---')
found=[r for r in rows if r[0]==late]
assert len(found)==1 and found[0][1:]==['6','0','0','0','0','0','0','0']
found[0][2:]=['1','18078','11','0','0','0','0']
p.write_text(''.join(' '.join(r)+'\n' for r in rows))
inp.write_text(''.join(' '.join(r)+'\n' for r in inputs if r[0]!='2069'))
extra=(root/'extended-run.tsv').read_text()
assert {r.split()[0] for r in extra.splitlines()}==set(expected)-{'2069'}
ng=Path(tag+'.ngram').read_text()
run=Path(tag+'.run').read_text()
assert len(ng.splitlines())==4041 and len(run.splitlines())==150
Path(tag+'.all-ngram').write_text(ng)
Path(tag+'.all-run').write_text(run+extra)
ids=[r.split()[0] for r in (ng+run+extra).splitlines()]
assert len(ids)==len(set(ids))==4196 and set(ids)==set(by_id)-{'2069'}
print('Validated candidate identities; late-query step 18078 is to be checked by Lean')
