"""Replace a single unresolved preorder cylinder by its complete later cut.

The Lean checker, not this splicer, verifies every query, split and certificate.
All unchanged nodes stay in their original order. The new open list is derived
from the actual spliced preorder rather than from an independent count.
"""
import sys
from pathlib import Path

prefix,sub,table=sys.argv[1:]
p=Path(prefix+'.tsv')
rows=p.read_text().splitlines()
subrows=Path(sub+'.tsv').read_text().splitlines()
assert subrows and subrows[0].split()[0]==table
assert subrows[0].split()[2]=='4'
idx=[i for i,r in enumerate(rows) if r.split()[0]==table]
assert len(idx)==1 and rows[idx[0]].split()[2]=='0'
assert rows[idx[0]].split()[1]==subrows[0].split()[1]
rows[idx[0]:idx[0]+1]=subrows
p.write_text('\n'.join(rows)+'\n')
Path(prefix+'.open').write_text(''.join(r.split()[0]+'\n' for r in rows if r.split()[2]=='0'))
