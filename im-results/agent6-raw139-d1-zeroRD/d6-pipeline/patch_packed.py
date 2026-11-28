"""Replace a generated tree-checker call by its formally equivalent packed checker.
The table literal is still checked against the packed integer in Lean.
"""
from pathlib import Path
import re,sys
mode=sys.argv[1]
assert mode in ('PackedTable','Direct')
for arg in sys.argv[2:]:
    p=Path(arg)
    s=p.read_text()
    s=s.replace('import D1PackedTree',f'import D1{mode}').replace('import D1PackedTable',f'import D1{mode}')
    def repl(m):
        b,table,cut,t=m.groups()
        x=sum(v<<(5*i) for i,v in enumerate(map(int,table[1:-1].split(','))))
        return f'BB6.Agent6D1{mode}.cover {b} {table} {x} {cut} {t} (by decide)'
    s=re.sub(r'BB6\.Agent6D1PackedTree\.cover (\d+) (\[[\d,]+\]) (\d+) (t\d+)',repl,s)
    if mode=='Direct':s=s.replace('BB6.Agent6D1PackedTable.cover','BB6.Agent6D1Direct.cover')
    p.write_text(s)
