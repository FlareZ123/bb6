"""Replay every selected run/block parameter using the unchanged exact generator."""
import json,sys
from pathlib import Path
from run42 import discover

tables=Path(sys.argv[1]).read_text().splitlines()
seen=set()
for line in Path(sys.argv[2]).read_text().splitlines():
    id,kind,*rest=line.split()
    i=int(id)-1
    assert 0 <= i < len(tables) and i not in seen
    seen.add(i)
    *p,n=map(int,rest)
    ds,count,es,cs=discover(tables[i],kind,tuple(p),3000)
    assert count==n,(i,count,n)
    print(json.dumps([tables[i],kind,p,ds,es,cs]))
