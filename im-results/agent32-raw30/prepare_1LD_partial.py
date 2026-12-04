#!/usr/bin/env python3
"""Materialize the frozen 1LD frontier. No accepted block/query/root claim."""
import json,sys
from pathlib import Path
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path("discovery-46865799811/1LD.json")
out=Path(sys.argv[2]) if len(sys.argv)>2 else Path("1LD-partial")
out.mkdir(parents=True,exist_ok=True)
data=json.loads(src.read_text())
rows=data["rows"]
assert data["counts"]==dict(nodes=1173961,open=50911,ngram=47946,runs=2644,hard=321)
assert [r["i"] for r in rows]==list(range(321))
assert len({r["table"] for r in rows})==321
prefix="BB6.Agent32"
proved={}
for i in [17,50,57,135,217,222,238,243,280,284,290,313]:
    mod=f"Raw30ZeroRELD{i}"
    proved[i]=(mod,prefix+mod,"never")
for i in [158,159,170,173,190]:
    mod="Raw30ZeroREBinaryCounter"
    proved[i]=(mod,prefix+mod+f".LD{i}","never")
for i in [240,251,271]:
    mod="Raw30ZeroREAdditionalPumps"
    proved[i]=(mod,prefix+mod+f".LD{i}","never")
mod="Raw30ZeroRELDAdapters"
proved[8]=(mod,prefix+mod+".LD8","never")
covers={66,69,101,117,118,179}
long_query={84:25454,90:25388,130:25321,137:58462}
def depth(x):
    return ":".join(map(str,x)) if isinstance(x,list) else str(x)
blocks=[]; late=[]; extra=[]; unresolved=[]
for row in rows:
    i,t=row["i"],row["table"]
    assert len(t)==36 and t.count("---")==row["holes"]
    if i in proved:
        assert row["query"] is None and "certificate" not in row
        extra.append(" ".join([t,*proved[i]]))
    elif i in covers:
        assert row["holes"]==(3 if i==69 else 2) and row["query"] is not None
        extra.append(f"{t} {mod} {prefix}{mod}.LD{i} safe")
    elif i in long_query or (row["query"] is not None and row["holes"]==1):
        assert row["holes"]==1
        late.append(f"{i}\t{t}\t{long_query.get(i,row['query'])}")
    elif "certificate" in row:
        c=row["certificate"]
        blocks.append(f"{t} {c['w']} {depth(c['ld'])} {depth(c['rd'])}")
    else:
        assert row["holes"]>1 and row["query"] is not None
        unresolved.append(f"{i}\t{t}\t{row['query']}")
assert (len(extra),len(blocks),len(late),len(unresolved))==(27,140,154,0)
for name,lines in [("extra-child.manifest",extra),("block-hard.manifest",blocks),("late-candidates.tsv",late),("open-hard.tsv",unresolved)]:
    (out/name).write_text("\n".join(lines)+("\n" if lines else ""))
print("321 = 27 accepted-source inputs + 140 block candidates + 154 single-hole late candidates; no unresolved multi-hole leaf")
