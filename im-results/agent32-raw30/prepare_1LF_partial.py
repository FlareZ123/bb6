#!/usr/bin/env python3
"""Exact 167-row LF hard frontier; generate candidates, never pretend a root Cover."""
import json,sys
from pathlib import Path
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path("discovery-46865799811/1LF.json")
out=Path(sys.argv[2]) if len(sys.argv)>2 else Path("1LF-partial")
out.mkdir(parents=True,exist_ok=True)
data=json.loads(src.read_text())
rows=data["rows"]
assert data["counts"]==dict(nodes=1320721,open=61162,ngram=59095,runs=1900,hard=167)
assert [r["i"] for r in rows]==list(range(167))
assert len(set(r["table"] for r in rows))==167
extra={
  15:("Raw30ZeroREAdditionalPumps","BB6.Agent32Raw30ZeroREAdditionalPumps.LF15","never"),
  20:("Raw30ZeroREAdditionalPumps","BB6.Agent32Raw30ZeroREAdditionalPumps.LF20","never"),
  34:("Raw30ZeroRELF34","BB6.Agent32Raw30ZeroRELF34","never"),
  41:("Raw30ZeroRELFAdapters","BB6.Agent32Raw30ZeroRELFAdapters.LF41","never"),
  42:("Raw30ZeroRELFAdapters","BB6.Agent32Raw30ZeroRELFAdapters.LF42","never"),
  52:("Raw30ZeroRELFAdapters","BB6.Agent32Raw30ZeroRELFAdapters.LF52","never"),
  53:("Raw30ZeroRELFAdapters","BB6.Agent32Raw30ZeroRELFAdapters.LF53","never"),
  59:("Raw30ZeroREOneLF59","BB6.Agent32Raw30ZeroREOneLF59","never"),
  65:("Raw30ZeroREOneLF65_67","BB6.Agent32Raw30ZeroREOneLF65_67.LF65","never"),
  67:("Raw30ZeroREOneLF65_67","BB6.Agent32Raw30ZeroREOneLF65_67.LF67","never"),
  91:("Raw30ZeroRELFAdapters","BB6.Agent32Raw30ZeroRELFAdapters.LF91","safe"),
  124:("Raw30ZeroRELF124","BB6.Agent32Raw30ZeroRELF124","never"),
  127:("Raw30ZeroREAdditionalPumps","BB6.Agent32Raw30ZeroREAdditionalPumps.LF127","never"),
}
long_query={22:111310,75:40816,76:321813,106:25321}
def depth(x):
    return ":".join(map(str,x)) if isinstance(x,list) else str(x)
blocks=[]; late=[]; proved=[]
for r in rows:
    i,t=r["i"],r["table"]
    assert len(t)==36 and t.count("---")==r["holes"]
    if i in extra:
        if i==91:
            assert r["holes"]==2 and r["query"]==1452
        else:
            assert r["query"] is None and "certificate" not in r
        proved.append(" ".join([t,*extra[i]]))
    elif i in long_query or r["query"] is not None:
        assert r["holes"]==1
        late.append(f"{i}\t{t}\t{long_query.get(i,r['query'])}")
    elif "certificate" in r:
        c=r["certificate"]
        blocks.append(f"{t} {c['w']} {depth(c['ld'])} {depth(c['rd'])}")
    else:
        raise ValueError(f"unclassified {i}")
assert (len(proved),len(blocks),len(late))==(13,82,72)
for name,lines in [("extra-child.manifest",proved),("block-hard.manifest",blocks),("late-candidates.tsv",late)]:
    (out/name).write_text("\n".join(lines)+"\n")
print("167 = 13 manual proof cylinders + 82 block candidates + 72 one-hole late candidates")
