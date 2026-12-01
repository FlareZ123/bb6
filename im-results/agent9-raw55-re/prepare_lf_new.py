#!/usr/bin/env python3
"""Merge exact discovery artifact with explicitly keyed hard-leaf witnesses."""
import json, sys
from pathlib import Path
root=Path(__file__).resolve().parent
tag=sys.argv[1]
base=json.loads(Path(sys.argv[2]).read_text())
assert base["f0"]==tag[2:] and base["move"]=="1LF"
sup=json.loads((root/"lf_new_supplement.json").read_text())[tag]
missing=dict(base.pop("missing"))
for kind in ("bidfa","late","counters"):
    for key,wit in sup.get(kind,{}).items():
        assert int(key) in missing and missing.pop(int(key))==wit[0]
        assert key not in base[kind]
        base[kind][key]=wit
base["bidfaQuotient"]=sup.get("bidfaQuotient",{})
assert not missing,missing
assert base["counts"]["open"] == base["far"]+sum(len(base[k]) for k in ("ngrams","recipes","counters","late","lateCycles","bidfa"))
(root/(tag.lower()+"_complete.json")).write_text(json.dumps(base,sort_keys=True,separators=(",",":"))+"\n")
print("COMPLETE",tag,base["counts"]["open"],"exact open hash",base["openSha"],flush=True)
