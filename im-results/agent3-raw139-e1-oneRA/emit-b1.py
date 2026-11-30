import json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"agent3-raw139-e1-zeroRD"))
import emit
part,bank,out=map(Path,sys.argv[1:4])
b=json.loads(bank.read_text()); a=json.loads(part.read_text())
assert a["counts"]==b["counts"] and a["open"]==b["open"]
assert b["parent"]==[7,24,11,4,14,24,24,16,24,3,24,24]
assert not b["residual"] and not b["unprocessed"]
recipes=b["recipes"]
# Accept either list or indexed dictionary, retaining its ordering.
hard=[7,17,11,4,14,21,6,16,9,3,24,1]
i=a["open"].index(hard)
key=i if isinstance(recipes,list) else str(i)
assert recipes[key]==["cycle",[13037,9526,False,67]]
recipes[key]=["external",hard]
emit.PARENT=b["parent"]; emit.NS="BB6.Agent3Raw139E1OneRAB1Code04"; emit.PREFIX="A3E1OneRAB1Code04"
emit.EXTERNAL_PROOFS={tuple(hard):("E1RAB1LongCycle","BB6.Agent3E1RAB1LongCycle.ctr","BB6.Agent3E1RAB1LongCycle.never")}
rp=part.parent/"recipes.json"; rp.write_text(json.dumps(recipes))
emit.main(part,rp,out,600)
