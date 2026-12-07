#!/usr/bin/env python3
"""Emit the three non-recurrence Raw134 LD block witnesses.
The exact accepted 40 recurrence leaves are imported separately.
"""
import json,sys
from pathlib import Path
from generate_raw134_lc import specialize, consumer, generate
HERE=Path(__file__).resolve().parent
def main(out):
    out.mkdir(parents=True,exist_ok=True)
    specs=json.loads((HERE/"raw134_ld_block_specs.json").read_text())
    specialize(out,[t["width"] for t in specs])
    for t in specs:
        generate(t["table"],out,width=t["width"],runs=t["runs"],cap=t["cap"],mod=t["mod"],flip=t["flip"],name=t["module"],minimize_left=True,left_mode=t["left_mode"])
        consumer(out,t,210002)
if __name__=="__main__":
    main(Path(sys.argv[1]).resolve())
