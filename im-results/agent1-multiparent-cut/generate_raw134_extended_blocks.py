#!/usr/bin/env python3
"""Replay width-specific candidate recipes with the existing verified FAR bridge.
These are discovery inputs, not evidence of acceptance until Lean checks them.
"""
import json,sys
from pathlib import Path
from generate_raw134_lc import generate,specialize,sparse_large,consumer
HERE=Path(__file__).resolve().parent
def entries(family):
    spec=json.loads((HERE/'raw134_extended_block_specs.json').read_text())
    for i,(table,width,runs,flip,cap,mod,left_mode) in enumerate(spec[family]):
        yield dict(table=table,width=width,runs=runs,flip=flip,cap=cap,mod=mod,left_mode=left_mode,module=f'Raw134{family.title()}Block{i:02}')
def main():
    out=Path(sys.argv[1]);family=sys.argv[2];out.mkdir(parents=True,exist_ok=True)
    rows=list(entries(family))
    if len(sys.argv)>3:
        ids={int(i) for i in sys.argv[3].split(',')}
        rows=[t for i,t in enumerate(rows) if i in ids]
    specialize(out,[t['width'] for t in rows])
    for t in rows:
        w=t['width'];name=t['module']
        print('Generating',name,t['table'],flush=True)
        data=generate(t['table'],out,width=w,runs=t['runs'],cap=t['cap'],mod=t['mod'],flip=t['flip'],name=name,minimize_left=True,left_mode=t['left_mode'],data_only=w>=5)
        if w>=5:sparse_large(out,name,data,w)
        consumer(out,t,1000000)
    root=''.join(f"import {t['module']}Consumer\n" for t in rows)
    root+=''.join(f"#print axioms BB6Generated.{t['module']}.safe\n" for t in rows)
    (out/f'Raw134{family.title()}BlockBank.lean').write_text(root)
if __name__=='__main__':main()
