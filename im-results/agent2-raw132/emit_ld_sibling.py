#!/usr/bin/env python3
"""Generate the cut5/6 LD E1 child, consuming only literal residual Covers.
Run from the packed-tools workdir; the archive is the existing pinned emitter.
"""
import argparse
from pathlib import Path
from collections import Counter
import types,sys


def load_base():
    source=Path('emit_packed132.py').read_text()
    edits=[
        ("assert node.cut==6, 'this emitter currently expects all six labels introduced'", "assert node.cut in (5,6)"),
        ('checkAt {B} {cs} 6 {t}', 'checkAt {B} {cs} {n.cut} {t}'),
        ('TNFSupport parent 6', 'TNFSupport parent {n.cut}'),
        ('check {B} parent 6 {root}.tree', 'check {B} parent {n.cut} {root}.tree'),
        ('closedCut 6 {root}.tree', 'closedCut {n.cut} {root}.tree'),
        ('checkAt_sound {B} codes 6 0', 'checkAt_sound {B} codes {n.cut} 0'),
        ('cover_of_checked {B} parent 6 {root}.tree', 'cover_of_checked {B} parent {n.cut} {root}.tree'),
    ]
    for old,new in edits:
        assert source.count(old)==1,old
        source=source.replace(old,new)
    module=types.ModuleType('packed_cut56');sys.modules[module.__name__]=module
    exec(compile(source,'packed_cut56.py','exec'),module.__dict__)
    return module

base=load_base()

# Only the hard cylinder(s) of this particular E1 sibling are imported. Every
# literal table equality is a type-level check against the frozen proof roster.
class LDEmitter(base.Emitter):
    def emit_certs(self,root):
        tables=sorted(set(self.collect(root)))
        ids={self.table_ids[t] for t in tables}
        assert ids==set(self.certs), (ids-set(self.certs),set(self.certs)-ids)
        hard=sorted(t for t in tables if self.certs[self.table_ids[t]][0]=='hard')
        ordinary=[t for t in tables if t not in set(hard)]
        for group_i, group in enumerate([ordinary[j:j+25] for j in range(0,len(ordinary),25)]+[[t] for t in hard]):
            name=f'{self.prefix}Cert{group_i:03d}';src='';imports=set()
            for t in group:
                i=self.table_ids[t];kind,row=self.certs[i]
                if kind=='hard':
                    module,theorem=row
                    imports.add(module)
                    src+=f'''namespace M{i}
def table : PartialMachine := FAR.fromCodes {base.codes(t)}
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 0 m :=
  ({theorem} 0).sound m hm
end M{i}
'''
                else:
                    src+=(base.cert_ng if kind=='ngram' else base.cert_run)(i,t,row)
                self.certmodule[t]=(name,i)
            self.write(name,src,imports)


def main():
    p=argparse.ArgumentParser();p.add_argument('branch');p.add_argument('--roster',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--bound',type=int,default=100000);p.add_argument('--chunk',type=int,default=1500);a=p.parse_args()
    tag='LD'+a.branch;prefix='Raw132'+tag;table='1RB---1RC---0RD---0RE---1LD'+a.branch+'------'
    rows=iter(Path(tag+'.tsv').read_text().splitlines());root=base.parse(rows,table);assert next(rows,None) is None
    ids={t:int(i) for i,t in (l.split() for l in Path(tag+'-input.txt').read_text().splitlines())}
    certs={}
    for kind,suffix in [('ngram','.ngram'),('run','.run'),('ngram','.extra-ngram')]:
        for line in Path(tag+suffix).read_text().splitlines():
            i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
    roster={int(i):t for b,i,t in (l.split() for l in a.roster.read_text().splitlines()) if b==a.branch}
    remaining={int(i):t for i,t in (l.split() for l in Path(tag+'.final').read_text().splitlines())}
    assert remaining==roster,(remaining,roster)
    for i,t in roster.items():
        assert ids[t]==i and i not in certs
        # 805's standalone proof has an existing accepted exact source closure.
        if a.branch=='0RF': module,theorem='Raw132RF805Cover','BB6.Agent2Raw132RF805Cover.cover_805'
        else:module,theorem='Raw132LDLiteralBank'+a.branch,f'BB6.Agent2Raw132LDLiteralBank.cover_{i}'
        certs[i]=('hard',(module,theorem))
    assert set(certs)==set(ids.values()),(set(certs)^set(ids.values()))
    e=LDEmitter(a.out,prefix,a.bound,a.chunk,certs,ids)
    files=e.root(root);(a.out/'order.txt').write_text('\n'.join(files)+'\n')
    print('parent',root.table,'cut',root.cut,'nodes',root.size,'leaves',dict(Counter(k for k,_ in certs.values())),'modules',len(files),flush=True)

if __name__=='__main__':main()
