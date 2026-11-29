"""Generate exact Raw132 F0=1LA cut witnesses, with isolated extended BiDFA leaves.
Requires archived emit_packed132.py, run42.py, minimize132.py and candidate banks.
"""
import argparse
from pathlib import Path
from emit_packed132 import Emitter, parse, cert_ng, cert_run, codes, slot
from emit_bitset import cert_run_bitset

HARD={270,271,287,311,3816,3818,3820,5642,5664}

class RFLAEmitter(Emitter):
    def emit_certs(self,root):
        tbl=sorted(set(self.collect(root)))
        ordinary=[]; special=[]
        for t in tbl:
            i=self.table_ids[t];kind,row=self.certs[i]
            (special if i in (HARD|{7528}) else ordinary).append(t)
        groups=[ordinary[j:j+25] for j in range(0,len(ordinary),25)]+[[t] for t in special]
        for j,g in enumerate(groups):
            name=f'{self.prefix}Cert{j:03d}';src=''
            for t in g:
                i=self.table_ids[t];kind,row=self.certs[i]
                src+=(cert_ng if kind=='ngram' else cert_run_bitset if i in HARD else cert_run)(i,t,row)
                self.certmodule[t]=(name,i)
            self.write(name,src,["BitsetBiDFA"] if any(self.table_ids[t] in HARD for t in g) else [])
            if any(self.table_ids[t] in HARD for t in g):
                path=self.out/(name+".lean")
                path.write_text(path.read_text().replace("set_option maxHeartbeats 0", "set_option maxHeartbeats 0\nset_option exponentiation.threshold 10000"))

def move_name(i):
    return f'{i//12}{"R" if (i%12)//6 else "L"}{chr(65+i%6)}'

class JoinEmitter(Emitter):
    def emit_certs(self,root):pass
    def emit_tree(self,n,t=0,z='startH'):
        assert n.typ==4
        imports=set();terms=[]
        for i,k in enumerate(n.kids):
            if k.size>1:
                p='Raw132RFLA'+move_name(i)
                imports.add(p+'Root');ns='BB6.Agent20'+p
                terms.append(f'.bounded {ns}.parent 10000 {ns}.cover')
            else:terms.append(self.render(k,imports))
        name=self.prefix+'Tree0001';cs=codes(n.table)
        tree=f'.split {n.n} {slot(n.slot)} (byCutMove [\n'+',\n'.join(terms)+'])'
        self.write(name,f'namespace {name}\ndef tree : Cut := {tree}\ntheorem checked : BB6.Agent32PackedCut.checkAt 10000 {cs} 6 {t} {z} tree = true := by decide\nend {name}\n',imports)
        return name

def generate(move,out,chunk):
    rows=iter(Path('F0-1LA.tsv').read_text().splitlines());root=parse(rows);assert next(rows,None) is None and root.slot==3
    ids={t:int(i) for i,t in (l.split() for l in Path('F0-1LA-input.txt').read_text().splitlines())}
    certs={}
    for kind,path in [('ngram','F0-1LA.all-ngram'),('run','F0-1LA.all-run')]:
        for line in Path(path).read_text().splitlines():i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
    assert len(ids)==len(certs)==7598
    files=[]
    def child(i):
        node=root.kids[i];prefix='Raw132RFLA'+move_name(i)
        e=RFLAEmitter(out,prefix,10000,chunk,certs,ids);fs=e.root(node);files.extend(fs);print(node.table,node.size,len(fs),'modules',flush=True)
    if move=='ALL':
        for i in sorted((i for i,k in enumerate(root.kids) if k.size>1),key=lambda i:root.kids[i].size):child(i)
        files.extend(JoinEmitter(out,'Raw132RFLA',10000,chunk,certs,ids).root(root))
    else:
        q,w,r=ord(move[2])-65,int(move[0]),int(move[1]=='R');child(12*w+6*r+q)
    (out/'order.txt').write_text('\n'.join(files)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--move',required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--chunk',type=int,default=2000);a=p.parse_args();generate(a.move,a.out,a.chunk)
