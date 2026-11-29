"""Generate exact Raw132 F0=0LF cut witnesses and independent child joins.
Requires archived emit_packed132.py, run42.py, minimize132.py and candidate banks.
"""
import argparse
from pathlib import Path
from emit_packed132 import Emitter, parse, cert_ng, cert_run, codes, slot

def move_name(i):
    return f'{i//12}{"R" if (i%12)//6 else "L"}{chr(65+i%6)}'

class JoinEmitter(Emitter):
    def emit_certs(self,root):pass
    def emit_tree(self,n,t=0,z='startH'):
        assert n.typ==4
        imports=set();terms=[]
        for i,k in enumerate(n.kids):
            if k.size>1:
                p='Raw132RF0LF'+move_name(i)
                imports.add(p+'Root');ns='BB6.Agent20'+p
                terms.append(f'.bounded {ns}.parent 1000 {ns}.cover')
            else:terms.append(self.render(k,imports))
        name=self.prefix+'Tree0001';cs=codes(n.table)
        tree=f'.split {n.n} {slot(n.slot)} (byCutMove [\n'+',\n'.join(terms)+'])'
        self.write(name,f'namespace {name}\ndef tree : Cut := {tree}\ntheorem checked : BB6.Agent32PackedCut.checkAt 1000 {cs} 6 {t} {z} tree = true := by decide\nend {name}\n',imports)
        return name

def generate(move,out,chunk):
    rows=iter(Path('F0-0LF.tsv').read_text().splitlines());root=parse(rows);assert next(rows,None) is None and root.slot==11
    ids={t:int(i) for i,t in (l.split() for l in Path('F0-0LF-input.txt').read_text().splitlines())}
    certs={}
    for kind,path in [('ngram','F0-0LF.ngram'),('run','F0-0LF.run')]:
        for line in Path(path).read_text().splitlines():i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
    assert len(ids)==len(certs)==3302
    files=[]
    def child(i):
        node=root.kids[i];prefix='Raw132RF0LF'+move_name(i)
        e=Emitter(out,prefix,1000,chunk,certs,ids);fs=e.root(node);files.extend(fs);print(node.table,node.size,len(fs),'modules',flush=True)
    if move=='ALL':
        for i in sorted((i for i,k in enumerate(root.kids) if k.size>1),key=lambda i:root.kids[i].size):child(i)
        files.extend(JoinEmitter(out,'Raw132RF0LF',1000,chunk,certs,ids).root(root))
    else:
        q,w,r=ord(move[2])-65,int(move[0]),int(move[1]=='R');child(12*w+6*r+q)
    (out/'order.txt').write_text('\n'.join(files)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--move',required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--chunk',type=int,default=1500);a=p.parse_args();generate(a.move,a.out,a.chunk)
