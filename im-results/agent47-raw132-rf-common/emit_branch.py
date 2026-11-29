"""Emit independently checked children and a bounded parent join for a Raw132 RF sibling."""
import argparse,json
from pathlib import Path
from emit_packed132 import Emitter,parse,cert_ng,cert_run,codes,slot
from emit_bitset import cert_run_bitset

C=None
HARD=set()
SPECIAL=set()

class BranchEmitter(Emitter):
    def emit_certs(self,root):
        tbl=sorted(set(self.collect(root)))
        ordinary=[]; special=[]
        for t in tbl:
            i=self.table_ids[t]
            (special if i in SPECIAL else ordinary).append(t)
        groups=[ordinary[j:j+25] for j in range(0,len(ordinary),25)]+[[t] for t in special]
        for j,g in enumerate(groups):
            name=f'{self.prefix}Cert{j:03d}'; src=''
            for t in g:
                i=self.table_ids[t];kind,row=self.certs[i]
                src+=(cert_ng if kind=='ngram' else cert_run_bitset if i in HARD else cert_run)(i,t,row)
                self.certmodule[t]=(name,i)
            bitset=any(self.table_ids[t] in HARD for t in g)
            self.write(name,src,['BitsetBiDFA'] if bitset else [])
            if bitset:
                path=self.out/(name+'.lean')
                path.write_text(path.read_text().replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option exponentiation.threshold 10000'))

def move_name(i):
    return f'{i//12}{"R" if (i%12)//6 else "L"}{chr(65+i%6)}'

class JoinEmitter(Emitter):
    def emit_certs(self,root):pass
    def emit_tree(self,n,t=0,z='startH'):
        assert n.typ==4
        imports=set();terms=[]
        for i,k in enumerate(n.kids):
            if k.size>1:
                p=C['prefix']+move_name(i)
                imports.add(p+'Root');ns='BB6.Agent20'+p
                terms.append(f".bounded {ns}.parent {C['bound']} {ns}.cover")
            else:terms.append(self.render(k,imports))
        name=self.prefix+'Tree0001';cs=codes(n.table)
        tree=f'.split {n.n} {slot(n.slot)} (byCutMove [\n'+',\n'.join(terms)+'])'
        self.write(name,f"namespace {name}\ndef tree : Cut := {tree}\ntheorem checked : BB6.Agent32PackedCut.checkAt {C['bound']} {cs} 6 {t} {z} tree = true := by decide\nend {name}\n",imports)
        return name

def generate(rootdir,move,out,chunk):
    global C,HARD,SPECIAL
    C=json.loads((rootdir/'config.json').read_text());HARD=set(C['bitsetIds'])
    SPECIAL={int(l.split()[0]) for l in (rootdir/'extended-run.tsv').read_text().splitlines()}
    assert HARD<=SPECIAL
    tag=C['tag'];bound=C['bound'];prefix=C['prefix']
    rows=iter(Path(tag+'.tsv').read_text().splitlines());root=parse(rows)
    assert next(rows,None) is None and root.slot==C['rootSlot']
    ids={t:int(i) for i,t in (l.split() for l in Path(tag+'-input.txt').read_text().splitlines())}
    certs={}
    for kind,path in [('ngram',tag+'.all-ngram'),('run',tag+'.all-run')]:
        for line in Path(path).read_text().splitlines():
            i,*row=line.split();i=int(i);assert i not in certs;certs[i]=(kind,row)
    assert len(ids)==len(certs)==C['counts']['0']-len(C['lateQueries'])
    assert set(ids.values())==set(certs)
    files=[]
    def child(i):
        node=root.kids[i];name=prefix+move_name(i)
        e=BranchEmitter(out,name,bound,chunk,certs,ids)
        fs=e.root(node);files.extend(fs);print(node.table,node.size,len(fs),'modules',flush=True)
    if move=='ALL':
        for i in sorted((i for i,k in enumerate(root.kids) if k.size>1),key=lambda i:root.kids[i].size):child(i)
        files.extend(JoinEmitter(out,prefix,bound,chunk,certs,ids).root(root))
    else:
        q,w,r=ord(move[2])-65,int(move[0]),int(move[1]=='R');child(12*w+6*r+q)
    (out/'order.txt').write_text('\n'.join(files)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('--move',required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--chunk',type=int,default=1500);a=p.parse_args();generate(a.root,a.move,a.out,a.chunk)
