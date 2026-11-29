#!/usr/bin/env python3
"""Split generated literal stack data and row checks without changing the certificate."""
from pathlib import Path
import sys,re
src=Path(sys.argv[1]);out=Path(sys.argv[2]);w=int(sys.argv[3]);out.mkdir(parents=True,exist_ok=True);assert w>0
s=src.read_text();stem=src.stem;ns='BB6.Agent8Raw54.'+stem

def fields(x):
    depth=0;j=0;result=[]
    for i,c in enumerate(x):
        if c in '[(':depth+=1
        elif c in '])':depth-=1
        elif c==',' and depth==0:result.append(x[j:i]);j=i+1
    result.append(x[j:]);return result

def array(x):
    assert x.startswith('#[') and x.endswith(']');return fields(x[2:-1])

header='import Raw54StackInvariant\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
def data(name,typ,x,parts):
    a=array(x);mod=stem+'Data'+name;parts.append(mod)
    lines=[header,f'namespace {ns}\nopen BB6.Agent8Raw54.StackInvariant\n'];names=[]
    for j in range(0,len(a),w):
        n=f'{name}Part{j//w}';names.append(n);lines.append(f'def {n} : Array {typ} := #[{",".join(a[j:j+w])}]\n')
    lines.append(f'def {name} : Array {typ} := '+ ' ++ '.join(names)+'\nend '+ns+'\n');(out/(mod+'.lean')).write_text(''.join(lines));return len(a)
parts=[];sizes=[];defs=[]
for side in ['left','right']:
    m=re.search(r'^def '+side+r'Graph : Graph := ⟨(.*)⟩$',s,re.M);assert m
    a,b=fields(m.group(1));data(side+'Delta','Nat',a,parts);data(side+'Incoming','(List (Bool × Nat))',b,parts);defs.append(f'def {side}Graph : Graph := ⟨{side}Delta,{side}Incoming⟩\n')
    s=s[:m.start()]+s[m.end():]
for i in range(12):
    m=re.search(r'^def row'+str(i)+r' : Array Trie := (.*)$',s,re.M);assert m
    sizes.append(data('row'+str(i),'Trie',m.group(1),parts));s=s[:m.start()]+s[m.end():]
s=s.replace('import Raw54StackInvariant','import Raw54StackChunk\n'+'\n'.join('import '+p for p in parts));s=s.replace('def cert : Cert :=',''.join(defs)+'def cert : Cert :=')
for i,size in enumerate(sizes):
    q,a=i//2,str(bool(i%2)).lower();count=size//w+1;old=f'theorem row_checked{i} : rowCheck p cert {q} {a} = true := by decide +kernel';assert old in s
    claims=[f'theorem row{i}Chunk{j} : chunkCheck p cert {q} {a} {j*w} {w} = true := by decide +kernel' for j in range(count)]
    claims+=[f'theorem row_checked{i} : rowCheck p cert {q} {a} = true := by\n  apply rowCheck_of_chunks (w := {w}) (by decide)\n  intro j hj\n  have hb : j < {count} := by\n    have he : (rows cert {q} {a}).size / {w} + 1 = {count} := by decide +kernel\n    exact he ▸ hj\n  have hs : '+' ∨ '.join(f'j = {k}' for k in range(count))+' := by omega\n  rcases hs with '+' | '.join(['rfl']*count)]+[f'  · exact row{i}Chunk{j}' for j in range(count)]
    s=s.replace(old,'\n'.join(claims))
(out/src.name).write_text(s)
