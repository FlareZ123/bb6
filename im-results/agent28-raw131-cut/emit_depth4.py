from pathlib import Path
import sys
base,trace,out,manifest=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
far={line.split()[1]:f'BB6.Agent46Raw131FAR.f{i:02d}' for i,line in enumerate((base/'far-leaves.tsv').read_text().splitlines())}
new={line.split()[3]:f'BB6.Agent28Raw131.R{int(line.split()[2]):05d}' for line in manifest.read_text().splitlines()}
assert len(far)==15 and len(new)==len(set(new.values())) and not set(far)&set(new)
used=set();lines=iter(trace.read_text().splitlines())
# Return exact source, residual count, and weighted unresolved mass.
def read(expected):
    table,*v=next(lines).split();cut,t,n,s,e,k,r,b=map(int,v)
    assert (table,cut)==expected
    holes=table.count('---')
    if t==0: src,count,mass='.unresolved',1,25**holes
    elif t==2:src,count,mass=f'.closed (.cycle {e} {k} {str(bool(r)).lower()} ({b}))',0,0
    elif t==3:src,count,mass=f'.state {n}',0,0
    elif t==1:src,count,mass=f'.closed (.last {n} ({s//2},{str(bool(s%2)).lower()}))',0,0
    else:
        assert t==4 and table[3*s:3*s+3]=='---'
        kids=['.unresolved']*24;count=mass=0
        for q in range(min(cut,5)+1):
            for w in range(2):
                for r0 in range(2):
                    i=12*w+6*r0+q;a=f'{w}{"R" if r0 else "L"}{chr(65+q)}'
                    child,c,m=read((table[:3*s]+a+table[3*s+3:],max(cut,q+1)))
                    kids[i]=child;count+=c;mass+=(6-cut if q==cut else 1)*m
        src=f'.split {n} ({s//2},{str(bool(s%2)).lower()}) (byCutMove [\n'+',\n'.join(kids)+'])'
    if table in far:
        name=far[table];assert table not in used;used.add(table)
        return f'.bounded {name} 1000 ({name}Bound 1000)',0,0
    if table in new:
        name=new[table];assert table not in used;used.add(table)
        return f'.bounded {name}.p 1000 ({name}.bound)',0,0
    return src,count,mass
root=next(lines).split();assert root==['1RB---1RC---0RD---0LE---------------','5','4','4','8','0','0','0','0']
rt=root[0];kids=[None]*24
for q in range(6):
    for w in range(2):
        for r in range(2):
            i=12*w+6*r+q;a=f'{w}{"R" if r else "L"}{chr(65+q)}'
            kids[i]=read((rt[:24]+a+rt[27:],max(5,q+1)))
assert next(lines,None) is None and used==set(far)|set(new)
header='''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent28Raw131Depth4
open BB6.Agent46Raw131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
'''
for i,(src,count,mass) in enumerate(kids):
    q,w,r=i%6,i//12,(i%12)//6
    mv=f'⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩';cut=max(5,q+1)
    text='import Raw131Base\nimport Raw131FAR\n'+''.join(f'import Raw131Closed{name[-5:]}\n' for name in new.values() if name+'.p' in src)+header
    text+=f'def kid{i:02} : Cut := '+src+'\n'
    text+=f'theorem checked{i:02} : check 1000 (child {mv}) {cut} kid{i:02} = true := by decide\n'
    text+=f'theorem count{i:02} : (residuals (child {mv}) {cut} kid{i:02}).length = {count} := by decide\n'
    text+=f'theorem mass{i:02} : openMass 7 {cut} kid{i:02} = {mass} := by decide\n'
    text+='end BB6.Agent28Raw131Depth4\n';(out/f'Raw131Depth4Kid{i:02}.lean').write_text(text)
    print(i,len(src),count,mass)
print('TOTAL',sum(x[1] for x in kids),sum(x[2] for x in kids))
