"""Untrusted generator; resulting proofs use the original zipper checker."""
from pathlib import Path
from itertools import groupby

def codes(t):
    return [24 if s=='---' else 4*(ord(s[2])-65)+2*int(s[0])+int(s[1]=='R') for s in (t[i:i+3] for i in range(0,36,3))]
def bits(w):
    parts=[]
    for b,g in groupby(w):
        n=len(list(g));v=str(bool(b)).lower()
        parts.append(f'[{v}]' if n==1 else f'List.replicate {n} {v}')
    return '('+' ++ '.join(parts)+')' if parts else '[]'
def generate(name,t,e,k,r,b,chunk=128):
    cs=codes(t);q=h=0;l=[];rr=[]; checkpoints=[(0,q,h,l,rr)]; rstr=str(bool(r)).lower()
    for n in range(e+k):
        if n>=e:assert h>=b if r else h<=b
        a=cs[2*q+(l[0] if l else 0)];assert a<24
        w=(a//2)%2;q=a//4
        if a%2:h+=1;l=[rr[0] if rr else 0,w]+l[1:];rr=rr[1:]
        else:h-=1;l=l[1:];rr=[w]+rr
        j=n+1
        if j==e or j==e+k or (j<e and j%chunk==0) or (j>e and (j-e)%chunk==0):checkpoints.append((j,q,h,l,rr))
    ei=next(i for i,c in enumerate(checkpoints) if c[0]==e)
    ns='BB6.Agent43.Raw54RootOneRF.'+name
    src=['import Raw54RootOneRFChunk','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6.Agent43.Raw54RootOneRFChunk',f'def table : PartialMachine := FAR.fromCodes {cs}']
    for i,(tt,qq,hh,ll,rr) in enumerate(checkpoints):src.append(f'private def c{i} : Z := ⟨{qq}, {hh}, {bits(ll)}, {bits(rr)}⟩')
    for i in range(len(checkpoints)-1):
        dt=checkpoints[i+1][0]-checkpoints[i][0]
        run='zrun table' if i<ei else f'zipWindow table {rstr} ({b})'
        src.append(f'private theorem s{i} : {run} {dt} c{i} = some c{i+1} := by rfl')
    def join(a,j,window):
        if a+1==j:return f's{a}'
        m=(a+j)//2;left=join(a,m,window);right=join(m,j,window)
        x=checkpoints[m][0]-checkpoints[a][0];y=checkpoints[j][0]-checkpoints[m][0]
        nm=f'j{a}_{j}';run=f'zipWindow table {rstr} ({b})' if window else 'zrun table'
        joiner=f'@window_join table {rstr} ({b})' if window else '@BB6Coverage.Agent50Zipper.join table'
        src.append(f'private theorem {nm} : {run} ({x}+{y}) c{a} = some c{j} := {joiner} {x} {y} c{a} c{m} c{j} {left} {right}')
        return nm
    last=len(checkpoints)-1
    start=join(0,ei,False) if ei else None
    win=join(ei,last,True)
    src.append(f'theorem run_exact : zrun table {e} start = some c{ei} := '+(start if start else 'rfl'))
    src.append(f'theorem window_exact : zipWindow table {rstr} ({b}) {k} c{ei} = some c{last} := {win}')
    src.append(f'theorem tail_exact : zipTailEq {rstr} ({b}) c{ei} c{last} = true := by decide')
    src.append(f'theorem cycle_exact : zipCycle table {e} {k} {rstr} ({b}) = true := by\n  unfold zipCycle\n  simp only [run_exact,window_exact]\n  exact tail_exact')
    src.append(f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := zipCycle_sound table {e} {k} {rstr} ({b}) (by decide) cycle_exact m hm')
    src.extend(['#print axioms never',f'end {ns}'])
    path=Path(name+'.lean');path.write_text('\n'.join(src)+'\n');print(path,len(checkpoints),path.stat().st_size)
if __name__=='__main__':
    generate('Raw54RootOneRFCycleA','1RB0LA1RC1RD0RD0RE1LD0LE1LA1RF0RB---',34878,6910,0,22)
    for line in Path('hard2.tsv').read_text().splitlines():
        t,cut,ty,n,s,e,k,r,b=line.split()
        if int(ty)==2 and int(e)+int(k)>10000:
            generate('Raw54RootOneRFCycle'+t[-3:],t,int(e),int(k),int(r),int(b))
