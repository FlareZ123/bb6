from pathlib import Path
from dataclasses import dataclass
import sys
def codes(t):
 return [24 if t[i]=='-' else 4*(ord(t[i+2])-65)+2*int(t[i])+int(t[i+1]=='R') for i in range(0,36,3)]
def arr(xs):return '['+', '.join(map(str,xs))+']'

def roots(paths):
 for p in paths:
  lines=iter(Path(p).read_text().splitlines())
  for line in lines:
   key,i,t,count=line.split();assert key=='HIT';n=int(count);buf=[]
   for _ in range(n):
    try:buf.append(next(lines))
    except StopIteration:return
   yield int(i),t,n,buf



@dataclass
class Node:
 t:str
 typ:int
 n:int
 s:int
 e:int
 k:int
 r:int
 b:int
 extra:list
 kids:list
 size:int

def parse(lines,expected=None):
 t,*v=next(lines).split();cut,typ,n,s,e,k,r,b=map(int,v[:8]);extra=list(map(int,v[8:]));assert cut==6 and (expected is None or t==expected)
 kids=[]
 if typ==4:
  assert t[3*s:3*s+3]=='---';kids=[None]*24
  for q in range(6):
   for w in range(2):
    for r0 in range(2):
     i=12*w+6*r0+q;a=f'{w}{"R" if r0 else "L"}{chr(65+q)}';kids[i]=parse(lines,t[:3*s]+a+t[3*s+3:])
 return Node(t,typ,n,s,e,k,r,b,extra,kids,1+sum(x.size for x in kids))

def leaf(x):
 if x.typ==2:return f'.closed (.cycle {x.e} {x.k} {str(bool(x.r)).lower()} ({x.b}))'
 if x.typ==3:return f'.state {x.n}'
 if x.typ==1:return f'.closed (.last {x.n} ({x.s//2},{str(bool(x.s%2)).lower()}))'
 if x.typ==5:
  ref,d=x.extra[:2];N=6*d+1;dfa=x.extra[2:2+2*d];row=x.extra[2+2*d:-1];z=x.extra[-1];assert len(row)==2*N
  return f'.closed (.far {str(bool(ref)).lower()} {d} ⟨0,{arr(dfa)},{arr(row[:N])},{arr(row[N:])},{z}⟩)'
 raise ValueError(x)

def render(x):
 if x.typ!=4:return leaf(x)
 return f'.split {x.n} ({x.s//2},{str(bool(x.s%2)).lower()}) (byCutMove [\n'+',\n'.join(map(render,x.kids))+'])'

def firsthole_path(t):
 p=['---']*12;p[0]='1RB';q=0;h=0;tape={};n=0;path=[];cut=2
 while len(path)<6:
  slot=2*q+tape.get(h,0);a=p[slot]
  if a=='---':
   a=t[3*slot:3*slot+3];assert a!='---';p[slot]=a
   mv=ord(a[2])-65;assert mv<=cut;cut=max(cut,mv+1);path.append((n,slot,a))
  tape[h]=int(a[0]);h+=1 if a[1]=='R' else -1;q=ord(a[2])-65;n+=1
  assert n<1000
 assert ''.join(p)==t
 return cut,path

def generate(i,t,n,buf,maxseg):
 lines=iter(buf);root=parse(lines,t);assert root.size==n and next(lines,None) is None
 defs=[];counter=0
 def emit(x,root=False):
  nonlocal counter
  refs={};size=x.size
  if x.typ==4 and size>maxseg:
   for j in sorted(range(24),key=lambda j:x.kids[j].size,reverse=True):
    if size<=maxseg:break
    y=x.kids[j];assert y.size>1
    a=emit(y);refs[j]=f'.bounded p{a} 1000 bound{a}';size-=y.size-1
  if x.typ==4:
   cert=f'.split {x.n} ({x.s//2},{str(bool(x.s%2)).lower()}) (byCutMove [\n'+',\n'.join(refs[j] if j in refs else render(y) for j,y in enumerate(x.kids))+'])'
  else:cert=leaf(x)
  name='' if root else str(counter);counter+=1
  defs.append(f'''def p{name} : PartialMachine := fromCodes {arr(codes(x.t))}
def cert{name} : Cut := {cert}
theorem checked{name} : check 1000 p{name} 6 cert{name} = true := by decide
theorem empty{name} : residuals p{name} 6 cert{name} = [] := by decide
theorem bound{name} : ∀ m, compatible p{name} m → WeightedBound 1000 m :=
  complete 1000 {arr(codes(x.t))} cert{name} (by decide) checked{name} empty{name}
''')
  return name
 emit(root,True)
 cut,path=firsthole_path(t);pa=', '.join(f'({n}, ({s//2},{str(bool(s%2)).lower()}), ⟨{str(a[0]=="1").lower()},{str(a[1]=="R").lower()},{ord(a[2])-65}⟩)' for n,s,a in path)
 return f'''import Raw131CompleteBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131Complete.R{i:04}
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent8TNFPath BB6.Agent31ThreeHole

'''+ '\n'.join(defs)+f'''
def path : List BB6.Agent50TNFPilot.PathEntry := [{pa}]
theorem reachable : FirstHolePath p {cut} := by
  have hh : BB6.Agent50TNFPilot.pathOK BB6.Agent50TNFPilot.root 2 path = true := by decide
  have hp := BB6.Agent50TNFPilot.pathOK_sound _ _ _ FirstHolePath.root hh
  have he : (BB6.Agent50TNFPilot.pathEnd BB6.Agent50TNFPilot.root 2 path).1 = p := tableOK_sound _ _ (by decide)
  have hc : (BB6.Agent50TNFPilot.pathEnd BB6.Agent50TNFPilot.root 2 path).2 = {cut} := by decide
  rw [he,hc] at hp
  exact hp

theorem assigned : assignedCount p = 7 := by decide
#print axioms bound
#print axioms reachable
end BB6.Agent46Raw131Complete.R{i:04}
'''

def main():
 out=Path(sys.argv[1]);out.mkdir(exist_ok=True);maxnodes=int(sys.argv[2]);maxseg=int(sys.argv[3]);allroots=sorted(roots(sys.argv[4:]),key=lambda x:x[2])
 for i,t,n,buf in allroots:
  if n>maxnodes:continue
  code=generate(i,t,n,buf,maxseg);name=f'Raw131Closed{i:04}';(out/f'{name}.lean').write_text(code);print(i,t,n,len(code),flush=True)
if __name__=='__main__':main()
