from pathlib import Path
from dataclasses import dataclass
import sys,json
from generate_late import TABLES

@dataclass
class Node:
 t:str;cut:int;typ:int;n:int;s:int;e:int;k:int;dir:int;b:int
 kids:tuple=();size:int=1

def code(t):return [24 if s=='---' else 4*(ord(s[2])-65)+2*int(s[0])+int(s[1]=='R') for s in (t[i:i+3] for i in range(0,36,3))]

def read_tree(f):
 p,cut,*v=next(f).split();z=Node(p,int(cut),*map(int,v))
 if z.typ==4:
  z.kids=tuple(read_tree(f) for i in range(4*(min(z.cut,5)+1)))
  for i,k in enumerate(z.kids):
   q=i//4;w=i%4//2;r=i%2
   assert k.t==z.t[:3*z.s]+f'{w}{"R" if r else "L"}{chr(65+q)}'+z.t[3*z.s+3:]
  z.size=1+sum(k.size for k in z.kids)
 return z

def leanlist(xs):return '['+','.join(map(str,xs))+']'

def far_leaf(line):
 t,*rest=line.split();rev,d,*v=map(int,rest);N=6*d+1
 assert len(v)==2*d+2*N+1
 f,r0,r1,z=v[:2*d],v[2*d:2*d+N],v[2*d+N:2*d+2*N],v[-1]
 return t,f'.closed (.far {str(bool(rev)).lower()} {d} ⟨0,{leanlist(f)},{leanlist(r0)},{leanlist(r1)},{z}⟩)'

def main(prefix,selected,stem,limit):
 with open('first.tsv') as f:
  z=read_tree(f);assert not f.read().strip()
 root=next(x for x in z.kids if x.t[24:27]==selected)
 far=dict(far_leaf(l) for suffix in ('.far','mut.far') for l in open(prefix+suffix))
 periodic={}
 for i,t,*_ in json.loads((Path(stem)/'specs.json').read_text()):
  mod=f'Raw54ZeroLA{stem}Period{i:03}'
  ns='BB6.Agent43.'+mod+f'.M{i}'
  periodic[t]=(mod,ns)
 out=Path('cut'+stem);out.mkdir(exist_ok=True)
 tasks=[];pending=[]
 B=int(sys.argv[5]) if len(sys.argv)>5 else 1000
 late={}
 if Path("othermut.long").exists():
  for l in open("othermut.long"):
   t,cut,holes,typ,n,slot,e,k,d,b=l.split();h=int(holes)
   if int(typ)==1 and h==1 and int(n)+6<=B:late[t]=f".closed (.last {n} ({int(slot)//2},{str(bool(int(slot)%2)).lower()}))"
   elif int(typ)==2:late[t]=f".closed (.cycle {e} {k} {str(bool(int(d))).lower()} ({b}))"
 ex=Path(stem)/'extra.json'
 if ex.exists():
  for t,kind,args,n,mod,ns in json.loads(ex.read_text()):
   periodic[t]=(mod,ns)
 def generate(z,path):
  mod='Raw54ZeroLA'+stem+'Cut'+path
  ns='BB6.Agent43.Raw54ZeroLA.'+mod
  imports=set();open_count=0
  def term(n,p,root=False):
   nonlocal open_count
   if n.size>limit and not root:
    m,ns2,opens=generate(n,p);imports.add(m)
    if opens==0:return f'.bounded {ns2}.table {B} {ns2}.bound'
    open_count+=1
    return '.unresolved'
   if n.typ==0:
    if B==100000 and selected=='1RB':
     for i,(t,_) in enumerate(TABLES,1):
      if n.t==t:
       imports.add(f'Raw54ZeroLAOneRBLate{i}')
       ns3=f'BB6.Agent43Raw54OneRBLate.M{i}'
       return f'.bounded {ns3}.p 100000 {ns3}.bound'
    if n.t=="1RB1RF1RC---0RD1RA1LD0LE0LE0LA1LE0RC":return ".closed (.last 503 (1,true))"
    if n.t=="1RB---1RC0RB0RD0RF1LD0LE0LC0LA1RA0RC":
     imports.add("Raw54ZeroLAZeroLCGrowth");return ".closed (.proven BB6.Agent43Raw54ZeroLCGrowth.p BB6.Agent43Raw54ZeroLCGrowth.never)"
    if n.t=="1RB1LE1RC1RA0RD0LD1LD0LE1LF0LA---0RB":
     imports.add("Raw54ZeroLAOneLFGrowth");return ".closed (.proven BB6.Agent43Raw54OneLFGrowth.p BB6.Agent43Raw54OneLFGrowth.never)"
    zeroLF_leaf = "1RB0RC1RC---0RD1RA1LD0LE0LF0LA1RA0LC"
    if n.t == zeroLF_leaf:
     imports.add("Raw54ZeroLFCover")
     ns3 = "BB6.Agent43Raw54ZeroLF"
     return f".closed (.proven {ns3}.p {ns3}.never)"
    oneRA_leaves={
     "1RB0LA1RC0RE0RD0RF1LD0LE1RA0LA---1RA":"a",
     "1RB0LA1RC0RE0RD1RF1LD0LE1RA0LA---0LB":"b",
    }
    if n.t in oneRA_leaves:
     imports.add("Raw54OneRACover")
     ns3="BB6.Agent7Raw54OneRA"; v=oneRA_leaves[n.t]
     return f".closed (.proven ({ns3}.p .{v}) ({ns3}.never .{v}))"
    pair_variants={
     "1RB0LE1RC1RA0RD0RF1LD0LE0RA0LA---1LA":"v0",
     "1RB0LE1RC1RA0RD1RF1LD0LE0RA0LA---1RA":"v1",
     "1RB0LE1RC1LC0RD1RF1LD0LE0RA0LA---1RA":"v3",
    }
    if n.t in pair_variants:
     imports.add("Raw54ZeroLAPairSound")
     ns3="BB6.Agent43Raw54PairSound"; v=pair_variants[n.t]
     return f".closed (.proven ({ns3}.p .{v}) ({ns3}.never .{v}))"
    if n.t=="1RB0LE1RC1RA0RD1RF1LD0LE0RA0LA---1RE":
     imports.add("Raw54ZeroLAPair2Sound")
     ns3="BB6.Agent43Raw54Pair2Sound"
     return f".closed (.proven ({ns3}.p .v2) ({ns3}.never .v2))"
    if n.t=="1RB0RD1RC1RF0RD---1LD0LE0RA0LA1LE1RA":
     imports.add("Raw54ZeroLAZeroRAC1")
     ns3="BB6.Agent43Raw54ZeroRAC1"
     return f".closed (.proven ({ns3}.p {ns3}.v) {ns3}.never)"
    if n.t=="1RB1LF1RC1LB0RD0RC1LD0LE0RA0LA0LB---":
     imports.add("Raw54ZeroLAZeroRABinary");return ".closed (.proven BB6.Agent43Raw54ZeroRABinary.p BB6.Agent43Raw54ZeroRABinary.never)"
    if n.t=="1RB1LF1RC0LD0RD0RC1LD0LE1RB0LA---1RB":
     imports.add("Raw54ZeroLAOneRBTripleClosure");return ".closed (.proven BB6.Agent43Raw54OneRBTriple.p BB6.Agent43Raw54OneRBTriple.never)"
    if n.t=="1RB0LF1RC---0RD0RC1LD0LE1RB0LA0LB0LF":
     imports.add("Raw54ZeroLAOneRBGrammar");return ".closed (.proven BB6.Agent43Raw54OneRBGrammar.p BB6.Agent43Raw54OneRBGrammar.never)"
    if n.t=="1RB0LF1RC---0RD0RC1LD0LE1RB0LA---0LE":
     imports.add("Raw54ZeroLAOneRBClosure");return ".closed (.proven BB6.Agent43Raw54OneRBBinary.p BB6.Agent43Raw54OneRBBinary.never)"
    if n.t in late:return late[n.t]
    if n.t in far:return far[n.t]
    if n.t in periodic:
     m,s=periodic[n.t];imports.add(m);return f'.closed (.proven {s}.table {s}.never)'
    open_count+=1;pending.append(n.t);return '.unresolved'
   if n.typ==1:return f'.closed (.last {n.n} ({n.s//2},{str(bool(n.s%2)).lower()}))'
   if n.typ==2:return f'.closed (.cycle {n.e} {n.k} {str(bool(n.dir)).lower()} ({n.b}))'
   if n.typ==3:return f'.state {n.n}'
   assert n.typ==4 and len(n.kids)==24
   kids=[None]*24
   for i,k in enumerate(n.kids):
    j=12*(i%4//2)+6*(i%2)+i//4
    kids[j]=term(k,p+f'_{j:02}')
   return f'.split {n.n} ({n.s//2},{str(bool(n.s%2)).lower()}) (byCutMove [\n'+',\n'.join(kids)+'\n])'
  tr=term(z,path,True)
  code_='import ZeroLAPrefix\n'+''.join(f'import {i}\n' for i in sorted(imports))+'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
  code_+=f'namespace {ns}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent43.Raw54ZeroLA\n'
  code_+=f'def table : PartialMachine := FAR.fromCodes {leanlist(code(z.t))}\ndef tree : Cut := {tr}\n'
  code_+=f'theorem checked : check {B} table 6 tree = true := (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans (by decide)\n'
  if open_count==0:
   code_+=f'theorem bound (m : Machine) (hm : compatible table m) : WeightedBound {B} m :=\n  complete {B} table tree (by decide) (codes_nohalt _) checked (by decide) m hm\n#print axioms bound\n'
  else:
   code_+=f'theorem residual_count : (residuals table 6 tree).length = {open_count} := by decide\n#print axioms checked\n'
  code_+='end '+ns+'\n'
  (out/(mod+'.lean')).write_text(code_)
  tasks.append(mod)
  return mod,ns,open_count
 m,ns,op=generate(root,'Root')
 (out/'tasks.txt').write_text('\n'.join(tasks)+'\n');print(root.size,len(tasks),op,m,ns)

if __name__=='__main__':main(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]))
