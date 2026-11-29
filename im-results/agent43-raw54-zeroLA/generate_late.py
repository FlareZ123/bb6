"""Generate kernel-checkable, chunked first-undefined-query proofs."""
from pathlib import Path
import itertools,sys
TABLES=[('1RB1RD1RC0RF0RD1RA1LD0LE1RB0LA0LC---',35015),('1RB1RD1RC0RF0RD1RA1LD0LE1RB0LA1LD---',34879),('1RB1RD1RC1RF0RD1RA1LD0LE1RB0LA1LE---',35015)]

def codes(t):return [24 if s=='---' else 4*(ord(s[2])-65)+2*int(s[0])+int(s[1]=='R') for s in (t[i:i+3] for i in range(0,36,3))]
def bits(w):
 if not w:return '[]'
 a=[]
 for b,g in itertools.groupby(w):
  n=len(list(g));v='true' if b else 'false'
  a.append(f'[{v}]' if n==1 else f'List.replicate {n} {v}')
 return '('+' ++ '.join(a)+')'
def generate(out,chunk=128):
 out=Path(out);out.mkdir(exist_ok=True,parents=True)
 for i,(t,expected) in enumerate(TABLES,1):
  cs=codes(t); q=h=0;l=[];r=[]; checkpoints=[(0,q,h,l,r)]
  n=0
  while n<=expected:
   a=cs[2*q+(l[0] if l else 0)]
   if a==24:break
   w=(a//2)%2; q=a//4
   if a%2: h+=1;l=[r[0] if r else 0,w]+l[1:];r=r[1:]
   else:h-=1;l=l[1:];r=[w]+r
   n+=1
   if n%chunk==0:checkpoints.append((n,q,h,l,r))
  assert n==expected and q==5 and l[0]==1
  if n%chunk:checkpoints.append((n,q,h,l,r))
  ns=f'BB6.Agent43Raw54OneRBLate.M{i}';mod=f'Raw54ZeroLAOneRBLate{i}'
  src=['import ZipThreeHoleAudit','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent50TNFPilot','',f'def p : PartialMachine := FAR.fromCodes {str(cs)}']
  for j,(tt,qq,hh,ll,rr) in enumerate(checkpoints):
   src.append(f'private def c{j} : Z := ⟨{qq}, {hh}, {bits(ll)}, {bits(rr)}⟩')
  for j in range(len(checkpoints)-1):
   dt=checkpoints[j+1][0]-checkpoints[j][0]
   src.append(f'private theorem s{j} : zrun p {dt} c{j} = some c{j+1} := by rfl')
  def join(a,b):
   if b==a+1:return f's{a}'
   m=(a+b)//2;left=join(a,m);right=join(m,b);x=checkpoints[m][0]-checkpoints[a][0];y=checkpoints[b][0]-checkpoints[m][0];name=f'j{a}_{b}'
   src.append(f'private theorem {name} : zrun p {x+y} c{a} = some c{b} := @BB6Coverage.Agent50Zipper.join p {x} {y} c{a} c{m} c{b} {left} {right}')
   return name
  j=len(checkpoints)-1;root=join(0,j)
  src.extend([f'theorem run_exact : zrun p {n} start = some c{j} := {root}',f'theorem slot_exact : readSlot (embed c{j}) = (5,true) := by rw [read_embed]; rfl',f'theorem bound (m : Machine) (hm : compatible p m) : WeightedBound 100000 m := by',f'  have hr : knownRun p {n} = some (embed c{j}) := by rw [knownRun_zip,run_exact]; rfl',f'  have cert : WeightedTNFCertificate 100000 p 6 := .lastHole (by decide) (support6 p) (by decide) hr (by rw [slot_exact]; decide) (by rw [slot_exact]; exact restOK_sound p (5,true) (by decide)) (by rw [slot_exact]; exact weightOK_sound p (5,true) {n} 100000 (by decide))','  exact cert.sound m hm','theorem cover : Cover (WeightedBound 100000) p := Cover.leaf _ bound','#print axioms cover',f'end {ns}'])
  path=out/(mod+'.lean');path.write_text('\n'.join(src)+'\n');print(path,len(checkpoints),path.stat().st_size)
if __name__=='__main__':generate(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 128)
