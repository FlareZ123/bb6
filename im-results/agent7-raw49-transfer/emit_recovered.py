"""Regenerate the source-checked sweep bank from fixed entry families.

Usage: python emit_recovered.py WORK
Fixed families are literal-keyed; the deterministic search only reconstructs
their finite macro schedules. Lean checks the schedules independently.
"""
import json,sys,base64,lzma,gzip,hashlib
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'agent48-raw139-f1-oneLA'))
import autopump as a
FAMILY_SHA='727b6a44832c8291ec96cecb12a787961c775223f998a7ec49a3d9c6ab1ddc1f'
BANK_SHA='df93a287a3a60cb713b4f014d3b500a4750b24de1863ba4514864f145e467e1e'
def read_families():
 raw=lzma.decompress(base64.b64decode((D/'recovered_families.xz.b64').read_text()))
 assert hashlib.sha256(raw).hexdigest()==FAMILY_SHA
 rows=json.loads(raw)
 assert len(rows)==len({r[1] for r in rows})==269
 return rows
def recover(row):
 i,t,e,(q,l,r),d=row
 p=tuple(24 if s=='---' else (ord(s[2])-65)*4+int(s[0])*2+int(s[1]=='R') for s in (t[i:i+3] for i in range(0,36,3)))
 def parse(w):return tuple(a.G(x[1:]) if x.startswith('*') else x for x in w)
 c=(q,parse(l),parse(r))
 def grow(w):return a.normalize([y for x in w for y in ((x,) if isinstance(x,str) else (x.p*d,x))])
 sol=a.solve(p,c,(q,grow(c[1]),grow(c[2])),350 if d==3 else 300 if i==350210 else 150)
 assert sol,(i,t)
 groups=[];b=slope=0
 def form(w):return [x if isinstance(x,str) else '*'+x.p for x in w]
 for op in sol[0]:
  if op[0]=='step':
   b+=1
   if groups and isinstance(groups[-1],int):groups[-1]+=1
   else:groups.append(1)
  else:
   side,_,sp,dp,P,O,k,sr,dr=op[3]
   lp,rp=(sp,dp) if side=='L' else (dp,sp)
   L,R=(sr,dr) if side=='L' else (dr,sr)
   slope+=k;groups.append([side,lp,rp,P,O,form(L),form(R),k])
 return [[i,t,e,[q,l,r],b,slope,groups],d]
def bits(s):return '['+','.join('true' if x=='1' else 'false' for x in s)+']'
def word(w):
 pre=''
 for i,x in enumerate(w):
  if x.startswith('*'):return f'(.periodic {bits(pre)} {bits(x[1:])} {word(w[i+1:])})'
  pre+=x
 return f'(.lit {bits(pre)})'
def table(t):
 lines=['def table : PartialMachine := fun s =>','  match s.1.val,s.2 with']
 for i in range(12):
  s=t[3*i:3*i+3]
  if s!='---':lines.append(f'  | {i//2},{str(bool(i%2)).lower()} => some (some ⟨{str(s[0]=="1").lower()},{str(s[1]=="R").lower()},{ord(s[2])-65}⟩)')
 return '\n'.join(lines+['  | _,_ => none'])
def emit(row,d):
 i,t,e,(q,l,r),b,slope,groups=row;ops=[]
 for g in groups:
  if isinstance(g,int):ops.append(f'List.replicate {g} Action.step')
  else:
   side,lp,rp,P,O,L,R,k=g
   ops.append(f'[Action.{"left" if side=="L" else "right"} {bits(lp)} {bits(rp)} {bits(P)} {bits(O)} {word(L)} {word(R)} {k}]')
 return '\n'.join([f'namespace M{i}',table(t),f'def cert : Cert := ⟨{e},⟨{q},{word(l)},{word(r)}⟩,{d},'+' ++ '.join(ops)+f',{slope},{b}⟩','theorem checked : check table cert = true := by decide','theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm','#print axioms never',f'end M{i}'])
def main(dest):
 dest.mkdir(parents=True,exist_ok=True)
 with ProcessPoolExecutor(max_workers=4) as pool:bank=list(pool.map(recover,read_families()))
 raw=json.dumps(bank,separators=(',',':')).encode()
 assert hashlib.sha256(raw).hexdigest()==BANK_SHA
 (dest/'recovered_sweeps.b64').write_text(base64.b64encode(gzip.compress(raw,mtime=0)).decode()+'\n')
 keys={}
 for i in range(0,len(bank),32):
  name=f'Raw49RecoveredSweep{i//32:02d}'
  (dest/(name+'.lean')).write_text('import Agent46AutoPump\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.'+name+'\nopen BB6Coverage BB6Coverage.Agent31Pump.Auto\n'+'\n\n'.join(emit(*r) for r in bank[i:i+32])+'\nend BB6.'+name+'\n')
  for row,d in bank[i:i+32]:
   keys['_'.join(row[1][j:j+6] for j in range(0,36,6))]=f'BB6.{name}.M{row[0]}'
 (dest/'sweep_proven.json').write_text(json.dumps(keys,sort_keys=True))
 print('269 deterministic schedules, exact SHA256',BANK_SHA)
if __name__=='__main__':main(Path(sys.argv[1]))
