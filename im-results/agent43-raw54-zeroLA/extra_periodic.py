from periodic import *
from itertools import product
from quotient import compress
from time import monotonic

# Deterministic state summarizes the far prefix via evicted aligned blocks
# or sliding grams, while preserving an exact near-head suffix.
def gram_push(k,delay,mod=1,weight=False,base=0,aligned=False):
 mask=(1<<k)-1
 @lru_cache(maxsize=20000)
 def f(x,b):
  if x==0:return (1,1,0,0,0,0) if b else 0
  n0,pre,n,s,phase,seen=x
  if n0<base:return (n0+1,pre*2+b,n,s,phase,seen)
  s=(s<<1)|b;n+=1
  if n>delay+k:
   a=(s>>(n-k))&mask
   stride=k if aligned else 1;n-=stride;s&=(1<<n)-1
   sym=a.bit_count() if weight else a
   seen|=1<<(phase*((k+1) if weight else (1<<k))+sym);phase=(phase+stride)%mod
  return n0,pre,n,s,phase,seen
 return f

def multi(p):
 for d in range(2,9):
  for r,m in product(range(1,4),range(1,4)):
   f=mkpush(list(range(1,d+1)),r,m,128)
   try:return 'multi',[d,r,m],check(p,f,f,20000)
   except ValueError:pass
 for k,delay,base in product(range(2,7),range(0,11),range(0,5)):
  f=gram_push(k,delay,base=base,aligned=True)
  try:return 'block',[k,delay,base],check(p,f,f,20000)
  except ValueError:pass
 for k,delay,mod,weight in product(range(2,7),range(0,8),range(1,4),[False,True]):
  f=gram_push(k,delay,mod,weight,base=1)
  try:return 'gram',[k,delay,mod,weight],check(p,f,f,20000)
  except ValueError:pass
 return None

def batch(stem):
 out=Path(stem);rows=[];remain=[]
 for i,line in enumerate((out/'remaining.open').read_text().splitlines()):
  t=line.split()[0];begin=monotonic();res=multi(parse(t))
  if res:
   kind,args,(n,dl,dr)=res;mod=f'Raw54ZeroLA{stem}Extra{i:03}';ns='BB6.Agent43.'+mod
   (out/(mod+'.lean')).write_text('import TwoSidedAutomata\nimport FARCheck\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace '+ns+'\nopen BB6Coverage\n'+emit(0,t,dl,dr,n,compressor=compress)+'\nend '+ns+'\n')
   rows.append([t,kind,args,n,mod,ns+'.M0'])
  else:remain.append(line)
  print(stem,t,res[:2] if res else 'OPEN',round(monotonic()-begin,2),flush=True)
  (out/'extra.json').write_text(json.dumps(rows,indent=2));(out/'still.open').write_text('\n'.join(remain)+'\n' if remain else '')

if __name__=='__main__':batch(sys.argv[1])
