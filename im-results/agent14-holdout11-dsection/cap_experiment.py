"""Observational accelerated replay; the formal proofs are in D0CertifiedParser."""
import sys
sys.setrecursionlimit(50000)

def pre(n,a): return ((a+1)<<n)-1
def ones(a): return ((a+1)&-(a+1)).bit_length()-1
def pump(n,b):
 p=1<<(6*n);return p*b+15*((p-1)//63)
def pair(n,b):
 p=1<<(6*n);return p*b+60*((p-1)//63)
def flush(n,b): return 16*b+15 if n==0 else 4*pump(n-1,256*b+255)

def parse(s,aug=True):
 if not s or s&1==0: raise ValueError(('no head',aug,s))
 if aug and s&1023==255 and s>>10:
  k=(s.bit_length()+9)//10
  z=s^(255*(((1<<(10*k))-1)//1023))
  k=min(k,((z&-z).bit_length()-1)//10) if z else k
  if s>>(10*k)==0:k-=1
  if k and (s>>(10*k))&1:
   z,c,x=parse(s>>(10*k),True);p=1<<(10*k)
   return z,c+(106 if z=='N' else 68)*k,p*x+(975 if z=='N' else 1020)*((p-1)//1023)
 n=ones(s);r=s>>n;g=(r&-r).bit_length()-1 if r else 999;t=r>>g if r else 0
 m=n//6
 if n%2: raise ValueError(('odd',aug,n,g))
 if n%6==4 and g>=2:
  b=r>>2
  return 'N',34*m+(42 if aug else 15),pump(m,16*b+15) if aug else pair(m,b)
 if n%6==0 and g>=3:return 'T',34*(m-1)+(77 if aug else 70),pair(m,r>>3)
 if n%6==2 and g>=7 and (aug or m>=1):return 'T',34*m+111 if aug else 34*(m-1)+138,pair(m+1,r>>7)
 if n%6==2 and g==4 and (aug or m>=1):
  z,c,x=parse(t,True)
  if aug:return z,c+34*m+68,pump(m+1,x) if z=='N' else pair(m+1,x)
  return z,c+34*(m-1)+(75 if z=='N' else 95),pair(m,4*x) if z=='N' else pair(m+1,x)
 if n%6==2 and g==2 and (aug or m>=1):
  z,c,x=parse(t,True)
  if aug:return z,c+34*m+(72 if z=='N' else 34),pump(m,16*x+15) if z=='N' else flush(m,x)
  return z,c+34*(m-1)+(79 if z=='N' else 61),4*pump(m-1,16*x+15) if z=='N' else pair(1,flush(m-1,x))
 if n%6==0 and g==1:
  z,c,x=parse(pre(4,t),True)
  if aug:return 'T' if z=='N' else 'N',c+34*(m-1)+(35 if z=='N' else 55),pair(m-1,4*x) if z=='N' else 16*pair(m-1,x)+15
  return 'T' if z=='N' else 'N',c+34*(m-1)+28,pair(m-1,4*x if z=='N' else x)
 if n%6==2 and g==2 and not aug and m==0:
  z,c,x=parse(t,True)
  if z=='T':return 'T',c+27,16*x+15
  raise ValueError('short2 needs preceding frame')
 if n%6==0 and g==2:
  if t&31==19:
   z,c,x=parse(t>>4,True)
   if z=='N':
    z,d,b=parse(x,False)
    if aug:return z,c+d+34*(m-1)+(201 if z=='N' else 181),16*pair(m,256*b+240)+15 if z=='N' else pair(m,256*b+204)
    return z,c+d+34*(m-1)+174,pair(m,256*b+(240 if z=='N' else 204))
  z,c,x=parse(t,False)
  if aug:return z,c+34*(m-1)+(99 if z=='N' else 79),16*pair(m-1,256*x+240)+15 if z=='N' else pair(m-1,256*x+204)
  return z,c+34*(m-1)+72,pair(m-1,256*x+(240 if z=='N' else 204))
 if n%6==4 and g==1:
  z,c,x=parse(t,False)
  if aug:return 'T' if z=='N' else 'N',c+34*m+44,pair(m,256*x+240) if z=='N' else pair(m,256*x+204)//4
  if m>=1:return 'T' if z=='N' else 'N',c+34*(m-1)+(71 if z=='N' else 51),pair(m,256*x+240) if z=='N' else pair(m-1,256*x+204)
  if z=='N':return 'T',c+37,256*x+240
  raise ValueError('short4 onegap T')
 raise ValueError(('unsupported',aug,n,g))

def fast(s):
 n=ones(s)
 if n==5:
  z,c,x=parse(s>>7,True)
  return (pre(7,4*x),c+30) if z=='N' else (pre(13,x),c+64)
 if n>=7 and n%6==1 and (s>>n)%4==0:
  m=(n-7)//6;x=s>>(n+2)
  return pre(5,4*pump(m,16*x+15)),34*m+54
 raise ValueError(('unknown marker',n))

if __name__=='__main__':
 r,t=127,23
 N=int(sys.argv[1]) if len(sys.argv)>1 else 100000
 for i in range(N):
  r,d=fast(r);t+=d
  if (i+1)%10000==0:print(i+1,t,r.bit_length(),flush=True)
 print('COMPLETED',N,t,r.bit_length())
