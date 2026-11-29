T='1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF'.replace('_','');t={(q,b):(int(T[3*(2*q+b)]),1 if T[3*(2*q+b)+1]=='R' else -1,ord(T[3*(2*q+b)+2])-65) for q in range(6) for b in range(2) if T[3*(2*q+b)]!='-'}
def extract(a,x):
 L=[];i=x-1
 while i>=min(a,default=x):
  n=0
  while i in a:n+=1;i-=1
  L.append(n);i-=1
 while L and L[-1]==0:L.pop()
 i=x+1;end=max(a,default=x);g=0;R=[]
 if i>end:return L,0,R
 while i not in a:g+=1;i+=1
 while i<=end:
  n=0
  while i in a:n+=1;i+=1
  R.append(n);i+=1
  assert i>end or i in a
 return L,g,R
def macro(L,g,R):
 L=L[:];R=R[:];a=L.pop(0) if L else 0
 if g in (0,3):
  j=L.pop(0) if L else 0
  if g==0:R=[3]
  else:R[0]+=3
  if a:R.insert(0,a)
  g=j+1+(a==0);cost=8+a+j
 elif g==2:
  n=R.pop(0);L.insert(0,a+n);g=3 if R else 0;cost=5*n
 else:
  n=R.pop(0)
  if n%2==0:L=[0,0]+[1]*(n//2-1)+[a+1]+L;g=1 if R else 0;cost=3*n-1
  elif not R:L=[1,0]+[1]*(n//2)+[a+1]+L;g=0;cost=3*n+1
  else:
   m=R.pop(0);assert m>=2;L=[m-1]+[1]*(n//2)+[a+1]+L;g=3 if R else 0;cost=3*n+3+5*(m-1)
 while L and L[-1]==0:L.pop()
 return L,g,R,cost
a={0};x=1;q=1;step=1;L,g,R=[1],0,[]
for i in range(10000):
 L,g,R,cost=macro(L,g,R)
 for _ in range(cost):
  w,d,q=t[q,x in a];a.add(x) if w else a.discard(x);x+=d
 step+=cost
 assert q==1 and x not in a and (L,g,R)==extract(a,x),(i,step,(L,g,R),extract(a,x))
print('MATCH',i+1,'whole-run macros',step,'primitive transitions',len(L),g,R)
