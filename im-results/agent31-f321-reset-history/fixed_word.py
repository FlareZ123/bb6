from dataclasses import dataclass
from itertools import product
from math import gcd, lcm

@dataclass(frozen=True)
class Aff:
    a: int
    b: int
    c: int
    def __add__(self, x):
        if isinstance(x, int):
            x = Aff(0, 0, x)
        return Aff(self.a+x.a, self.b+x.b, self.c+x.c)
    __radd__ = __add__
    def __neg__(self):
        return Aff(-self.a, -self.b, -self.c)
    def __sub__(self, x):
        return self + (-x)
    def __mul__(self, x: int):
        return Aff(x*self.a, x*self.b, x*self.c)
    __rmul__ = __mul__
    def value(self, k: int) -> int:
        return (self.a << (24*k+21)) + self.b*k+self.c
    def mod(self, k: int, n: int) -> int:
        return (self.a*pow(2, 24*k+21, n)+self.b*k+self.c) % n
    def stable(self) -> tuple[int, bool]:
        """From threshold onward, the inequality self>=0 has constant truth."""
        if self.a:
            K = max(0, ((abs(self.b)+abs(self.c)).bit_length()-21+22)//23)
            return K, self.a > 0
        if self.b:
            return abs(self.c)//abs(self.b)+1, self.b > 0
        return 0, self.c >= 0

@dataclass(frozen=True)
class Branch:
    name: str
    inequalities: tuple[Aff, ...]
    congruences: tuple[tuple[Aff, int], ...]
    def valid(self, k: int) -> bool:
        return all(g.mod(k, n)==0 for g,n in self.congruences) and all(g.value(k)>=0 for g in self.inequalities)
    def threshold(self) -> tuple[int,bool]:
        ss = [g.stable() for g in self.inequalities]
        return max(k for k,_ in ss), all(ok for _,ok in ss)

@dataclass(frozen=True)
class Word:
    c: int
    delta: int
    w: str
    denominator: int
    x0: Aff
    branches: tuple[Branch, ...]
    def candidate(self, k: int) -> tuple[int,int,str] | None:
        for branch in self.branches:
            if branch.valid(k):
                x, rem = divmod(self.x0.value(k), self.denominator)
                assert not rem
                return x-(self.c+24*k+21+self.delta+5), self.c, branch.name
        return None

def compile_word(c: int, delta: int, word: str, root_parity: bool=True) -> Word:
    if (c,delta) not in ((1,0),(1,1),(2,0)) or not word or word[0]!='F' or set(word)-{'H','F'}:
        raise ValueError('standard leading choice and nonempty interior suffix starting F required')
    P,Q,S,K = 1,0,0,0
    for t in word:
        if t=='H':
            P,Q,S,K=2*P,2*Q,S+1,2*K
        else:
            P,Q,S,K=4*P,4*Q+3,S+6,4*K-3*S+6
    W=(c+3)<<delta
    N=7*(Q+1)
    x=Aff(16+7*P*W,-42,-44-7*S+7*K)
    v=Aff(N*W,0,0)
    r=x-Aff(0,24*N,N*(c+21+delta+5))
    guards=[r,x-v-2*N]  # initial nonnegative r and final leading-H guard
    congr=[(x,N)]
    if root_parity:
        congr.append((r if c==1 else r-2*N,(2 if c==1 else 4)*N))
    X,V=x,v
    for t in word:
        if t=='H':
            guards.append(X-2*V-N)
            X,V=X+N,2*V
        else:
            guards.append(4*V-3*X)
            X,V=X+6*N,4*V-3*X+6*N
    # X,V are scaled by N. Source middleOdd and Far-to-one are disjoint.
    eq=4*V-3*X+2*N
    return Word(c,delta,word,N,x,(Branch('middleOdd',tuple(guards+[2*V-X-2*N,3*X-4*V-3*N]),tuple(congr+[(X,2*N)])),Branch('farOne',tuple(guards+[eq,-eq]),tuple(congr))))

def primes(n: int):
    d = 2
    while d*d <= n:
        if n%d == 0:
            yield d
            while n%d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n>1:
        yield n


def order_mod(a: int, n: int) -> int:
    if n == 1:
        return 1
    assert gcd(a,n)==1
    phi = n
    for p in primes(n):
        phi = phi//p*(p-1)
    o = phi
    for p in primes(phi):
        while o%p == 0 and pow(a,o//p,n)==1:
            o //= p
    return o


def crt_pair(a: int, m: int, b: int, n: int) -> tuple[int,int] | None:
    g = gcd(m,n)
    if (b-a)%g:
        return None
    t = ((b-a)//g*pow(m//g,-1,n//g)) % (n//g) if n//g>1 else 0
    M = lcm(m,n)
    return (a+m*t)%M,M


def linear_congruence(b: int, rhs: int, n: int) -> tuple[int,int] | None:
    g = gcd(b,n)
    if rhs%g:
        return None
    q=n//g
    return (rhs//g*pow(b//g,-1,q))%q if q>1 else 0,q


@dataclass(frozen=True)
class ParamSet:
    name: str
    threshold: int
    exceptions: tuple[int, ...]
    residues: tuple[tuple[int,int], ...]
    def contains(self,k: int) -> bool:
        if k<self.threshold:
            return k in self.exceptions
        return any(k%n==r for r,n in self.residues)


def all_parameters(branch: Branch) -> ParamSet:
    """Exact all-k answer for this fixed word and boundary. May be expensive
    for long words: order/factor computation and explicit class enumeration.
    No finite-k cutoff on the returned parameter set.
    """
    K, possible = branch.threshold()
    M = lcm(*(n for _,n in branch.congruences))
    v2 = (M & -M).bit_length()-1
    K = max(K,0,(v2-21+23)//24)
    exceptions = tuple(k for k in range(K) if branch.valid(k))
    if not possible:
        return ParamSet(branch.name,K,exceptions,())
    q = order_mod(1<<24, M>>v2)
    classes = []
    for j in range(q):
        k0 = j+max(0,(K-j+q-1)//q)*q
        P = pow(2,24*k0+21,M)
        acc = (j,q)
        for f,n in branch.congruences:
            lin = linear_congruence(f.b,-f.a*P-f.c,n)
            if lin is None:
                break
            nxt = crt_pair(*acc,*lin)
            if nxt is None:
                break
            acc = nxt
        else:
            classes.append(acc)
    return ParamSet(branch.name,K,exceptions,tuple(classes))


def replay(r,c,h,word,k,root_parity=True):
    if r<0 or (root_parity and (r%2 or c==2 and r%4!=2)):
        return None
    a,d=r,c
    for t in 'H'*h+word:
        if t=='H' and a>=d+2:
            a,d=a-d-2,2*d+3
        elif t=='F' and d>=3*a+3:
            a,d=4*a+6,d-3*a
        else:
            return None
    R=4*a+6
    if 7*R+168*k+190 != 1<<(24*k+27):
        return None
    if a<d<=3*a and (d-a)%2==1:
        return 'middleOdd'
    if d==3*a+1:
        return 'farOne'
    return None

if __name__=='__main__':
    count=0; hits=[]; stable_words=[]; branches=0
    for l in range(1,10):
        for rest in product('HF',repeat=l-1):
            w='F'+''.join(rest)
            for c,delta in ((1,0),(1,1),(2,0)):
                spec=compile_word(c,delta,w)
                for branch in spec.branches:
                    threshold, possible=branch.threshold()
                    if possible: stable_words.append((c,delta,w,branch.name,threshold))
                    branches+=1
                    for k in range(threshold,threshold+5):
                        assert all(g.value(k)>=0 for g in branch.inequalities)==possible
                for k in range(32):
                    q,rem=divmod(spec.x0.value(k),spec.denominator)
                    r=q-(c+24*k+21+delta+5)
                    a=spec.candidate(k)
                    b=None if rem else replay(r,c,24*k+21+delta,w,k)
                    assert (None if a is None else a[2])==b,(c,delta,w,k,a,b)
                    if a is not None: hits.append((c,delta,w,k,b))
                    count+=1
    print('tested',count,'branch forms',branches,'stable guard branches',len(stable_words),'hits',len(hits))
    print('hits',hits[:30])
    print('stable examples',stable_words[:20])
    nsets=0; nclasses=0
    for l in range(1,7):
        for rest in product('HF',repeat=l-1):
            w='F'+''.join(rest)
            for c,delta in ((1,0),(1,1),(2,0)):
                for br in compile_word(c,delta,w).branches:
                    params=all_parameters(br)
                    for k in list(range(50))+list(range(params.threshold,params.threshold+10)):
                        assert params.contains(k)==br.valid(k)
                    # Periodic classes also tested far beyond the small scan.
                    for r,n in params.residues:
                        k=r+max(0,(params.threshold-r+n-1)//n)*n
                        assert br.valid(k) and br.valid(k+7*n)
                    nsets+=1; nclasses+=len(params.residues)
    print('all-parameter sets tested',nsets,'classes',nclasses)
    for c,delta,w in [(1,1,'FF'),(1,0,'FHF'),(2,0,'FHH')]:
        for br in compile_word(c,delta,w).branches:
            print(c,delta,w,all_parameters(br))
