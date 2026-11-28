"""Exact event-interval certificate for the F421 secondary lifetime recurrence.

All times are pre-cycle times. A row born in cycle t enters at t+1.
An exclusive stop <= H is a death; stop H+1 is a final survivor.
The cap generator and the interval checker have separate arithmetic:
the checker uses only birth/death intervals, not normalized lifetimes.
"""
from dataclasses import dataclass
import argparse
import hashlib
import sys

sys.set_int_max_str_digits(0)
LIVES = (327661, 14, 30, 6, 22, 14, 1, 2)
CREDITS = (3145739, 6294521, 6297591, 6300661, 6304756, 6308851, 6309874, 6311921)

@dataclass
class Row:
    start: int
    stop: int

class IntervalWeights:
    """Range doubling and range sum, exact integers. Initially every weight=1."""
    def __init__(self, n):
        self.n = 1 << max(0, (n-1).bit_length())
        self.s = [0] * (2*self.n)
        self.lazy = [0] * self.n
        for i in range(self.n, self.n+n):
            self.s[i] = 1
        for i in range(self.n-1, 0, -1):
            self.s[i] = self.s[2*i] + self.s[2*i+1]

    def query(self, lo, hi):
        def rec(i, a, b):
            if lo <= a and b <= hi:
                return self.s[i]
            if hi <= a or b <= lo:
                return 0
            m = (a+b)//2
            return (rec(2*i,a,m)+rec(2*i+1,m,b)) << self.lazy[i]
        return rec(1,0,self.n) if lo < hi else 0

    def double(self, lo, hi):
        def rec(i, a, b):
            if lo <= a and b <= hi:
                self.s[i] <<= 1
                if i < self.n:
                    self.lazy[i] += 1
                return
            if hi <= a or b <= lo:
                return
            m = (a+b)//2
            rec(2*i,a,m); rec(2*i+1,m,b)
            self.s[i] = (self.s[2*i]+self.s[2*i+1]) << self.lazy[i]
        if lo < hi:
            rec(1,0,self.n)

def generate(horizon):
    """Finite-horizon lifetimes, preserving immutable birth IDs."""
    rows = [Row(0,horizon+1) for _ in LIVES]
    active = [(l,i) for i,l in enumerate(LIVES) if l <= horizon]
    n = len(LIVES)
    counts = [n]
    peak = len(active)
    for t in range(horizon):
        d = 0; new = []
        remaining = horizon-t-1
        for l,i in active:
            if l == 1:
                assert rows[i].stop == horizon+1
                rows[i].stop = t+1
                d += 1
            else:
                y = (l-1) << d
                if y <= remaining:
                    new.append((y,i))
        l = 1 << (d+1)
        if l <= remaining:
            new.append((l,len(rows)))
        rows.append(Row(t+1,horizon+1))
        n += 1-d
        counts.append(n)
        active = new
        peak = max(peak,len(active))
    return rows, counts, peak

def check(rows, horizon):
    """Check every death and survivor by independent interval expenditure.

    Before visiting row i, the tree at t is 2^(number of older active rows).
    Its start/stop interval supplies the exact positional spend. The
    newborn P length is 16*2^(pre-birth count), and its cumulative credit
    increment equals this length minus one. A second event sweep obtains
    the pre-birth counts without consulting the cap generator.
    """
    assert len(rows) == len(LIVES)+horizon
    delta = [0]*(horizon+2)
    for i,r in enumerate(rows):
        expected_start = 0 if i < len(LIVES) else i-len(LIVES)+1
        assert r.start == expected_start and r.start < r.stop <= horizon+1
        delta[r.start] += 1; delta[r.stop] -= 1
    count = []
    n = 0
    for d in delta:
        n += d; count.append(n)
    assert count[0] == len(LIVES) and count[-1] == 0
    tree = IntervalWeights(horizon)
    survivors = []
    last_credit = 0
    for i,r in enumerate(rows):
        if i < len(LIVES):
            initial = LIVES[i] << (i+3)
            credit = CREDITS[i]
        else:
            initial = 16 << count[r.start-1]
            credit = last_credit + initial-1
        stop = min(r.stop,horizon)
        spent = 8*tree.query(r.start,stop)
        if r.stop <= horizon:
            assert spent == initial, (i,r,spent,initial)
        else:
            assert spent < initial, (i,r,spent,initial)
            survivors.append((initial-spent,credit))
        last_credit = credit
        tree.double(r.start,stop)
    assert len(survivors) == count[horizon]
    pairs = []
    prev = 0
    for j,(p,c) in enumerate(survivors):
        q = c-prev-(4<<j)
        assert q > 0 and p > 0 and p % (8<<j) == 0
        pairs.append((p,q))
        prev = c
    return pairs,count[:-1]

def direct(horizon):
    """Small independent literal normalized P/Q tag recurrence."""
    tags = list(zip(LIVES,CREDITS))
    for _ in range(horizon):
        d=0; ys=[]
        for l,c in tags:
            if l==1: d+=1
            else: ys.append(((l-1)<<d,c))
        ys.append((1<<(d+1),tags[-1][1]+(16<<len(tags))-1))
        tags=ys
    p=[];prev=0
    for j,(l,c) in enumerate(tags):
        p.append((l<<(j+3),c-prev-(4<<j)));prev=c
    return p

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--horizon',type=int,default=32750)
    ap.add_argument('--dump',help='write exact head P/Q pairs far-to-near')
    ap.add_argument('--events',help='write stop times, indexed by birth order')
    a=ap.parse_args(); h=a.horizon; assert h>=0
    for k in (0,1,2,3,10,100,500,1000):
        rs,cs,_=generate(k); pairs,ns=check(rs,k)
        assert cs==ns and pairs==direct(k)
    rs,cs,peak=generate(h); pairs,ns=check(rs,h)
    assert cs==ns
    digest=hashlib.sha256()
    for p,q in pairs:
        digest.update(f'{p} {q}\n'.encode())
    mass=sum(p//8 for p,_ in pairs)
    qsum=131073+2883586+sum(q for _,q in pairs)
    if h==32750:
        assert len(pairs)==8215
        assert qsum==3506202+16*mass-(1<<(len(pairs)+2))
    print(f'horizon={h} births={len(rs)} deaths={len(rs)-len(pairs)} survivors={len(pairs)} activePeak={peak}')
    print(f'headPQSha256={digest.hexdigest()}')
    print(f'first8={pairs[:8]}')
    print(f'weightedMassBits={mass.bit_length()} qSumBits={qsum.bit_length()}')
    if a.dump:
        with open(a.dump,'w') as f:
            for p,q in pairs: f.write(f'{p} {q}\n')
    if a.events:
        with open(a.events,'w') as f:
            for r in rs: f.write(f'{r.stop}\n')

if __name__=='__main__': main()
