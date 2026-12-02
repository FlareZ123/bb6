"""Replay compact forced-factor countercertificates against the actual H011 table.

No external packages or search required. Assumes the source-faithful D0 round
semantics and the authentic D0 seed at time 23 established in this dossier.
Every normal edge and terminal hazard is additionally checked by primitive().
"""
from itertools import groupby
from pathlib import Path
import json
from phase_transducer import decode, encode, normal, phase, primitive

def expand(s):
    l, r = s.split('/')
    def bits(t):
        return ''.join(('1' if i % 2 == 0 else '0') * int(n, 36)
                       for i, n in enumerate(t))
    return bits(l) + '#' + bits(r)

def raw_factors(w, k):
    w = '0' * (k-1) + normal(w) + '0' * (k-1)
    return {w[i:i+k] for i in range(len(w)-k+1)} | {'0'*k}

def run_factors(w, k):
    # Side-tag each maximal run, with length classes:
    # ones: exact 1..12 then period 6; zeros: exact 1..6 then period 2.
    def cls(b, n):
        cap, period = (12,6) if b == '1' else (6,2)
        return n if n <= cap else cap + 1 + (n-cap-1) % period
    l,r = normal(w).split('#')
    tokens = []
    for side, s in enumerate((l,r)):
        if side: tokens.append('#')
        tokens.extend((side,b,cls(b,len(list(g)))) for b,g in groupby(s))
    a = ['^']*(k-1) + tokens + ['$']*(k-1)
    return {tuple(a[i:i+k]) for i in range(len(a)-k+1)}

def round_word(w):
    x = decode(w)
    assert x[1] & 1
    y,n = phase(*x, True)
    assert y is not None
    z,m = phase(*y, False)
    assert z is not None and z[1] & 1
    assert primitive(*x,n+m) == (z,n+m)
    return encode(*z)

def verify(mode,k,seeds,pairs,bad):
    f = raw_factors if mode == 'raw' else run_factors
    F = set(); w = encode(0,127)
    for i in range(seeds):
        F.update(f(w,k))
        if i+1 < seeds: w = round_word(w)
    for a,b in pairs:
        assert f(a,k) <= F, ('unforced input',a)
        assert round_word(a) == b, ('invalid round',a,b)
        F.update(f(b,k))
    assert f(bad,k) <= F
    x = decode(bad)
    assert x[1] & 1
    y,n = phase(*x,True)
    assert y is None and primitive(*x,n) == (None,n)
    return dict(mode=mode,width=k,seed_states=seeds,pairs=len(pairs),
                factors=len(F),forced_bad=bad,halt_query_from_bad=n)

def main():
    pairs=[]
    for line in Path(__file__).with_name('factor_obstruction.txt').read_text().splitlines():
        if line.startswith('# mode '):
            words=line.split()
            mode=words[2].strip(','); k=int(words[4].strip(',')); seeds=int(words[5])
            pairs=[]
        elif line.startswith('BAD '):
            print(json.dumps(verify(mode,k,seeds,pairs,expand(line.split()[1]))))
        elif line and not line.startswith('#'):
            a,b=line.split()
            pairs.append((expand(a),expand(b)))

if __name__ == '__main__': main()
