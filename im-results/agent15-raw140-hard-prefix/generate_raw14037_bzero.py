# Deterministic generator for the Raw37 low B-tail 62 -> AR bridge.
from functools import lru_cache
from dataclasses import dataclass
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'agent10-nov26-cryptids'))
from generate_raw140_37_blow import C, ONE, ZERO, Blocked, push, pop, fmt, cfg, symbols, SIMP, exit

# The Raw37 variant table.  F1 is the only remaining hole.
M37 = (7,21,11,12,15,1,6,18,4,17,17,24)

def derive(limit=3000):
    L = [(5, C(1,0))]
    R = symbols([6,2])
    q, d = 1, 1
    body, total = [], ZERO
    targetL = [(3, C(0,4)), (5, C(1,2))]
    targetR = symbols([6,2])
    def record(pre, cost, lemma):
        nonlocal total
        total += cost
        body.append((pre, cost, lemma, cfg(q,d,L,R)))
    for _ in range(limit):
        if (q,d) == (0,1) and L == targetL and R == targetR:
            return 'AR', L, R, body, total
        pre = cfg(q,d,L,R)
        side = R if d else L
        if side and side[0] == 'X':
            return 'FRAME', L, R, body, total
        a,c = side[0] if side else (0,ONE)
        e = exit(M37,q,d,a)
        if e is None:
            return 'UNDEFINED', L, R, body, total
        r,z,b,k = e
        dr = 'R' if d else 'L'
        sweep = (r,z) == (q,d) and c != ONE and bool(side)
        n = c if sweep else ONE
        try:
            pop(side,n)
        except Blocked as ex:
            return str(ex), L, R, body, total
        l0,r0 = fmt(L),fmt(R)
        if sweep:
            lemma = f'sweep{dr} M37 {q} (S {a}) (S {b}) {k} {n.lean()} {l0} {r0} (by rfl)'
        else:
            lemma = f'step{dr} M37 {q} {r} {str(bool(z)).lower()} (S {a}) (S {b}) {k} {l0} {r0} (by rfl)'
        q,d = r,z
        push(L if z else R,b,n)
        record(pre,n*k,lemma)
    return 'LIMIT', L, R, body, total

def emit():
    typ,L,R,body,total = derive()
    assert typ == 'AR' and total == C(18,256) and len(body) == 73, (typ,total,len(body))
    start = cfg(1,1,[(5,C(1,0))],symbols([6,2]))
    end = cfg(0,1,L,R)
    print('import Raw140VariantTransfer')
    print('namespace Raw14037BZero')
    print('open BB6BlockFAR Raw140Orbit Raw140Extra Raw140VariantTransfer')
    print('set_option maxRecDepth 100000')
    print('set_option maxHeartbeats 0')
    print('attribute [local irreducible] boundary run')
    print('')
    print('theorem b62_to_ar (p : Nat) :')
    print(f'    run M37 (18*p+256) ({start}) = some ({end}) := by')
    for i,(pre,cost,lemma,post) in enumerate(body):
        print(f'  have h{i} : run M37 ({cost.lean()}) ({pre}) = some ({post}) := by')
        print(f'    simpa only [{SIMP}] using {lemma}')
    expr = 'h0'
    for i in range(1,len(body)):
        expr = f'(join {expr} h{i})'
    print(f'  have h := {expr}')
    cost = '+'.join(c.lean() for _,c,_,_ in body)
    print(f'  rw [show ({cost}) = 18*p+256 by omega] at h')
    print(f'  simpa only [{SIMP}] using h')
    print('')
    print('#print axioms b62_to_ar')
    print('end Raw14037BZero')

if __name__ == '__main__':
    emit()
