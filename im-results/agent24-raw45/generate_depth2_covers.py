#!/usr/bin/env python3
"""Deterministically emit original-source Raw45 depth-two candidate Covers.

Discovery is untrusted; generated Lean uses existing zipCheck, ngram check,
certifiedZip, and exact-table Hybrid grafting. No heuristic is a proof.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

ROOT = '1RB---_1RC---_0RD---_1LD1RB_------_------'
PARENTS = {
    'a': '1RB---_1RC0LC_0RD1LA_1LD1RB_------_------',
    'b': '1RB---_1RC0LD_0RD0LA_1LD1RB_------_------',
    'c': '1RB---_1RC0LE_0RD---_1LD1RB_---0RB_------',
    'd': '1RB1LC_1RC1LA_0RD---_1LD1RB_------_------',
    't': '1RB---_1RC1LB_0RD0LA_1LD1RB_------_------',
    'u': '1RB---_1RC1LB_0RD1LA_1LD1RB_------_------',
    'v': '1RB---_1RC1LB_0RD0RA_1LD1RB_------_------',
    'w': '1RB---_1RC1LB_0RD1RA_1LD1RB_------_------',
    'x': '1RB---_1RC1LB_0RD0RC_1LD1RB_------_------',
    'y': '1RB---_1RC1LB_0RD1RC_1LD1RB_------_------',
    'z': '1RB---_1RC1LB_0RD0LD_1LD1RB_------_------',
    'aa': '1RB---_1RC1LB_0RD0LE_1LD1RB_------_------',
    'ab': '1RB---_1RC1LB_0RD1LE_1LD1RB_------_------',
    'ac': '1RB---_1RC1LB_0RD0RE_1LD1RB_------_------',
    'ad': '1RB---_1RC1LB_0RD1RE_1LD1RB_------_------',
}
BOUND = 1000
MOVES = [(w, r, q) for w in (0, 1) for r in (0, 1) for q in range(6)]
TAGS = [f'{w}{"R" if r else "L"}{chr(65+q)}' for w,r,q in MOVES]

def parse(s):
    s = s.replace('_', '')
    assert len(s) == 36
    return tuple(-1 if s[i:i+3] == '---' else TAGS.index(s[i:i+3]) for i in range(0, 36, 3))

def fmt(p):
    a = ['---' if x < 0 else TAGS[x] for x in p]
    return '_'.join(''.join(a[i:i+2]) for i in range(0, 12, 2))

def refine(p,s,m):
    return p[:s]+(m,)+p[s+1:]

def scan(p, cap):
    # Absolute-coordinate bitset: offset keeps every visited index nonnegative.
    off = cap+2
    h, q, t = off, 0, 0
    heads = []
    hist = [[] for _ in range(6)]
    for n in range(cap+1):
        low = high = h
        for e,eh,et in reversed(hist[q][-32:]):
            # Include the endpoint as a conservative extra restriction.
            for x in heads[e:n]:
                low, high = min(low,x), max(high,x)
            delta = h-eh
            if delta >= 0 and et >> low == t >> (low+delta):
                return ('cycle',e,n-e,True,low-off)
            if delta <= 0 and (et & ((1 << (high+1))-1)) == (t & ((1 << (high+delta+1))-1)) << (-delta):
                return ('cycle',e,n-e,False,high-off)
        s = 2*q+((t>>h)&1)
        m = p[s]
        if m < 0:
            return ('query',n,s)
        hist[q].append((n,h,t))
        heads.append(h)
        w,r,q = MOVES[m]
        t = t | (1<<h) if w else t & ~(1<<h)
        h += 1 if r else -1
    return ('open',)

def ngram(p,k):
    # Sparse port of agent1-ngram/ngram.cpp, with the same edge/state encoding.
    M = 1<<k
    mask = M-1
    seen, todo = set(), []
    edges = [{0:1},{0:1}]
    waiting = [defaultdict(list),defaultdict(list)]
    fail = False
    def add(s,l,r):
        nonlocal fail
        a = (s,l,r)
        if a not in seen:
            seen.add(a)
            todo.append(a)
            if p[s] < 0:
                fail = True
    def pop(a,e):
        s,l,r = a
        w,d,q = MOVES[p[s]]
        if d:
            add(2*q+(r&1),((l<<1)|w)&mask,(r>>1)|(e<<(k-1)))
        else:
            add(2*q+(l&1),(l>>1)|(e<<(k-1)),((r<<1)|w)&mask)
    def edge(d,x,e):
        old = edges[d].get(x,0)
        if old&(1<<e):
            return
        edges[d][x] = old|(1<<e)
        for a in waiting[d][x]:
            pop(a,e)
    add(0,0,0)
    for a in todo:
        if fail or len(todo) > 200000:
            return None
        s,l,r = a
        w,d,q = MOVES[p[s]]
        push,popx = (l,r) if d else (r,l)
        edge(0 if d else 1,((push<<1)|w)&mask,push>>(k-1))
        d = 1 if d else 0
        waiting[d][popx].append(a)
        es = edges[d].get(popx,0)
        for e in (0,1):
            if es&(1<<e):
                pop(a,e)
    if fail:
        return None
    bits = [sum(es<<(2*x) for x,es in ed.items()) for ed in edges]
    rows = [[] for _ in range(12)]
    for s,l,r in seen:
        rows[s].append(l*M+r)
    return (k-1,*bits,[sorted(row) for row in rows])

def audit(p, stats):
    r = scan(p,100)
    if r[0] == 'open':
        for k in range(1,7):
            c = ngram(p,k)
            if c is not None:
                stats['ngram'] += 1
                return ('ngram',p,c)
        r = scan(p,1000)
    if r[0] == 'cycle':
        stats['cycle'] += 1
        return r
    if r[0] != 'query':
        raise RuntimeError(f'undecided residual: {fmt(p)}')
    _,n,s = r
    stats['max_query'] = max(stats['max_query'],n)
    if n+6 > BOUND:
        raise RuntimeError(f'query exceeds conservative weighted bound: {n}')
    if p.count(-1) == 1:
        stats['last'] += 1
        return ('last',n,s)
    stats['split'] += 1
    return ('split',n,s,[audit(refine(p,s,m),stats) for m in range(24)])

def bl(b):
    return 'true' if b else 'false'

def slot(s):
    return f'({s//2},{bl(s%2)})'

def move(m):
    w,d,q = MOVES[m]
    return f'⟨{bl(w)},{bl(d)},{q}⟩'

def table(name,p):
    lines = [f'def {name} : PartialMachine := fun s => match s with']
    for s,m in enumerate(p):
        if m >= 0:
            lines.append(f'  | {slot(s)} => some (some {move(m)})')
    return '\n'.join(lines+['  | _ => none',''])

def trie(a):
    if not a:
        return '.empty'
    if a == [0]:
        return '.leaf'
    return '(.branch '+trie([x//2 for x in a if not x%2])+' '+trie([x//2 for x in a if x%2])+')'

def emit_tree(t,bank):
    kind = t[0]
    if kind == 'cycle':
        _,e,k,r,b = t
        return f'.cycle {e} {k} {bl(r)} ({b})'
    if kind == 'last':
        return f'.last {t[1]} {slot(t[2])}'
    if kind == 'ngram':
        _,p,c = t
        i = len(bank)
        bank.append((p,c))
        return f'.proven ngP{i} ngNever{i}'
    _,n,s,children = t
    return f'.split {n} {slot(s)} (byMove [\n'+',\n'.join(emit_tree(x,bank) for x in children)+'\n])'

COMMON = '''set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent13BlankDelay
'''

def root_lemmas():
    return '''theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
'''

def emit_child(out,prefix,i,p,t):
    mod = f'{prefix}Child{i:02d}'
    ns = f'BB6.Agent24{mod}'
    bank = []
    tree = emit_tree(t,bank)
    blocks = ['import ZipThreeHoleAudit\nimport NGramCertificate\n'+COMMON,f'namespace {ns}\n',table('parent',p),root_lemmas()]
    for j,(ngp,c) in enumerate(bank):
        n,l,r,rows = c
        blocks.extend([table(f'ngP{j}',ngp),
          f'def ngC{j} : BB6.Agent1NGram.Cert := ⟨{n},{hex(l)},{hex(r)},#[{",".join(trie(row) for row in rows)}]⟩\n',
          f'theorem ngOK{j} : BB6.Agent1NGram.check ngP{j} ngC{j} = true := by decide\n',
          f'theorem ngNever{j} (m : Machine) (hm : compatible ngP{j} m) : NeverHalts m := BB6.Agent1NGram.never ngP{j} ngC{j} ngOK{j} m hm\n'])
    blocks.append(f'''def tree : Audit := {tree}
theorem checked : zipCheck {BOUND} parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound {BOUND}) parent :=
  Cover.leaf _ (certifiedZip {BOUND} parent tree parent_root parent_nohalt checked).sound
#print axioms checked
#print axioms cover
end {ns}
''')
    (out/(mod+'.lean')).write_text('\n'.join(blocks),encoding='utf-8')
    return mod,ns

def emit_parent(out,key):
    p = parse(PARENTS[key])
    root = parse(ROOT)
    _,n1,s1 = scan(root,100)
    m1 = p[s1]
    stage = refine(root,s1,m1)
    _,n2,s2 = scan(stage,100)
    m2 = p[s2]
    assert m1>=0 and m2>=0 and refine(stage,s2,m2)==p and p.count(-1)==5
    stats = Counter()
    t = audit(p,stats)
    if t[0] == 'ngram':
        prefix = 'Raw45D2Auto'+key.upper()
        ns = f'BB6.Agent24{prefix}'
        bank = []
        tree = emit_tree(t,bank)
        text = 'import Raw45ZipHybrid\\nimport NGramCertificate\\n'+COMMON
        text += f'namespace {ns}\\nopen BB6.Agent24Raw45ZipHybrid\\n'
        text += table('root',root)+table('parent',p)+root_lemmas()
        for j,(ngp,c) in enumerate(bank):
            n,l,r,rows = c
            text += table(f'ngP{j}',ngp)
            text += f'def ngC{j} : BB6.Agent1NGram.Cert := ⟨{n},{hex(l)},{hex(r)},#[{",".join(trie(row) for row in rows)}]⟩\\n'
            text += f'theorem ngOK{j} : BB6.Agent1NGram.check ngP{j} ngC{j} = true := by decide\\n'
            text += f'theorem ngNever{j} (m : Machine) (hm : compatible ngP{j} m) : NeverHalts m := BB6.Agent1NGram.never ngP{j} ngC{j} ngOK{j} m hm\\n'
        text += f'def firstRefinement : PartialMachine := refine root {slot(s1)} (some {move(m1)})\\n'
        text += f'theorem first_query : zipQueryOK {BOUND} root {n1} {slot(s1)} = true := by decide +kernel\\n'
        text += f'theorem second_query : zipQueryOK {BOUND} firstRefinement {n2} {slot(s2)} = true := by decide +kernel\\n'
        text += f'theorem parent_is_refinement : parent = refine firstRefinement {slot(s2)} (some {move(m2)}) := by\\n  funext s\\n  rcases s with ⟨q,b⟩\\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide\\n'
        text += f'def tree : Hybrid {BOUND} := .closed ({tree})\\n'
        text += f'''theorem checked : BB6.Agent24Raw45ZipHybrid.check {BOUND} parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound {BOUND}) parent :=
  BB6.Agent24Raw45ZipHybrid.sound {BOUND} parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound {BOUND} m := cover.sound
#print axioms first_query
#print axioms second_query
#print axioms parent_is_refinement
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
end {ns}
'''
        (out/(prefix+'.lean')).write_text(text,encoding='utf-8')
        print(f'{key}: {fmt(p)} {dict(stats)}; first queries {n1}/{slot(s1)}, {n2}/{slot(s2)}; root {prefix}.lean (root n-gram)')
        return
    assert t[0]=='split'
    _,n,s,kids = t
    prefix = 'Raw45D2Auto'+key.upper()
    modules = [emit_child(out,prefix,i,refine(p,s,i),child) for i,child in enumerate(kids)]
    ns = f'BB6.Agent24{prefix}'
    text = 'import Raw45ZipHybrid\n'+''.join(f'import {m}\n' for m,_ in modules)+COMMON
    text += f'namespace {ns}\nopen BB6.Agent24Raw45ZipHybrid\n'
    text += table('root',root)+table('parent',p)+root_lemmas()
    text += f'''def firstRefinement : PartialMachine := refine root {slot(s1)} (some {move(m1)})
theorem first_query : zipQueryOK {BOUND} root {n1} {slot(s1)} = true := by decide +kernel
theorem second_query : zipQueryOK {BOUND} firstRefinement {n2} {slot(s2)} = true := by decide +kernel
theorem parent_is_refinement : parent = refine firstRefinement {slot(s2)} (some {move(m2)}) := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
'''
    text += f'def tree : Hybrid {BOUND} := .split {n} {slot(s)} (byHybridMove [\n'
    text += ',\n'.join(f'  .covered {childns}.parent {childns}.cover' for _,childns in modules)
    text += f'''\n])
theorem checked : BB6.Agent24Raw45ZipHybrid.check {BOUND} parent tree = true := by decide +kernel
theorem cover : Cover (WeightedBound {BOUND}) parent :=
  BB6.Agent24Raw45ZipHybrid.sound {BOUND} parent tree parent_root parent_nohalt checked
theorem all_completions_weighted : ∀ m, compatible parent m → WeightedBound {BOUND} m := cover.sound
#print axioms first_query
#print axioms second_query
#print axioms parent_is_refinement
#print axioms checked
#print axioms cover
#print axioms all_completions_weighted
end {ns}
'''
    (out/(prefix+'.lean')).write_text(text,encoding='utf-8')
    print(f'{key}: {fmt(p)} {dict(stats)}; first queries {n1}/{slot(s1)}, {n2}/{slot(s2)}, {n}/{slot(s)}; root {prefix}.lean')

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('key',choices=[*PARENTS,'all'])
    ap.add_argument('out',type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    for key in PARENTS if args.key=='all' else [args.key]:
        emit_parent(args.out,key)
