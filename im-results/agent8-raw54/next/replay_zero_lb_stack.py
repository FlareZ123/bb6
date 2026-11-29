#!/usr/bin/env python3
"""Frozen 146-row block-stack discovery replay. The generated Lean checker is authoritative."""
import base64,hashlib,json,lzma,struct,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ANCHORS="/Td6WFoAAATm1rRGAgAhARYAAAB0L+Wj4AP9AntdAAGAM/b5SMsTLjylit5zC0uXkvvcvAknjdlCmhodbTK5U3JuxoCptVRgP/1Gzz6OPL/tstyn4J7cbubt8FHvt0rI7h1cvEHtICILgqCJya5mIwN3GkwD8zhV7p9r5i78/WYDQ1N9upalbuF5c6U84q7c+QJjjScaTN+QqDcN7tBx1CQx+7K3Fq2l+e4bLYeMvssSmo6OBrAp1rtDm6dPLR0sCcjETBxwkcAklSfyRsPapeGuGdrtT0TUrGvT14ArdJSjSL/WnUaE+QM/3FTRzAR552crTocR5hGRn1WCTmgPT0ugvOM5oMjJJBAeo5/HN8QmGy1Sxfb29TACB4lTwX5RxjRms07Kr9C2+wX36KFojwATc76WLlqBbsBpM4zqq4BtTPrLZQEPaiSAEXQq/h/e33rCIYpGZ25IpgQtwDCCIgEaodUXx/Po/deMYkyrRMsu5f9YD8tJrpyYaIM1aFosdYqVuS3EWNbfYMouYdBwcFsfCWF3B/bYmiF6ZRG1FTU3xvma9XWL4UTSPhbyODIV0TTOcbyV0R5tuw+wCz3uqGMswH4hEukirONOdZ/lY1bl9JyuAwJaZM/iq9gspcmrm0j7E5lo9JFYlwKbXzMkVxBbIqJ6Amdn+XxJYSf60ojvu7SWHe11YY7k+QGienXP929N1NMM76F4gxIScWQRrk2ULtptLR68eSMmvjU0Jrd3T0qvjBJ1WTmLj6qcw6u9DpCoTe1YRhgJTqeWq6vhB2GMIgYAdBqs7yQ5XOItYCxkgHHMNUdvGmUAnHI8ZKz4WoxJZw1meOgvG6TvnPwc0bBUzlZf8YR53DJ11e2w3HOvHaWSwI+HAMyCAACc9Yhw0z+HewABlwX+BwAARwogaLHEZ/sCAAAAAARZWg=="

def partition(keys):
    ids={};return [ids.setdefault(k,len(ids)) for k in keys]

def quotient(c,side):
    g=c[side];n=len(g['incoming']);i=1 if side=='left' else 2;j=3-i
    signatures=[[] for _ in range(n)]
    for s in c['states']:signatures[s[i]].append((s[0],s[j]))
    signatures=[tuple(sorted(v)) for v in signatures]
    delta=[[-1,-1] for _ in range(n)]
    for dst,pred in enumerate(g['incoming']):
        for b,src in pred:
            assert delta[src][b] in (-1,dst);delta[src][b]=dst
    groups=partition(signatures)
    while True:
        nxt=partition((groups[k],*(groups[v] if v>=0 else -1 for v in delta[k])) for k in range(n))
        if nxt==groups:break
        groups=nxt
    m=max(groups)+1
    if m==n:return False
    ds=[[-1,-1] for _ in range(m)];incoming=[set() for _ in range(m)]
    for src,row in enumerate(delta):
        for b,dst in enumerate(row):
            if dst<0:continue
            s,t=groups[src],groups[dst]
            assert ds[s][b] in (-1,t);ds[s][b]=t;incoming[t].add((b,s))
    c[side]={'delta':[max(0,d) for row in ds for d in row],'incoming':[sorted(x) for x in incoming]}
    c['states']=sorted({tuple(groups[v] if k==i else v for k,v in enumerate(s)) for s in c['states']})
    return True

def minimize(c):
    while True:
        changed=quotient(c,'left');changed=quotient(c,'right') or changed
        if not changed:return c

def check(c,table):
    code=table.replace('_','');moves=[code[i:i+3] for i in range(0,36,3)]
    l,r=c['left'],c['right'];S={tuple(s) for s in c['states']}
    assert (0,0,0) in S and (0,0) in map(tuple,l['incoming'][0]) and (0,0) in map(tuple,r['incoming'][0])
    for qa,i,j in S:
        mv=moves[qa];assert mv!='---';w=int(mv[0]);q=ord(mv[2])-65
        if mv[1]=='R':
            a=l['delta'][2*i+w];assert (w,i) in map(tuple,l['incoming'][a]);assert all((2*q+b,a,x) in S for b,x in r['incoming'][j])
        else:
            a=r['delta'][2*j+w];assert (w,j) in map(tuple,r['incoming'][a]);assert all((2*q+b,x,a) in S for b,x in l['incoming'][i])

def codes(table):
 t=table.replace('_','');return [24 if x=='---' else int(x[0])*12+(x[1]=='R')*6+ord(x[2])-65 for x in (t[i:i+3] for i in range(0,36,3))]
def trie(v):
 if not v:return '.empty'
 if v=={0}:return '.leaf'
 return '(.branch '+trie({x//2 for x in v if not x%2})+' '+trie({x//2 for x in v if x%2})+')'
def graph(g):
 return '⟨#'+str(g['delta'])+',#['+','.join('['+','.join(f'({str(bool(b)).lower()},{j})' for b,j in pred)+']' for pred in g['incoming'])+']⟩'
def emit(table,c,out,name):
 s=['import Raw54StackInvariant','import Raw54SymbolicBank','import Raw54OneRDGraft','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option autoImplicit false',f'namespace BB6.Agent8Raw54.{name}','open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.StackInvariant BB6.Agent8Raw54.OneRDGraft',f'def codes : List Nat := {codes(table)}','abbrev p := BB6Coverage.SymbolicSweep.Bank.decode codes',f'def leftGraph : Graph := {graph(c["left"])}',f'def rightGraph : Graph := {graph(c["right"])}']
 rows=[[set() for _ in c['left']['incoming']] for _ in range(12)]
 for qa,l,r in c['states']:rows[qa][l].add(r)
 for i,row in enumerate(rows):s.append(f'def row{i} : Array Trie := #['+','.join(trie(v) for v in row)+']')
 s.append('def cert : Cert := ⟨leftGraph,rightGraph,#['+','.join(f'row{i}' for i in range(12))+']⟩')
 for i in range(12):s.append(f'theorem row_checked{i} : rowCheck p cert {i//2} {str(bool(i%2)).lower()} = true := by decide +kernel')
 s.extend(['theorem checked : check p cert = true := by','  apply check_of_rows','  · decide +kernel','  · decide +kernel','  · decide +kernel','  · intro q a','    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega','    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a'])
 s.extend(f'    · exact row_checked{i}' for i in range(12))
 s.extend(['theorem cover (B : Nat) : Cover (WeightedBound B) p := BB6.Agent8Raw54.StackInvariant.cover p cert checked B','def keys : List (List (Option Transition)) := [key p]','theorem covered (B : Nat) : CoveredKeys B keys := consCovered (cover B) (emptyCovered B)','#print axioms covered',f'end BB6.Agent8Raw54.{name}']);(out/(name+'.lean')).write_text('\n'.join(s)+'\n')

def replay(roster,out):
    raw=roster.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d'
    tables=raw.decode().splitlines()
    data=lzma.decompress(base64.b64decode(ANCHORS))
    assert hashlib.sha256(data).hexdigest()=='a6ef5eab7a810130947e1b791b0cbf86789a283e33fd1e0661a54c4213676b93'
    rows=list(struct.iter_unpack('<HBBBBB',data))
    assert len(rows)==146 and len({r[0] for r in rows})==146
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'search';cert=Path(d)/'cert.json'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'zero_lb_stack.cpp'),'-o',str(exe)],check=True)
        for index,i,*params in rows:
            table=tables[index]
            subprocess.run([str(exe),table,*map(str,params),str(cert)],check=True)
            c=json.loads(cert.read_text());minimize(c);check(c,table)
            if i in (137,147):
                from emit_zero_lb_packed import emit as packed
                packed(table,c,out,f'Raw54ZeroLBPacked{i:04d}')
            else:
                emit(table,c,out,f'Raw54ZeroLBStack{i:04d}')
                if i==125:
                    print('ID 125: apply split_large_stack.py before Lean compilation',flush=True)
            print(index,i,len(c['states']),flush=True)
if __name__=='__main__':replay(Path(sys.argv[1]),Path(sys.argv[2]))
