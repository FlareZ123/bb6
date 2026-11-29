"""Generate exact C1/B1 sibling certificates. Search is untrusted; Lean rechecks every leaf."""
import argparse, subprocess
from pathlib import Path
from collections import Counter
MOVES=[w+d+q for q in 'ABCDEF' for w in '01' for d in 'LR']
SLOTS=[q+w for q in 'ABCDEF' for w in '01']
CLOSED={'0RB','0RE','0RF','1LE','0LA','0LD','0RD','1LB','1LD'}
HARD='1RB0RC0LA1LD1LD1RE1LE---1RF0LB1RA0RF'
def parse(t):
    t=t.replace('_','')
    return [t[i:i+3] for i in range(0,36,3)]
def scan(tab,limit=1000,period=512):
    O=limit+10;q=0;h=O;bits=0;history=[]
    for t in range(limit+1):
        lo=hi=h
        for e in range(t-1,max(-1,t-period-1),-1):
            qe,he,be=history[e];lo=min(lo,he);hi=max(hi,he)
            if qe!=q:continue
            delta=h-he
            if delta>=0 and (be>>lo)==(bits>>(lo+delta)):
                return dict(kind='side',entry=e,period=t-e,right=True,boundary=lo-O)
            if delta<=0 and (be&((1<<(hi+1))-1)) == ((bits&((1<<(hi+delta+1))-1))<<(-delta)):
                return dict(kind='side',entry=e,period=t-e,right=False,boundary=hi-O)
        history.append((q,h,bits))
        s=2*q+((bits>>h)&1);m=tab[s]
        if m=='---':return dict(kind='hole',step=t,slot=SLOTS[s])
        if m[0]=='1':bits|=1<<h
        else:bits&=~(1<<h)
        q=ord(m[2])-65;h+=1 if m[1]=='R' else -1
    return dict(kind='unknown')

def trie(xs):
    if not xs:return '.empty'
    if xs==[0]:return '.leaf'
    return '(.branch '+trie([x//2 for x in xs if x%2==0])+' '+trie([x//2 for x in xs if x%2==1])+')'
def boolstr(b):return str(b).lower()
def action(m):return f'⟨{boolstr(m[0]=="1")},{boolstr(m[1]=="R")},{ord(m[2])-65}⟩'
def slot(s):return f'({ord(s[0])-65},{boolstr(s[1]=="1")})'
def ngram_cert(line):
    k,n,L,R,S=line.split();k=int(k);M=1<<k;rows=[[] for _ in range(12)]
    for j in map(int,S.rstrip(',').split(',')):rows[j//(M*M)].append(j%(M*M))
    assert sum(map(len,rows))==int(n)
    edge=lambda s:hex(sum(int(x)<<(2*j) for j,x in enumerate(s)))
    return '⟨'+str(k-1)+','+edge(L)+','+edge(R)+',#['+','.join(trie(r) for r in rows)+']⟩'
def emit_leaf(c,ngram):
    if c['kind']=='side':return f".side {c['entry']} {c['period']} {boolstr(c['right'])} ({c['boundary']})"
    if c['kind']=='hole':return f".last {c['step']} {slot(c['slot'])}"
    if c['table']==HARD:return '.deep'
    return '.ngram '+ngram_cert(ngram[c['id']])
def generate(exe,out):
    base=parse('1RB0RC_0LA---_1LD---_1LE---_1RF0LB_1RA0RF');parents=[];unknown=[]
    for m in MOVES:
        if m in CLOSED:continue
        p=base.copy();p[5]=m;r=scan(p)
        assert r['kind']=='hole',(m,r)
        s=SLOTS.index(r['slot']);children=[]
        for mv in MOVES:
            ch=p.copy();ch[s]=mv;res=scan(ch)
            child=dict(move=mv,table=''.join(ch),id=len(parents)*24+len(children),**res)
            children.append(child)
            if res['kind']=='unknown' and child['table']!=HARD:unknown.append(child)
        parents.append(dict(move=m,table=''.join(p),**r,children=children))
    proc=subprocess.run([str(exe),'9'],input=''.join(f"{x['id']} {x['table']}\n" for x in unknown),text=True,capture_output=True,check=True)
    ng=dict((int(i),cert) for i,cert in (line.split(maxsplit=1) for line in proc.stdout.splitlines()))
    assert len(ng)==len(unknown),(len(ng),len(unknown),proc.stderr)
    assert len(parents)==15 and len(ng)==24
    assert sum(c['table']==HARD for p in parents for c in p['children'])==1
    head=['import F344DeepCert','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace BB6.Agent50F344C1DeepBank','open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50F344DeepCert']
    tail=['end BB6.Agent50F344C1DeepBank']
    def write(name,lines):
        (out/name).write_text('\n'.join(lines)+'\n')
    out.mkdir(parents=True,exist_ok=True)
    tables=[]
    for name,slot_id,tab in [('c1Table',5,base),('b1Table',3,parse('1RB0RC_0LA---_1LD0RB_1LE---_1RF0LB_1RA0RF'))]:
        tables += [f'def {name} (mv : Move) : PartialMachine := fun s =>', '  match s.1.val,s.2 with']
        for j,a in enumerate(tab):
            if j==slot_id:tables.append(f'  | {j//2},{boolstr(j%2==1)} => some (some mv)')
            elif a!='---':tables.append(f'  | {j//2},{boolstr(j%2==1)} => some (some {action(a)})')
        tables.append('  | _,_ => none')
    write('F344C1Tables.lean',head+tables+tail)
    casehead=['import F344C1Tables']+head[1:]
    imports=[]
    for i,p in enumerate(parents):
        name=f'F344C1Case{i:02}'
        imports.append('import '+name)
        lines=[f'def spec{i} : Split where',f'  n := {p["step"]}',f'  s := {slot(p["slot"])}','  witness := fun mv => match mv.write,mv.right,mv.next.val with']
        for ch in p['children']:
            m=ch['move'];lines.append(f'  | {boolstr(m[0]=="1")},{boolstr(m[1]=="R")},{ord(m[2])-65} => {emit_leaf(ch,ng)}')
        lines += ['  | _,_,_ => .deep',f'theorem check{i} : splitCheck (c1Table {action(p["move"])}) spec{i} = true := by decide',f'theorem bound{i} : ∀ m, compatible (c1Table {action(p["move"])}) m → WeightedBound 7014 m :=',f'  splitSound _ spec{i} check{i}',f'#print axioms bound{i}']
        write(name+'.lean',casehead+lines+tail)
    b1=[]
    for m in ['1RC','0LD','1RD']:
        tab=parse('1RB0RC_0LA---_1LD0RB_1LE---_1RF0LB_1RA0RF');tab[3]=m;r=scan(tab)
        assert r['kind']=='hole' and r['slot']=='D1'
        b1 += [f'theorem boundB1{m} : ∀ m, compatible (b1Table {action(m)}) m → WeightedBound 7014 m :=',f'  sound _ (.last {r["step"]} (3,true)) (by decide)',f'#print axioms boundB1{m}']
    write('F344B1Cases.lean',casehead+b1+tail)
    write('F344C1DeepBank.lean',imports+['import F344B1Cases'])
    print(Counter(c['kind'] for p in parents for c in p['children']))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('exe',type=Path);p.add_argument('out',type=Path);a=p.parse_args();generate(a.exe.resolve(),a.out)
