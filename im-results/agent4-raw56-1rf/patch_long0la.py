#!/usr/bin/env python3
"""Replace costly Part049 kernel evaluations by exact sweep certificates."""
from pathlib import Path
import hashlib,json,sys
ROWS=[(0,803,'0LA','la'),(1,308,'0LB','lb'),(6,320,'0RA','ra'),(7,850,'0RB','rb'),(12,97,'1LA','oneLA'),(21,3959,'1RD','oneRD'),(2,169697,'0LC','lc'),(9,60151,'0RD','rd'),(15,169689,'1LD','oneLD'),(18,26824,'1RA','oneRA'),(19,37686,'1RB','oneRB'),(22,60153,'1RE','oneRE')]
P='011';Q='00011'

def put(w,n,x):
    if not w or n==0:return x
    if x and x[0][0]==w:return [(w,n+x[0][1])]+x[1:]
    return [(w,n)]+x

def push(w,x):
    for b in reversed(w):x=put(b,1,x)
    return x

def pop(x):
    if not x:return '0',[]
    w,n=x[0]
    return w[0],push(w[1:],put(w,n-1,x[1:]))

def strip(w,n,x):
    assert n==0 or x and x[0][0]==w and x[0][1]>=n
    return x if n==0 else put(w,x[0][1]-n,x[1:])

def raw(tab,c):
    q,l,r=c;a,ll=pop(l);v=tab[2*q+int(a)]
    if v=='---':return None
    w,d,nq=v;nq=ord(nq)-65
    if d=='R':
        b,rr=pop(r);return nq,put(b,1,put(w,1,ll)),rr
    return nq,ll,put(w,1,r)

def macro(c):
    q,l,r=c
    if q!=4:return None
    if l and l[0][0]==P:
        n=l[0][1];return f'.popP {n}',5*n,(q,strip(P,n,l),put('1',3*n,r))
    if r and r[0][0]=='1':
        a=r[0][1]
        if not l and a%3==0:
            n=a//3;rr=strip('1',a,r)
            if not rr:return f'.transferEnd {n-1}',6*n*(n+1),(q,[],put('0',1,put('1',5*n,[])))
            if rr[0][0]=='0':return f'.transfer {n}',6*n*(n+1),(q,[],put('0',1,put('1',5*n,strip('0',1,rr))))
        n=(a-1)//3
        if n>0 and not l:
            return f'.scanBlank {n-1}',7*n,(q,put(Q,1,put(P,n-1,[])),put('1',1,strip('1',3*n+1,r)))
        if n>0 and l and l[0][0]==Q:
            return f'.scanQ {n}',7*n,(q,put(Q,1,put(P,n,strip(Q,1,l))),put('1',1,strip('1',3*n+1,r)))
    return None

def trace(f0,target):
    table='1RB0RD_1RC---_0RD0RF_1LD1LE_0LA0LE_'+f0+'0RA'
    s=table.replace('_','');tab=[s[i:i+3] for i in range(0,36,3)]
    c=(0,[],[]);t=0;out=[];pending=0
    while t<target:
        x=macro(c)
        if x:
            if pending:out.append(f'.raw {pending}');pending=0
            cmd,dt,c=x;out.append(cmd);t+=dt
        else:
            c=raw(tab,c);assert c is not None,(f0,t)
            t+=1;pending+=1
    if pending:out.append(f'.raw {pending}')
    assert t==target and c[0]==1 and pop(c[1])[0]=='1',(f0,t,target,c)
    assert raw(tab,c) is None
    return out

def main(d):
    macrofile=d/'Raw56LE0LAMacro.lean'; replayfile=d/'Raw56LE0LAReplay.lean'; part=d/'Raw56LE0LAPart049.lean'
    plan=json.loads((d/'shards.json').read_text())
    for f in (macrofile,replayfile,part):assert hashlib.sha256(f.read_bytes()).hexdigest()==plan['source_hashes'][f.name],f
    m=macrofile.read_text().replace('LE0LAMacro','LE0LAExtraMacro')
    m=m.replace('  | ld | le | lf | rc | re | oneRC','  | ld | le | lf | rc | re | oneRC | '+' | '.join(x[3] for x in ROWS))
    cases='\n'.join(f'      | .{v} => ⟨{str(a[0]=="1").lower()},{str(a[1]=="R").lower()},{ord(a[2])-65}⟩' for _,_,a,v in ROWS)
    m=m.replace('      | .oneRC => ⟨true,true,2⟩))','      | .oneRC => ⟨true,true,2⟩\n'+cases+'))')
    (d/'Raw56LE0LAExtraMacro.lean').write_text(m)
    r=replayfile.read_text().replace('LE0LAMacro','LE0LAExtraMacro').replace('LE0LAReplay','LE0LAExtraReplay')
    (d/'Raw56LE0LAExtraReplay.lean').write_text(r)
    p=part.read_text();p=p.replace('import Raw56LE0LABase\n','import Raw56LE0LABase\nimport Raw56LE0LAExtraReplay\n')
    old='theorem c_09_11_06 : canonicalCheck 9000000000 p_09_11_06 6 t_09_11_06 = true := by decide +kernel'
    assert p.count(old)==1
    kstart=p.index('def t_09_11_06 :');kend=p.index(old)
    orig=p[kstart:kend]
    body=orig.split('(byPartialMove [\n',1)[1].rsplit('])',1)[0]
    children=body.strip().split(',\n');assert len(children)==24
    out=[];out.append('open BB6.Agent4Raw56.LE0LAExtraMacro BB6.Agent4Raw56.LE0LAExtraReplay\n')
    for i,child in enumerate(children):
        w=i//12==1;dr=i%12>=6;q=i%6
        mv=f'⟨{str(w).lower()},{str(dr).lower()},{q}⟩'
        name=f'c_09_11_06_{i:02d}'
        cp=f'(refine p_09_11_06 (5,false) (some {mv}))'
        target=f'canonicalCheck 9000000000 {cp} 6 ({child}) = true'
        row=next((r for r in ROWS if r[0]==i),None)
        if row is None:out.append(f'theorem {name} : {target} := by decide +kernel\n');continue
        _,n,f0,v=row;cmds=trace(f0,n)
        print(i,n,f0,len(cmds),cmds,flush=True)
        out.append(f'def trace_{i:02d} : List Cmd := [{",".join(cmds)}]\n')
        out.append(f'theorem read_{i:02d} : (knownRun (table .{v}) {n}).map readSlot = some (1,true) := check_sound (by decide : check .{v} trace_{i:02d} {n} (1,true) = true)\n')
        out.append(f'theorem {name} : {target} := by\n')
        out.append(f'  have ht : {cp} = table .{v}  := BB6.Agent31FourHoleRoster.sameTable_sound (by decide)\n')
        out.append(f'  rw [ht,canonicalCheck,prefixCheck_eq,zipCheck,zipQueryOK,BB6Coverage.Agent10ZipAudit.zipRead_eq,read_{i:02d}]\n  decide\n')
    out.append('theorem ck_09_11_06 (mv : Move) : (if mv.next.val ≤ 6 then canonicalCheck 9000000000 (refine p_09_11_06 (5,false) (some mv)) (max 6 (mv.next.val+1)) ((byPartialMove ['+','.join(children)+']) mv) else true) = true := by\n')
    out.append('  cases mv\n  rename_i writeBit directionBit nextState\n  have hq : nextState = 0 ∨ nextState = 1 ∨ nextState = 2 ∨ nextState = 3 ∨ nextState = 4 ∨ nextState = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases writeBit <;> cases directionBit\n')
    for q in range(6):
        for i in (q,q+6,q+12,q+18):
            mv=f'(⟨{str(i>=12).lower()},{str(i%12>=6).lower()},{q}⟩ : Move)'
            out.append(f'  · rw [if_pos (show {mv}.next.val ≤ 6 by decide), show max 6 ({mv}.next.val+1) = 6 by decide, show byPartialMove [{",".join(children)}] {mv} = ({children[i]}) by rfl]\n    exact c_09_11_06_{i:02d}\n')
    out.append('theorem c_09_11_06 : canonicalCheck 9000000000 p_09_11_06 6 t_09_11_06 = true := by\n  have hq : zipQueryOK 9000000000 p_09_11_06 95 (5,false) = true := by decide\n  simp only [t_09_11_06,canonicalCheck,hq,Bool.true_and]\n  exact allMoves_of _ ck_09_11_06\n#print axioms c_09_11_06\n')
    p=p.replace(old,''.join(out))
    p=p.replace('  · exact c_09_11_06\n', '  · rw [if_pos (show (⟨false,true,0⟩ : Move).next.val ≤ 6 by decide), show max 6 ((⟨false,true,0⟩ : Move).next.val+1) = 6 by decide, show k_09_11 ⟨false,true,0⟩ = t_09_11_06 by rfl]\n    exact c_09_11_06\n')
    part.write_text(p)
    for name in ['Raw56LE0LAExtraMacro','Raw56LE0LAExtraReplay','Raw56LE0LAPart049']:
        f=d/(name+'.lean');plan['source_hashes'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
    (d/'shards.json').write_text(json.dumps(plan,indent=2)+'\n')

if __name__=='__main__':main(Path(sys.argv[1]))
