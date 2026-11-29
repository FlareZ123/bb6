#!/usr/bin/env python3
"""Generate proof-producing scanner invariants using Agent35's discovery.
Discovery is untrusted; each generated Lean file checks every local rule,
every finite product edge, the blank entry, and the positive-cost return.
"""
import sys
import subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'agent35-raw44-b10lb'))
from scan_discover import parse, discover, getstages, learn

T={
234:'1RB1RD_1RC0LB_0RD0RE_1LD1LB_---1RF_1RA0LA',
271:'1RB1RD_1RC0LB_0RD0RE_1LD1LB_---1RF_1RA1LD',
612:'1RB1LD_1RC0LB_0RD1RE_1LD1LB_---0RF_0RB1RA',
619:'1RB1LD_1RC0LB_0RD1RE_1LD1LB_---0RF_1RB1RA',
155:'1RB1RF_1RC0LB_0RD0RE_1LD1LB_1RA1LC_---1RE',
214:'1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LC1LD',
302:'1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RA1RA',
304:'1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RC1RA',
346:'1RB1RF_1RC0LB_0RD1LE_1LD1LB_1RA0RC_---0RE',
500:'1RB0RD_1RC0LB_0RD1RE_1LD1LB_0RF0RA_0LD---',
589:'1RB0RB_1RC0LB_0RD1RE_1LD1LB_0RD0RF_---1RA',
590:'1RB0RB_1RC0LB_0RD1RE_1LD1LB_1LA0RF_---1RA',
594:'1RB0RF_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA',
601:'1RB1LC_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA',
604:'1RB1LC_1RC0LB_0RD1RE_1LD1LB_---0RF_0RA1RA',
631:'1RB1RF_1RC0LB_0RD1RE_1LD1LB_---0RF_1RA1RA',
638:'1RB0RF_1RC0LB_0RD1RE_1LD1LB_1RA1LA_---0RD',
647:'1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA',
653:'1RB0RC_1RC0LB_0RD1RE_1LD1LB_0RF1RA_0LD---',
659:'1RB0RC_1RC0LB_0RD1RE_1LD1LB_1RF1RA_1LD---',
665:'1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1RA_0RD0RB',
670:'1RB1RF_1RC0LB_0RD1RE_1LD1LB_---1RA_0RC0RD',
678:'1RB0LE_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---',
679:'1RB0RD_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---',
680:'1RB1LC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---',
682:'1RB1RA_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---',
683:'1RB1RC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---',
712:'1RB---_1RC0LB_0RD1RE_1LD1LB_1LB1RF_1RA0RC',
716:'1RB---_1RC0LB_0RD1RE_1LD1LB_1RD1RF_1RA0RC'
}
def table_for(i):
    if i in T:
        return T[i]
    # Resolve non-catalogued IDs from the frozen canonical B1=0LB hard roster.
    # The hash pins both the exact search result and the interpretation of IDs.
    code = (
        "const d=require(process.argv[1])({b1:'0LB'});"
        "const h=require('crypto').createHash('sha256').update(JSON.stringify(d.hard)).digest('hex');"
        "if(h!=='c8db419a227c2d472a303998c440187d39b95d6a8585467956b7db19365aee41')"
        "throw Error('frozen B1=0LB hard-roster hash mismatch: '+h);"
        "const r=d.hard[Number(process.argv[2])];"
        "if(!r)throw Error('hard-leaf ID outside frozen roster');"
        "console.log(r[0]);"
    )
    table = subprocess.check_output(
        ['node', '-e', code, str(here/'canonical_search.cjs'), str(i)],
        cwd=here, text=True
    ).strip()
    if len(table.replace('_', '')) != 36:
        raise ValueError(f'invalid canonical table for leaf {i}: {table!r}')
    print(f'resolved frozen B1=0LB leaf {i}: {table}', file=sys.stderr)
    return table

def bits(s): return '['+','.join('o' if x=='1' else 'z' for x in s)+']'
def app(s,v): return f'({bits(s)}++{v})'
def b(x): return 'true' if x else 'false'
def gen(i,d,table):
    l,(entry,seed),a,prefix,cost,rules,terms,start,dfa,acc=d
    def edge(buf,c):
        if buf=='C': return 'C',c,[]
        buf+=c; out=''; steps=[]; visited=set()
        while True:
            if buf in visited: raise ValueError('loop')
            visited.add(buf)
            rule=next((v for k,v in rules.items() if buf.startswith(k)),None)
            if rule is None:
                return (buf,out,steps) if any(k.startswith(buf) for k in rules) else None
            rem=buf[len(rule[1]):]
            steps.append((rule,rem))
            if rule[0]=='stop':return 'C',out+rule[2]+rem,steps
            out+=rule[3];buf=rule[2]+rem
    def run(q,w):
        for c in w:q=dfa[q][int(c)]
        return q
    def emit(s,q,w):
        take=min(s,len(w));assert w[:take]=='0'*take
        return s-take,run(q,w[take:])
    init=(start,'',len(a),run(start,prefix));rows=[init];seen={init};edges={};finishes={}
    for q,buf,skip,out in rows:
        if acc[q]:
            fin='' if buf=='C' else terms[buf][2]
            assert emit(skip,out,fin)[0]==0 and acc[emit(skip,out,fin)[1]]
            finishes[buf]=fin
        for c in '01':
            j=dfa[q][int(c)]
            if not j:continue
            e=edge(buf,c);assert e is not None,(q,buf,c)
            edges[buf,c]=e;t,w,_=e
            s,o=emit(skip,out,w);r=(j,t,s,o)
            if r not in seen:seen.add(r);rows.append(r)
    states=['','C']+sorted({buf for _,buf,_,_ in rows}-{'','C'},key=lambda x:(len(x),x)); ix={s:j for j,s in enumerate(states)}
    print(i,'states',len(states),'edges',len(edges),'rows',len(rows),file=sys.stderr)
    ns=f'BB6Coverage.Agent16.Raw44Scan{i}'
    P=['import ScanRules','set_option maxRecDepth 1000000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules','', 'def table : PartialMachine := fun s => match s.1.val,s.2 with']
    t=table.replace('_','')
    for j in range(12):
        w=t[3*j:3*j+3]
        if w!='---': P.append(f'  | {j//2},{b(j%2)} => some (some ⟨{b(w[0]=="1")},{b(w[1]=="R")},{ord(w[2])-65}⟩)')
    P+=['  | _,_ => none']
    used={r[1]:r for _,_,steps in edges.values() for r,_ in steps}
    for x,r in used.items():
        if r[0]=='stop':
            _,x,y,k=r;P+=[f'theorem rule{x} (w : Bits) : Scan table ({bits(x)}++w) ({bits(y)}++w) := by',f'  intro L; exact ⟨{k},rfl⟩']
        else:
            _,x,z,y,pre,k,h=r;P+=[f'theorem rule{x} (w out : Bits) (h : Scan table ({bits(z)}++w) out) : Scan table ({bits(x)}++w) ({bits(y)}++out) :=',f'  recRule table {bits(x)} {bits(z)} {bits(pre)} {bits(y)} {k} {h} (by intro L R; rfl) (by intro L R; rfl) w out h']
    P+=['def buf : Nat → Bits']+[f'  | {j} => {bits(s)}' for j,s in enumerate(states) if s!='C']+['  | _ => []','def sem (s : Nat) (w v : Bits) : Prop := if s = 1 then v = w else Scan table (buf s++w) v','def tickCore : Tick := fun s b => match s,b with']
    ordered=sorted(edges,key=lambda p:(ix[p[0]],p[1]))
    for s,c in ordered:
        t,w,_=edges[s,c];P+=[f'  | {ix[s]},{b(c=="1")} => some ({ix[t]},{bits(w)})']
    P+=['  | _,_ => none','def finishCore : Finish := fun s => match s with']
    for s in sorted(finishes,key=ix.get):P+=[f'  | {ix[s]} => some {bits(finishes[s])}']
    P+=['  | _ => none',f'def tick : Tick := fun s b => if s < {len(states)} then tickCore s b else none',f'def finish : Finish := fun s => if s < {len(states)} then finishCore s else none','theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by','  intro s b t u w v h hs',f'  have hcases : {" ∨ ".join([f"s = {j}" for j in range(len(states))]+[f"{len(states)} ≤ s"])} := by omega',f'  rcases hcases with {"|".join(["rfl"]*len(states)+["hlarge"])}',f'  all_goals try (simp only [tick,show ¬s < {len(states)} by omega,if_false] at h)','  all_goals cases b <;> simp [tick,tickCore] at h','  all_goals try (obtain ⟨rfl,rfl⟩ := h)']
    for s,c in ordered:
        t,w,steps=edges[s,c]
        if s=='C':P+=['  · change v=w at hs; subst v; rfl'];continue
        if not steps:P+=['  · exact hs'];continue
        if t=='C': P+=['  · change v=w at hs; subst v'];v='w'
        else:P+=[f'  · change Scan table ({bits(t)}++w) v at hs'];v='v'
        P+=[f'    change Scan table ({bits(s+c)}++w) ({bits(w)}++{v})']
        proof='hs'; suffix=''
        for r,rem in reversed(steps):
            if r[0]=='stop':proof=f'rule{r[1]} {app(rem,"w")}';suffix=r[2]+rem
            else:
                proof=f'rule{r[1]} {app(rem,"w")} {app(suffix,v)} (by exact {proof})';suffix=r[3]+suffix
        P+=[f'    exact {proof}']
    P+=['theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by','  intro s v h',f'  have hcases : {" ∨ ".join([f"s = {j}" for j in range(len(states))]+[f"{len(states)} ≤ s"])} := by omega',f'  rcases hcases with {"|".join(["rfl"]*len(states)+["hlarge"])}',f'  all_goals try (simp only [finish,show ¬s < {len(states)} by omega,if_false] at h)','  all_goals simp [finish,finishCore] at h','  all_goals subst v']
    for s in sorted(finishes,key=ix.get):P+=['  · rfl' if s=='C' else f'  · intro L; exact ⟨{terms[s][3]},rfl⟩']
    P+=['def d : DFA := ⟨#['+','.join(f'({x},{y})' for x,y in dfa)+'], #['+','.join(map(b,acc))+']⟩']
    P+=['def rows : List Row := [',',\n'.join(f'  ⟨{q},{ix[t]},⟨{s},{o}⟩⟩' for q,t,s,o in rows)+']',f'def init : Row := ⟨{start},0,⟨{len(a)},{run(start,prefix)}⟩⟩','theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel',f'def stage (w : Bits) : Z0 := ⟨1,{bits(l)},w⟩',f'def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run {start} w)=true',f'theorem wrap (R : Bits) : run0 table {cost} ⟨1,{bits(l[1:])},{bits(a)}++R⟩ = some (stage ({bits(prefix)}++R)) := rfl', 'theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by','  obtain ⟨w,rfl,hw⟩ := hc','  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound','    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw',f"  have he' : emit d ⟨{len(a)},d.run {start} {bits(prefix)}⟩ v = some out := he",f"  obtain ⟨tail,ht,hq⟩ := emit_n d {len(a)} (d.run {start} {bits(prefix)}) v out he' hskip",f'  change v = {bits(a)}++tail at ht','  rw [ht] at hs',f'  have hg : d.ok (d.run {start} ({bits(prefix)}++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc',f'  obtain ⟨n,hn⟩ := hs {bits(l[1:])}',f'  exact ⟨n+{cost},stage ({bits(prefix)}++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩',f'theorem first : run0 table {entry} ⟨0,[],[]⟩ = some (stage {bits(seed)}) := by decide +kernel']
    P += [f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=',f'  never_of_invariant table good {entry} (stage {bits(seed)}) first ⟨_,rfl,by decide +kernel⟩ closed m hm','#print axioms never',f'end {ns}']
    return '\n'.join(P)+'\n'
if __name__=='__main__':
    import json
    i=int(sys.argv[1])
    table=table_for(i)
    if len(sys.argv)>2:
        d=json.loads(Path(sys.argv[2]).read_text())
    else:
        p=parse(table);res=discover(p,getstages(p));d=learn(res) if res is not None else None
    if d is None:raise SystemExit('No inductive scanner candidate found')
    print(gen(i,d,table),end='')
