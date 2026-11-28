#!/usr/bin/env python3
"""Generate proof-carrying FAR choice envelopes and a prefix-checked audit cut.

Usage: python Raw54ChoiceCutGen.py tree.json Raw54OneRDBank.lean PATH OUT
PATH is a comma-separated sequence of ordinary-move indices from E1=1RD.
Discovery is untrusted: all envelope rules, exact first-hole splits, cycles,
last leaves, and residual keys are checked by Lean's kernel.
"""
import sys, json, re, ast, collections
from pathlib import Path
from Raw54OneRDFARBankGen import codes,partial,masks

def saturate(domains,raw,rev):
    d=len(raw)//2; n=6*d+1; halt=n-1
    r=[[0]*n for _ in range(2)]; r[0][halt]=r[1][halt]=1<<halt
    rules=[]
    for l in range(d):
        for q in range(6):
            for a in range(2):
                i=6*l+q; vs=domains[2*q+a]
                while vs:
                    h=vs&-vs; vs-=h; v=h.bit_length()-1
                    if v==24: r[a][i]|=1<<halt
                    else:
                        w=v//12; right=v%12>=6; dest=v%6
                        if right!=rev: r[a][i]|=1<<(6*raw[2*l+w]+dest)
                        else:
                            for j in range(d):
                                for b in range(2):
                                    if raw[2*j+b]==l: rules.append((a,i,b,6*j+dest,w))
    z=1<<halt
    def zero_closure(z):
        while True:
            new=z
            for j in range(n):
                if r[0][j]&z: new|=1<<j
            if new&1: return None
            if new==z: return z
            z=new
    z=zero_closure(z)
    if z is None: return None
    while True:
        change=False
        for a,i,b,j,w in rules:
            bits=r[b][j]; v=r[a][i]
            while bits:
                t=bits&-bits; bits-=t; v|=r[w][t.bit_length()-1]
            if v!=r[a][i]: r[a][i]=v; change=True
        z=zero_closure(z)
        if z is None: return None
        if not change: return r[0],r[1],z

def options(r0,r1,raw,rev):
    d=len(raw)//2; n=6*d+1; r=[r0,r1]
    left=[[[0]*d for _ in range(6)] for _ in range(2)]
    for j in range(d):
        for b in range(2):
            l=raw[2*j+b]
            for q in range(6):
                v=r[b][6*j+q]
                for w in range(2):
                    t=v; res=0
                    while t:
                        h=t&-t; t-=h; res|=r[w][h.bit_length()-1]
                    left[w][q][l]|=res
    out=[]
    for q in range(6):
        for a in range(2):
            mask=0
            for w in range(2):
                for dest in range(6):
                    if all((r[a][6*l+q]>>(6*raw[2*l+w]+dest))&1 for l in range(d)):
                        mask|=1<<(12*w+6*(not rev)+dest)
                    if all(left[w][dest][l]&~r[a][6*l+q]==0 for l in range(d)):
                        mask|=1<<(12*w+6*rev+dest)
            if all(r[a][6*l+q]>>(n-1)&1 for l in range(d)): mask|=1<<24
            out.append(mask)
    return out

def coverage(allowed,bits,remaining):
    z=remaining
    for s,mask in enumerate(allowed):
        b=0
        while mask:
            h=mask&-mask; mask-=h; b|=bits[s][h.bit_length()-1]
        z&=b
        if not z: break
    return z

def load_cut(tree_path,path):
    t=json.loads(tree_path.read_text())
    p=codes('1RB---_1RC---_0RD---_1LD0LE_---1RD_------')
    for v in path:
        assert t[0]=='split'; p[t[2]]=v; t=t[3][v]
    return t,p

def make_envs(t,p,bank,greedy_limit=None):
    tables=collections.defaultdict(list); residual=[]
    def collect(t,p):
        if t[0]=='far': tables[t[1]].append(p)
        elif t[0]=='open': residual.append(p)
        elif t[0]=='split':
            s=t[2]
            for v,k in enumerate(t[3]): collect(k,p[:s]+[v]+p[s+1:])
    collect(t,p); envs=[]; mapping={}
    for idx,ps in sorted(tables.items()):
        rev,d,raw=bank[idx]; n=len(ps); rem=(1<<n)-1
        bs=[[bytearray((n+7)//8) for _ in range(25)] for _ in range(12)]
        for i,p in enumerate(ps):
            for s,v in enumerate(p): bs[s][v][i//8]|=1<<(i%8)
        bits=[[int.from_bytes(b,'little') for b in row] for row in bs]
        order=sorted([(s,v) for s in range(12) for v in range(25) if bits[s][v]],key=lambda sv:bits[sv[0]][sv[1]].bit_count(),reverse=True)
        start=len(envs)
        while rem:
            i=(rem&-rem).bit_length()-1; p=ps[i]
            dom=[1<<v for v in p]; r0,r1,z=masks(p,raw,rev)
            for s,v in (order if greedy_limit is None or d<=greedy_limit else []):
                if dom[s]>>v&1 or not bits[s][v]&rem: continue
                new=dom.copy(); new[s]|=1<<v
                cert=saturate(new,raw,rev)
                if cert is not None: dom=new; r0,r1,z=cert
            al=options(r0,r1,raw,rev); cov=coverage(al,bits,rem)
            assert cov>>i&1; rem^=cov
            used=[sum(1<<v for v in range(25) if bits[s][v]&cov) for s in range(12)]
            assert all(u&a==u for u,a in zip(used,al))
            if rev:
                used=[sum(1<<((v+6 if v%12<6 else v-6) if v<24 else 24) for v in range(25) if u>>v&1) for u in used]
            env_id=len(envs); envs.append((rev,d,raw,r0,r1,z,used,cov.bit_count()))
            while cov:
                b=cov&-cov; cov-=b; mapping[(idx,tuple(ps[b.bit_length()-1]))]=env_id
        print('dfa',idx,'leaves',n,'envelopes',len(envs)-start,flush=True)
    residual=[]
    def ordered(t,p):
        if t[0]=='open': residual.append(p)
        elif t[0]=='split':
            s=t[2]
            for q in range(6):
                for w in range(2):
                    for r in range(2):
                        v=12*w+6*r+q
                        ordered(t[3][v],p[:s]+[v]+p[s+1:])
    ordered(t,p)
    return envs,mapping,residual

def emit(tree_path,bank_path,path,out):
    bank=[(r=='true',int(d),ast.literal_eval(a)) for r,d,a in re.findall(r'⟨(true|false),(\d+),by decide,(\[.*?\])⟩',bank_path.read_text())]
    t,p=load_cut(tree_path,path)
    envs,mapping,residual=make_envs(t,p,bank)
    print('TOTAL',len(mapping),len(envs),'residual',len(residual),flush=True)
    name='Raw54ChoiceCut'+'_'.join(f'{x:02d}' for x in path)
    ns='BB6.Agent8Raw54.ChoiceCuts.'+name
    common='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
    opened='open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot\nopen BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.OneRDBankAudit BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.FARQuick BB6.Agent8Raw54.ChoiceAudit\n'
    out.mkdir(parents=True,exist_ok=True); parts=[]
    for start in range(0,len(envs),12):
        mod=name+f'Part{start//12:03d}'; parts.append(mod)
        lines=['import Raw54ChoiceAudit\nimport Raw54FARQuick\n',common,f'namespace {ns}.{mod}\n',opened]
        for i,(rev,d,raw,r0,r1,z,used,n) in enumerate(envs[start:start+12],start):
            lines += [f'-- envelope {i}, {n} exact leaves\ndef env{i} : Envelope := ⟨{str(rev).lower()},{d},⟨0,{raw},{r0},{r1},{z}⟩,{used}⟩\n',f'theorem chk{i} : env{i}.check = true := quickEnvelopeCheck_sound env{i} (by decide +kernel)\n']
        ids=list(range(start,min(start+12,len(envs))))
        lines += ['def entries : List Envelope := ['+','.join(f'env{i}' for i in ids)+']\n','theorem checked : entries.all Envelope.check = true := by\n  simp only [entries,List.all_cons,List.all_nil,'+','.join(f'chk{i}' for i in ids)+',Bool.true_and]\n',f'#print axioms checked\nend {ns}.{mod}\n']
        (out/(mod+'.lean')).write_text(''.join(lines))
    def expr(t,p):
        typ=t[0]
        if typ=='far': return f'.far {mapping[(t[1],tuple(p))]}'
        if typ=='open': return '.unresolved'
        if typ=='cycle': return f'.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]})'
        if typ=='last': return f'.last {t[1]} ({t[2]//2},{str(bool(t[2]%2)).lower()})'
        if typ=='split':
            s=t[2]; kids=[expr(k,p[:s]+[v]+p[s+1:]) for v,k in enumerate(t[3])]
            return f'.split {t[1]} ({s//2},{str(bool(s%2)).lower()}) (byBankMove [\n'+',\n'.join(kids)+'\n])'
        raise ValueError(t)
    lines=['import Raw54ChoiceAudit\nimport Raw54FARQuick\n',''.join('import '+n+'\n' for n in parts),common,f'namespace {ns}\n',opened]
    lines+=['def entries : List Envelope := '+(' ++ '.join(part+'.entries' for part in parts) or '[]')+'\n',
            'theorem checked : entries.all Envelope.check = true := by\n  '+('simp only [entries,List.all_append,'+','.join(part+'.checked' for part in parts)+',Bool.true_and]' if parts else 'rfl')+'\n',
            'def bank : Array Envelope := entries.toArray\n',
            'theorem hb : verified bank := verified_of_all bank (by simpa [bank] using checked)\n',
            f'def p : PartialMachine := {partial(p)}\n',
            f'def tree : BankAudit := {expr(t,p)}\n',
            'theorem hf : p initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel\n',
            'theorem hno : weightedTNFNoAssignedHalt p := by\n  intro s\n  rcases s with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel\n',
            'theorem hc : BB6.Agent8Raw54.ChoiceAudit.prefixCheck bank 1006 p tree = true := by decide +kernel\n']
    if not residual:
        lines+=['theorem empty : residualKeys p tree = [] := by decide +kernel\n',
                'theorem cover : Cover (WeightedBound 1006) p := BB6.Agent8Raw54.ChoiceAudit.close (by decide) hb hf hno hc (by rw [empty]; simp) (emptyCovered 1006)\n',
                '#print axioms cover\n']
    else:
        lines+=['def keys : List (List (Option Transition)) := ['+','.join('key ('+partial(k)+')' for k in residual)+']\n',
                'theorem residual_eq : residualKeys p tree = keys := by decide +kernel\n',
                'theorem coverWith {B : Nat} (hB : 1006 ≤ B) (h : CoveredKeys B keys) : Cover (WeightedBound B) p :=\n  BB6.Agent8Raw54.ChoiceAudit.close hB hb hf hno hc (by rw [residual_eq]; intro k hk; exact hk) h\n',
                '#print axioms coverWith\n']
    lines+=[f'end {ns}\n']
    (out/(name+'.lean')).write_text(''.join(lines))
    print(name,'parts',len(parts),'parent',p,flush=True)

if __name__=='__main__':
    emit(Path(sys.argv[1]),Path(sys.argv[2]),[int(x) for x in sys.argv[3].split(',')],Path(sys.argv[4]))
