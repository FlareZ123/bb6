#!/usr/bin/env python3
"""Emit exact kernel-checked late-query traces; never infer nonhalting from timeout.
The simulator is untrusted: every edge is checked by Lean run0, all edges
are joined, and halter_exact transports the trace to arbitrary completions.
"""
import json,sys
from pathlib import Path
DIR=Path(__file__).resolve().parent
SPECS=json.loads((DIR/'raw134_primitive_late.json').read_text())
BLOCK=512

def mov(t):
    return int(t[0]), t[1]=='R', ord(t[2])-65

def trace(code,expected,slot):
    table=[None if t=='---' else mov(t) for t in (code[i:i+3] for i in range(0,36,3))]
    assert len(table)==12 and table.count(None)==1 and table[slot] is None
    # Match the accepted LD padded Z0 definition exactly, including zero tails.
    q=0;nl=321;l=0;nr=64;r=0
    checkpoints=[(0,q,nl,l,nr,r)]
    for i in range(expected):
        ix=2*q+(l&1)
        assert table[ix] is not None, (code,i,ix)
        w,right,q=table[ix]
        if right:
            l=((l>>1)<<2)|(w<<1)|(r&1)
            nl=max(nl-1,0)+2
            r>>=1;nr=max(nr-1,0)
        else:
            r=(r<<1)|w;nr+=1
            l>>=1;nl=max(nl-1,0)
        if (i+1)%BLOCK==0 or i+1==expected:
            checkpoints.append((i+1,q,nl,l,nr,r))
    assert 2*q+(l&1)==slot
    return table,checkpoints

def balanced(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return '(join0 '+balanced(names[:m])+' '+balanced(names[m:])+')'

def emit(out,name,code,n,slot):
    table,cp=trace(code,n,slot)
    module='Raw134Primitive'+name
    namespace='BB6Generated.'+module
    p=['import Raw134LdLateCovers','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
       'namespace '+namespace,
       'open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent1Raw134LdLate BB6.Agent13BlankDelay',
       'def p : PartialMachine']
    for ix,t in enumerate(table):
        if t is not None:
            w,right,q=t
            p.append(f'  | ({ix//2},{str(bool(ix%2)).lower()}) => some (some ⟨{str(bool(w)).lower()},{str(right).lower()},{q}⟩)')
    p+=['  | _ => none','def s0 : Z0 := project padded']
    for i,(_,q,nl,l,nr,r) in enumerate(cp[1:],1):
        p.append(f'def s{i} : Z0 := z {q} {nl} {l} {nr} {r}')
    for i in range(len(cp)-1):
        k=cp[i+1][0]-cp[i][0]
        p.append(f'theorem edge{i} : run0 p {k} s{i} = some s{i+1} := by decide +kernel')
    end=len(cp)-1
    # Explicit named balanced joins prevent elaborator from trying to reduce
    # a huge nested run0 term to infer the implicit clocks.
    def joins(i,j):
        if j==i+1:return f'edge{i}'
        m=(i+j)//2
        a,b=joins(i,m),joins(m,j)
        k=cp[m][0]-cp[i][0];h=cp[j][0]-cp[m][0]
        ident=f'join_{i}_{j}'
        p.append(f'theorem {ident} : run0 p {k+h} s{i} = some s{j} := @join0 p {k} {h} s{i} s{m} s{j} {a} {b}')
        return ident
    full=joins(0,end)
    p += [f'theorem query : run0 p {n} (project padded) = some s{end} :=',
          '  '+full,
          f'theorem terminal_slot : (s{end}.q,s{end}.l.headD false) = ({slot//2},{str(bool(slot%2)).lower()}) := by decide +kernel',
          f'theorem rest : ∀ s, s ≠ (s{end}.q,s{end}.l.headD false) → ∃ mv, p s = some (some mv) := by',
          '  rintro ⟨i,b⟩ hs',
          '  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega',
          '  rcases hi with h|h|h|h|h|h <;> subst i <;> cases b <;>',
          '    first | exact ⟨_,rfl⟩ | exact False.elim (hs (by rw [terminal_slot]))',
          'theorem safe (m : Machine) (hm : compatible p m) : WeightedBound 1000000 m := by',
          '  intro k d hk hd',
          '  have he := halter_exact p _ _ query rest m hm k hk',
          '  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal p (by rfl) m hm)).mp hd',
          '  have h5 := terminal_delay_le_five hp',
          '  omega',
          'end '+namespace]
    (out/(module+'.lean')).write_text('\n'.join(p)+'\n')
    print(module, 'steps',n,'edges',end,flush=True)
    return module

def main():
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    modules=[emit(out,*s) for s in SPECS if len(sys.argv)<3 or s[0].startswith(sys.argv[2])]
    (out/'Raw134PrimitiveLateBank.lean').write_text('\n'.join('import '+m for m in modules)+'\n\n'+'\n'.join('#print axioms BB6Generated.'+m+'.safe' for m in modules)+'\n')
if __name__=='__main__':main()
