"""Generate exact alternating-run or ordinary-run DFA certificates.
Run inside the extracted Raw30 workspace, after unpacking the existing tools.
Usage: python3 alternating_run_cert.py TABLE K T PERIOD LABEL [CAP] [alt|run]
The resulting Lean file proves safety through the original FastBiDFA checker.
"""
import sys
import run42
from pathlib import Path
original=run42.stack_dfa
def stack_dfa(kind,params):
    if kind!='alt':return original(kind,params)
    k,t,m=params
    assert k>=1 and t>=1 and m>=1
    states=[()];idx={():0};tr=[[-1,-1]]
    def push(i,b):
        if tr[i][b]>=0:return tr[i][b]
        runs=states[i]
        if i==0 and b==0:st=()
        elif runs and runs[0][0]!=b:
            n=runs[0][1];st=((b,n+1 if n<t+m-1 else t),)+runs[1:]
        else:st=((b,1),)+runs[:k-1]
        if st not in idx:idx[st]=len(states);states.append(st);tr.append([-1,-1])
        tr[i][b]=idx[st];return tr[i][b]
    return push,tr
run42.stack_dfa=stack_dfa
if __name__=='__main__':
    s=sys.argv[1];k,t,m=map(int,sys.argv[2:5]);label=sys.argv[5]
    cap=int(sys.argv[6]) if len(sys.argv)>6 else 20000
    kind=sys.argv[7] if len(sys.argv)>7 else 'alt'
    assert kind in ('alt','run')
    params=(k,t,m) if kind=='alt' else (k,t,t,m,m)
    d,n,e,c=run42.discover(s,kind,params,cap)
    print('joint states',n,'DFA states',[len(x)//2 for x in d],'edges',[len(x) for x in e])
    sys.argv=['emit_packed.py','unused','600',s,label,'unused']
    import emit_packed as ep
    src=ep.emit_cert(0,s,d,e,c)
    checks='\n'.join(f'theorem checked_{q}_{a} : rowCheck table cert {q} {str(bool(a)).lower()} = true := by decide' for q in range(6) for a in range(2))
    checks+='\ntheorem checked : BB6.Agent32FastBiDFA.check table cert = true := by\n  apply check_of_rows <;> try decide\n  intro q a\n  obtain ⟨n,hn⟩ := q\n  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega\n  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> first | exact checked_0_0 | exact checked_0_1 | exact checked_1_0 | exact checked_1_1 | exact checked_2_0 | exact checked_2_1 | exact checked_3_0 | exact checked_3_1 | exact checked_4_0 | exact checked_4_1 | exact checked_5_0 | exact checked_5_1'
    needle='theorem checked : BB6.Agent32FastBiDFA.check table cert = true := by decide'
    assert src.count(needle)==1
    src=src.replace(needle,checks)
    Path('Raw30'+label+'.lean').write_text('import PackedCut\n'+ep.CERT_HEADER+src+'end '+ep.NS+'\n#print axioms '+ep.NS+'.M0.safe\n')
