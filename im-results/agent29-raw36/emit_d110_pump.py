"""Kernel-check exact arbitrary-tail pumps in the original zipper semantics."""
from pathlib import Path

def bits(s):
    assert set(s)<=set('01')
    return '['+','.join('true' if x=='1' else 'false' for x in s)+']'

def emit(i,t,v):
    assert len(t)==36 and v[0]=='g'
    _,entry,period,side,q,prefix,block,tail,fixed=v
    assert 0<=q<6 and side in (0,1) and period>0 and entry>=0 and block
    table=[]
    for j in range(12):
        a=t[3*j:3*j+3]
        if a=='---':continue
        table.append(f'  | {j//2},{str(bool(j%2)).lower()} => some (some ⟨{str(a[0]=="1").lower()},{str(a[1]=="R").lower()},{ord(a[2])-65}⟩)')
    def z(x):return f'⟨{q},{x},R⟩' if side==0 else f'⟨{q},R,{x}⟩'
    return '\n'.join([f'namespace M{i}',
        'def table : PartialMachine := fun s => match s.1.val,s.2 with',*table,'  | _,_ => none',
        f'abbrev P : List Bool := {bits(prefix)}',f'abbrev W : List Bool := {bits(block)}',
        f'abbrev T : List Bool := {bits(tail)}',f'abbrev R : List Bool := {bits(fixed)}',
        f'def family (n : Nat) : Z0 := {z("P ++ rep W n ++ T")}',
        f'theorem entry : run0 table {entry} ⟨0,[],[]⟩ = some (family 0) := by rfl',
        f'theorem pump (L : List Bool) : run0 table {period} {z("P ++ L")} = some {z("P ++ W ++ L")} := by rfl',
        f'theorem growth (n : Nat) : run0 table {period} (family n) = some (family (n+1)) := by',
        '  simpa only [family,rep,List.append_assoc] using pump (rep W n ++ T)',
        'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=',
        f'  never_of_growth table family {entry} (fun _ => {period}) entry (by intro n; decide) growth m hm',
        '#print axioms never',f'end M{i}'])

def generate(rows,out,stem='Raw36D110',ns='BB6.Agent29Raw36D110Pump'):
    out=Path(out);out.mkdir(exist_ok=True,parents=True);xs=[(i,t,v) for i,(t,v) in enumerate(rows) if v[0]=='g'];modules={}
    for j in range(0,len(xs),8):
        name=f'{stem}Pump{j//8:02d}'
        lines=['import SweepPumping','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage BB6Coverage.Agent31Pump']
        for i,t,v in xs[j:j+8]:
            lines.append(emit(i,t,v));modules[t]=(name,f'{ns}.M{i}')
        lines.append(f'end {ns}');(out/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    return modules
