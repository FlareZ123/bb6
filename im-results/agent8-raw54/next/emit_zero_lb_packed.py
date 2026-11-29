"""Adapt minimized stack certificates to the existing packed Lean checker."""
import json,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
def emit(table,c,out,prefix):
    ns='BB6.Agent8Raw54.'+prefix
    def graph(g):
        return dict(delta=[(i//2,i%2,v) for i,v in enumerate(g['delta'])],
                    pred=list(enumerate(g['incoming'])))
    data=dict(table=table,left=graph(c['left']),right=graph(c['right']),
              states=sorted((qa//2,qa%2,l,r) for qa,l,r in c['states']))
    src=(HERE/'packed/emit.py').read_text().replace('BB6.Agent8Raw54.Packed.Last',ns).replace("PREFIX='Raw54PackedLast'","PREFIX="+repr(prefix))
    src=src.replace("END='end ","HEADER += 'open BB6.Agent8Raw54.Packed\\n'\nEND='end ",1)
    with tempfile.TemporaryDirectory() as d:
        inp=Path(d)/'certificate.json';inp.write_text(json.dumps(data))
        argv=sys.argv
        try:
            sys.argv=['emit.py',str(inp),str(out),'64','160']
            exec(compile(src,str(HERE/'packed/emit.py'),'exec'),{'__name__':'__main__'})
        finally:sys.argv=argv
    lines=['import Raw54PackedBridge\nimport Raw54OneRDGraft\nimport '+prefix+'Checked\n',
           'namespace '+ns+'\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent8Raw54.Packed BB6.Agent8Raw54.OneRDGraft\n',
           'def p : PartialMachine := fun s => match s.1.val,s.2 with\n']
    T=[x for s in table.split('_') for x in (s[:3],s[3:])]
    for i,x in enumerate(T):
        if x!='---':lines.append(f'  | {i//2}, {str(bool(i%2)).lower()} => some (some ⟨{str(x[0]=="1").lower()},{str(x[1]=="R").lower()},{ord(x[2])-65}⟩)\n')
    lines.append('  | _, _ => none\ntheorem exact_table : encode p = table := by\n  funext q a\n  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 := by omega\n  rcases hq with h|h|h|h|h|h <;> cases a <;> simp [encode,p,table,h]\n')
    lines.append('theorem cover (B : Nat) : Cover (WeightedBound B) p := Packed.cover p cert (by rw [exact_table]; exact checked) B\ndef keys : List (List (Option Transition)) := [OneRDGraft.key p]\ntheorem covered (B : Nat) : CoveredKeys B keys := consCovered (cover B) (emptyCovered B)\n#print axioms covered\nend '+ns+'\n')
    (out/(prefix+'.lean')).write_text(''.join(lines))
