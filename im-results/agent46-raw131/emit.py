import sys
from pathlib import Path

src=Path(sys.argv[1])
out=Path(sys.argv[2])
out.mkdir(parents=True,exist_ok=True)
lines=iter(src.read_text().splitlines())
far_lines=Path(__file__).with_name('far-leaves.tsv').read_text().splitlines()
far={line.split()[1]:f'f{i:02}' for i,line in enumerate(far_lines)}
assert len(far)==len(far_lines)
used=set()
def read(expected=None):
    table, *v = next(lines).split()
    cut,t,n,s,e,k,r,b=map(int,v)
    if expected is not None: assert (table,cut)==expected
    if t==0:
        if table in far:
            used.add(table)
            name='BB6.Agent46Raw131FAR.'+far[table]
            return f'.bounded {name} 1000 ({name}Bound 1000)'
        return ".unresolved"
    if t==2: return f".closed (.cycle {e} {k} {str(bool(r)).lower()} ({b}))"
    if t==3: return f".state {n}"
    slot=f"({s//2},{str(bool(s%2)).lower()})"
    if t==1: return f".closed (.last {n} {slot})"
    assert t==4 and table[3*s:3*s+3]=="---"
    kids=[".unresolved"]*24
    for q in range(min(cut,5)+1):
        for w in range(2):
            for r in range(2):
                i=12*w+6*r+q
                a=f"{w}{'R' if r else 'L'}{chr(65+q)}"
                child=table[:3*s]+a+table[3*s+3:]
                kids[i]=read((child,max(cut,q+1)))
    return (n,slot,kids)

def render(t):
    if isinstance(t,str):return t
    n,slot,kids=t
    return f".split {n} {slot} (byCutMove [\n"+",\n".join(map(render,kids))+"])"
n,slot,kids=read(("1RB---1RC---0RD---0LE---------------",5))
assert (n,slot)==(4,"(4,false)")
assert next(lines,None) is None
assert used==set(far),set(far)-used
header="""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
"""
for i,t in enumerate(kids):
    q,w,r=i%6,i//12,(i%12)//6
    mv=f"⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩"
    text="import Raw131Base\nimport Raw131FAR\n"+header+f"def kid{i:02} : Cut := "+render(t)+"\n"
    text+=f"theorem checked{i:02} : check 1000 (child {mv}) {max(5,q+1)} kid{i:02} = true := by decide\n"
    text+=f"theorem count{i:02} : (residuals (child {mv}) {max(5,q+1)} kid{i:02}).length = {render(t).count('.unresolved')} := by decide\n"
    text+="end BB6.Agent46Raw131\n"
    (out/f"Raw131Kid{i:02}.lean").write_text(text)
