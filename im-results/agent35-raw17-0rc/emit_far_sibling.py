from pathlib import Path
import sys
src=Path(__file__).parent
d1=sys.argv[1]
lines=sorted([line.split() for p in src.glob(f'far{d1}.*.out') for line in p.read_text().splitlines()],key=lambda x:int(x[1]))
assert all(l[0]=='HIT' for l in lines)
assert len(lines)==len((src/f'd1_{d1}.open').read_text().splitlines())
def fmt(xs):return '['+', '.join(map(str,xs))+']'
def codes(table):return [24 if t=='---' else 4*(ord(t[2])-65)+2*int(t[0])+int(t[1]=='R') for t in [table[i:i+3] for i in range(0,36,3)]]
s=f'''import FastFAR
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent35Raw17FAR{d1}
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
'''
for l in lines:
 i,table,d,rev=l[1:5];d=int(d);N=6*d+1;rev=int(rev);ix=l.index('MASK');iz=l.index('Z');dfa=list(map(int,l[6:ix]));rows=list(map(int,l[ix+1:iz]));z=int(l[iz+1]);name=f'f{int(i):02}';p=f'(reflectPartial {name})' if rev else name
 proof=f'exact reflectNever m ({name}Data.sound _ ({name}Data.fastValid_sound _ {name}Checked) (reflectTable m) (reflectCompatible _ m hm))' if rev else f'exact {name}Data.sound _ ({name}Data.fastValid_sound _ {name}Checked) m hm'
 s+=f'''
def {name} : PartialMachine := fromCodes {fmt(codes(table))}
def {name}Data : Data {d} := ⟨0,{fmt(dfa)},{fmt(rows[:N])},{fmt(rows[N:])},{z}⟩
theorem {name}Checked : {name}Data.fastValid {p} = true := by decide
theorem {name}Never (m : Machine) (hm : compatible {name} m) : NeverHalts m := by
  {proof}
theorem {name}Bound (m : Machine) (hm : compatible {name} m) : WeightedBound 1000 m := weighted_never 1000 m ({name}Never m hm)
#print axioms {name}Bound
'''
s+=f'end BB6.Agent35Raw17FAR{d1}\n'
Path(sys.argv[2]).write_text(s)
(src/f'residuals{d1}.txt').write_text(''.join(f'{l[1]} {l[2]}\n' for l in lines))
