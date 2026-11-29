#!/usr/bin/env python3
"""Replace one large generated kid by a split of independently checked grandkids."""
from pathlib import Path
from collections import Counter
import sys
from emit_cover import read,render

def main():
 d,i,tsv,roster,out=sys.argv[1:]; i=int(i); out=Path(out)
 prefix=f'Raw17_0RC_1LA_0RD_{d}'; ns=f'BB6.Agent35{prefix}'; module=f'{prefix}Kid{i:02}'
 farNS='BB6.Agent35Raw17FAR' if d=='0RD' else f'BB6.Agent35Raw17FAR{d}'
 header=f'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut {farNS}\n'
 roster={line.split()[1]:f'f{int(line.split()[0]):02}' for line in Path(roster).read_text().splitlines()}
 root=read(iter(Path(tsv).read_text().splitlines()),(f'1RB0RD1RC0RC1LB1LA---{d}------------',4),roster,Counter())
 n,s,kids,c=root[2][i]; topmv=f'⟨{str(bool(i//12)).lower()},{str(bool((i%12)//6)).lower()},{i%6}⟩'; assert c==max(4,i%6+1)
 p=f'(child {topmv})'; valid=[]; names={}
 for q in range(min(c,5)+1):
  for w in range(2):
   for r in range(2):
    j=12*w+6*r+q; valid.append(j);mv=f'⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩';cc=max(c,q+1)
    name=f'sub{i:02}_{j:02}'; names[j]=name
    src=f'import {prefix}Base\n'+header+f'def {name} : Cut := {render(kids[j])}\n'
    src+=f'theorem {name}Checked : check 1000 (refine {p} {s} (some {mv})) {cc} {name} = true := by decide\nend {ns}\n'
    (out/f'{module}Sub{j:02}.lean').write_text(src)
 src=''.join(f'import {module}Sub{j:02}\n' for j in valid)+header
 src+=f'def subKids{i:02} : Move → Cut := byCutMove ['+','.join(names.get(j,'.unresolved') for j in range(24))+']\n'
 src+=f'def kid{i:02} : Cut := .split {n} {s} subKids{i:02}\n'
 src+=f'''theorem subKids{i:02}Checked (mv : Move) (hv : mv.next.val ≤ {c}) :
    check 1000 (refine {p} {s} (some mv)) (nextCut {c} mv) (subKids{i:02} mv) = true := by
  rcases mv with ⟨w,r,q⟩
  change q.val ≤ {c} at hv
  have hq : '''+' ∨ '.join(f'q = {q}' for q in range(min(c,5)+1))+' := by omega\n  rcases hq with '+'|'.join(['rfl']*(min(c,5)+1))+'\n  all_goals cases w <;> cases r\n'
 for q in range(min(c,5)+1):
  for j in (q,q+6,q+12,q+18):src+=f'  · exact {names[j]}Checked\n'
 src+=f'''theorem checked{i:02} : check 1000 {p} {c} kid{i:02} = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 {p} {n} {s} &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ {c} then check 1000 (refine {p} {s} (some mv)) (nextCut {c} mv) (subKids{i:02} mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  by_cases h : mv.next.val ≤ {c}
  · simp [h, subKids{i:02}Checked mv h]
  · simp [h]
theorem count{i:02} : (residuals {p} {c} kid{i:02}).length = 0 := by decide
#print axioms checked{i:02}
#print axioms count{i:02}
end {ns}
'''
 (out/f'{module}.lean').write_text(src)
if __name__=='__main__':main()
