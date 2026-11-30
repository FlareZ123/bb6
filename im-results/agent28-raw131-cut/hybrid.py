from pathlib import Path
import sys,re
base,graft,deep,out=map(Path,sys.argv[1:5]);selected={int(i) for i in sys.argv[5:]};out.mkdir(parents=True,exist_ok=True)
stats={int(i):(int(c),int(m)) for i,_,c,m in [l.split() for l in (deep/'stats.tsv').read_text().splitlines() if not l.startswith('TOTAL')]}
# Only explicitly listed kernel-checked depth-four children replace the
# existing checked depth-three graft children.
name={i:f'BB6.Agent28Raw131{"Depth4" if i in selected else "Graft"}' for i in range(24)}
def kid(i):return name[i]+f'.kid{i:02d}'
def count(i):return name[i]+f'.count{i:02d}'
def mass(i):return name[i]+f'.mass{i:02d}' if i in selected else f'massGraft{i:02d}'
def mv(i):return f'⟨{str(bool(i//12)).lower()},{str(bool(i%12//6)).lower()},{i%6}⟩'
def cut(i):return max(5,i%6+1)
counts={};masses={}
for i in range(24):
    if i in selected:counts[i],masses[i]=stats[i]
    else:
        s=(graft/f'Raw131GraftKid{i:02d}.lean').read_text();c=int(re.search(r'\.length = (\d+) := by decide',s).group(1));counts[i]=c;masses[i]=c*25**5
src=(base/'Raw131.lean').read_text();src=src.replace('import Raw131Kid','import Raw131GraftKid').replace('namespace BB6.Agent46Raw131\n','namespace BB6.Agent28Raw131Hybrid\nopen BB6.Agent46Raw131\n').replace('end BB6.Agent46Raw131','end BB6.Agent28Raw131Hybrid')
for i in range(24):
    if i in selected:src=src.replace(f'import Raw131GraftKid{i:02d}',f'import Raw131Depth4Kid{i:02d}')
    src=re.sub(rf'\bkid{i:02d}\b',kid(i),src)
    src=re.sub(rf'\bchecked{i:02d}\b',name[i]+f'.checked{i:02d}',src)
# Use per-child count and mass proofs to avoid reducing the entire tree.
order=[12*w+6*r+q for q in range(6) for w in range(2) for r in range(2)]
count_proof='theorem frontier_count : frontier.length = '+str(sum(counts.values()))+' := by\n  unfold frontier parentCut\n  rw [residuals, List.length_flatMap]\n  simp only [List.length_map]\n  change ['+', '.join(f'(residuals (child {mv(i)}) {cut(i)} {kid(i)}).length' for i in order)+'].sum = '+str(sum(counts.values()))+'\n  rw ['+', '.join(count(i) for i in range(24))+']\n  decide'
mass_proofs='\n'.join(f'theorem massGraft{i:02d} : openMass 7 {cut(i)} {kid(i)} = {masses[i]} := by decide' for i in range(24) if i not in selected)
mass_proof='theorem frontier_mass : openMass 8 5 parentCut = '+str(sum(masses.values()))+' := by\n  change 0'+''.join(f' + 1 * openMass 7 {cut(i)} {kid(i)}' for i in order)+' = '+str(sum(masses.values()))+'\n  rw ['+', '.join(mass(i) for i in range(24))+']\n  decide'
src=re.sub(r'theorem frontier_count[^\n]*',count_proof,src);src=re.sub(r'theorem frontier_mass[^\n]*',mass_proofs+'\n'+mass_proof,src)
(out/'Raw131Hybrid.lean').write_text(src)
print('Selected',sorted(selected),'residuals',sum(counts.values()),'mass',sum(masses.values()))
