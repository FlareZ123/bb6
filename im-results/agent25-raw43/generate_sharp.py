"""Generate cheap reweighting proofs from the exact accepted E1LF source artifact."""
from pathlib import Path
import re
import sys
root=Path(sys.argv[1] if len(sys.argv)>1 else '.')
files=sorted(root.glob('Raw43B1LE_E1LFShard_root*.lean'),key=lambda p: (-p.stem.count('_'),p.stem))
assert len(files)==217, "Expected complete accepted E1LF source tree"
head='''import Raw43B1LE_E1LFData
import TightAuditWeight
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43B1LEE1LFSharp
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent25TightAudit
open BB6.Agent25Raw43B1LE_E1LF
'''
parts=[head]
for file in files:
    name=file.stem.split('Shard_')[1]
    src=file.read_text()
    imports=re.findall(r'^import Raw43B1LE_E1LFShard_(root\S*)$',src,re.M)
    if not imports:
        parts.append(f'theorem tw_{name} : tightAuditOK 11287 p_{name} t_{name} = true := by decide\n')
        continue
    assert len(imports)==24,(name,len(imports))
    m=re.search(r'^def t_'+name+r' : Audit := \.split (\d+) (\([^\n]+?\)) k_'+name+r'$',src,re.M)
    assert m,(name,src[-2000:])
    n,s=m.groups()
    parts.append(f'''theorem tw_{name} : tightAuditOK 11287 p_{name} t_{name} = true := by
  change (tightWeightOK 11287 p_{name} {n} {s} &&
    allMoves (fun mv => tightAuditOK 11287 (refine p_{name} {s} (some mv)) (k_{name} mv))) = true
  simp only [Bool.and_eq_true]
  refine ⟨by decide, allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
''')
    parts.extend(f'  · exact tw_{name}_{i:02d}\n' for q in range(6) for i in (q,q+6,q+12,q+18))
parts.append('''theorem all_completions : ∀ m, compatible p43child m → WeightedBound 11287 m :=
  (certifiedZip 11287 p43child t_root p43child_root p43child_nohalt
    (rebound 11287 11292 _ _ c_root tw_root)).sound
#print axioms tw_root
#print axioms all_completions
end BB6.Agent25Raw43B1LEE1LFSharp
''')
(root/'Raw43B1LEE1LFSharp.lean').write_text('\n'.join(parts))
print(len(files), 'shards',sum(len(x) for x in parts),'chars')
