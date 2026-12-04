"""Emit the exact residual cut after installing accepted Raw30/1RE Covers.
Manifest: moveCode label artifact_id sha256 run_id bound. All accepted child roots
must export a weighted-bound Cover under their original namespace.
"""
import sys
from pathlib import Path
labels={0:'OneREZeroLA',2:'OneREOneLA',4:'OneREZeroLB',6:'OneREOneLB',10:'OneREOneLC',12:'OneREZeroLD',14:'OneREOneLD',15:'OneREOneRD',16:'OneREZeroLE',18:'OneREOneLE',20:'OneREZeroLF',21:'OneREZeroRF',22:'OneREOneLF',23:'OneREOneRF'}
accepted={}
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.strip() or line.startswith('#'):continue
    c,label,aid,digest,run,bound=line.split()
    c=int(c);assert c in labels and label==labels[c] and c not in accepted
    accepted[c]=(label,int(bound))
    assert int(bound)>=0
# Bound must dominate every installed child, including compressed long halters.
# Retain the old floor for the immediate cycle/growth cut and compatibility.
parent_bound=max([20000]+[b for _,b in accepted.values()])
remaining=sorted(set(labels)-set(accepted))
text=Path('Raw30OneREJoin.lean').read_text()
start=text.index('def cut : Cut :=')
end=text.index('\ndef frontier',start)
expr=text[start:end].strip().replace('def cut : Cut :=','def remainingCut : Cut :=')
rows=expr.splitlines()
assert len(rows)==25
for c,(label,bound) in sorted(accepted.items()):
    q,w,r=c//4,(c//2)%2,c%2
    i=12*w+6*r+q
    assert rows[i+1].strip().startswith('.unresolved')
    old=rows[i+1];tail=','
    rows[i+1]='  .bounded BB6.Agent32Raw30'+label+'.parent '+str(bound)+' BB6.Agent32Raw30'+label+'.cover'+tail
expr='\n'.join(rows)
def b(x):return str(bool(x)).lower()
def move(c):return f'⟨{b((c//2)%2)},{b(c%2)},{c//4}⟩'
mass=len(remaining)*25**6
o=['import Raw30OneREJoin']+['import Raw30'+l+'Root' for l,_ in accepted.values()]
o+=['set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace BB6.Agent32Raw30OneREJoin',
    'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent32FastCut',expr,
    'def remainingFrontier := residuals parent 5 remainingCut',
    'def remainingMoves : List Move := ['+','.join(map(move,remaining))+']',
    'def remainingCodes : List Nat := ['+','.join(map(str,remaining))+']',
    f'theorem remaining_checked : check {parent_bound} parent 5 remainingCut = true := by decide',
    'theorem remaining_exact : remainingFrontier = remainingMoves.map (fun mv => ([mv],refine parent (4,false) (some mv))) := rfl',
    'theorem remaining_codes_exact : remainingMoves.map moveCode = remainingCodes := rfl',
    f'theorem remaining_count : remainingFrontier.length = {len(remaining)} := by decide',
    f'theorem remaining_mass : openMass 7 5 remainingCut = {mass} := by decide',
    f'theorem cover_of_remaining (B : Nat) (hB : {parent_bound} ≤ B)',
    '    (hfront : ∀ c ∈ remainingCodes, ∀ m, compatible (child c) m → WeightedBound B m)',
    '    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by',
    f'  rcases BB6.Agent46CanonicalCut.sound {parent_bound} parent 5 remainingCut (by decide) parent_support parent_root parent_nohalt remaining_checked m (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩',
    '  · intro k d hk hd',
    '    exact Nat.le_trans (hb k d hk hd) hB',
    '  · change e ∈ remainingFrontier at he',
    '    rw [remaining_exact] at he',
    '    rcases List.mem_map.mp he with ⟨mv,hmem,rfl⟩',
    '    apply safe_quotient _ _ m hq',
    '    · exact refine_preserves_firstOne parent (4,false) (some mv) (by decide) parent_root',
    '    · rw [← child_refine]',
    '      apply hfront',
    '      rw [← remaining_codes_exact]',
    '      exact List.mem_map.mpr ⟨mv,hmem,rfl⟩',
    '#print axioms cover_of_remaining']
if not remaining:
    o += [f'theorem cover (m : Machine) (hm : compatible parent m) : WeightedBound {parent_bound} m := by',
          f'  apply cover_of_remaining {parent_bound} (by decide) _ m hm',
          '  intro c hc',
          '  simp [remainingCodes] at hc',
          '#print axioms cover']
o+=['end BB6.Agent32Raw30OneREJoin']
Path('Raw30OneRERemaining.lean').write_text('\n'.join(o)+'\n')
print('remaining',remaining,'literal mass',mass,'weighted bound',parent_bound)
