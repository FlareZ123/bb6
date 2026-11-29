"""Untrusted packed snapshots; each chunk and the final first hole are checked by Lean."""
from emit_far import codes,partial
def step(c,z):
 q,h,l,r=z;v=c[2*q+(l&1)];assert v<24
 w=v//12;q=v%6
 return (q,h+1,(r&1)+2*(w+2*(l>>1)),r>>1) if v%12>=6 else (q,h-1,l>>1,w+2*r)
def lit(z): return f'⟨{z[0]},({z[1]}),0x{z[2]:x},0x{z[3]:x}⟩'
def combine(seq):
 if len(seq)==1:return seq[0]
 m=len(seq)//2;a,n=combine(seq[:m]);b,k=combine(seq[m:]);return f'(PackedRun.join (a := {n}) (b := {k}) (n := {n+k}) (by decide) {a} {b})',n+k

def emit(table,n,out,name,B=100000,chunk=512):
 c=codes(table);slot=c.index(24);assert c.count(24)==1
 ns='BB6.Agent8Raw54.'+name
 s=f'import Raw54PackedRun\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.PackedAudit BB6.Agent8Raw54.PackedRun BB6.Agent48PrefixAudit BB6.Agent47PartialAudit\n-- {table}\ndef p : PartialMachine := {partial(c)}\ndef z0 : Cfg := PackedAudit.start\n'
 z=(0,0,0,0);parts=[];i=0
 for start in range(0,n,chunk):
  k=min(chunk,n-start);i+=1
  for _ in range(k):z=step(c,z)
  s+=f'def z{i} : Cfg := {lit(z)}\ntheorem h{i} : PackedAudit.run p {k} z{i-1} = some z{i} := by decide +kernel\n';parts.append((f'h{i}',k))
 assert 2*z[0]+(z[2]&1)==slot
 s+=f'theorem prefixRun : PackedAudit.run p {n} PackedAudit.start = some z{i} := {combine(parts)[0]}\ndef s : Slot := ({slot//2},{str(bool(slot%2)).lower()})\ntheorem hno : weightedTNFNoAssignedHalt p := by\n  intro s\n  rcases s with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel\ntheorem cover : Cover (WeightedBound {B}) p := lastCover (s := s) prefixRun (by decide +kernel) (by decide +kernel) (by decide +kernel) hno\ndef keys : List (List (Option Transition)) := [key p]\ntheorem covered : CoveredKeys {B} keys := consCovered cover (emptyCovered {B})\n#print axioms covered\nend {ns}\n'
 (out/(name+'.lean')).write_text(s)
