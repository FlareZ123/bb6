"""Generate the exact conditional 0LB ledger after replaying all four certificate banks."""
import base64,lzma,struct,hashlib,sys
from pathlib import Path
from replay_zero_lb_stack import ANCHORS,codes

def partial(c):
 return 'fromKey ['+','.join('none' if x==24 else f'some (some ⟨{str(x//12==1).lower()},{str(x%12>=6).lower()},{x%6}⟩)' for x in c)+']'

def emit(roster_path,G):
 raw=roster_path.read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d'
 roster=raw.decode().splitlines()
 G.mkdir(parents=True,exist_ok=True)
 mods=[('ZeroLBResidualBank','Raw54ZeroLBResidualBank','joinedKeys','joinedCovered 2000000')]
 def add(m,proof='covered 2000000'):
  mods.append((m,m,'keys',proof))
 for i in range(132):add(f'Raw54ZeroLBSweep{i:04d}')
 stackids=sorted(row[1] for row in struct.iter_unpack('<HBBBBB',lzma.decompress(base64.b64decode(ANCHORS))))
 for i in stackids:
  if i not in (125,137,147):add(f'Raw54ZeroLBStack{i:04d}')
 add('Raw54ZeroLBStack0125')
 for i in (137,147):add(f'Raw54ZeroLBPacked{i:04d}')
 for i in range(19):
  if i!=15:add(f'Raw54ZeroLBFinite{i:04d}','covered')
 for i in (13,98):add(f'Raw54ZeroLBMacro{i}','covered')
 assert len(mods)==299
 NS='BB6.Agent8Raw54.NextLBResidualLedger'
 s=['import Raw54SortedKeys\n'+''.join('import '+m[1]+'\n' for m in mods),'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+NS+'\nopen BB6Coverage BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys BB6.Agent13BlankDelay\n']
 for i,idx in enumerate([2273,2415]):s.append(f'def hole{i} : PartialMachine := {partial(codes(roster[idx]))}\n')
 keys=[m[0]+'.'+m[2] for m in mods]+['[key hole0]','[key hole1]']
 proof=[m[0]+'.'+m[3] for m in mods]+['consCovered h0 (emptyCovered 2000000)','consCovered h1 (emptyCovered 2000000)']
 def bal(xs,fn):
  if len(xs)==1:return xs[0]
  k=len(xs)//2;return fn(bal(xs[:k],fn),bal(xs[k:],fn))
 s.append('def keys : List (List (Option Transition)) := '+bal(keys,lambda a,b:f'({a} ++ {b})')+'\n')
 s.append('theorem coveredWith (h0 : Cover (WeightedBound 2000000) hole0) (h1 : Cover (WeightedBound 2000000) hole1) : CoveredKeys 2000000 keys := by\n  exact '+bal(proof,lambda a,b:f'(appendCovered ({a}) ({b}))')+'\n#print axioms coveredWith\nend '+NS+'\n')
 (G/'Raw54NextLBResidualLedger.lean').write_text(''.join(s))
 s=['import Raw54NextLBResidualLedger\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+NS+'\nopen BB6Coverage BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys\n']
 s.append('def census : List (List (Option Transition)) := [\n'+',\n'.join('key ('+partial(codes(t))+')' for t in roster)+'\n]\n')
 s.append('theorem exactRoster : sortedCodes census = sortedCodes keys := by decide +kernel\ntheorem censusCovered (h0 : Cover (WeightedBound 2000000) hole0) (h1 : Cover (WeightedBound 2000000) hole1) : CoveredKeys 2000000 census := sortedKeysCovered exactRoster (coveredWith h0 h1)\n#print axioms censusCovered\nend '+NS+'\n')
 (G/'Raw54LBExactRoster.lean').write_text(''.join(s))
 # Smaller alternative: avoid elaborating 30,912 individual Option constructor literals.
 s=['import Raw54NextLBResidualLedger\nimport Raw54FARChoice\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\nnamespace '+NS+'\nopen BB6Coverage BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys BB6.Agent8Raw54.FARChoice\n']
 s.append('def censusCodes : List (List Nat) := [\n'+',\n'.join(str(codes(t)) for t in roster)+'\n]\n')
 s.append('def compactCensus : List (List (Option Transition)) := censusCodes.map (List.map decodeChoice)\ntheorem exactRosterCompact : sortedCodes compactCensus = sortedCodes keys := by decide +kernel\ntheorem compactCensusCovered (h0 : Cover (WeightedBound 2000000) hole0) (h1 : Cover (WeightedBound 2000000) hole1) : CoveredKeys 2000000 compactCensus := sortedKeysCovered exactRosterCompact (coveredWith h0 h1)\n#print axioms compactCensusCovered\nend '+NS+'\n')
 (G/'Raw54LBCompactRoster.lean').write_text(''.join(s))
if __name__=='__main__':emit(Path(sys.argv[1]),Path(sys.argv[2]))
