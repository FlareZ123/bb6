"""Emit the exact two-way literal-table membership check for the 95-child plan.
Run after prepare_transfer.py produced r49.open; uses accepted Progress95.
"""
from pathlib import Path
import sys
from prepare_transfer import ALL
def main(rows,out):
    rows=rows.read_text().splitlines()
    assert len(rows)==125
    s="""import Raw49Progress95
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7Raw49TransferRoster
open BB6Coverage BB6.Agent7Raw49Cut
def tableFrom (xs : List Nat) : PartialMachine := fun s =>
  let a := xs[2*s.1.val+s.2.toNat]!
  if a < 24 then some (some ⟨decide (12 ≤ a),decide (6 ≤ a % 12),⟨a % 6,Nat.mod_lt _ (by decide)⟩⟩) else none
def codes : List (Nat × List Nat) := [
"""
    for i in ALL:
        t=rows[i].replace('_','');parts=[t[j:j+3] for j in range(0,36,3)]
        code=[24 if p=='---' else 12*int(p[0])+6*(p[1]=='R')+ord(p[2])-65 for p in parts]
        s+=f'  ({i},{code}),\n'
    s=s.rstrip(',\n')+'\n]\n'
    s+="""def tables := codes.map (fun e => tableFrom e.2)
def hasTable (p : PartialMachine) := tables.any (equalTable p)
theorem exact_count : tables.length = 95 := by decide
theorem exact_coverage : BB6.Agent7Raw49Progress95.residuals.filter (fun e => !hasTable e.2) = [] := by decide
theorem exact_reverse : tables.all (fun p => BB6.Agent7Raw49Progress95.residuals.any (fun e => equalTable p e.2)) = true := by decide
#print axioms exact_coverage
#print axioms exact_reverse
end BB6.Agent7Raw49TransferRoster
"""
    out.write_text(s)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
