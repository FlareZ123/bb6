"""Generate the exact 671-key residual theorem from the original audit tree.
Usage: python Raw54ResidualLedgerGen.py tree.json OUTPUT.lean
The roster equality is checked in Lean, not assumed from discovery.
"""
import json,sys
from pathlib import Path
from Raw54OneRDFARBankGen import codes,partial
def emit(tree,out):
    p=codes('1RB---_1RC---_0RD---_1LD0LE_---1RD_------')
    t=json.loads(tree.read_text()); res=[]
    def walk(t,p):
        if t[0]=='open': res.append(p)
        elif t[0]=='split':
            s=t[2]
            for v,k in enumerate(t[3]): walk(k,p[:s]+[v]+p[s+1:])
    walk(t,p)
    assert len(res)==671 and len(set(map(tuple,res)))==671
    s='''import Raw54SortedKeys
import Raw54OneRDFARBank
import Raw54OneRDLassoBank
import Raw54SymbolicJoin
import Raw54TwoHoleGrowth
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ResidualLedger
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys
'''
    s+='def keys : List (List (Option Transition)) := [\n'+',\n'.join('  key ('+partial(p)+')' for p in res)+']\n'
    s+='''def joined := BB6.Agent8Raw54.OneRDFARBank.keys ++ BB6.Agent8Raw54.OneRDLassoBank.keys ++ BB6.Agent8Raw54.SymbolicJoin.keys ++ [key BB6.Agent8Raw54.TwoHoleGrowth.table]
theorem exactRoster : sortedCodes keys = sortedCodes joined := by decide +kernel
theorem count : keys.length = 671 := by decide +kernel
theorem covered : CoveredKeys 100000 keys :=
  sortedKeysCovered exactRoster (appendCovered (appendCovered (appendCovered BB6.Agent8Raw54.OneRDFARBank.covered BB6.Agent8Raw54.OneRDLassoBank.covered) BB6.Agent8Raw54.SymbolicJoin.covered)
    (consCovered (liftCover (by decide) BB6.Agent8Raw54.TwoHoleGrowth.cover) (emptyCovered 100000)))
#print axioms exactRoster
#print axioms covered
end BB6.Agent8Raw54.ResidualLedger
'''
    out.write_text(s)
if __name__=='__main__': emit(Path(sys.argv[1]),Path(sys.argv[2]))
