"""Generate the three post-initialization invariants and exact leaf wrappers.
The proof checker establishes each finite prefix and every invariant row.
"""
from pathlib import Path
import sys
from generate_seeded_support import specialize_seed, BLOCK, DIR
import subprocess
sys.path.insert(0,str(BLOCK))
from generate_multi import generate

ROWS=[
    (7396,"1RB0LE_1RC0RF_1RD0LB_1LA1RA_0RC0LA_1RA---",2,1,1,1,2,"runs"),
    (8283,"1RB0LE_1RC1LF_1RD0RB_1LA1RA_0RC0LA_---0LC",4,2,4,2,4,"runs"),
    (6515,"1RB0LE_1RC0RB_1RD0RD_1LA1RA_---1LF_0LF1LD",5,2,2,3,2,"runs"),
]
# Tuple: id, table, width, seed suffix/runs, modulus, cap, actual runs, mode.
# 7396: local candidate (seed=500,width=2,r=1,mod=2,cap=2).
# 8283: local candidate (seed=500,width=4,r=2,mod=4,cap=2).
# 6515: local candidate (seed=500,width=5,r=3,mod=2,cap=2).
PARAMS={7396:(2,2,2,1),8283:(4,2,4,2),6515:(5,2,2,3)}

def main():
    subprocess.run([sys.executable,str(BLOCK/"specialize.py"),"4","5"],check=True)
    for w in (2,4,5): specialize_seed(w)
    imports=["import ZipThreeHoleAudit","import BlockFARBridge","import BlockFARBridge4","import BlockFARBridge5"]
    body=["set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace BB6.Agent15Raw140SeededLeaves","open BB6Coverage BB6.Agent31ThreeHole"]
    for i,table,*_ in ROWS:
        width,cap,mod,runs=PARAMS[i]
        name=f"A15Seeded{i}"
        generate(table,DIR,width=width,cap=cap,mod=mod,runs=runs,
                 name=name,left_mode="runs",minimize_left=True,seed_steps=500)
        imports.append("import "+name+"Proof")
        ns="BB6BlockFAR"+str(width)
        bridge="BB6BlockFAR" if width==2 else ns
        literal=table.replace("_","")
        codes=[24 if a=="---" else 4*(ord(a[2])-65)+2*int(a[0])+int(a[1]=="R") for a in (literal[j:j+3] for j in range(0,36,3))]
        body.append(f"""
namespace L{i}
def p : PartialMachine := FAR.fromCodes {codes}
theorem table_eq : {bridge}.partialTable {ns}.{name}.machine = p :=
  tableOK_sound _ _ (by decide)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply {bridge}.transfer_never {ns}.{name}.machine m
  · rwa [table_eq]
  · exact {ns}.{name}.never
#print axioms never
end L{i}
""")
    (DIR/"Raw140SeededLeaves.lean").write_text("\n".join(imports+body+["end BB6.Agent15Raw140SeededLeaves",""]))
if __name__=="__main__":
    main()
