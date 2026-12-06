#!/usr/bin/env python3
"""Replay and check only the named F22 residual; retain source and objects."""
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g
HERE=Path(__file__).resolve().parent
def main(i,src,inputs,out):
    base.fetch_pin("reuse",inputs)
    base.run("node",HERE/"replay_f22_hard.cjs",i,src)
    root=src/("F22Hard"+i+".lean")
    g.compile_sources([root],out,[src],base.bundle(inputs),
      g.PROV+[HERE/"replay_f22_hard.cjs",HERE/"f01_last_macro.cjs",HERE/"index_macro_certificate.cjs",HERE/"split_macro_certificate.cjs",Path(__file__)],
      ["BB6.Agent10F22Hard"+i+".cover"],jobs=4)
if __name__=="__main__":
    main(sys.argv[1],*(Path(x) for x in sys.argv[2:]))
