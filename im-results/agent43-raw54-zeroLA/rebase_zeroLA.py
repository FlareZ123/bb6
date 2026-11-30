#!/usr/bin/env python3
"""Rebuild one drifted child against the old accepted state-checker closure.
Every imported object is accepted only via the existing exact identity checks.
The original child theorem is the output root; the anchor is not a new proof."""
import json,sys
from pathlib import Path
import compose_zeroLA as cz

def main():
    assert len(sys.argv)==5
    move=sys.argv[1]
    inputs,merged,work=map(lambda x:Path(x).resolve(),sys.argv[2:])
    runs={"0LA":"46212976979",move:{
        "1RB":"46244202033","1RA":"46300689735",
        "0LF":"46302957263","0RA":"46263682783"}[move]}
    cz.merge(inputs,runs,merged,anchor_override="0LA")
    for src in merged.rglob("*.lean"):
        cz.lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)]=str(src)
    mod=cz.module(move)
    cz.lc.compile_closure(roots=[merged/(mod+".lean")], workdir=work,
        jobs=3,lean="lean",extra_source_roots=[merged],
        manifest_path=work/"manifest.json",label="Raw54 zero-LA rebased "+move,
        theorem=cz.NS+mod+".bound",
        parent_table=cz.PARENT.replace("---0LA",move+"0LA"),
        weighted_bound=100000,artifact_name="raw54-zero-la-"+move,
        provenance_inputs=[Path(__file__),Path(cz.__file__)],
        precompiled_manifest_path=merged/"manifest.json",precompiled_dir=merged)
if __name__=="__main__":
    main()
