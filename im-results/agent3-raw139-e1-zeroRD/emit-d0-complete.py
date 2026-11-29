#!/usr/bin/env python3
"""Decode a fixed candidate bank; reconcile its exact ordered opens with replay.cpp.
Every candidate is checked by the existing original Lean emitter. The compact
bytes are an untrusted recipe selection, never a proof of nonhalting.
"""
import base64
import hashlib
import json
import pathlib
import sys
import zlib

import emit

CONTEXTS = [
    (1,1,1,False), (1,1,2,False), (1,2,1,False), (1,2,2,False),
    (1,3,2,False), (1,1,2,True), (1,1,3,True), (1,2,3,False),
    (2,1,2,False), (1,1,4,True), (1,1,3,False), (1,3,3,False),
    (2,2,2,False), (1,5,2,False), (1,1,5,True), (1,1,6,True),
    (1,2,4,False), (1,3,4,False), (1,5,4,False), (2,1,3,False),
]
QUICK = [
    [w,c,m,r,flip,phase]
    for w in (2,3)
    for flip in (False,True)
    for c,m,r,phase in CONTEXTS
]

def decode(fixture, data):
    assert fixture["maxd"] == 2 and fixture["limit"] in (140,180)
    assert data["counts"] == fixture["counts"], (data["counts"],fixture["counts"])
    opens = json.dumps(data["open"],separators=(",",":")).encode()
    assert hashlib.sha256(opens).hexdigest() == fixture["open_sha256"]
    packed = zlib.decompress(base64.b64decode(fixture["recipes_zlib_base64"],validate=True))
    assert hashlib.sha256(packed).hexdigest() == fixture["recipe_bytes_sha256"]
    assert len(packed) == len(data["open"])
    exceptions = json.loads(zlib.decompress(base64.b64decode(fixture["exceptions_zlib_base64"],validate=True)))
    assert set(exceptions) == {str(i) for i,b in enumerate(packed) if b == 255}
    recipes = {}
    for i,b in enumerate(packed):
        recipes[str(i)] = exceptions[str(i)] if b == 255 else ["block",QUICK[b]]
    assert max([data["counts"]["maxquery"]]+[r[1][0] for r in recipes.values() if r[0]=="last"])+6 == fixture["bound"]
    return recipes

def main():
    part, out = map(pathlib.Path,sys.argv[1:3])
    cap, code = map(int,sys.argv[3:5])
    fixture = json.loads(pathlib.Path(__file__).with_name("census-d0-complete-banks.json").read_text())[str(code)]
    suffix = {2:"OneLA",3:"OneRA",4:"ZeroLB",5:"ZeroRB",6:"OneLB",9:"ZeroRC",11:"OneRC",18:"OneLE",19:"OneRE",20:"ZeroLF"}[code]
    assert fixture["parent"] == [7,24,11,24,14,24,code,16,24,13,24,24]
    recipes = decode(fixture,json.loads(part.read_text()))
    rp = part.with_name("recipes.json")
    rp.write_text(json.dumps(recipes,separators=(",",":"))+"\n")
    emit.PARENT = fixture["parent"]
    emit.NS = "BB6.Agent3Raw139E1ZeroRDD0"+suffix
    emit.PREFIX = "A3E1ZeroRDD0"+suffix
    emit.main(part,rp,out,cap)

if __name__ == "__main__":
    main()
