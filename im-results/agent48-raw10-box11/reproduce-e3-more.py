#!/usr/bin/env python3
"""Expand fixed E0=3 recipes in the recovered Box11 work directory.
Usage: python reproduce-e3-more.py 1 10 17
Then compile each E3B{b}X*.lean, External, Shard*.lean and Cover, in that order.
"""
import base64,hashlib,json,re,subprocess,sys,zlib
from pathlib import Path
raw=zlib.decompress(base64.b64decode(Path("e3-more-source.json.zlib.b64").read_text()))
assert hashlib.sha256(raw).hexdigest()=="a2661efe6b503980620dd6fb52e4faab8a16b608972e06da765d980cb1175838"
for name,content in json.loads(raw).items():
    assert re.fullmatch(r"(?:solve_e3|blocksearch2|emit_width2|emit_external|emit_e3)\.py|e3b(?:1|10|17)-all2\.json",name)
    Path(name).write_text(content)
sweeps=zlib.decompress(base64.b64decode(Path("sweeps.json.zlib.b64").read_text()))
assert hashlib.sha256(sweeps).hexdigest()=="47a8425b8148adb8525c8e7035652e205e8c131376b5dca61abf24122ef75909"
Path("sweeps-good.json").write_bytes(sweeps)
bs=[int(x) for x in sys.argv[1:]] or [1,10,17]
expected={1:(55,"a6fbf078dfa02983dc456c350baba86155269fbbf2f748bcbf280523ba02ed83"),10:(86,"cf1c0b211a5014a156b49725c08231793c16c18021b06a20a4fb913676d7cb4e"),17:(50,"faf613dc638d7eb36809ebadf56d5b17ee1cb663b5789c44f88c2254ec6c85c3")}
assert all(b in expected for b in bs)
from scan import branch
from emit_width2 import emit
for b in bs:
    _,_,leaves=branch(b,3,200)
    Path(f"e3b{b}.json").write_text(json.dumps(leaves,separators=(",",":")))
    subprocess.run([sys.executable,"solve_e3.py",str(b)],check=True)
    for i,(t,params) in enumerate(json.loads(Path(f"e3b{b}-all2.json").read_text())):
        name=f"E3B{b}X{i}"
        Path(name+".lean").write_text(emit(t,params,name))
    subprocess.run([sys.executable,"emit_external.py",str(b)],check=True)
    subprocess.run([sys.executable,"emit_e3.py",str(b)],check=True)
    files=sorted(p for p in Path(".").glob(f"E3B{b}*.lean") if re.fullmatch(fr"E3B{b}(X\d+|External|Shard\d+|Cover)\.lean",p.name))
    h=hashlib.sha256()
    for p in files:h.update(p.name.encode()+b"\0"+p.read_bytes())
    assert (len(files),h.hexdigest())==expected[b],(b,len(files),h.hexdigest())
    print(b,len(files),h.hexdigest(),flush=True)
