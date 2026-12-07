#!/usr/bin/env python3
"""Consume the exact accepted OneREOneLA hard roster, without re-running expensive proofs.
All source and manifest bindings are reconstructed. The original source checker
has already accepted each proof; the receiving DAG binds each exact literal
against its typed theorem, and the final frozen-cut diff rejects any omission.
"""
import hashlib,json,os,re,subprocess,sys,zipfile
from pathlib import Path
repo="FlareZ123/bb6"
lean=os.environ.get("LEAN","lean")
rows=json.loads(Path("1LA.json").read_text())["rows"]
assert [r["i"] for r in rows]==list(range(104))
assert len({r["table"] for r in rows})==104
actual=[line.split()[1] for line in Path(sys.argv[1]).read_text().splitlines()]
assert sorted(actual)==sorted(r["table"] for r in rows)
blocks=[line.split() for line in Path("OneREOneLA-blocks.tsv").read_text().splitlines()]
assert len(blocks)==43
assert {b[0] for b in blocks}=={r["table"] for r in rows if "certificate" in r}
receipts=[]
for line in Path("onela-accepted.tsv").read_text().splitlines():
    if not line.strip() or line.startswith("#"):continue
    typ,j,aid,digest,run=line.split()
    assert typ in ("block-group","block-row","leaf-group")
    assert re.fullmatch(r"[0-9a-f]{64}",digest)
    receipts.append((typ,int(j),aid,digest,run))
assert len({(t,j) for t,j,*_ in receipts})==len(receipts)
assert {j for t,j,*_ in receipts if t=="leaf-group"}==set(range(13))
assert sorted(i for t,j,*_ in receipts if t.startswith("block-") for i in ([j] if t=="block-row" else range(j,43,9)))==list(range(43))
def api(p):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/{p}"]))
def artifact(aid,digest):
    p=Path("onela-"+aid+".zip")
    with p.open("wb") as out:
        subprocess.run(["gh","api",f"repos/{repo}/actions/artifacts/{aid}/zip"],stdout=out,check=True)
    assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
    return p
def compile_mod(m):
    subprocess.run([lean,"-s","262144","-o",m+".olean",m+".lean"],check=True)
def source_match(z,m):
    assert z.read(m+".lean")==Path(m+".lean").read_bytes(),m
def check_log(z,name,ns,thm):
    log=z.read(name+".log").decode()
    assert re.search(re.escape("'"+ns+"."+thm+"' depends on axioms: ")+r"\[propext, (Classical.choice, )?Quot.sound\]",log),name
    assert not re.search(r"sorryAx|native_decide|error:",log),name
def object_match(z,m):
    source_match(z,m)
    data=z.read(m+".olean")
    assert data,m
    Path(m+".olean").write_bytes(data)

# Recreate small common dependencies rather than recompiling the accepted leaves.
for m in ["SweepPumping","Raw45PadZipper","Raw30OneREOneLAR33","Raw30OneREOneLALateCore",
          "Raw30OneREOneLACounter","Raw30OneREOneLAR25","Raw30OneREOneLAR40",
          "Raw30OneREOneLAR41","Raw30OneREOneLAR67","Raw30OneREOneLAR95","PackedQuery"]:
    compile_mod(m)
# Exact accepted original R60 module, not an unchecked replacement.
p=artifact("16071679376","226ab4fc1cf7ad2745ba289c6317bb406aa23c0f03122e061a31dab19ad6f2df")
with zipfile.ZipFile(p) as z:
    object_match(z,"Raw30OneREOneLAR60")
p.unlink()
compile_mod("MaskMap")
for w in sorted({int(b[1]) for b in blocks}):
    subprocess.run(["python3","specialize.py",str(w)],check=True)
    for m in ["BlockMacro","BlockFAR","BlockFARBridge"]:
        compile_mod(m+str(w))
    for m in ["BlockPair","FastBlockPair"]:
        Path(m+str(w)+".lean").write_text(Path(m+".template.lean").read_text().replace("WIDTH",str(w)))
        compile_mod(m+str(w))
manifest={}
for typ,j,aid,digest,run in receipts:
    # Each artifact is pinned byte-for-byte, and all manifest entries must match
    # freshly generated exact source. Group artifacts may come from a partially
    # failed matrix, but only the complete accepted groups are listed.
    p=artifact(aid,digest)
    with zipfile.ZipFile(p) as z:
        got=z.read("manifest.tsv").decode().splitlines()
        if typ=="leaf-group":
            subprocess.run(["python3","emit_onere_1LA_leaves.py","1LA.json",str(j)],check=True)
            want=Path("expected.manifest").read_text().splitlines()
            assert got==want,(typ,j)
            if j==12:
                for m in ["Raw30OneREOneLAR39Macro","R39RepeatFeed","R39SymbolicSound","R39Machine"]:
                    object_match(z,m)
                check_log(z,"R39Machine","BB6.Agent32R39Machine","never")
            if 1<=j<=4:
                source_match(z,"PackedQuery")
            for line in want:
                table,m,ns,kind=line.split()
                check_log(z,m,ns,"cover")
                object_match(z,m)
                assert kind=="safe"
        else:
            ids=[j] if typ=="block-row" else list(range(j,43,9))
            want=[]
            for i in ids:
                table,w,l,r=blocks[i]
                name=f"OneREOneLABlock{i}";m="Raw30"+name;ns="BB6.Agent32"+m
                subprocess.run(["python3","block_pair_cert.py",table,w,l,r,name],check=True,
                               env={**os.environ,"FAST_BLOCK_PAIR":"1" if typ=="block-row" else "0"})
                check_log(z,name,ns,"never")
                object_match(z,m)
                want.append(f"{table} {m} {ns} never")
            assert got==want,(typ,j)
        for line in want:
            table=line.split()[0]
            assert table not in manifest,table
            manifest[table]=line
    p.unlink()
assert set(manifest)==set(actual)
with Path("extra-child.manifest").open("a") as out:
    out.write("".join(manifest[r["table"]]+"\n" for r in rows))
print("Consumed exact accepted OneREOneLA hard roster: 43 block + 15 manual + 46 late",flush=True)
