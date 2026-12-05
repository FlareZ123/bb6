#!/usr/bin/env python3
"""Resume the exact 0LD repair from its authenticated failed-job artifact.
The prior job's successful Lean modules are reused; the failed module and
all of its reverse dependency closure are discarded. No theorem changes.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, re, shutil, subprocess, zipfile
from recover_onere_zerold import ROOT, RUN, SOURCE, CHILD, BAD, api, digest, download

REPAIR_RUN = 47354163710
REPAIR_SOURCE = "727ec3a92c16b4cad154a78a65d94d3a8afb99b5"
REPAIR_ARTIFACT = 15853172291
REPAIR_DIGEST = "sha256:97c4966a77a52e56abe129c5c6c9f15c39af4d989e261ca779dd9dbc7bd1aa06"
FAILED = "Raw30OneREZeroLDTree621"

def archive_row(run, name):
    data = api(f"actions/runs/{run}/artifacts?per_page=100")
    assert data["total_count"] <= 100
    rows = [r for r in data["artifacts"] if r["name"] == name]
    assert len(rows) == 1
    return rows[0]

def main():
    old = api(f"actions/runs/{RUN}")
    assert old["status"] == "completed" and old["display_title"] == f"Raw30 parallel {CHILD} source={SOURCE}"
    prev = api(f"actions/runs/{REPAIR_RUN}")
    assert prev["status"] == "completed" and prev["conclusion"] == "failure"
    assert prev["display_title"] == f"Raw30 1RE 0LD repair source={REPAIR_SOURCE}"
    prep = archive_row(RUN,"raw30-prepared-dag")
    partial = archive_row(REPAIR_RUN,"raw30-packed-OneREZeroLD")
    assert prep["id"] == 15831535384
    assert partial["id"] == REPAIR_ARTIFACT and partial["digest"] == REPAIR_DIGEST
    dst = Path("/tmp/0ld-prepared.zip")
    download(prep,dst)
    tar = Path("/tmp/0ld-prepared.tar.zst")
    with zipfile.ZipFile(dst) as z:
        names = [x for x in z.namelist() if Path(x).name == "raw30-prepared.tar.zst"]
        assert len(names) == 1
        with z.open(names[0]) as src, tar.open("wb") as out:
            shutil.copyfileobj(src,out)
    dst.unlink()
    subprocess.run(["tar","--zstd","-xf",str(tar),"-C","/tmp"],check=True)
    tar.unlink()
    proof = ROOT/"proof"
    assert not list(proof.glob("*.olean"))
    dst = Path("/tmp/0ld-partial.zip")
    download(partial,dst)
    with zipfile.ZipFile(dst) as z:
        names = set(z.namelist())
        assert len(names) == len(z.namelist())
        for n in names:
            p = PurePosixPath(n)
            assert not p.is_absolute() and ".." not in p.parts
        receipt = json.loads(z.read("proof/repair-receipt.json"))
        merged = json.loads(z.read("proof/merged-shards.json"))
        assert receipt["original_run"] == RUN and receipt["original_source"] == SOURCE
        assert receipt["prepared_artifact"] == prep["id"] and receipt["prepared_digest"] == prep["digest"]
        assert receipt["missing_shards"] == sorted(BAD)
        original = merged["partition"]["source_sha256"]
        prior = {Path(x).stem for x in merged["modules"]}
        assert receipt["reused"] == len(prior)
        assert set(receipt["remaining_modules"]) == set(original)-prior
        changes = {r["module"]:r for r in receipt["source_changes"]}
        assert len(changes) == len(receipt["source_changes"]) and not (set(changes)&prior)
        # Reconstruct the authorized changes from original prepared source.
        for m,h in original.items():
            p = proof/(m+".lean")
            assert digest(p) == h, m
            src = p.read_text()
            if m not in prior:
                src = src.replace("BB6.Agent32Raw30OneREZeroLDR0.table","BB6.Agent32Raw30OneREZeroLDR0.tab")
                src = re.sub(r"(?m)^set_option maxRecDepth \d+$","set_option maxRecDepth 1000000",src)
            b = src.encode()
            h2 = hashlib.sha256(b).hexdigest()
            if h2 != h:
                assert changes[m]["old_sha256"] == h and changes[m]["new_sha256"] == h2, m
            else:
                assert m not in changes, m
            assert z.read("proof/"+m+".lean") == b, m
            p.write_bytes(b)
        for n in names:
            if n.endswith("/") or n.startswith("proof/"):
                continue
            p = ROOT/n
            # The prior job did not change the prepared base objects/sources.
            if p.is_file() and p.suffix in (".lean",".olean"):
                with z.open(n) as src:
                    assert hashlib.file_digest(src,"sha256").hexdigest() == digest(p), n
        available = {m for m in original if "proof/"+m+".olean" in names}
        assert prior <= available
        # The failure may leave a partial object; discard it and anything
        # that could import it. Require a dependency-closed remaining cache.
        usable = available-{FAILED}
        deps = {m:{l.split()[1] for l in (proof/(m+".lean")).read_text().splitlines() if l.startswith("import ")} & set(original) for m in original}
        while True:
            new = {m for m in usable if deps[m] <= usable}
            if new == usable:
                break
            usable = new
        assert prior <= usable
        for m in sorted(usable):
            with z.open("proof/"+m+".olean") as src, (proof/(m+".olean")).open("wb") as out:
                shutil.copyfileobj(src,out)
        for n in ("merged-shards.json","repair-receipt.json"):
            (proof/n).write_bytes(z.read("proof/"+n))
        (proof/"resume-receipt.json").write_text(json.dumps({
            "repair_run": REPAIR_RUN, "repair_artifact": REPAIR_ARTIFACT,
            "repair_digest": REPAIR_DIGEST, "source_count":len(original),
            "reused":len(usable),"discarded":sorted(available-usable),
            "remaining":sorted(set(original)-usable)
        },indent=2)+"\n")
        print(f"RESUME_READY reused={len(usable)} remaining={len(original)-len(usable)}",flush=True)
    dst.unlink()

if __name__ == "__main__":
    main()
