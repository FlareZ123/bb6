#!/usr/bin/env python3
"""Allow only source-compatible packed branch revisions at a common join.

Generated branch proof sources may differ (e.g. smaller FAR certificates).
Every relevant copied/generated common proof input must be byte-identical.
The two explicitly reviewed preparation scripts differ only in additional
families; for 1LE/1RE both select the same modules and digest-pinned archives.
Other combinations still require exact preparation-script identity. The Lean
join still verifies every literal child equality and zero-frontier theorem.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
A12="im-results/agent12-raw46/"
A1="im-results/agent1-multiparent-cut/"
COMMON=[
 A12+"prepare_packed_raw46.sh",
 A1+"raw19-0la-0rd/MixedListCut.lean",
 *[A1+"Raw46_"+n+"Base.lean" for n in ("0Le","0Re","1La","1Le","1Ra","1Re")],
 *[A12+n+".lean" for n in ("Raw46Ternary","Raw46HardLE","Raw46HardRE",
    "Raw46E0BaseRefine","Raw46RootAt","Raw46ZeroRECounter","Raw46Hard0RE",
    "Raw46OneRACounters","Raw46Hard1RA")],
 A12+"generate_late_raw46.py",
]
# Exact Git blob IDs of reviewed legacy and extended family setup scripts.
# Their 1LE/1RE compile lists, dependency ZIP identities, LEAN_PATH ordering,
# and late-source generation commands coincide.
LEGACY_SETUP="2a60b989f9e22c15320609d78bccc3af9ebedcb2"
EXTENDED_SETUP="69a45c5fb5003479007100ed7712b050168a1e1c"
LEGACY_COMMON=[
 A1+"raw19-0la-0rd/MixedListCut.lean",
 *[A1+"Raw46_"+n+"Base.lean" for n in ("1Le","1Re")],
 *[A12+n+".lean" for n in ("Raw46Ternary","Raw46HardLE","Raw46HardRE",
    "Raw46E0BaseRefine","Raw46RootAt")],
 A12+"generate_late_raw46.py",
]
def git(*args):
 return subprocess.check_output(["git",*args],cwd=REPO)
def require(ok,msg):
 if not ok: raise RuntimeError(msg)
def main():
 a=argparse.ArgumentParser()
 a.add_argument("--root",type=Path,required=True)
 a.add_argument("--mv",required=True)
 a.add_argument("--selected",required=True)
 a.add_argument("--current",required=True)
 args=a.parse_args()
 current=args.current
 require(re.fullmatch(r"[0-9a-f]{40}",current) and git("rev-parse","HEAD").decode().strip()==current,
         "wrong current join source pin")
 selected=json.loads(args.selected)
 receipts=json.loads((args.root/"branch-receipts.json").read_text())
 expected={f"raw46-packed-{args.mv}-k{k}" for k in selected}
 require(set(receipts)==expected,"branch receipt roster mismatch")
 pins=set()
 for name,x in receipts.items():
  pin=x["source_ref"]
  require(re.fullmatch(r"[0-9a-f]{40}",pin),"invalid branch source pin")
  require((args.root/name/"source-ref.txt").read_text().strip()==pin,"branch source receipt mismatch")
  pins.add(pin)
 if pins=={current}:
  print("single exact source revision",current,flush=True)
  return
 for pin in sorted(pins-{current}):
  if subprocess.run(["git","cat-file","-e",pin+"^{commit}"],cwd=REPO,
                    stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
   subprocess.run(["git","fetch","--no-tags","--depth=1","origin",pin],cwd=REPO,check=True)
 setup={pin:git("rev-parse",f"{pin}:{A12}prepare_packed_raw46.sh").decode().strip()
        for pin in sorted(pins|{current})}
 if len(set(setup.values()))>1:
  require(args.mv in ("1LE","1RE") and set(setup.values())=={LEGACY_SETUP,EXTENDED_SETUP},
          "unreviewed preparation-script change")
  paths=LEGACY_COMMON
 else:
  paths=LEGACY_COMMON+[A12+"prepare_packed_raw46.sh"] if args.mv in ("1LE","1RE") else COMMON
 current_bytes={f:git("show",f"{current}:{f}") for f in paths}
 for pin in sorted(pins-{current}):
  for f,src in current_bytes.items():
   require(git("show",f"{pin}:{f}")==src,f"common proof input differs: {pin} {f}")
  print(f"PASS common proof identity at {pin}: {len(paths)} exact source inputs",flush=True)
 identity={f:hashlib.sha256(src).hexdigest() for f,src in sorted(current_bytes.items())}
 (args.root/"common-source-identities.json").write_text(json.dumps(
   {"join_source_ref":current,"branch_source_refs":sorted(pins),"inputs":identity,"setup_blobs":setup},
   indent=2,sort_keys=True)+"\n")
if __name__=="__main__":main()
