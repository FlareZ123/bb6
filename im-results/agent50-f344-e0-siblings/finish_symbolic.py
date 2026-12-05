#!/usr/bin/env python3
"""Close the exact preserved E0=0RB/0RC/0RD/0RF banks, not a resampled roster."""
import hashlib, json, shutil, subprocess, sys
from pathlib import Path
here = Path(__file__).resolve().parent
data, out, tools = map(lambda p: Path(p).resolve(), sys.argv[1:4])
move, prior, bound = sys.argv[4], Path(sys.argv[5]).resolve(), int(sys.argv[6])
cfg = data / (move + ".json")
c = json.loads(cfg.read_text())
assert c["move"] == move
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f, "sha256").hexdigest()
for f,h in c["sha256"].items(): assert sha(data/f) == h, f
for f,h in c["tool_sha256"].items(): assert sha(tools/f) == h, f
for module,_,_ in c["direct"].values(): assert (prior/(module+".lean")).is_file(), module
spec = {
    "0RB": ("remaining_learn.json", 14413, {
        "1446": ("ZeroRB1446", "1RB0RC0LA1RA1LD1RF1LE1LA0RB0LD0RE---"),
        "1624": ("ZeroRB1624", "1RB0RC0LA1RA1LD0RE1LE1LF0RB0LD---1LC")}),
    "0RC": ("remaining_learn.json", 14413, {
        "19496": ("ZeroRC19496", "1RB0RC0LA---1LD1RF1LE0LD0RC0LD1LF1RA")}),
    "0RD": ("remaining_home.json", 14413, {
        "2273": ("ZeroRD2273", "1RB0RC0LA---1LD1RD1LE1RA0RD0LF1RC0LF")}),
    "0RF": ("remaining_fresh.json", 22000, {
        "33200": ("ZeroRF33200", "1RB0RC0LA---1LD1RA1LE0RF0RF0LE1LC1RF")})
}
remaining_file, expected_bound, proofs = spec[move]
assert bound == expected_bound and bound >= c["bound"]
remaining = json.loads((data/remaining_file).read_text())
late = "1RB0RC0LA---1LD0LE1LE1LA0RF1LD1RA1RF"
expected = {i: table for i, (module, table) in proofs.items()}
if move == "0RF":
    expected["29270"] = late
assert remaining == expected, remaining
for i, (module, table) in proofs.items():
    assert i not in c["direct"]
    c["direct"][i] = [module, "BB6.Agent50"+module+".never", table]
if move == "0RF":
    tape, q, head = set(), 0, 0
    actions = [late[i:i+3] for i in range(0,36,3)]
    for n in range(21054):
        a = int(head in tape)
        tr = actions[2*q+a]
        if tr == "---": break
        if tr[0] == "1": tape.add(head)
        else: tape.discard(head)
        head += 1 if tr[1] == "R" else -1
        q = ord(tr[2])-65
    assert (n,q,a,tr) == (21053,1,1,"---")
    assert n+1+5 <= bound
    c.setdefault("late",{})["29270"] = [n,q,a,late]
c["bound"] = bound
cfg.write_text(json.dumps(c,indent=2)+"\n")
out.mkdir(parents=True,exist_ok=True)
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
subprocess.run([sys.executable,str(here.parent/"agent34-f344-f1rd"/"emit_late.py"),str(out),str(data),str(tools),str(cfg)],check=True)
(out/"root.txt").write_text(c["prefix"]+"\n")
print("SYMBOLIC_COMPLETE", move, "bound", bound, "exact remaining leaves", sorted(remaining), flush=True)
