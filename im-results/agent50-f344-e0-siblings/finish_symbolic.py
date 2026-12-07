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
    "0RA": ("unresolved.json", 14413, {}),
    "1RA": ("remaining_fresh.json", 14413, {
        "3450": ("OneRAAliases", "1RB0RC0LA1LB1LD1RA1LE1LA1RA0LF1LD---"),
        "10718": ("OneRAAliases", "1RB0RC0LA0LF1LD0RD1LE1RC1RA1LB0LA---"),
        "11784": ("OneRAAliases", "1RB0RC0LA---1LD0RD1LE1RF1RA0LF0RB0LE"),
        "11879": ("OneRAAliases", "1RB0RC0LA---1LD0RD1LE1RF1RA0LF1RB0LE"),
        "12307": ("OneRAAliases", "1RB0RC0LA---1LD0RD1LE1RC1RA1LF0LA0LB"),
        "23425": ("OneRAAliases", "1RB0RC0LA1LB1LD0LF1LE1LA1RA0LC0RE---"),
        "23450": ("OneRAAliases", "1RB0RC0LA1LB1LD0LF1LE0LE1RA0LC0RE---"),
        "25711": ("OneRAAliases", "1RB0RC0LA---1LD0RF1LE0LA1RA1LF1RC0LB"),
        "25991": ("OneRAAliases", "1RB0RC0LA---1LD0RF1LE1LD1RA1LF1RC0LB"),
        "26414": ("OneRAAliases", "1RB0RC0LA---1LD0RF1LE0LB1RA0LC0RD1LE"),
        "26415": ("OneRAAliases", "1RB0RC0LA---1LD0RF1LE0LB1RA0LC0RD0LF"),
        "34324": ("OneRAAliases", "1RB0RC0LA---1LD1RF1LE1RA1RA0LF1LD1LA")}),
    "1RC": ("remaining_fresh.json", 14413, {
        "3666": ("OneRC3666", "1RB0RC0LA0RB1LD1RA1LE---1RC0LF1LC1LE"),
        "5808": ("OneRC5808", "1RB0RC0LA0RD1LD0RB1LE0RD1RC0LF0LC---"),
        "5940": ("OneRC5940", "1RB0RC0LA0LE1LD0RB1LE0RD1RC0LF0LC---"),
        "8967": ("OneRC8967", "1RB0RC0LA1LD1LD1RB1LE0RD1RC0LF0LC---"),
        "16249": ("OneRC16249", "1RB0RC0LA0RF1LD1RD1LE1RA1RC0LE---0LD"),
        "16252": ("OneRC16252", "1RB0RC0LA0RF1LD1RD1LE1RA1RC0LE---1LE"),
        "16267": ("OneRC16267", "1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---0LC"),
        "16272": ("OneRC16272", "1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---0RD"),
        "16274": ("OneRC16274", "1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1RD"),
        "16276": ("OneRC16276", "1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1LE"),
        "16277": ("OneRC16277", "1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1RE"),
        "31007": ("OneRC31007", "1RB0RC0LA---1LD1RF1LE1RA1RC0LF1LD1LA"),
        "31308": ("OneRC31308", "1RB0RC0LA---1LD1RF1LE1LC1RC0LE1LE1RA"),
        "35139": ("OneRC35139", "1RB0RC0LA0RB1LD1RF1LE1RB1RC0LE---1RE")}),
    "1RB": ("remaining_fresh.json", 14413, {
        "2477": ("OneRB2477", "1RB0RC0LA1RA1LD0RC1LE---1RB0LF0LD1LB"),
        "12230": ("OneRB12230", "1RB0RC0LA1RC1LD1LF1LE1RF1RB0LC---0RB")}),
    "1RE": ("remaining_fresh.json", 14413, {
        "5218": ("OneRE5218PDS", "1RB0RC0LA---1LD1RD1LE1RA1RE0LF1RC0LF")}),
    "1LF": ("remaining_fresh.json", 14413, {
        "3882": ("OneLF3882", "1RB0RC0LA1RA1LD0RB1LE---1LF0LC1LA1LA"),
        "3885": ("OneLF3885", "1RB0RC0LA1RA1LD0RB1LE---1LF0LC1LA0RC"),
        "8080": ("OneLF8080", "1RB0RC0LA1RE1LD0RB1LE---1LF1LC1RA0LF"),
        "8228": ("OneLF8228PDS", "1RB0RC0LA0RA1LD1RB1LE---1LF0LD1RA1LB"),
        "10427": ("OneLF10427", "1RB0RC0LA---1LD0RE1LE1LC1LF0LD1RA1RF"),
        "11529": ("OneLF11529", "1RB0RC0LA---1LD0RF1LE0LD1LF1RE1RA0LD"),
        "27883": ("OneLF27883", "1RB0RC0LA---1LD0RF1LE0RA1LF0LD1RC0LE"),
        "34119": ("OneLF34119", "1RB0RC0LA---1LD0RE1LE0RF1LF0LE1RD1RA")}),
    "0LF": ("remaining_fresh.json", 14413, {
        "944": ("ZeroLF944", "1RB0RC0LA0RB1LD---1LE1LB0LF1LA0RA0LD"),
        "5240": ("ZeroLF5240", "1RB0RC0LA0RA1LD0RB1LE---0LF1LB1LA0LD"),
        "5271": ("ZeroLF5271", "1RB0RC0LA0RA1LD0RB1LE---0LF1LB1LA1LD"),
        "5522": ("ZeroLF5522", "1RB0RC0LA1RA1LD0RC1LE---0LF1RA1LA0LC"),
        "5598": ("ZeroLF5598", "1RB0RC0LA1RA1LD0RC1LE---0LF1RC1LA0LC"),
        "13914": ("ZeroLF13914", "1RB0RC0LA---1LD1RD1LE1RA0LF0LF1RC0LF")}),
    "1LA": ("remaining_fresh.json", 22000, {
        "17176": ("OneLA17176", "1RB0RC0LA1RD1LD0LE1LE0RD1LA1LF---0LA"),
        "17181": ("OneLA17181", "1RB0RC0LA1RD1LD0LE1LE0RD1LA1LF---1LD"),
        "26093": ("OneLA26093", "1RB0RC0LA0RF1LD1LE1LE---1LA0LC0RC1RF")}),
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
if move == "0RA":
    # The cancelled full-parent artifact retains the original unresolved roster
    # even after every row was classified. Recover the exact remaining set from
    # its accumulated direct and late proofs, checking the literal row identity.
    for i, t in list(remaining.items()):
        if i in c["direct"]:
            assert c["direct"][i][2] == t, (i,t)
            del remaining[i]
        elif i in c.get("late", {}):
            assert c["late"][i][3] == t, (i,t)
            del remaining[i]
late_specs = {
    "0RF": {"29270": (21053, 1, 1, "1RB0RC0LA---1LD0LE1LE1LA0RF1LD1RA1RF")},
    "1LA": {
        "5402": (14656, 5, 0, "1RB0RC0LA1RB1LD1RA1LE0LF1LA1LD---1RE"),
        "8244": (15434, 5, 0, "1RB0RC0LA0LC1LD1RA1LE0LF1LA1LD---1RE"),
        "8257": (15178, 5, 0, "1RB0RC0LA0LC1LD1RA1LE1LF1LA1LD---0RC")}
}
late = late_specs.get(move, {})
expected = {i: table for i, (module, table) in proofs.items()}
expected.update({i: row[3] for i, row in late.items()})
still_open = {
    "31101": "1RB0RC0LA---1LD1RF1LE0LD1RC0LA1RE1RA",
    "31337": "1RB0RC0LA---1LD1RF1LE0LD1RC1LE1RE1RA",
} if move == "1RC" else {}
bounded_specs = {
    "31342": ("OneRC31342", "BB6.Agent50OneRC31342.closed", "1RB0RC0LA---1LD1RF1LE1LD1RC1RE---1RA", 14413)
} if move == "1RC" else {}
expected_bounded = {i: row[2] for i,row in bounded_specs.items()}
assert set(expected_bounded).isdisjoint(still_open)

assert set(expected).isdisjoint(still_open)
assert remaining == {**expected, **expected_bounded, **still_open}, remaining
if bounded_specs:
    c.setdefault('bounded_direct', {}).update(bounded_specs)
    c['local_direct_imports'] = True
for i, (module, table) in proofs.items():
    assert i not in c["direct"]
    theorem = f"BB6.Agent50OneRAAliases.Leaf{i}.never" if move == "1RA" else "BB6.Agent50"+module+".never"
    c["direct"][i] = [module, theorem, table]
for i, (steps, expect_q, expect_a, table) in late.items():
    tape, q, head = set(), 0, 0
    actions = [table[i:i+3] for i in range(0,36,3)]
    for n in range(steps+1):
        a = int(head in tape)
        tr = actions[2*q+a]
        if tr == "---": break
        if tr[0] == "1": tape.add(head)
        else: tape.discard(head)
        head += 1 if tr[1] == "R" else -1
        q = ord(tr[2])-65
    assert (n,q,a,tr) == (steps,expect_q,expect_a,"---")
    assert n+1+5 <= bound
    c.setdefault("late",{})[i] = [n,q,a,table]
c["bound"] = bound
cfg.write_text(json.dumps(c,indent=2)+"\n")
out.mkdir(parents=True,exist_ok=True)
if move == "1LF":
    from emit_8228_pds import build
    build(out)
if move == "1RE":
    from emit_5218_pds import build
    build(out)
if move == "1RB":
    from emit_phase_pds import build
    build(out, ["OneRB2477", "OneRB12230"])
if move == "1RC":
    from emit_phase_pds import build
    build(out, [m for m,_ in proofs.values()] + ["OneRC313420LA","OneRC313420LC","OneRC313420LD","OneRC313420LE","OneRC313420LF","OneRC313420RA","OneRC313420RB","OneRC313420RC","OneRC313420RD","OneRC313420RE","OneRC313420RF","OneRC313421LA","OneRC313421LC","OneRC313421LD","OneRC313421LE","OneRC313421LF","OneRC313421RA","OneRC313421RB","OneRC313421RC","OneRC313421RD","OneRC313421RE","OneRC313421RF"])
    for witness in out.glob("*.witness.json"): shutil.copyfile(witness,data/witness.name)
if still_open:
    # Preserve the exact accepted leaf bank, adding only literal-table proofs.
    root=c["prefix"]+"SymbolicLeafBank"
    (out/(root+".lean")).write_text("".join("import "+v[0]+"\n" for v in list(c["direct"].values())+list(c.get("bounded_direct",{}).values()))+"\n"+"\n".join("#print axioms "+v[1] for v in list(c["direct"].values())+list(c.get("bounded_direct",{}).values()))+"\n")
    (out/"root.txt").write_text(root+"\n")
    (data/"remaining_symbolic.json").write_text(json.dumps(still_open,indent=2)+"\n")
    print("SYMBOLIC_PARTIAL",move,"new",sorted(proofs),"remaining",still_open,flush=True)
    sys.exit(0)
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
subprocess.run([sys.executable,str(here.parent/"agent34-f344-f1rd"/"emit_late.py"),str(out),str(data),str(tools),str(cfg)],check=True)
(out/"root.txt").write_text(c["prefix"]+"\n")
print("SYMBOLIC_COMPLETE", move, "bound", bound, "exact remaining leaves", sorted(remaining), flush=True)
