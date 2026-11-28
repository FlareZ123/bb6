"""Reproduce Agent43's Raw54 finite periodic-stack certificates.
Discovery and generation are untrusted: compile every emitted Lean module
against the original TwoSidedAutomata and FARCheck closure.
"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent18-raw36-d112-far"))
from emit_periodic import mkpush, check, compress, blockpush
from emit_trace_learn import parse, emit

def decode(code):
    a = "0123456789abcdefghijklmno"
    slots = []
    for ch in code:
        v = a.index(ch)
        slots.append("---" if v == 24 else f"{v//2%2}{'R' if v%2 else 'L'}{chr(65+v//4)}")
    return "_".join("".join(slots[i:i+2]) for i in range(0,12,2))

def main(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    specs = (HERE / "specs.txt").read_text().splitlines()
    assert len(specs) == 176 and len(set(s[:12] for s in specs)) == 176
    rows = []
    for s in specs:
        assert len(s) == 15 and s[:12].count("o") == 1
        t = decode(s[:12])
        p,r,m = map(int,s[12:])
        f = mkpush([p],r,m,96)
        n,l,rr = check(parse(t),f,f,12000)
        rows.append((t,n,l,rr))
    assert rows == sorted(rows)
    for j in range(0,len(rows),4):
        mod = f"Raw54Agent43Periodic{j//4:02}"
        ns = "BB6.Agent43" + mod
        lines = ["import TwoSidedAutomata","import FARCheck","set_option maxRecDepth 100000","set_option maxHeartbeats 0",f"namespace {ns}","open BB6Coverage"]
        for i,(t,n,l,r) in enumerate(rows[j:j+4],j):
            lines.append(emit(i,t,l,r,n, None if j//4 in (0,1,2,3,4,5,6,8,9,10) else compress))
        lines.append("end " + ns)
        (out/(mod+".lean")).write_text("\n".join(lines)+"\n")
    for i, line in enumerate((HERE / "extra.txt").read_text().splitlines()):
        t, kind, *args = line.split()
        *params, expected = map(int, args)
        f = mkpush([params[0]],params[1],params[2],96) if kind == "p" else blockpush(*params,0)
        n,l,r = check(parse(t),f,f,16000)
        assert n == expected, (i,n,expected)
        mod = f"Raw54Agent43Extra{i:02}"
        ns = "BB6.Agent43" + mod
        lines = ["import TwoSidedAutomata","import FARCheck","set_option maxRecDepth 100000","set_option maxHeartbeats 0",f"namespace {ns}","open BB6Coverage"]
        lines.append(emit(i,t,l,r,n,compress))
        lines.append("end " + ns)
        (out/(mod+".lean")).write_text("\n".join(lines)+"\n")
    print("Generated",len(rows)+7,"candidate certificates in",len(rows)//4+7,"modules")

if __name__=="__main__":
    main(sys.argv[1])
