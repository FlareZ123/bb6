"""Generate the F368 concrete double-marker and valuation-4666 proof.

Run in this directory: python f368_witness_gen.py
This writes F368MarkerWitness.lean; compile its original-source import
closure using Lean 4.36.0-rc2.  No native_decide or external checker trust.
The generated proof is about 2.8 MB.  All supplied quotient certificates
and all 80 suffix rules are checked by Lean.
"""
from pathlib import Path
from f368_dyadic import AA, C, V, scanP, suffix_rule

N = 4665
CHUNK = 32
P, s = 1, AA
rules = {}
entries = []
states = [(P, s)]
for j in range(N):
    p, Q = scanP(P)
    rule, raw = suffix_rule(s, p)
    assert rule is not None, (j, raw)
    m, v, t = rule
    k = (s, p)
    if k not in rules:
        rules[k] = (len(rules), raw[1], m, v, t)
    entries.append((rules[k][0], Q))
    P, s = (Q << m) ^ v, t
    states.append((P, s))
assert len(rules) == 80
assert P.bit_length() - 1 == 4479
assert s == C + V * 6 + C + AA
print("N", N, "rules", len(rules), "endpoint suffix", s, "degree", P.bit_length() - 1)

def bl(x):
    return "[" + ",".join("true" if b == "1" else "false" for b in x) + "]"

with Path(__file__).with_name("F368MarkerWitness.lean").open("w", encoding="utf-8", newline="\n") as f:
    f.write("""import F368TraceChecker
namespace F368
namespace MarkerWitness
open NestedFatal (word)
open ValuationHazard (AA InnerPath)
open TraceChecker
set_option maxRecDepth 32768
set_option maxHeartbeats 0
""")
    for (s, p), (i, n, m, v, t) in rules.items():
        v = bin(v)[2:].zfill(m) if m else ""
        f.write(f"def r{i} : Rule := ⟨{bl(s)},{str(bool(p)).lower()},{bl(v)},{bl(t)},{n},by intro r; rfl⟩\n")
    f.write("def rules : Array Rule := #[" + ",".join("r"+str(i) for i in range(len(rules))) + "]\n")
    for i, a in enumerate(range(0, N, CHUNK)):
        b = min(N, a + CHUNK)
        P, s = states[a]
        Q, t = states[b]
        f.write(f"def c{i} : List (Nat × Nat) := [" + ",".join(f"({idx},{hex(q)})" for idx, q in entries[a:b]) + "]\n")
        f.write(f"theorem h{i} : check rules c{i} {hex(P)} {bl(s)} = some ({hex(Q)},{bl(t)}) := by decide\n")
    count = (N + CHUNK - 1) // CHUNK
    f.write("theorem marker_witness : ∃ w, InnerPath 4665 AA (word w (pre NestedFatal.C (word [true,true,true,true,true,true] (pre NestedFatal.C AA)))) := by\n")
    for i in range(count):
        w = "[]" if i == 0 else f"w{i-1}"
        h = "rfl" if i == 0 else f"hcode{i-1}"
        f.write(f"  obtain ⟨w{i},hcode{i},hp{i}⟩ := check_sound rules c{i} _ _ _ _ h{i} {w} {h}\n")
        if i:
            f.write(f"  have acc{i} := path_append " + ("hp0" if i == 1 else f"acc{i-1}") + f" hp{i}\n")
    f.write(f"  exact ⟨w{count-1},acc{count-1}⟩\n")
    f.write("theorem valuation4666_halts (w : List Bool) (H : Nat) (hw : polyWord w = mulXPow 4666 H) (hodd : polyParity H = true) : ∃ n, run n (a (word w AA) blank) = none := by\n")
    f.write("  obtain ⟨u,hu⟩ := marker_witness\n")
    f.write("  exact ValuationHazard.valuation_hazard 4665 u [true,true,true,true,true,true] w AA H hu hw hodd\n")
    f.write("#print axioms marker_witness\n#print axioms valuation4666_halts\n")
    f.write("end MarkerWitness\nend F368\n")
