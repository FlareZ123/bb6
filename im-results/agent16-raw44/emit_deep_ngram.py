#!/usr/bin/env python3
"""Reconstruct the six deeper finite-window nonhalting certificates."""
import json
import subprocess
import sys
from pathlib import Path
from emit_canonical import from_codes, trie, mask

HERE = Path(__file__).resolve().parent
TABLES = [
    ("0RB", 1, 12, "1RB1LE_1RC0RB_0RD0LA_1LD1LB_1LF1LB_1LA---"),
    ("0RB", 2, 10, "1RB1LE_1RC0RB_0RD0LA_1LD1LB_1LF1LD_1LA---"),
    ("0RB", 7, 13, "1RB0LC_1RC0RB_0RD0LE_1LD1LB_1LF1LE_1LA---"),
    ("0RB", 121, 9, "1RB0LA_1RC0RB_0RD1RE_1LD1LB_0RF1LA_0RB---"),
    ("0RB", 122, 9, "1RB0LA_1RC0RB_0RD1RE_1LD1LB_1RF1LA_1LB---"),
    ("1LC", 21, 14, "1RB---_1RC1LC_0RD0RE_1LD1LB_1RA0LF_0LB---"),
]

def main():
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    for b, i, k, t in TABLES:
        raw = subprocess.check_output(["node", "-e",
            "const s=require(process.argv[1]);const p=process.argv[2].replaceAll('_','').match(/.../g).map(s.enc);console.log(JSON.stringify(s.ngram(p,Number(process.argv[3]),2000000)))",
            str(HERE / "canonical_search.cjs"), t, str(k)])
        result = json.loads(raw)
        if not result["ok"]:
            raise RuntimeError(f"no certificate: {t}")
        edges, ids = result["edges"], result["ids"]
        K = 2**k
        rows = [[] for _ in range(12)]
        for a in ids:
            rows[a//(K*K)].append(a%(K*K))
        name = f"Raw44DeepNG{b}{i}"
        s = f'''import NGramCertificate
import FARCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent16{name}
open BB6Coverage BB6.Agent1NGram
-- {t}
def table : PartialMachine := {from_codes(t)}
def cert : Cert := ⟨{k-1}, {mask(edges[0])}, {mask(edges[1])}, #[{", ".join(map(trie,rows))}]⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent1NGram.never table cert checked m hm
#print axioms never
end BB6.Agent16{name}
'''
        (dest / (name + ".lean")).write_text(s)
        print(name, len(ids))

if __name__ == "__main__":
    main()
