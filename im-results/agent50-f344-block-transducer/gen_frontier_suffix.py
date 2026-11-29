#!/usr/bin/env python3
"""Build the exact frontier-to-pump proof, independently of the blank anchor.

Reuse the existing endpoint generators, with strictly checked changes to
the starting proposition and imports. All resulting Lean modules must be
compiled and axiom-audited. No fabricated reachability witness is introduced.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FRONTIER = "ent B 6 (sixes 9 ++ false::Phase0.initialBits) []"


def generate(script, *args):
    subprocess.run([sys.executable, str(HERE / script), *map(str, args)], check=True)


def replace_exact(s, old, new, count=1):
    if s.count(old) != count:
        raise ValueError(f"unexpected occurrence count for {old!r}: {s.count(old)} != {count}")
    return s.replace(old, new)


def convert(path, edits):
    s = path.read_text()
    for old, new, count in edits:
        s = replace_exact(s, old, new, count)
    path.write_text(s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("bridge0_dag", type=Path)
    ap.add_argument("bridge0_metadata", type=Path)
    ap.add_argument("pump_entry_dag", type=Path)
    ap.add_argument("pump_entry_metadata", type=Path)
    args = ap.parse_args()
    d = args.output
    d.mkdir(parents=True, exist_ok=True)
    for p in range(4):
        if not (d / f"Phase{p}Calls.lean").is_file():
            raise SystemExit(f"missing Phase{p}Calls")
    for p in (1, 2):
        if not (d / f"Bridge{p}Endpoint.lean").is_file():
            raise SystemExit(f"missing Bridge{p}Endpoint")

    p0 = d / "FrontierPhase0.lean"
    generate("gen_blank_phase0.py", d / "Phase0Calls.lean", p0)
    convert(p0, [
        ("import AnchorEndpoint\n", "import BlankPadding\n", 1),
        ("def phase0_preEvent", f"def frontier0 : Z0 := {FRONTIER}\n\ndef phase0_preEvent", 1),
        ("EqExec ⟨0,[],[]⟩", "EqExec frontier0", 1),
        ("exact eqExec_compose anchor_entry\n    (exec_eq ", "exact exec_eq ", 1),
        (" [])))", " []) )", 1),
        ("blank_to_phase0_preEvent", "frontier_to_phase0_preEvent", 2),
    ])

    p1 = d / "Bridge0Local.lean"
    generate("gen_bridge0_endpoint.py", args.bridge0_dag, args.bridge0_metadata,
             d / "Phase1Calls.lean", p1)
    convert(p1, [
        ("import BlankPhase0", "import FrontierPhase0", 1),
        ("EqExec ⟨0,[],[]⟩", "EqExec frontier0", 1),
        ("blank_to_phase0_preEvent", "frontier_to_phase0_preEvent", 1),
        ("blank_to_phase1_preEvent", "frontier_to_phase1_preEvent", 2),
    ])

    p2 = d / "FrontierPhase2.lean"
    generate("gen_blank_phase2.py", d / "Phase2Calls.lean", p2)
    convert(p2, [
        ("import Bridge0Endpoint", "import Bridge0Local", 1),
        ("EqExec ⟨0,[],[]⟩", "EqExec frontier0", 1),
        ("blank_to_phase1_preEvent", "frontier_to_phase1_preEvent", 1),
        ("blank_to_phase2_preEvent", "frontier_to_phase2_preEvent", 2),
    ])

    p3 = d / "FrontierPhase3.lean"
    generate("gen_blank_phase3.py", d / "Phase3Calls.lean", p3)
    convert(p3, [
        ("import BlankPhase2", "import FrontierPhase2", 1),
        ("EqExec ⟨0,[],[]⟩", "EqExec frontier0", 1),
        ("blank_to_phase2_preEvent", "frontier_to_phase2_preEvent", 1),
        ("blank_to_phase3_preEvent", "frontier_to_phase3_preEvent", 2),
    ])

    pump = d / "F344Suffix.lean"
    generate("gen_pump_entry_endpoint.py", args.pump_entry_dag,
             args.pump_entry_metadata, d / "Phase3Calls.lean", pump)
    convert(pump, [
        ("import BlankPhase3", "import FrontierPhase3", 1),
        ("EqExec ⟨0,[],[]⟩ (pumpFamily", "EqExec frontier0 (pumpFamily", 1),
        ("blank_to_phase3_preEvent", "frontier_to_phase3_preEvent", 1),
        ("blank_to_pump", "frontier_to_pump", 3),
        ("theorem f344_never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  f344_never_of_entry entryPumpTail frontier_to_pump m hm",
         "theorem f344_never_from_frontier (h : EqExec ⟨0,[],[]⟩ frontier0)\n    (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  f344_never_of_entry entryPumpTail (eqExec_compose h frontier_to_pump) m hm", 1),
        ("#print axioms f344_never\n", "#print axioms f344_never_from_frontier\n", 1),
    ])

    # No suffix module can import the missing anchor or a blank-prefix module.
    for path in (p0, p1, p2, p3, pump):
        imports = re.findall(r"^import (\S+)", path.read_text(), re.M)
        if any(x == "AnchorEndpoint" or x.startswith("BlankPhase") for x in imports):
            raise RuntimeError(f"anchor dependency survived in {path}")
    print("Generated exact frontier-to-pump and conditional nonhalting proof.")


if __name__ == "__main__":
    main()
