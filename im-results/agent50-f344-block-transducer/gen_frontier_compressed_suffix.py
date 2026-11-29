#!/usr/bin/env python3
"""Compose the exact F344 frontier suffix from a cropped bridge-zero proof
and the independently source-checked compressed pump-entry certificate.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def generate(script, *args):
    subprocess.run(
        [sys.executable, str(HERE / script), *map(str, args)],
        check=True,
    )


def replace_exact(source, old, new, count=1):
    found = source.count(old)
    if found != count:
        raise SystemExit(f"expected {count} occurrences of {old!r}, found {found}")
    return source.replace(old, new)


def convert(path, edits):
    source = path.read_text()
    for old, new, count in edits:
        source = replace_exact(source, old, new, count)
    path.write_text(source)


def final_path_name(path):
    names = re.findall(
        r"^#print axioms ([A-Za-z_][A-Za-z0-9_]*)$",
        path.read_text(),
        re.M,
    )
    if not names:
        raise SystemExit(f"{path} has no final #print axioms theorem")
    return names[-1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("cropped_bridge0_source", type=Path)
    args = parser.parse_args()
    d = args.output
    d.mkdir(parents=True, exist_ok=True)

    required = [
        "Phase0Calls.lean",
        "Phase1Calls.lean",
        "Phase2Calls.lean",
        "Phase3Calls.lean",
        "PhasePrefixes.lean",
        "Bridge1Endpoint.lean",
        "Bridge2Endpoint.lean",
        "CroppedBridge0Endpoint.lean",
        "CompressedPumpEntryInterface.lean",
        "HierPumpAccepted.lean",
    ]
    missing = [name for name in required if not (d / name).is_file()]
    if missing:
        raise SystemExit(f"missing source inputs: {missing}")

    # Rebase only the blank-to-phase-zero edge. The finite phase-0 path itself
    # is unchanged, and the new frontier is the exact Canonical37 residual.
    p0 = d / "FrontierPhase0.lean"
    generate("gen_blank_phase0.py", d / "Phase0Calls.lean", p0)
    convert(p0, [
        ("import AnchorEndpoint\n", "import BlankPadding\n", 1),
        (
            "def phase0_preEvent",
            "def frontier0 : Z0 := ent B 6 (sixes 9 ++ false::Phase0.initialBits) []\n\ndef phase0_preEvent",
            1,
        ),
        ("EqExec ⟨0,[],[]⟩", "EqExec frontier0", 1),
        ("exact eqExec_compose anchor_entry\n    (exec_eq ", "exact exec_eq ", 1),
        (" [])))", " []))", 1),
        ("blank_to_phase0_preEvent", "frontier_to_phase0_preEvent", 2),
    ])

    # The cropped bridge has arbitrary unchanged exterior tails and only a
    # 512-cell checked window. Reuse FrontierPhase0's phase-0 event definition
    # and add the exact phase-1 controller prefix to expose the same interface
    # as the original bridge-zero generator.
    phase1_name = final_path_name(d / "Phase1Calls.lean")
    bridge0 = args.cropped_bridge0_source.read_text()
    bridge0 = replace_exact(
        bridge0, "import Phase0Calls\n", "import FrontierPhase0\n", 1
    )
    bridge0 = replace_exact(
        bridge0,
        "import Phase1Calls\n",
        "import Phase1Calls\nimport Bridge1Endpoint\n",
        1,
    )
    lines = [
        line for line in bridge0.splitlines()
        if not line.startswith("def phase0_preEvent ")
    ]
    bridge0 = "\n".join(lines) + "\n"
    theorem = f"""theorem frontier_to_phase1_preEvent :
    EqExec frontier0 (phase1_preEvent_bridge Phase1.finalBits) := by
  exact eqExec_compose
    (eqExec_compose frontier_to_phase0_preEvent bridge0_entry)
    (exec_eq (phase1_prefix _ _ (Phase1.{phase1_name} [])))

#print axioms frontier_to_phase1_preEvent
"""
    bridge0 = replace_exact(
        bridge0,
        "#print axioms cropped_bridge0_good\n",
        theorem + "#print axioms cropped_bridge0_good\n",
        1,
    )
    (d / "Bridge0Local.lean").write_text(bridge0)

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

    suffix = f"""import FrontierPhase3
import CompressedPumpEntryInterface
import HierPumpAccepted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

/-- The source-accepted phase chain reaches the exact event used by the
    compressed 35,699,765-step pump-entry certificate. -/
theorem frontier_to_pump :
    EqExec frontier0 (pumpFamily 1 pumpWindow pumpWord compressedEntryTail 0) := by
  have h : phase3_preEvent_bridge Phase3.finalBits =
      compressedPhase3Event Phase3.finalBits := by
    rfl
  exact eqExec_compose frontier_to_phase3_preEvent (by
    rw [h]
    exact compressed_pump_entry)

/-- Conditional F344 nonhalting from the exact Canonical37 frontier. -/
theorem f344_never_from_frontier (hblank : EqExec ⟨0,[],[]⟩ frontier0)
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  f344_never_of_entry compressedEntryTail
    (eqExec_compose hblank frontier_to_pump) m hm

#print axioms frontier_to_pump
#print axioms f344_never_from_frontier

end BB6.Agent50F344Finite
"""
    (d / "F344Suffix.lean").write_text(suffix)

    for path in (p0, d / "Bridge0Local.lean", p2, p3, d / "F344Suffix.lean"):
        imports = re.findall(r"^import (\S+)", path.read_text(), re.M)
        forbidden = [
            name for name in imports
            if name in {"AnchorEndpoint", "BlankPhase0", "BlankPhase1",
                        "BlankPhase2", "BlankPhase3"}
        ]
        if forbidden:
            raise RuntimeError(f"blank-anchor dependency survived in {path}: {forbidden}")

    print("Generated cropped arbitrary-tail bridge and compressed frontier-to-pump suffix.")


if __name__ == "__main__":
    main()
