#!/usr/bin/env python3
"""Replace the expensive Raw42 0LE/g0p2 Run15760 DFA certificate by its checked growth invariant.

The generated leaf's explicit transition table is preserved.  A Lean function
extensionality proof checks that table against the independently source-accepted
growth table before the original leaf theorem name is reintroduced.
"""
from __future__ import annotations

import hashlib
import shutil
import sys
from pathlib import Path

TABLE = "1RB0RA1RC0LE0RD0LA1LD0LB1LF1RD0RA---"

def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def main() -> None:
    if len(sys.argv) != 5:
        raise SystemExit("usage: repair_growth_leaf.py GENERATED_DIR BRANCH PART LEAF")
    generated = Path(sys.argv[1])
    branch, part, leaf = sys.argv[2:]
    if (branch, part, leaf) != ("0LE", "g0p2", "15760"):
        raise SystemExit("growth replacement is intentionally pinned to 0LE/g0p2/15760")

    target = generated / "Raw420LERun15760.lean"
    growth_source = Path("im-results/agent32-raw42/Raw420LERun15760Growth.lean")
    if not target.is_file() or not growth_source.is_file():
        raise SystemExit("missing frozen Run15760 source or checked growth source")

    original = target.read_text()
    original_sha = sha(original.encode())
    lines = original.splitlines()
    table_comments = [line.strip()[3:] for line in lines if line.strip().startswith("-- ")]
    if TABLE not in table_comments:
        raise SystemExit("frozen generated Run15760 table comment does not match growth theorem")
    if "namespace Leaf15760" not in original or "def table : PartialMachine" not in original:
        raise SystemExit("generated source is not the expected Run15760 leaf")

    start_cert = original.find("def cert : Cert :=")
    start_live = original.find("theorem live", start_cert)
    audit = original.find("#print axioms", start_live)
    if start_cert < 0 or start_live < 0 or audit < 0:
        raise SystemExit("could not isolate generated certificate and live theorem")
    signature = original[start_live:original.find("\\n", start_live)]
    if "compatible table m" not in signature or "NeverHalts m" not in signature:
        raise SystemExit("generated live theorem has an unexpected type")

    # The table definition and its original namespace are retained verbatim;
    # only the large DFA certificate and its checker theorem are removed.
    shutil.copy2(growth_source, generated / "Raw420LERun15760Growth.lean")
    prefix = original[:start_cert]
    tail = original[audit:]
    adapter = """
theorem table_eq_growth : table = BB6.Agent32Raw42Run15760Growth.p := by
  funext s
  rcases s with ⟨q, b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    omega
  rcases hq with h | h | h | h | h | h <;>
    subst q <;> cases b <;> decide

theorem live (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent32Raw42Run15760Growth.never m (table_eq_growth ▸ hm)

#print axioms table_eq_growth
"""
    rewritten = (
        "import Lean.Elab.Tactic.Omega\\n"
        "import Raw420LERun15760Growth\\n"
        + prefix
        + adapter
        + tail
    )
    target.write_text(rewritten)
    print(f"Frozen Run15760 table: {TABLE}")
    print(f"Original source SHA-256: {original_sha}")
    print(f"Growth replacement SHA-256: {sha(rewritten.encode())}")
    print("The original table is preserved and Lean proves its function equality to the growth table.")

if __name__ == "__main__":
    main()
