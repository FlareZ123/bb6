#!/usr/bin/env python3
"""Replace only the expensive Raw42 0LE/g0p2 Run15760 leaf proof with its checked growth invariant.

The original generated p remains the source of truth.  The replacement proof first
proves its table function equal to the independently checked growth table; the
partition roots then recompile against that exact module.
"""
from __future__ import annotations

import hashlib
import shutil
import sys
from pathlib import Path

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
    if "theorem live" not in original or "#print axioms" not in original:
        raise SystemExit("unexpected generated Run15760 source shape")
    if "Leaf15760" not in original:
        raise SystemExit("generated source is not the expected Run15760 leaf")
    print("Run15760 generated source head:")
    for line in original.splitlines()[:16]:
        print(line)
    print("Run15760 generated source tail:")
    for line in original.splitlines()[-16:]:
        print(line)
    if "p" not in original:
        raise SystemExit("generated source has no p table")

    # Compile the growth module from the same generated source root, using the
    # already-authenticated Raw42 core objects supplied by the recovery workflow.
    shutil.copy2(growth_source, generated / "Raw420LERun15760Growth.lean")

    start = original.find("theorem live")
    assign = original.find(":= by", start)
    audit = original.find("#print axioms", assign)
    if start < 0 or assign < 0 or audit < 0:
        raise SystemExit("could not isolate generated live proof")
    signature = original[start:assign + len(":= by")]
    if "compatible" not in signature or "NeverHalts" not in signature:
        raise SystemExit("generated live theorem has an unexpected type")

    proof = """
  have hp : BB6.Agent32Raw420LE.Run.Leaf15760.p =
      BB6.Agent32Raw42Run15760Growth.p := by
    funext s
    rcases s with ⟨q, b⟩
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      omega
    rcases hq with h | h | h | h | h | h <;>
      subst q <;> cases b <;> decide
  intro m hm
  exact BB6.Agent32Raw42Run15760Growth.never m (hp ▸ hm)
"""
    rewritten = (
        "import Lean.Elab.Tactic.Omega\n"
        "import Raw420LERun15760Growth\n"
        + original[:start]
        + signature
        + proof
        + "\n"
        + original[audit:]
    )
    target.write_text(rewritten)
    print(f"Run15760 original source SHA-256: {original_sha}")
    print(f"Run15760 replacement source SHA-256: {sha(rewritten.encode())}")
    print("Replacement is table-guarded by a Lean equality proof against the frozen generated p.")

if __name__ == "__main__":
    main()
