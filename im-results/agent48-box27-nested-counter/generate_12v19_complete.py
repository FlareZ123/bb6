#!/usr/bin/env python3
"""Rebuild the Box27 12/19 child with both exact nonhalting rows discharged.

The orbit search and finite certificate emitters remain untrusted. The output
is accepted only after the pinned Lean source-closure workflow checks the
generated child and Canonical120 adapter.
"""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "im-results/agent49-raw10-box27"))
import generate_12v19_conditional as cond  # noqa: E402

PROOF_DIR = None


def copy_verified_proof(name, repository_path, output_path):
    expected = (ROOT / repository_path).read_bytes()
    candidate = (PROOF_DIR / name) if PROOF_DIR is not None else (ROOT / repository_path)
    actual = candidate.read_bytes()
    if actual != expected:
        raise RuntimeError(f"audited proof artifact differs from current source: {name}")
    shutil.copyfile(candidate, output_path)


def complete_bank(prefix, proofs, out):
    out = Path(out)
    cond.counters.generate(out / "Box27D12V19Counters.lean")
    # Preserve the existing deterministic synthesized-leaf bank and its
    # exact row proofs; only replace the two conditional hard-row hypotheses.
    cond.dynamic_write(prefix, proofs, out)

    proof_sources = (
        (
            "Box27D12V19FirstFAR.lean",
            "im-results/agent49-raw10-box27/Box27D12V19FirstFAR.lean",
        ),
        (
            "Box27NestedCounter.lean",
            "im-results/agent48-box27-nested-counter/Box27NestedCounter.lean",
        ),
    )
    for name, repository_path in proof_sources:
        copy_verified_proof(name, repository_path, out / name)

    for name in ("Box27CanonicalFrontier.lean", "Box27CanonicalD12Reduction.lean"):
        source = ROOT / "im-results/agent49-raw10-box27" / name
        shutil.copyfile(source, out / name)

    bank_path = out / (prefix + "Bank.lean")
    source = bank_path.read_text(encoding="utf-8")
    i = source.index("def bank (B : Nat)")
    j = source.index("def known (B : Nat)")
    header = source[:i]
    header = header.replace(
        "import Box27ReturnBank\n",
        "import Box27ReturnBank\n"
        "import Box27D12V19Counters\n"
        "import Box27D12V19FirstFAR\n"
        "import Box27NestedCounter\n",
        1,
    )
    old = (
        "def bank (B : Nat) : Array (Certified B) := "
        "BB6.Agent49.Box27ReturnBank.bank B ++ #["
    )
    new = "def synthBank (B : Nat) : Array (Certified B) := #["
    synth = source[i:j].replace(old, new, 1)
    if synth == source[i:j]:
        raise RuntimeError("could not isolate the synthesized proof-bank entries")

    entries = []
    for name, count in (("R", 5), ("Q", 4)):
        for k in range(count):
            ns = f"BB6.Agent49.Box27D12V19Counters.{name}{k}"
            entries.append(f"fromNever B {ns}.p {ns}.never")
    entries.extend(
        [
            "fromNever B BB6.Agent49.Box27D12V19FirstFAR.table "
            "BB6.Agent49.Box27D12V19FirstFAR.never",
            "fromNever B BB6.Agent48Box27Nested.p "
            "BB6.Agent48Box27Nested.never",
        ]
    )
    fixed = (
        "def fixedBank (B : Nat) : Array (Certified B) := "
        "BB6.Agent49.Box27ReturnBank.bank B ++ #[\n  "
        + ",\n  ".join(entries)
        + "\n]\n"
    )
    rest = """
def bank (B : Nat) : Array (Certified B) := fixedBank B ++ synthBank B
def known (B : Nat) : Array PartialMachine := tables B (bank B)
theorem knownGood (B : Nat) :
    ∀ (i : Nat) (q : PartialMachine), (known B)[i]? = some q →
      BB6.Agent49.Box27Slice.Good B q := by
  intro i q h
  exact tables_good B (bank B) i q h
#print axioms knownGood
end BB6.Agent49.Box27Orbit12V19Bank
"""
    bank_path.write_text(header + fixed + synth + rest, encoding="utf-8")


def write_canonical_adapter(out, child_bound):
    source = f"""import Box27CanonicalD12Reduction
import Box27Orbit12V19Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48.Box27D12V19Canonical120
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49.Box27CanonicalD12Reduction

/-- The 12/19 child is discharged by its complete original-source Cover. -/
def remaining120 (d v : Fin 25) : Bool :=
  remaining121 d v && !decide (d = 12 ∧ v = 19)

theorem twelveNineteenWasResidual : remaining121 12 19 = true := by decide
theorem twelveNineteenRemoved : remaining120 12 19 = false := by decide
theorem remainingCount120 :
    (canonicalKeys.filter (fun (d,v) => remaining120 d v)).length = 120 := by
  decide

theorem childBound : ChildBound {child_bound} 12 19 := by
  intro m hm
  exact BB6.Agent49.Box27Orbit12V19.source_bound m hm

/-- Exact conditional reduction of the fixed Raw10 Box27 parent to 120
canonical child Covers, assuming the seven previously established bounds. -/
theorem cover_iff_remaining120 (C : Nat)
    (hC : max 423 {child_bound} ≤ C)
    (h02 : ChildBound 255 12 2) (h04 : ChildBound 255 12 4)
    (h18 : ChildBound 255 12 18) (h1418 : ChildBound 255 14 18)
    (h20 : ChildBound 255 12 20)
    (h03 : ChildBound 423 12 3) (h17 : ChildBound 391 12 17) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound C m) ↔
    (∀ d v : Fin 25, remaining120 d v = true → ChildBound C d v) := by
  constructor
  · intro h d v hc m hm
    exact h m hm.1
  · intro h
    apply (cover_iff_remaining121 C (by omega)
      h02 h04 h18 h1418 h20 h03 h17).2
    intro d v hc
    by_cases he : d = 12 ∧ v = 19
    · rcases he with ⟨rfl, rfl⟩
      exact liftBound C {child_bound} (by omega) 12 19 childBound
    · exact h d v (by simp [remaining120, hc, he])

#print axioms childBound
#print axioms remainingCount120
#print axioms cover_iff_remaining120
end BB6.Agent48.Box27D12V19Canonical120
"""
    (out / "Box27D12V19Canonical120.lean").write_text(source, encoding="utf-8")


def main(output, proof_dir=None):
    global PROOF_DIR
    out = Path(output)
    out.mkdir(parents=True, exist_ok=True)
    PROOF_DIR = Path(proof_dir) if proof_dir else None
    cond.orbit.KNOWN_ROWS = (
        *cond.orbit.KNOWN_ROWS,
        *cond.counters.ROWS,
        *cond.counters.RADIX4_ROWS,
        *cond.OPEN,
    )
    cond.orbit.rescue = cond.rescue
    cond.dynamic.write_bank = complete_bank
    tree, bound = cond.orbit.discover(12, 7, 19, out)
    cond.orbit.emit(12, 7, 19, tree, bound, out, dynamic=True)
    write_canonical_adapter(out, bound)
    print("unconditional 12/19 child bound", bound, flush=True)
    print("generated exact residual count target: 120", flush=True)


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: generate_12v19_complete.py OUTPUT_DIR [AUDITED_PROOF_DIR]")
    main(sys.argv[1], sys.argv[2] if len(sys.argv) == 3 else None)
