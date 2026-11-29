#!/usr/bin/env python3
"""Screen the four authentic D blank-root traces against the known A108 path.

This reuses Agent36's conditional F-section transition model verbatim.  It is
an empirical/model screen, not a Lean proof of the composed root trajectories.
The full checkpoint membership test includes the 8**j factor, not only the
necessary 3-adic congruence.
"""
from __future__ import annotations

import importlib.util
import json
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TRACE_PATH = ROOT / "im-results/agent36-cryptid-trace/trace_four_starts.py"
SPEC = importlib.util.spec_from_file_location("trace_four_starts", TRACE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {TRACE_PATH}")
TRACE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = TRACE
SPEC.loader.exec_module(TRACE)

CHECKPOINTS = [
    (0,  "1975700577069254261393123959451562008800234946348086", ""),
    (10, "35925965576050291197954676646168812866911688985763244505", "010101011"),
    (20, "653274599173389056319717515476765122857837155218448003942322", "01011101010111"),
    (30, "11879087870908968104360314522392758770461111276045783640742261386", "0111010111"),
    (40, "216008289352335720339610602524813115320952275950623503089297980541682", "010110111"),
    (50, "3927875740627220359664132971002588353805172690412603331883223229967369354", "011111111010"),
    (60, "71424147101329785314496471805836819044114607618056461822634921267834080686730", "011011111110"),
    (70, "1298770410781319861625359536628288369435308900216028055554241136144906066587587722", "011111010111111"),
    (80, "23616726952692910182205306669292505610517611280824263889413609179834777358573759023858", "01011111011111"),
    (90, "429444486360386240087203819295254784395458238425633310167425409595064063059982219052239602", "0100101011"),
    (100,"7808980780222260203826248505306665087325883016528076661998155848237077485933315200811517542561", "0101011111111011"),
    (107,"7488166283129708930486796847462680979065226437987146331898837006603604720521272903526417758309106", "01011011"),
]


def valuation3(value: int) -> int | None:
    value = abs(value)
    if value == 0:
        return None
    result = 0
    while value % 3 == 0:
        value //= 3
        result += 1
    return result


def run_root(name: str, seed: int, offset: int, steps: int) -> dict:
    state = TRACE.Section(seed, "", offset)
    rules: Counter[str] = Counter()
    suffix_counts: Counter[str] = Counter()
    checkpoint = {
        j: {
            "suffix": suffix,
            "count": 0,
            "max_v3": -1,
            "max_v3_macro": None,
            "max_v3_delta_sign": None,
            "exact_hits": [],
        }
        for j, _, suffix in CHECKPOINTS
    }
    digest = sha256()
    empty_count = 0
    max_suffix_len = 0

    for macro in range(1, steps + 1):
        state, rule = TRACE.advance(state)
        rules[rule] += 1
        suffix_counts[state.suffix] += 1
        max_suffix_len = max(max_suffix_len, len(state.suffix))
        if state.suffix == "":
            empty_count += 1

        digest.update(state.n.to_bytes((state.n.bit_length() + 7) // 8, "big"))
        digest.update(b"|")
        digest.update(state.suffix.encode("ascii"))
        digest.update(b"|")
        digest.update(state.time.to_bytes((state.time.bit_length() + 7) // 8, "big"))
        digest.update(b"\n")

        for j, d_text, suffix in CHECKPOINTS:
            if state.suffix != suffix:
                continue
            d = int(d_text)
            delta = state.n - d
            row = checkpoint[j]
            row["count"] += 1
            v = valuation3(delta)
            if v is not None and v > row["max_v3"]:
                row["max_v3"] = v
                row["max_v3_macro"] = macro
                row["max_v3_delta_sign"] = "+" if delta >= 0 else "-"
            modulus = (3 ** (108 - j)) * (8 ** j)
            if delta >= 0 and delta % modulus == 0:
                row["exact_hits"].append({
                    "macro": macro,
                    "k": str(delta // modulus),
                })

    return {
        "root": name,
        "macros": steps,
        "rule_counts": dict(sorted(rules.items())),
        "distinct_suffixes": len(suffix_counts),
        "max_suffix_length": max_suffix_len,
        "empty_suffix_count": empty_count,
        "checkpoint_screen": [
            {"j": j, **checkpoint[j]} for j, _, _ in CHECKPOINTS
        ],
        "exact_hit_count": sum(len(row["exact_hits"]) for row in checkpoint.values()),
        "final": {
            "n_digits": len(str(state.n)),
            "n_bits": state.n.bit_length(),
            "time_digits": len(str(state.time)),
            "time_bits": state.time.bit_length(),
            "suffix": state.suffix,
        },
        "trace_sha256": digest.hexdigest(),
    }


def main() -> None:
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=30000)
    args = parser.parse_args()
    results = [
        run_root(name, seed, offset, args.steps)
        for name, seed, offset in TRACE.ROOTS
    ]
    print(json.dumps({"steps": args.steps, "roots": results}, indent=2))


if __name__ == "__main__":
    main()
