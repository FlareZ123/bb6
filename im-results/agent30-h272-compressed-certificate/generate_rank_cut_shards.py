#!/usr/bin/env python3
"""Generate the complete, disjoint rank-cut kernel source matrix.

There are exactly seven offsets and four disjoint groups of 16 high-prefix
chunks per offset. Each theorem checks 256 Cantor guesses using the reflected
Nat-shifted verifier. The final module imports all 28 groups and joins them.
No externally asserted finite computation result is inserted as an axiom.
"""
from pathlib import Path
import argparse

BASE = Path(__file__).resolve().parent
OUT = BASE / "cut-shards-generated"
OFFSETS = (1, 3, 5, 7, 9, 11, 13)

def guesses(n):
    gs = [0]
    for _ in range(n):
        gs = [4*g+d for g in gs for d in (0, 1)]
    return gs

def shard_name(eps, group):
    return f"H272CutShardE{eps}G{group}"

def block_type(eps, g):
    return f"checkBlockFast {eps} (leaf (({eps}:Nat):Int)) (chunk {g})=true"

def shard_body(eps, group, gs):
    # Explicit theorem applications: never ask simp to match a Nat-to-Int
    # cast against an Int numeral or to re-evaluate a checked chunk.
    term = "rfl"
    for i in reversed(range(len(gs))):
        tail = ",".join(map(str, gs[i+1:]))
        term = (f"block_cons (eps := {eps}) (g := {gs[i]}) "
                f"(gs := [{tail}]) c{i} ({term})")
    return [f"  exact shard_of_list (gs := [{','.join(map(str, gs))}]) "
            f"(by decide +kernel) ({term})"]

def shard(eps, group):
    name = shard_name(eps, group)
    gs = guesses(6)[16*group:16*(group+1)]
    lines = ["import H272CutShardBase", "", f"namespace {name}",
             "open H272CutCarry H272CutFinish H272CutFast H272CutShardBase",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
    for i, g in enumerate(gs):
        lines += [f"theorem c{i} : {block_type(eps,g)} := by decide +kernel"]
    lines += ["", f"theorem shard : shardCheck {eps} {group}=true := by"]
    lines += shard_body(eps, group, gs)
    lines += ["", "#print axioms shard", f"end {name}", ""]
    return "\n".join(lines)

def all_offsets_term(ref):
    return "all_offsets " + " ".join(
        "(shard_join " + str(e) + " " + " ".join(ref(e,g) for g in range(4)) + ")"
        for e in OFFSETS)

def full():
    lines = ["import H272CutJoinBase"]
    lines += [f"import {shard_name(e,g)}" for e in OFFSETS for g in range(4)]
    lines += ["", "namespace H272CutFull",
              "open H272CutCarry H272CutFinish H272CutFast H272CutShardBase H272CutCrossing H272CutUpper H272CutJoinBase",
              "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt",
              "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
              "theorem all_checks (eps : Nat) (he : 1≤eps) (hh : eps≤13) (ho : eps%2=1) :",
              "    checkOffsetFast eps (leaf eps)=true :=",
              "  " + all_offsets_term(lambda e,g: f"{shard_name(e,g)}.shard") + " eps he hh ho",
              "", "theorem windows : WindowSafe :=",
              "  windows_of_fast_checks all_checks", "",
              "theorem weighted (B : Nat) (hb : 2^280≤B) : WeightedBound B H272EndpointCover.h272 :=",
              "  weighted_of_windows windows B hb", "",
              "theorem cover (B : Nat) (hb : 2^280≤B) :",
              "    Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272) :=",
              "  cover_of_windows windows B hb", "",
              "#print axioms all_checks", "#print axioms windows", "#print axioms weighted",
              "#print axioms cover", "end H272CutFull", ""]
    return "\n".join(lines)

def preflight():
    # The exact producer's group assembly and final join, checked with
    # explicit hypotheses instead of recomputing the 448 expensive blocks.
    eps, group = 5, 1
    gs = guesses(6)[16*group:16*(group+1)]
    lines = ["import H272CutJoinBase", "", "namespace H272CutJoinPreflight",
             "open H272CutCarry H272CutFinish H272CutFast H272CutShardBase H272CutCrossing H272CutJoinBase",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
             "theorem shard_from_assumptions"]
    lines += [f"    (c{i} : {block_type(eps,g)})" for i,g in enumerate(gs)]
    lines += [f"    : shardCheck {eps} {group}=true := by"]
    lines += shard_body(eps, group, gs)
    lines += ["", "theorem all_checks_of_shards"]
    lines += [f"    (h{e}_{g} : shardCheck {e} {g}=true)" for e in OFFSETS for g in range(4)]
    lines += ["    : ∀ eps : Nat, 1≤eps → eps≤13 → eps%2=1 →",
              "      checkOffsetFast eps (leaf eps)=true :=",
              "  " + all_offsets_term(lambda e,g: f"h{e}_{g}"),
              "", "#print axioms shard_from_assumptions", "#print axioms all_checks_of_shards",
              "end H272CutJoinPreflight", ""]
    return "\n".join(lines)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=OUT)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for e in OFFSETS:
        for g in range(4):
            (args.out / (shard_name(e,g) + ".lean")).write_text(shard(e,g), encoding="utf-8")
    (args.out / "H272CutFull.lean").write_text(full(), encoding="utf-8")
    (args.out / "H272CutJoinPreflight.lean").write_text(preflight(), encoding="utf-8")

if __name__ == "__main__":
    main()
