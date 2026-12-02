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

def shard(eps, group):
    name = shard_name(eps, group)
    gs = guesses(6)[16*group:16*(group+1)]
    lines = ["import H272CutShardBase", "", f"namespace {name}",
             "open H272CutCarry H272CutFinish H272CutFast H272CutShardBase",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
    for i, g in enumerate(gs):
        lines += [f"theorem c{i} : checkBlockFast {eps} (leaf {eps}) (chunk {g})=true := by decide +kernel"]
    lines += ["", f"theorem shard : shardCheck {eps} {group}=true := by",
              "  unfold shardCheck",
              f"  rw [show shardGuesses {group}=[{','.join(map(str, gs))}] by decide +kernel]",
              "  simp only [List.all_cons,List.all_nil," + ",".join(f"c{i}" for i in range(16)) + ",Bool.and_self]",
              "", "#print axioms shard", f"end {name}", ""]
    return "\n".join(lines)

def full():
    lines = ["import H272CutUpper"]
    lines += [f"import {shard_name(e,g)}" for e in OFFSETS for g in range(4)]
    lines += ["", "namespace H272CutFull",
              "open H272CutCarry H272CutFinish H272CutFast H272CutShardBase H272CutCrossing H272CutUpper",
              "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt",
              "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
              "theorem all_checks (eps : Nat) (he : 1≤eps) (hh : eps≤13) (ho : eps%2=1) :",
              "    checkOffsetFast eps (leaf eps)=true := by",
              "  have h : " + " ∨ ".join(f"eps={e}" for e in OFFSETS) + " := by omega",
              "  rcases h with " + " | ".join("rfl" for _ in OFFSETS)]
    for e in OFFSETS:
        lines += ["  · exact shard_join " + str(e) + " " + " ".join(f"{shard_name(e,g)}.shard" for g in range(4))]
    lines += ["", "theorem windows : WindowSafe := by",
              "  intro eps a s0 a0 t b es fs he ha ha0 hb hback hfor hes hfs",
              "  let e := eps.toNat",
              "  have hec : (e:Int)=eps := by dsimp [e]; omega",
              "  have hen : 1≤e ∧ e≤13 ∧ e%2=1 := by omega",
              "  rw [←hec] at hback hfor ⊢",
              "  exact offset_fast_sound ⟨hen.1,hen.2.1⟩ ha ha0 hb hback hfor hes hfs",
              "    (all_checks e hen.1 hen.2.1 hen.2.2)", "",
              "theorem weighted (B : Nat) (hb : 2^280≤B) : WeightedBound B H272EndpointCover.h272 :=",
              "  weighted_of_windows windows B hb", "",
              "theorem cover (B : Nat) (hb : 2^280≤B) :",
              "    Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272) :=",
              "  cover_of_windows windows B hb", "",
              "#print axioms all_checks", "#print axioms windows", "#print axioms weighted", "#print axioms cover", "end H272CutFull", ""]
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

if __name__ == "__main__":
    main()
