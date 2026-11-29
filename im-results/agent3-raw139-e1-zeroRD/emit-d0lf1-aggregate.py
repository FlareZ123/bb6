#!/usr/bin/env python3
"""Assemble the 206 audited Raw139 D0=1LF regions and F067 exceptional leaf."""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def shard_ids(plan: dict) -> list[list[int]]:
    regions = plan["ordinary_regions"]
    if len(regions) != 206:
        raise ValueError(f"expected 206 ordinary regions, got {len(regions)}")
    banks = [[] for _ in range(16)]
    weights = [0] * 16
    for i in sorted(
        range(206),
        key=lambda i: regions[i]["nodes"] + 20 * regions[i]["open"],
        reverse=True,
    ):
        shard = min(range(16), key=lambda j: weights[j])
        banks[shard].append(i)
        weights[shard] += regions[i]["nodes"] + 20 * regions[i]["open"]
    result = [sorted(bank) for bank in banks]
    if sorted(i for bank in result for i in bank) != list(range(206)):
        raise AssertionError("ordinary shard partition is not a disjoint cover")
    return result


def build(plan: dict) -> str:
    banks = shard_ids(plan)
    lines = [
        *(f"import D0LF1OrdinaryShard{i}" for i in range(16)),
        "import Raw139D0LF1ConditionalSpine",
        "import F067RayComplete",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "open BB6Coverage",
        "namespace BB6.Agent3D0LF1Aggregate",
        "",
        "def audits : BB6.Agent3D0LF1Spine.Audits := fun i =>",
        "  match i.val with",
    ]
    for i in range(205):
        lines.append(f"  | {i} => BB6.Agent3D0LF1Ordinary.tR{i}")
    lines.append("  | _ => BB6.Agent3D0LF1Ordinary.tR205")
    lines += [
        "",
        "theorem f067_table_eq :",
        "    BB6.Agent3D0LF1Spine.pF067 = BB6.Agent3F067.ctr :=",
        "  BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)",
        "",
        "theorem safe3506 : BB6.Agent3D0LF1Spine.Safe3506 := by",
        "  intro m hm",
        "  have hm' : BB6Coverage.compatible BB6.Agent3F067.ctr m := by",
        "    rw [← f067_table_eq]",
        "    exact hm",
        "  exact BB6.Agent3F067.f067_weighted_cover.sound m hm'",
        "",
        "theorem checkedAudits : BB6.Agent3D0LF1Spine.CheckedAudits audits := by",
        "  intro i",
        "  have hiLt : i.val < 206 := i.isLt",
    ]

    for shard, ids in enumerate(banks):
        if len(ids) == 1:
            lines.append(
                f"  have hShard{shard} := BB6.Agent3D0LF1Ordinary.shard{shard}_checked"
            )
            lines.append(f"  have hR{ids[0]} := hShard{shard}")
        else:
            binders = ", ".join(f"hR{i}" for i in ids)
            lines.append(
                f"  rcases BB6.Agent3D0LF1Ordinary.shard{shard}_checked "
                f"with ⟨{binders}⟩"
            )

    disjunction = " ∨\n    ".join(f"i.val = {i}" for i in range(206))
    lines += [
        f"  have hidx : {disjunction} := by omega",
        "  rcases hidx with " + " | ".join(f"hidx{i}" for i in range(206)),
    ]

    for i in range(206):
        lines += [
            f"  · have hi : i = (⟨{i}, by decide⟩ : Fin 206) := Fin.ext hidx{i}",
            "    subst i",
            "    change BB6.Agent48PackedPrefix.packedPrefixCheck 148142",
            f"      (BB6.Agent3D0LF1Spine.regionTable (⟨{i}, by decide⟩ : Fin 206))",
            f"      (audits (⟨{i}, by decide⟩ : Fin 206)) = true",
            "    rw [BB6.Agent48PackedPrefix.packedPrefixCheck_eq]",
            "    change BB6.Agent3PackedAudit.packedCheck 148142",
            f"      BB6.Agent3D0LF1Ordinary.pR{i}",
            f"      BB6.Agent3D0LF1Ordinary.tR{i} = true",
            f"    exact hR{i}",
        ]

    lines += [
        "",
        "theorem parent_cover :",
        "    BB6Coverage.Cover",
        "      (BB6Coverage.WeightedBound BB6.Agent3Raw139D0OneLFTarget.largeBound)",
        "      BB6.Agent3D0LF1Spine.pRoot :=",
        "  BB6.Agent3D0LF1Spine.parent_cover_conditional audits checkedAudits safe3506",
        "",
        "theorem parent_champion_cover :",
        "    BB6Coverage.Cover",
        "      (BB6Coverage.WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7))",
        "      BB6.Agent3D0LF1Spine.pRoot := by",
        "  exact BB6.Agent3Raw139D0OneLFTarget.lift_hybrid_cover",
        "    BB6.Agent3D0LF1Spine.pRoot parent_cover",
        "",
        "#print axioms f067_table_eq",
        "#print axioms safe3506",
        "#print axioms checkedAudits",
        "#print axioms parent_cover",
        "#print axioms parent_champion_cover",
        "end BB6.Agent3D0LF1Aggregate",
        "",
    ]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("plan", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    plan = json.loads(args.plan.read_text(encoding="utf-8"))
    source = build(plan)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(source, encoding="utf-8")
    print(
        f"Wrote {args.output} ({len(source)} bytes), "
        f"206 ordinary audits, 16 shard theorems, 2 exceptional leaves"
    )


if __name__ == "__main__":
    main()
