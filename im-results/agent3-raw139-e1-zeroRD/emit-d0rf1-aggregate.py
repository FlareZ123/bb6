#!/usr/bin/env python3
"""Emit a Lean Cover.branch proof joining the accepted D0=1RF region shards."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

ORDER = [4 * q + 2 * w + r for w in range(2) for r in range(2) for q in range(6)]
PARENT = [7, 24, 11, 24, 14, 24, 23, 16, 24, 13, 24, 24]
BOUND = 8543


def lean_list(values: list[int]) -> str:
    return "[" + ", ".join(map(str, values)) + "]"


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_move(child_index: int) -> str:
    write = child_index // 12
    right = (child_index // 6) % 2
    next_state = child_index % 6
    return f"⟨{lean_bool(bool(write))}, {lean_bool(bool(right))}, {next_state}⟩"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("plan", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()

    plan = json.loads(args.plan.read_text(encoding="utf-8"))
    assert plan["parent"] == PARENT
    assert plan["exception_indexes"] == []
    regions = plan["ordinary_regions"]
    spine = plan["spine"]
    assert len(regions) == 1 + 23 * len(spine)
    region_map = {tuple(item["path"]): (i, item) for i, item in enumerate(regions)}
    spine_map = {tuple(item["path"]): (i, item) for i, item in enumerate(spine)}
    assert len(region_map) == len(regions)
    assert len(spine_map) == len(spine)
    assert () in spine_map
    root_id = spine_map[()][0]

    # Validate that every expanded split has exactly the 24 children recorded
    # by the plan, in the replay's Move enumeration order.
    for path, (_, node) in spine_map.items():
        table = node["table"]
        slot = node["query_slot"]
        assert table[slot] == 24
        for j, code in enumerate(ORDER):
            child_path = path + (j,)
            child = region_map.get(child_path) or spine_map.get(child_path)
            assert child is not None, (path, j, child_path)
            assert child[1]["table"] == table[:slot] + [code] + table[slot + 1:], (
                path, j, child[1]["table"], table[:slot] + [code] + table[slot + 1:]
            )

    lines: list[str] = [
        "import Raw139E1ZeroRDD0Split",
        *[f"import D0RF1OrdinaryShard{i}" for i in range(16)],
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "namespace BB6.Agent3D0RF1Aggregate",
        "open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay",
        "open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle",
        "",
        f"-- Exact replay plan: {len(regions)} ordinary regions, {len(spine)} expanded split nodes.",
        f"-- Parent table: {lean_list(PARENT)}; weighted bound: {BOUND}.",
        "",
    ]

    # Emit descendants before ancestors so each split proof can use its child
    # split theorem directly. Region leaves are imported from the 16 shards.
    for path, (split_id, node) in sorted(
        spine_map.items(), key=lambda item: (-len(item[0]), item[0])
    ):
        table = node["table"]
        slot_index = node["query_slot"]
        query_step = node["query_step"]
        slot = f"({slot_index // 2}, {lean_bool(bool(slot_index % 2))})"
        table_literal = lean_list(table)
        child_table = (
            "fromCodes [" + ", ".join(
                "i.val" if j == slot_index else str(value)
                for j, value in enumerate(table)
            ) + "]"
        )
        lines += [
            f"def pS{split_id} : PartialMachine := fromCodes {table_literal}",
            f"def slotS{split_id} : Slot := {slot}",
            f"def childS{split_id} (i : Fin 24) : PartialMachine := {child_table}",
            "",
            f"theorem haltS{split_id} : Cover (WeightedBound {BOUND}) (refine pS{split_id} slotS{split_id} none) := by",
            f"  have hq := packedQueryOK_sound (show packedQueryOK {BOUND} pS{split_id} {query_step} slotS{split_id} = true by decide +kernel)",
            "  obtain ⟨hread,hu,hw⟩ := hq",
            f"  cases hr : knownRun pS{split_id} {query_step} with",
            "  | none => simp [hr] at hread",
            "  | some c =>",
            f"    have hs : readSlot c = slotS{split_id} := by simpa [hr] using hread",
            "    apply Cover.leaf",
            "    rw [← hs]",
            f"    exact first_hole_weighted_halt {BOUND} pS{split_id} {query_step} c (by decide +kernel) hr",
            "      (by simpa only [hs] using hu)",
            f"      (by simpa only [hs] using weightOK_sound pS{split_id} slotS{split_id} {query_step} {BOUND} hw)",
            "",
            f"theorem kidsS{split_id} (mv : Move) :",
            f"    Cover (WeightedBound {BOUND}) (refine pS{split_id} slotS{split_id} (some mv)) := by",
            "  rcases mv with ⟨w,r,q⟩",
            "  cases w <;> cases r",
            "  all_goals",
            "    have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by",
            "      have hq := q.isLt",
            "      simp only [Fin.ext_iff]",
            "      omega",
            "    rcases h with h|h|h|h|h|h",
            "    all_goals subst q",
        ]

        for child_index, code in enumerate(ORDER):
            child_path = path + (child_index,)
            if child_path in region_map:
                region_id = region_map[child_path][0]
                child_parent = f"BB6.Agent3D0RF1Ordinary.pR{region_id}"
                child_cover = f"BB6.Agent3D0RF1Ordinary.coverR{region_id}"
            else:
                child_split_id = spine_map[child_path][0]
                child_parent = f"pS{child_split_id}"
                child_cover = f"coverS{child_split_id}"
            move = lean_move(child_index)
            lines += [
                f"  · have he : refine pS{split_id} slotS{split_id} (some {move}) = {child_parent} := by",
                "      apply tableOK_sound",
                "      decide +kernel",
                "    rw [he]",
                f"    exact {child_cover}",
            ]

        lines += [
            "",
            f"theorem coverS{split_id} : Cover (WeightedBound {BOUND}) pS{split_id} := by",
            f"  apply Cover.branch pS{split_id} slotS{split_id} (by decide +kernel)",
            "  intro t _",
            "  cases t with",
            f"  | none => exact haltS{split_id}",
            f"  | some mv => exact kidsS{split_id} mv",
            "",
        ]

    lines += [
        f"def parent : PartialMachine := pS{root_id}",
        f"theorem parent_cover : Cover (WeightedBound {BOUND}) parent := by",
        f"  exact coverS{root_id}",
        "",
        "#print axioms parent_cover",
        "end BB6.Agent3D0RF1Aggregate",
        "",
    ]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("\n".join(lines), encoding="utf-8")
    print(
        f"EMITTED parent_cover: {len(regions)} region Covers, "
        f"{len(spine)} split nodes, {BOUND} weighted bound; root split {root_id}",
        flush=True,
    )


if __name__ == "__main__":
    main()
