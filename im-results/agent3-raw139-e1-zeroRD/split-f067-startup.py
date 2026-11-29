#!/usr/bin/env python3
"""Split F067 startup transitions into opaque, kernel-checked Lean proof modules."""
from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "F067RayStartupChunks.source"
source = SOURCE.read_text(encoding="utf-8")
first = source.index("theorem startupChunk1 :")
last = source.index("theorem phase1_raw_reach :")
prefix = source[:first].rstrip()
section = source[first:last]
tail = source[last:]
matches = list(re.finditer(r"(?m)^theorem startupChunk(\d+) :", section))
indices = [int(match.group(1)) for match in matches]
if indices != list(range(1, 60)):
    raise SystemExit(f"expected startupChunk1..59, found {indices}")
blocks = [
    section[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(section)]
    for i, match in enumerate(matches)
]

# Recover exact lengths/endpoints from source theorem types. This validates
# contiguity and the phase total without expanding any transition proof.
records = []
for index, block in enumerate(blocks, 1):
    match = re.search(
        r"(?m)^theorem startupChunk(\d+) : ReachesIn target_tm (\d+) "
        r"\(evalStartup startupC(\d+)\) \(evalStartup startupC(\d+)\) :=",
        block,
    )
    if match is None:
        raise SystemExit(f"could not parse exact transition type for startupChunk{index}")
    actual_index, steps, start, finish = map(int, match.groups())
    if actual_index != index or start != index - 1 or finish != index:
        raise SystemExit(
            f"nonconsecutive startup transition {index}: "
            f"{(actual_index, steps, start, finish)}"
        )
    records.append((steps, start, finish))


def compose(names):
    """Build a balanced ReachesIn.trans term for a nonempty consecutive chain."""
    if not names:
        raise ValueError("cannot compose an empty reachability chain")
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(ReachesIn.trans {compose(names[:mid])} {compose(names[mid:])})"


def compose_steps(steps):
    """Mirror compose's tree exactly, avoiding huge Nat-add normalization."""
    if not steps:
        raise ValueError("cannot compose an empty step-count chain")
    if len(steps) == 1:
        return str(steps[0])
    mid = len(steps) // 2
    return f"({compose_steps(steps[:mid])} + {compose_steps(steps[mid:])})"


(HERE / "F067RayStartupBase.lean").write_text(
    prefix + "\n\nend BB6.Agent3F067\n", encoding="utf-8"
)
group_names = []
for group_index, offset in enumerate(range(0, len(blocks), 5)):
    chunk_name = f"F067RayStartupChunk{group_index:02d}"
    group_name = f"F067RayStartupJoin{group_index:02d}"
    group_names.append(group_name)
    end = min(offset + 5, len(blocks))
    body = "".join(blocks[offset:end]).strip()
    (HERE / f"{chunk_name}.lean").write_text(
        f"/- Kernel-checked startup transitions {offset + 1}–{end}. -/\n"
        "import F067RayStartupBase\n"
        "open BB6BlockFAR\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n"
        "namespace BB6.Agent3F067\n"
        + body + "\nend BB6.Agent3F067\n",
        encoding="utf-8",
    )
    names = [f"startupChunk{i}" for i in range(offset + 1, end + 1)]
    step_expression = compose_steps([record[0] for record in records[offset:end]])
    start = records[offset][1]
    finish = records[end - 1][2]
    (HERE / f"{group_name}.lean").write_text(
        f"/- Opaque kernel-checked composition of startup transitions {offset + 1}–{end}. -/\n"
        "import F067RayStartupBase\n"
        + f"import {chunk_name}\n"
        "open BB6BlockFAR\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n"
        "namespace BB6.Agent3F067\n"
        + f"theorem startupGroup{group_index:02d} : "
        + f"ReachesIn target_tm {step_expression} "
        + f"(evalStartup startupC{start}) (evalStartup startupC{finish}) := by\n"
        + f"  exact {compose(names)}\n"
        "end BB6.Agent3F067\n",
        encoding="utf-8",
    )

if len(group_names) != 12:
    raise SystemExit(f"expected 12 opaque joins, found {len(group_names)}")

phase_header, separator, _ = tail.partition(":= by")
if not separator:
    raise SystemExit("could not locate phase1_raw_reach proof body")
expected_steps = sum(record[0] for record in records)
header_steps = re.search(r"⊢\^\{(\d+)\}", phase_header)
if header_steps and int(header_steps.group(1)) != expected_steps:
    raise SystemExit(
        f"phase1 step count {header_steps.group(1)} != transition sum {expected_steps}"
    )
phase_header = phase_header.rstrip()
# The outer countedCast lets omega certify the large natural-number sum.
# This avoids reducing billions/trillions of successors in definitional equality.
wrapper = (
    "/- Exact startup reachability assembled through opaque kernel-sized joins. -/\n"
    "import F067RayStartupBase\n"
    + "".join(f"import {name}\n" for name in group_names)
    + "open BB6BlockFAR\n"
    + "set_option maxRecDepth 1000000\n"
    + "set_option maxHeartbeats 0\n"
    + "set_option linter.defProp false\n"
    + "namespace BB6.Agent3F067\n"
    + phase_header + " := by\n"
    + "  refine countedCast " + compose([f"startupGroup{i:02d}" for i in range(len(group_names))]) + " ?_\n"
    + "  omega\n"
    + "end BB6.Agent3F067\n"
)
(HERE / "F067RayStartupChunks.lean").write_text(wrapper, encoding="utf-8")
print(
    f"generated {len(group_names)} opaque five-transition joins; "
    f"total startup steps {expected_steps}"
)
