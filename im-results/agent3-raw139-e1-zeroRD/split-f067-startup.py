#!/usr/bin/env python3
"""Split F067 startup transitions and compose them through bounded Lean proof modules."""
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


def compose(names):
    """Build a balanced ReachesIn.trans term for a nonempty consecutive chain."""
    if not names:
        raise ValueError("cannot compose an empty reachability chain")
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(ReachesIn.trans {compose(names[:mid])} {compose(names[mid:])})"


(HERE / "F067RayStartupBase.lean").write_text(
    prefix + "\n\nend BB6.Agent3F067\n", encoding="utf-8"
)
group_names = []
for group_index, offset in enumerate(range(0, len(blocks), 5)):
    chunk_name = f"F067RayStartupChunk{group_index:02d}"
    group_name = f"F067RayStartupJoin{group_index:02d}"
    group_names.append(group_name)
    body = "".join(blocks[offset:offset + 5]).strip()
    (HERE / f"{chunk_name}.lean").write_text(
        f"/- Kernel-checked startup transitions {offset + 1}–{min(offset + 5, 59)}. -/\n"
        "import F067RayStartupBase\n"
        "open BB6BlockFAR\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n"
        "namespace BB6.Agent3F067\n"
        + body + "\nend BB6.Agent3F067\n",
        encoding="utf-8",
    )
    names = [
        f"startupChunk{i}"
        for i in range(offset + 1, min(offset + 5, 59) + 1)
    ]
    (HERE / f"{group_name}.lean").write_text(
        f"/- Balanced composition of startup transitions {offset + 1}–{min(offset + 5, 59)}. -/\n"
        "import F067RayStartupBase\n"
        + f"import {chunk_name}\n"
        "open BB6BlockFAR\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n"
        "set_option linter.defProp false\n"
        "namespace BB6.Agent3F067\n"
        + f"def startupGroup{group_index:02d} := {compose(names)}\n"
        "end BB6.Agent3F067\n",
        encoding="utf-8",
    )

phase_header, separator, _ = tail.partition(":= by")
if not separator:
    raise SystemExit("could not locate phase1_raw_reach proof body")
phase_header = phase_header.rstrip()
wrapper = (
    "/- Exact startup reachability assembled through kernel-sized joins. -/\n"
    "import F067RayStartupBase\n"
    + "".join(f"import {name}\n" for name in group_names)
    + "open BB6BlockFAR\n"
    + "set_option maxRecDepth 1000000\n"
    + "set_option maxHeartbeats 0\n"
    + "set_option linter.defProp false\n"
    + "namespace BB6.Agent3F067\n"
    + phase_header + " := by\n"
    + "  exact " + compose([f"startupGroup{i:02d}" for i in range(len(group_names))]) + "\n\n"
    + "#print axioms phase1_raw_reach\n"
    + "end BB6.Agent3F067\n"
)
(HERE / "F067RayStartupChunks.lean").write_text(wrapper, encoding="utf-8")
print(
    f"generated base, {len(group_names)} five-transition chunk modules, "
    f"{len(group_names)} balanced join modules, and a {len(group_names)}-join wrapper"
)
