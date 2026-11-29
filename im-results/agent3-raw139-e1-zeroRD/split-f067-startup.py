#!/usr/bin/env python3
"""Split the 59 exact startup transitions into independently compiled Lean modules."""
from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "F067RayStartupChunks.source"
text = SOURCE.read_text(encoding="utf-8")
first = text.index("theorem startupChunk1 :")
last = text.index("theorem phase1_raw_reach :")
prefix = text[:first].rstrip()
section = text[first:last]
tail = text[last:]
matches = list(re.finditer(r"(?m)^theorem startupChunk(\d+) :", section))
indices = [int(match.group(1)) for match in matches]
if indices != list(range(1, 60)):
    raise SystemExit(f"expected startupChunk1..59, found {indices}")
blocks = [
    section[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(section)]
    for i, match in enumerate(matches)
]
(HERE / "F067RayStartupBase.lean").write_text(
    prefix + "\n\nend BB6.Agent3F067\n", encoding="utf-8"
)
chunk_names = []
for group_index, offset in enumerate(range(0, len(blocks), 5)):
    name = f"F067RayStartupChunk{group_index:02d}"
    chunk_names.append(name)
    body = "".join(blocks[offset:offset + 5]).strip()
    content = (
        f"/- Kernel-checked startup transition chunks {offset + 1}–{min(offset + 5, 59)}. -/\n"
        "import F067RayStartupBase\n"
        "open BB6BlockFAR\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n"
        "namespace BB6.Agent3F067\n"
        + body + "\nend BB6.Agent3F067\n"
    )
    (HERE / f"{name}.lean").write_text(content, encoding="utf-8")
wrapper = (
    "/- Exact startup reachability assembled from independently compiled chunk modules. -/\n"
    "import F067RayStartupBase\n"
    + "".join(f"import {name}\n" for name in chunk_names)
    + "open BB6BlockFAR\n"
      "set_option maxRecDepth 1000000\n"
      "set_option maxHeartbeats 0\n"
      "namespace BB6.Agent3F067\n"
    + tail.strip() + "\n"
)
(HERE / "F067RayStartupChunks.lean").write_text(wrapper, encoding="utf-8")
print(f"generated base, {len(chunk_names)} chunk modules, and wrapper for {len(blocks)} exact steps")
