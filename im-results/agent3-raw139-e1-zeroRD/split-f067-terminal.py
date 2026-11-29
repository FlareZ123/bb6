#!/usr/bin/env python3
"""Split the 186-step F067 terminal-form proof chain into kernel-sized Lean modules."""
from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "F067RayTerminalTrace.lean"
source = SOURCE.read_text(encoding="utf-8")
first = source.index("theorem terminalForm185 :")
print_at = source.index("#print axioms terminalForm0", first)
prefix = source[:first].rstrip()
section = source[first:print_at].rstrip() + "\n"
matches = list(re.finditer(r"(?m)^theorem terminalForm(\d+) :", section))
indices = [int(match.group(1)) for match in matches]
if indices != list(range(185, -1, -1)):
    raise SystemExit(
        f"expected terminalForm185..terminalForm0, found {indices[:5]}...{indices[-5:]}"
    )
blocks = [
    section[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(section)]
    for i, match in enumerate(matches)
]
for i, index in enumerate(indices):
    if index < 185 and f"terminalForm{index + 1}" not in blocks[i]:
        raise SystemExit(f"terminalForm{index} does not depend on terminalForm{index + 1}")

(HERE / "F067RayTerminalBase.lean").write_text(
    prefix + "\n\nend BB6.Agent3F067\n", encoding="utf-8"
)
chunk_names = []
for chunk_index, offset in enumerate(range(0, len(blocks), 15)):
    name = f"F067RayTerminalChunk{chunk_index:02d}"
    chunk_names.append(name)
    previous = f"import {chunk_names[-2]}\n" if chunk_index > 0 else ""
    body = "".join(blocks[offset:offset + 15]).strip()
    (HERE / f"{name}.lean").write_text(
        f"/- Terminal-form proofs {indices[offset]} down to {indices[min(offset + 14, len(indices) - 1)]}. -/\n"
        "import F067RayTerminalBase\n"
        + previous
        + "set_option maxRecDepth 1000000\n"
        + "set_option maxHeartbeats 0\n"
        + "namespace BB6.Agent3F067\n"
        + body + "\nend BB6.Agent3F067\n",
        encoding="utf-8",
    )

wrapper = (
    "/- Terminal trace wrapper; the full theorem chain is in imported proof chunks. -/\n"
    + f"import {chunk_names[-1]}\n"
    + "namespace BB6.Agent3F067\n"
    + "#print axioms terminalForm0\n"
    + "end BB6.Agent3F067\n"
)
(HERE / "F067RayTerminalTrace.lean").write_text(wrapper, encoding="utf-8")
print(
    f"generated base, {len(chunk_names)} sequential chunks of at most 15 terminal forms, "
    "and terminalForm0 wrapper"
)
