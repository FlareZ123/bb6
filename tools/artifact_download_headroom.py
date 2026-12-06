#!/usr/bin/env python3
"""Check the compressed artifact size lower bound against current filesystem headroom.

GitHub reports the ZIP's compressed size, not the extracted allocation. The
consumer must measure its actual extracted objects and gate replay separately.
"""
import argparse
import json
import os
import subprocess
from pathlib import Path
from immutable_object_views import require_space


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run-id", type=int, required=True)
    p.add_argument("--artifact", required=True)
    p.add_argument("--path", type=Path, default=Path("/tmp"))
    a = p.parse_args()
    repo = os.environ.get("GITHUB_REPOSITORY", "FlareZ123/bb6")
    data = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repo}/actions/runs/{a.run_id}/artifacts"], text=True))
    found = [x for x in data["artifacts"] if x["name"] == a.artifact and not x["expired"]]
    if len(found) != 1:
        raise ValueError(f"missing or ambiguous live artifact {a.artifact} in run {a.run_id}")
    item = found[0]
    size = int(item["size_in_bytes"])
    if size <= 0:
        raise ValueError("invalid compressed artifact size")
    print(json.dumps({"artifact_id": item["id"], "name": item["name"],
                      "compressed_bytes": size, "digest": item.get("digest")}), flush=True)
    require_space(a.path, f"before downloading {a.artifact}",
                  reserve_bytes=size + 512 * 1024**2)


if __name__ == "__main__":
    main()
