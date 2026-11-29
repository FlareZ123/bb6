#!/usr/bin/env python3
"""Select exact original producer source copies for the checked Raw47 overlay."""
import json
from pathlib import Path
import runpy
import sys
from sweep_extension_link import sha

MODE = "authenticated-sweepdata-conservative-extension"

def main():
    report_path, source_root = map(Path, sys.argv[1:3])
    report = json.loads(report_path.read_text())
    args = sys.argv[3:]
    if report.get("mode") == MODE:
        assert report["complete"] is True
        for name, entry in sorted(report["selected_producer_modules"].items()):
            assert name and name.replace("_", "").isalnum(), name
            source = (source_root / (name + ".lean")).resolve()
            assert sha(source) == entry["source_sha256"], name
            args.extend(["--override", f"{name}={source}"])
    compiler = Path(__file__).resolve().parents[2] / "tools/lean_compile_closure.py"
    sys.argv = [str(compiler), *args]
    runpy.run_path(str(compiler), run_name="__main__")

if __name__ == "__main__":
    main()
