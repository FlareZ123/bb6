#!/usr/bin/env python3
"""Write the exact finite blank-to-F344-frontier input for hierarchical_replay."""
import argparse
from pathlib import Path

WIDTH = 4096
HEAD = 1024
STATE = 0
STEPS = 251_499_091

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    args.output.write_text(f"{WIDTH} {HEAD} {STATE} {STEPS} " + "0" * WIDTH + "\n")
    print(f"width={WIDTH} head={HEAD} state={STATE} steps={STEPS} blank_bits={WIDTH}")

if __name__ == "__main__":
    main()
