#!/usr/bin/env python3
"""Emit the Lean endpoint theorem for the authenticated F344 blank prefix DAG."""
import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from suffix_acceleration import SEED

WIDTH = 4096
STEPS = 251_499_091
HEAD = 1024

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("dag", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    rows = args.dag.read_text().splitlines()
    if not rows:
        raise SystemExit("empty hierarchy DAG")
    fields = rows[-1].split()
    n, q, h, w, Q, H, W, cost, child_count, *children = fields
    n, q, h, Q, H, cost, child_count = map(int, (n, q, h, Q, H, cost, child_count))
    if n != WIDTH or h != HEAD or q != 0 or cost != STEPS or child_count != len(children):
        raise SystemExit(f"unexpected anchor root: {fields[:9]}")
    if Q != 1 or H != 1661:
        raise SystemExit(f"unexpected frontier endpoint q/head: {(Q, H)}")
    if any(c not in "01" for c in w + W) or len(w) != WIDTH or len(W) != WIDTH:
        raise SystemExit("malformed root tape words")
    start_word = int(w[::-1], 2)
    end_word = int(W[::-1], 2)
    seed = [int(c, 16) for c in SEED]
    seed_literal = "[" + ", ".join(map(str, seed)) + "]"
    target_left_len = 44 + 4 * len(seed)  # include the explicit trailing blank sentinel block
    left_padding = 1662 - target_left_len
    right_padding = WIDTH - 1662
    if target_left_len != 688 or left_padding != 974 or right_padding != 2434:
        raise SystemExit(f"unexpected aligned anchor lengths: {(target_left_len, left_padding, right_padding)}")
    text = f"""import HierBlock
import BlankPadding
import HierAnchorW{WIDTH}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def anchorSummary : Summary :=
  ⟨⟨{q}, {h+1}, {start_word}⟩, ⟨{Q}, {H+1}, {end_word}⟩, {cost}⟩

theorem anchorSummary_good : Good table {WIDTH} anchorSummary :=
  BB6.Agent50HierBlock.Anchor.bankGood{WIDTH} 0 anchorSummary (by decide)

theorem anchor_exec :
    Exec (cfg {WIDTH} anchorSummary.a [] []) (cfg {WIDTH} anchorSummary.b [] []) :=
  ⟨anchorSummary.cost, by decide, anchorSummary_good [] []⟩

def anchorSeedBlocks : List Nat := {seed_literal}
def anchorSuffix : List Bool := (bits anchorSeedBlocks).tail ++ List.replicate 4 false

theorem word_zero (n : Nat) : word n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

theorem anchor_start_cfg :
    cfg {WIDTH} anchorSummary.a [] [] =
      ⟨0, List.replicate {HEAD+1} false, List.replicate {WIDTH-HEAD-1} false⟩ := by
  simp [cfg, loc, anchorSummary, word_zero]

theorem anchor_start_eq :
    ZEq (cfg {WIDTH} anchorSummary.a [] []) ⟨0,[],[]⟩ := by
  rw [anchor_start_cfg]
  exact ⟨rfl, word_symm (word_append_zeros [] {HEAD+1}),
    word_symm (word_append_zeros [] {WIDTH-HEAD-1})⟩

theorem anchor_end_left :
    ((word {WIDTH} anchorSummary.b.w).take anchorSummary.b.h).reverse =
      (digit 6 ++ sixes 9 ++ false::anchorSuffix) ++ List.replicate {left_padding} false := by
  decide

theorem anchor_end_right :
    (word {WIDTH} anchorSummary.b.w).drop anchorSummary.b.h =
      List.replicate {right_padding} false := by
  decide

theorem anchor_end_eq :
    ZEq (cfg {WIDTH} anchorSummary.b [] [])
      (ent B 6 (sixes 9 ++ false::anchorSuffix) []) := by
  unfold cfg loc
  rw [BB6.Agent50HierBlock.word_length {WIDTH} anchorSummary.b.w]
  rw [if_pos (by decide : anchorSummary.b.h ≤ {WIDTH})]
  refine ⟨rfl, ?_, ?_⟩
  · change WordEq ((word {WIDTH} anchorSummary.b.w).take anchorSummary.b.h).reverse
      (digit 6 ++ sixes 9 ++ false::anchorSuffix)
    rw [anchor_end_left]
    exact word_symm (word_append_zeros _ {left_padding})
  · change WordEq (word {WIDTH} anchorSummary.b.w).drop anchorSummary.b.h []
    rw [anchor_end_right]
    exact word_symm (word_append_zeros [] {right_padding})

theorem anchor_entry :
    EqExec ⟨0,[],[]⟩ (ent B 6 (sixes 9 ++ false::anchorSuffix) []) :=
  eqExec_padding anchor_start_eq anchor_end_eq (exec_eq anchor_exec)

#print axioms anchorSummary_good
#print axioms anchor_exec
#print axioms anchor_entry

end BB6.Agent50F344Finite
"""
    args.output.write_text(text)
    print(f"root q={q} h={H} cost={cost}; end_local_h={H+1}; wrote {args.output}")

if __name__ == "__main__":
    main()
