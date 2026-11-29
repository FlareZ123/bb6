# Raw19 C1=0LA / A1=1RD

Root `1RB1RD1RC---0LC0LA------------------` with cut 4 and seven holes. Target `BB6.Agent17Raw19LaR1d.cover` at weighted bound 30,000. Literal completion mass 6,103,515,625 (threefold at parent because D is fresh).

Discovery at 994: 32,553 unresolved, 254,536 last, 1,009,417 cycle, 32,888 state and 57,803 split. Masses 6,647,250; 12,726,800; 5,498,701,100; 122,100,000; 463,340,475 (halt alternatives only for split); sum 6,103,515,625.

Preset 0 closed 32,462 and preset 2 another 14. Of the 77 remaining, 75 closed by exact replay recipes: 29 count, 45 phase-gram, and one phase-indexed run-length summary. Quotient compression reduces their 68,650 joint states to 12,286 (largest 955). Two last holes arrive at 1,200 and 1,170 moves. All candidate leaves have dispositions. The 75 standalone automata proofs and two delayed-last proofs all passed Lean 4.36.0-rc2 with only the standard axioms propext, Classical.choice, Quot.sound. Full source root acceptance is separate.

`recipes.tsv.gz` uncompressed SHA256 7909585ce91008aa7655fa391b8538761d7d305b5cdbfd9ccb251bbf1c2d3952. Run replay.sh using the pinned dependencies of 1LA. Target source lemma uses the exact canonical A1=1RD child, not its 0RD sibling. Full root theorem and global frontier decrement are not claimed.

## Accepted exact subcylinder

The complete six-hole D0=0LB branch `1RB1RD1RC---0LC0LA0LB---------------` at bound 30,000 was accepted locally by Lean 4.36.0-rc2 on 2026-11-29. Its 43,625-node certificate DAG with 378 automata witnesses compiled in 59 modules. The source bridge `BB6.Agent17Raw19LaR1d0LB.bound` (commit 658f4ff895519bea01e425b7309ee0ec91e14e5b) checks the exact table-code identity and has only [propext, Classical.choice, Quot.sound]. This discharges one of the nine difficult hypotheses of Raw19LaR1dAssembly; eight remain. Replay from the repository root with the same pinned imports:

```sh
repo="$PWD"; d="$repo/im-results/agent17-raw19-0la-1rd"; u="$repo/im-results/agent17-raw19-0la-1la"; w=/tmp/raw19-la-rd
BB6_REPLAY_WORK="$w" bash "$d/replay.sh" banks
python "$u/prepare_subtree.py" "$d/emit.py" "$w" "$w/sub0lb" 1RB1RD1RC---0LC0LA0LB--------------- 4 R19LaR1d0LB BB6.Agent17Raw19LaR1d0LB
export LEAN_PATH="$w/bulkdeps:$w/packed:$w/original/tmp/a46-raw13:$w:$w/sub0lb/proof"
cd "$w"
python "$u/build_target.py" sub0lb/proof R19LaR1d0LBP00058 --jobs 2
cp "$d/"{Raw19LaR1dAssembly,Raw19LaR1d0LB}.lean .
lean -j1 -o Raw19LaR1dAssembly.olean Raw19LaR1dAssembly.lean
lean -j1 -o Raw19LaR1d0LB.olean Raw19LaR1d0LB.lean
```

The eleven direct six-hole siblings and exact conditional root assembly were also accepted locally (850988d47f6bbfa55a5beb86a2d0ad99afcec972).
