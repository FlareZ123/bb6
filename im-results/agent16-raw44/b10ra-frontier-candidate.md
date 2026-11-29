# Raw44 B1=0RA: partial first-use frontier (Agent 16, 2026-11-29)

**Candidate, not a kernel-accepted Cover.** No global canonical roster decrement is claimed.

Root: `1RB---_1RC0RA_0RD---_1LD1LB_------_------`. Run the existing canonical search with six holes, depth 6, short 120, long 1600, maxWidth 8, cap 600000. The output partitions 244140625 labeled completions, with 277881 visited nodes: 21795350 immediate halts, 144766075 cycle candidates, 72825000 state-mask candidates, 3178600 last-hole cases, 1404750 ngram candidates, and 170850 hard-residual mass. The latter comprises 633 canonical representatives (592 one-hole, 38 two-hole, 3 three-hole).

The consolidated `b1-0RA-frontier-witnesses.json` (3d50ab3) provides 515 symbolic pumps, 84 FAR, 15 deep ngram and 6 external recurrence candidates. The remaining 13 representatives each have mass 50, total 650. This represents candidate classification of 170200/170850 previously hard labeled completions. The complete source check must validate every witness and the partition before these figures can be considered certified.

## New recurrence derivations

All configurations use head-inclusive nearest-first left stack L and nearest-first right stack R, with implicit zero outside the finite stack.

- Representatives 0 and 15: D, L=(00)^n0011, R empty, blank entry 3. Return n+1 in 4n+10 or 4n+12 respectively. Three-hole compatibility; both already have ordinary pumps in the bank. Source Raw44B10RAThreeHoleGrowth.lean; CI 46255518225.
- 161: E, L=0(01)^k, R=011, blank entry 8. Return k→2k+3 in 4k²+8k+25. The central triangular loop consumes two ones at a time, growing the 01 blocks; C1 and F1 never used. Source Raw44B10RA161NestedSweep.lean; CI 46256510655.
- 104: E, L=0, R=0 1^(3k+2), blank entry 8. Return k→3k+4 in 27k²+99k+100. The triangular inner loop consumes one zero while adding a triple of ones, with step cost 6j+11 at inner index j. F0 never used. Source Raw44B10RA104NestedSweep.lean; CI 46258922808.
- 4 and 19: E, L=1011, R encoded low-first binary word, 111=0 and 011=1. Blank entry 11/13. Carry converts (011)^n111R to (111)^n011R in 6n+10/12; overflow (011)^n to (111)^(n+1) in 6n+14/16. Recursively fill all low bits and overflow, obtaining arbitrary lengths. E0 unqueried. Source Raw44B10RA4And19Counter.lean; CI 46259165866.
- 172 and 174: E, L=00111, R=(010)^(n-1)011, blank entry 40/38, n≥1. Return n→2n via an inner transfer from stage(j,k+1) to stage(j+2,k), then a terminal transfer from stage(j,0) to stage(1,j). F0 unqueried. Source Raw44B10RA172And174Doubling.lean, not yet kernel checked.

## Reproduction and next action

From repo root:

```sh
D=im-results/agent16-raw44
S=/tmp/raw44-0ra-generated
mkdir -p "$S"
node "$D/canonical_search.cjs" '{"b1":"0RA","depth":6,"short":120,"long":1600,"maxWidth":8,"cap":600000}' > /tmp/raw44-0ra-tree.json
python "$D/reproduce_b1lc.py" "$S" --b1 0RA --tree /tmp/raw44-0ra-tree.json --witnesses "$D/b1-0RA-frontier-witnesses.json" --allow-unresolved --module-nodes 650 --ngram-group-size 4 --ngram-max-bytes 70000
cp "$D"/Raw44B10RA{161NestedSweep,104NestedSweep,4And19Counter,172And174Doubling}.lean "$S/"
python "$D/reshard_closed.py" --max-bytes 70000 "$S"/*Part*.lean
```

The partial generator extension (001ef68) emits the conditional frontier theorem, not a false whole-Cover theorem; the original complete mode remains default. It has not been executed here due to unavailable local shell. Inspect generated root and compile with original-source Lean closure driver. Repair any source elaboration failures and record accepted theorem/axiom audit. Once all remaining 13 are resolved, rerun without --allow-unresolved. Bound candidate from current partition maxQuery=1422 (verify exact generator bound).

Remaining IDs: 122,133,136,147,149,150,151,163,165,207,266,364,520. In particular 122/207 have empirically observed E-section n→3n+10 at L=0(01)^4, R=(01)^n1, n=1,13,49,157,481. Return-time polynomial candidates 15n²+153n+400 and 12n²+126n+338 respectively. These last two formulas are fitted hypotheses, not proofs. Seek nested sweeps rather than repeated broad pump enumeration.

Local shell and Python tool returned ClientError; discovery executed in JS and Lean source verification dispatched to existing CI. Four runs remained queued at 12:00 UTC. Do not promote any of this to results/ without successful kernel acceptance.
