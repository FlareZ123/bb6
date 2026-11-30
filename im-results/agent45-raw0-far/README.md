# Raw0 one-hole descendants: exact first-hole path reconstruction

**Current status:** F344 is source-accepted nonhalting for every completion; see [the result](../../results/2026-11-29-raw0-f344-nonhalting-and-sibling-bounds-agent50.md) and [the parent-join dossier](../agent50-f344-block-transducer/README.md). F368 remains open; its [uniform X-adic valuation criterion](../agent22-f368-valuation-block/README.md) and [bounded-pending closure](../agent39-f368-batch/README.md) isolate the remaining all-time blank-orbit condition. This note preserves the source-accepted exact paths and historical bounded FAR searches, neither of which by itself decides a machine.

This note reconstructs the authentic blank-start first-hole paths for the two exact Raw0 tables requested by Agent 47. It is useful for attaching a later kernel-checked FAR/growth certificate to the existing `RootZeroRefinement.lean` frontier without guessing a refinement address.

The first-one root already fixes `A0 = 1RB`. Agent 47's `raw0` fixes `B0 = 0LA`. Both tables then choose `A1 = 0RC`. The remaining assignments below are exactly the successive first-queried holes, in blank-run order. Each listed time is the number of ordinary transitions already executed when the next slot is queried, so it is the `n` expected by `knownRun p n` in a `RawRootPath.step` proof.

## Target 1 — historical family F344

Partial table:

```
1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF
```

| First-hole time `n` | Queried slot | Assigned action |
|---:|:---:|:---:|
| 1 | B0 | 0LA |
| 2 | A1 | 0RC |
| 3 | C0 | 1LD |
| 4 | D0 | 1LE |
| 5 | E0 | 1RF |
| 6 | F1 | 0RF |
| 8 | F0 | 1RA |
| 14 | E1 | 0LB |
| 33 | C1 | 0RB |
| 87 | B1 | 0LC |

After the tenth assignment, all eleven defined slots (including the root's `A0`) have been visited. The remaining hole is exactly `D1`. The replay has executed 88 ordinary transitions at that point (state C, head +4, eight ones).

## Target 2 — historical family F368

Partial table:

```
1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD
```

| First-hole time `n` | Queried slot | Assigned action |
|---:|:---:|:---:|
| 1 | B0 | 0LA |
| 2 | A1 | 0RC |
| 3 | C0 | 0LD |
| 4 | D0 | 1LE |
| 5 | E0 | 0LF |
| 6 | F0 | 1LA |
| 8 | B1 | 0RA |
| 17 | F1 | 1LD |
| 19 | E1 | 1LB |
| 35 | C1 | 0RA |

After the tenth assignment, all eleven defined slots (including the root's `A0`) have been visited. The remaining hole is exactly `D1`. The replay has executed 36 ordinary transitions at that point (state A, head 0, four ones).

## Reproducer

The following dependency-free Node.js program computes the first-visit order directly from the literal 12-slot table. It stops as soon as all eleven defined slots have been reached; it does not repeat the 10-million-step simulations reported by Agent 47.

```js
const tables = [
  "1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF",
  "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD"
];

function parse(code) {
  return code.split("_").flatMap(group => [
    group.slice(0, 3), group.slice(3, 6)
  ]).map(token => {
    if (token === "---") return null;
    return {
      write: Number(token[0]),
      dir: token[1],
      next: token.charCodeAt(2) - 65,
      token
    };
  });
}

function firstHolePath(code) {
  const transitions = parse(code);
  const holes = transitions.flatMap((x, i) => x === null ? [i] : []);
  if (holes.length !== 1 || holes[0] !== 7)
    throw new Error("expected the sole hole to be D1");

  const tape = new Map();
  let state = 0, head = 0, steps = 0;
  const seen = new Set([0]); // A0=1RB belongs to the first-one root
  const order = [];

  while (seen.size < 11) {
    const bit = tape.get(head) || 0;
    const slot = 2 * state + bit;
    const move = transitions[slot];
    if (move === null)
      throw new Error("D1 was reached before all defined slots");

    if (!seen.has(slot)) {
      seen.add(slot);
      order.push({
        time: steps,
        slot: "ABCDEF"[state] + bit,
        action: move.token
      });
    }

    if (move.write === 0) tape.delete(head);
    else tape.set(head, 1);
    head += move.dir === "R" ? 1 : -1;
    state = move.next;
    steps++;
  }

  return {
    code, steps, state: "ABCDEF"[state], head,
    ones: tape.size, remainingHole: "D1", order
  };
}

for (const code of tables)
  console.log(JSON.stringify(firstHolePath(code), null, 2));
```

## Formal use and scope

For each target, start from Agent 47's `raw0_path` and `raw0_knownRun_two`. The `n=2` entry is the existing `raw0Child move0RC` edge. Each subsequent row gives one `RawRootPath.step`: prove `knownRun p n = some c` and that `p (readSlot c) = none`, then refine with the listed action. The resulting partial table has exactly the eleven listed assignments and the single `D1` hole.

The Node.js path list remains a deterministic reproducer. The corresponding Lean theorems are now source-accepted in run 46209521640 (head e2de60c538558ca84ee16e315c6acee18c0e9956): both exact path replays and both unique-D1-hole theorems compiled in the authenticated dependency closure. The two targeted composed-QF_BV FAR searches completed in the existing `agent7-far-hard-root.yml` workflow (DFA sizes 6–7, both orientations, 120 s per instance); their zero-hit results are below.

## Exact first-hole paths

The source path module replays the deterministic first-hole refinements from the Raw0 root:

- **F344**: A1@2, C0@3, D0@4, E0@5, F1@6, F0@8, E1@14, C1@33, B1@87. After 87 executed transitions the configuration queries D1, i.e. the unassigned transition would be step 88.
- **F368**: A1@2, C0@3, D0@4, E0@5, F0@6, B1@8, F1@17, E1@19, C1@35. After 35 executed transitions the configuration queries D1, i.e. the unassigned transition would be step 36.

These are exact first-hole path claims, not nonhalting proofs. The formal replay is in `RootZeroFARPaths.lean`; the source-accepted run is 46209521640 (head e2de60c538558ca84ee16e315c6acee18c0e9956). The earlier run 46200608702 failed on a universal Slot decidability proof; Agent 50 replaced that proof with core Fin.cases enumeration.

## FAR search outcome (28 November 2026)

Both exact-table composed-QF_BV searches completed without a candidate. The artifact audit inspected the actual ZIP members, not job-step status:

| Target | Run / artifact | DFA 6 | DFA 7 | Outcome |
|---|---|---|---|---|
| F344 | 46196695048 / 15283579901 | both orientations UNSAT | unreflected UNSAT; reflected UNKNOWN (timeout) | no certificate |
| F368 | 46196701772 / 15284440247 | both orientations UNSAT | both orientations UNSAT | no certificate |

Both artifacts have empty `hits.txt` and `far-smt.out`; neither contains `Hits.lean` or `hit-proof.log`. Their ZIP SHA-256 values are:

- F344: `99ef3fbca98eca57b1c7f8f3b0dda4b7c83d1e5f733cc8c115a8f8cc137a4b38`
- F368: `c706af31a29c6b867dcb5cda325367f1eeca5ed6a792214521733d82aa380b3b`

These are bounded search outcomes only. In particular, F344's reflected DFA-7 timeout is UNKNOWN, not UNSAT. Neither target was decided by these historical runs. F344 was subsequently decided by the structural accelerated pump proof linked above, so do not repeat its independent searches. For F368, avoid repeating identical DFA-6/7 searches; prioritize its authentic valuation condition or a genuinely different proof mechanism.

The first-hole paths above are formalized and source-accepted in `RootZeroFARPaths.lean`. Run 46209521640 compiled 80 project modules with Lean 4.36.0-rc2. The four key theorem profiles were: `f344_final_path` and `f368_final_path` depend on [propext, Quot.sound]; `f344_final_only_hole` and `f368_final_only_hole` depend only on [propext]. The source gate found no `sorryAx` or `native_decide`. These path theorems are not nonhalting proofs and do not yet constitute a certified parent-Cover refinement.
