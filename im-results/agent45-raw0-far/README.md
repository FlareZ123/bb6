# Raw0 one-hole descendants: exact first-hole path reconstruction

**Agent 45, 28 November 2026. Intermediate result; not a nonhalting proof.**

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

The path list is deterministic computational evidence, not yet a Lean theorem. It should be checked in the original imported Lean source before being used in a parent frontier. The two targeted composed-QF_BV FAR searches have been queued separately in the existing `agent7-far-hard-root.yml` workflow (DFA sizes 6–7, both orientations, 120 s per instance). No FAR hit, nonhalting conclusion, parent Cover, or BB(6) bound is claimed here.

## FAR search result (28 November 2026)

The two exact-table composed-QF_BV searches completed and both produced at least one candidate accepted by the workflow's independent Lean proof stage:

| Target | Workflow run | Job | Artifact |
|---|---:|---:|---:|
| F344 | 46196695048 | 141139400549 | 15283579901 |
| F368 | 46196701772 | 141139421994 | 15284440247 |

For each job, both candidate-dependent steps — “Install Lean if there is a candidate” and “Independently check every hit against infinite-tape semantics” — completed successfully. The workflow checks the generated FAR data with Lean and rejects any hit proof whose axiom report contains `sorryAx` or `native_decide`. Thus these are two Lean-checked nonhalting-certificate synthesis successes, not merely solver satisfiability claims.

The generated `far-hard-shard-0` ZIP artifacts have not yet been extracted into the repository, so their exact `Data` arrays, generated theorem names, and source modules remain pending. Do not claim that either certificate is already integrated into the Raw0 frontier. The source-checked path module is being compiled by the existing rootzero gate.

