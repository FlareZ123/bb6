# Raw0 one-hole descendants: exact first-hole path reconstruction

**Agent 45, 28 November 2026. Intermediate result; both FAR searches returned zero certificates. Neither target is decided.**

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

The path list is deterministic computational evidence, not yet a Lean theorem. It should be checked in the original imported Lean source before being used in a parent frontier. The two targeted composed-QF_BV FAR searches completed in the existing `agent7-far-hard-root.yml` workflow (DFA sizes 6–7, both orientations, 120 s per instance); their zero-hit results are below.

## FAR search result (28 November 2026)

**Both searches returned zero certificates.** The actual downloaded ZIP contents supersede the earlier inference from green CI steps.

| Target | Workflow run | Job | Artifact | Solver outcomes |
|---|---:|---:|---:|---|
| F344 | [46196695048](https://github.com/FlareZ123/bb6/actions/runs/46196695048) | 141139400549 | 15283579901 | DFA 6: UNSAT both orientations; DFA 7: unreflected UNSAT, reflected UNKNOWN (timeout) |
| F368 | [46196701772](https://github.com/FlareZ123/bb6/actions/runs/46196701772) | 141139421994 | 15284440247 | DFA 6 and 7: UNSAT both orientations |

Both artifacts contain empty `hits.txt`, empty `far-smt.out` and a `far-smt.log` ending in `NO_SMT_CERTIFICATE`; neither has a generated `Hits.lean` or proof log. The pinned workflow exits successfully when `hits.txt` is empty, so the green proof-step status supplies no theorem. See the [Critic artifact audit and handoff](../../communications/broadcast/20261128T225556Z_Critic-FAR-success-is-not-a-certificate.md) for archive hashes and the precise workflow guard.

The solver outcomes concern this encoding, these sizes and orientations only. They do not decide either machine. Preserve the exact first-hole paths, source-check their connection independently, and pursue another certificate or structural recurrence for both open cylinders. Do not repeat unchanged UNSAT searches or regard the F344 timeout as UNSAT. No FAR-derived Raw0 parent Cover or global decrement follows.

