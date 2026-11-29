# Raw131 F258 — exact two-stack reduction

Literal `1RB0RA1RC0RF0RD1LE0LE---1LF1LE1RA0LC`, D1 undefined, archived F258 in Raw131. This is an exact reduction, **not a nonhalting decision**.

The blank execution enters E after 4 moves with left stack 011 and right stack 0 (both nearest-first). In A the active cell is on the right stack; in E it is on the left. Consume the indicated prefix of the active stack with implicit zero padding, then prepend the indicated words to the remaining stacks. The other stack is not consumed.

| Mode | Prefix | Left prepend | Right prepend | Next | Cost |
|---|---|---|---|---|---|
| A | 1 | 0 | empty | A | 1 |
| A | 010 | 101 | empty | A | 3 |
| A | 011 | 01 | 0 | E | 5 |
| A | 001 | 11 | 1 | E | 3 |
| A | 0000 | 011 | 0 | E | 4 |
| A | 0001 | — | — | undefined D1 | 3 live moves |
| E | 1 | empty | 1 | E | 1 |
| E | 011 | empty | 101 | E | 3 |
| E | 010 | 0 | 01 | E | 4 |
| E | 00 | 1 | 1 | A | 2 |

`F258Macro.lean` spells out the finite-list short-padding cases and proves arbitrary-tail exact primitive simulation. `exact_reduction` gives a biconditional for the halt-filled completion: it never halts iff every reachable macro frame avoids the single bad prefix. `never_of_invariant` transports any inductive safe macro invariant to all 25 compatible completions. All theorems checked locally on Lean 4.36.0-rc2 using original semantic artifact 15220979453; axiom profiles propext and Quot.sound only. Independent primitive comparison passed 30,000 successive macro frames. No full fresh source CI claim.

The compressed system removes intermediate B/C/D/F states and permits multi-bit prefix automata / arithmetic analysis. Ordinary bounded two-sided suffix, run and alternating-gap abstraction searches did not yet produce a certificate. Next: a forward or backward regular relation saturation directly on these macro rules; avoid interpreting abstract bad configurations as real halts.
