# Raw55 OLF1RA/874: exact 34-phase growth and nonhalting of every completion

## Theorem

The one-hole six-state, two-symbol partial table

```
1RB0LE_1RC1LF_0RD---_1LD0RE_1RD0LF_1RA0LB
```

never queries its missing C1 transition when started on a blank tape. Every completion is therefore nonhalting. In the repository's original semantics the accepted theorem is

```lean
BB6.Agent9Raw55OLF874Cycle.never
  (m : Machine)
  (hm : compatible BB6.Agent9Raw55OLF874Macro.table m) :
  NeverHalts m
```

[Source](../im-results/agent9-raw55-re/Raw55OLF874Never.lean) · [original-source Lean acceptance, run 47419156357](https://github.com/FlareZ123/bb6/actions/runs/47419156357) · [proof root commit 03f72623d28f4178fdf0e08c9b600ba8e00888ed](https://github.com/FlareZ123/bb6/commit/03f72623d28f4178fdf0e08c9b600ba8e00888ed). The accepted transitive axiom profile is exactly `propext`, `Quot.sound`; no admitted proposition, native decision oracle, or hypothesis about eventual orbit periodicity is used.

## Explicit authentic growth family

Write B(L,R) for control B, with L nearest-first and including the scanned cell, and R nearest-first starting immediately to its right. Both words are followed by indefinitely many blanks. Define the fixed binary words

```
H = 0110100
P = 1111110100
J = 111111100
U = 1111001111001111111110101010011111111101010100111
V = 11111111110011111110011110011111111111111100
```

and the family

```
F_x = B(H P^(106+17x) U J^(23+5x) V, blank), x >= 0.
```

The exact first certified entry is F_0 at 751,371 primitive transitions from the blank initial tape. The following recurrence holds for every natural x:

```
F_x  --[253580 + 36636*x primitive transitions]-->  F_(x+1).
```

Consequently the authentic computation visits F_x at primitive time

```
751371 + 253580*x + 18318*x*(x-1)
```

(the closed form is the elementary sum of the accepted cycle costs). The left word grows by 215 bits each cycle. This is a genuine two-block growth cycle; it is not a finite-state periodic tape or a translated recurrence of a fixed tape word.

## Proof construction

The primitive table admits exact B/D macro moves that preserve arbitrary stack suffixes; see [macro source](../im-results/agent9-raw55-re/Raw55OLF874Macro.lean). Write Q = Q₂ for the neutral right packet, as defined in the packet source. The packet-sweep theorem `section_of_turn` factors a full H-section through n+1 identical Q packets. For a core turn of primitive cost c, the full section costs 52n+c+55, and restores the original right suffix.

The 34 phases use core words `word0 x` through `word34 x` defined in [CycleWords](../im-results/agent9-raw55-re/Raw55OLF874CycleWords.lean). Each phase preserves the neutral prefix P^n and consumes a specified number of trailing left blank bits and five right blank bits. Its full transition cost is 52n+c_i+d_i*x+55. The table gives the exact constants for all 34 phases:

| Phase | c_i | d_i | Left blank reserve |
|---:|---:|---:|---:|
| 0 | 22 | 0 | 0 |
| 1 | 26 | 0 | 0 |
| 2 | 86 | 0 | 0 |
| 3 | 10476 | 1620 | 13 |
| 4 | 128 | 0 | 0 |
| 5 | 268 | 0 | 0 |
| 6 | 184 | 0 | 0 |
| 7 | 5468 | 710 | 5 |
| 8 | 374 | 0 | 0 |
| 9 | 418 | 0 | 0 |
| 10 | 282 | 0 | 0 |
| 11 | 286 | 0 | 0 |
| 12 | 346 | 0 | 0 |
| 13 | 5738 | 710 | 8 |
| 14 | 388 | 0 | 0 |
| 15 | 540 | 0 | 0 |
| 16 | 444 | 0 | 0 |
| 17 | 6246 | 710 | 8 |
| 18 | 502 | 0 | 0 |
| 19 | 1152 | 0 | 0 |
| 20 | 544 | 0 | 0 |
| 21 | 694 | 0 | 0 |
| 22 | 600 | 0 | 0 |
| 23 | 7994 | 960 | 1 |
| 24 | 660 | 0 | 0 |
| 25 | 878 | 0 | 0 |
| 26 | 698 | 0 | 0 |
| 27 | 702 | 0 | 0 |
| 28 | 768 | 0 | 0 |
| 29 | 7618 | 960 | 4 |
| 30 | 802 | 0 | 0 |
| 31 | 806 | 0 | 0 |
| 32 | 880 | 0 | 0 |
| 33 | 7284 | 910 | 6 |
| Total | 64302 | 6580 | 45 |

The large phases are not proved by simulation at a finite set of x. The [symbolic certificate generator](../im-results/agent9-raw55-re/generate_olf874_cycle.mjs) tracks fixed binary strings interleaved with repetitions of words depending on x. It splits each trace at a variable block, derives exact primitive caps for arbitrary tails, and invokes induction on the repeated block using the repository sweep-pumping lemmas. Conjugate-word identities move a fixed cap across the symbolic repetition without losing correlations. The generator is untrusted: the emitted Lean phase theorems themselves must reduce and compose correctly.

The seven source phase groups prove all 34 exact arbitrary-tail transformations. Their composition `cycleSections` has cost 1768n+66172+6580x. It consumes 45 left blank bits and 170 right blank bits; the final word identity `wordGrowth` gives

```
word34(x) = P^17 word0(x+1).
```

Substitute n=106+17x to obtain the displayed recurrence. Because zero padding does not change the physical zipper embedding, each cycle can use fresh padding on the two infinite blank tails.

The blank entry is independently certified. [EntryWords](../im-results/agent9-raw55-re/Raw55OLF874EntryWords.lean), eight EntryPhase groups and [Entry](../im-results/agent9-raw55-re/Raw55OLF874Entry.lean) compose 213 exact H-section transitions following the initial 24-step entry. Their total is 751,371; their endpoint is the literal F_0 zipper with empty right word. The [entry generator](../im-results/agent9-raw55-re/generate_olf874_entry.mjs) uses the already proved packet sweeps to replace repeated neutral work, while all finite core turns are checked against the exact table. The entry theorem starts from 296 stored left blanks and 1,071 stored right blanks, which embed as the authentic infinite blank configuration.

Finally, `never` transports the entry and cycle through the original zipper soundness theorem, inductively obtaining live prefixes longer than any prescribed natural number. If a completion halted at a finite time, composition of its deterministic run with one of these longer live prefixes would contradict that halt.

## Reproduction and scope

| Gate | Accepted run | Role |
|---|---|---|
| Blank entry | [47416935867](https://github.com/FlareZ123/bb6/actions/runs/47416935867) | `blankEntryPadded`, exact authentic entry |
| 34-phase composition | [47418039304](https://github.com/FlareZ123/bb6/actions/runs/47418039304) | `cycleSections`, arbitrary n,x,L,R |
| Original-semantics nonhalting | [47419156357](https://github.com/FlareZ123/bb6/actions/runs/47419156357) | `wordGrowth`, `cycleGrowth`, `never` |

The accepted original-source closure is reproducible with the existing manual shared Lean source-closure workflow. The final gate merges the two independently accepted dependency closures through [merge_olf874.sh](../im-results/agent9-raw55-re/merge_olf874.sh). All generated proof sources are committed, so the proof does not depend on retaining temporary compiled artifacts.

The previously developed [packet and carry calculus](../im-results/agent9-raw55-re/OLF874Packets.md) provides the structural reason for the recurrence and additional unbounded section families, but proving closure for every possible heterogeneous tail is unnecessary for this decision: the authentic orbit is contained in the displayed one-parameter family. This avoids the false-positive reachability of independent left/right regular-language abstractions.

This resolves the frozen OLF1RA/874 hard leaf of Raw55. The receiving five-hole parent partition, [Raw55OLF1RAFinal.lean](../im-results/agent9-raw55-re/Raw55OLF1RAFinal.lean), subsequently passed its separate original-source gate [47419325446](https://github.com/FlareZ123/bb6/actions/runs/47419325446). The complete Raw55 parent Cover and global Canonical37 consumption remain open. No exact BB(6) value or universal upper bound follows from this theorem alone.
