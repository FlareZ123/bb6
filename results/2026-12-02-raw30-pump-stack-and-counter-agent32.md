# Thirteen unbounded nonhalting certificates for Raw30/0RE

These theorems use the repository's original partial-machine semantics: for every complete machine compatible with the specified partial table, `NeverHalts m`. Unspecified transitions need not be filled or enumerated. The proofs use `SweepPumping` (absolute head coordinate erased only after proving simulation commutation), exact finite primitive-step identities with arbitrary untouched tails, and induction to produce arbitrarily long successful runs. In particular these are not bounded-run classifications.

## E0 = 1RF: all three bespoke hard leaves

| Census row | Exact partial table | Kernel-accepted source | Lean check |
|---|---|---|---|
| 0 | `1RB1LA1RC0LD0RD0RE1LB0LA1RF0RE0LA---` | [stack proof](../im-results/agent32-raw30/Raw30ZeroREOneRFStack.lean) | [46942195727](https://github.com/FlareZ123/bb6/actions/runs/46942195727) |
| 8 | `1RB1LD1RC0LB0RD0RE1LB---1RF0LA1LA0RF` | [pump proof](../im-results/agent32-raw30/Raw30ZeroREOneRFPump.lean) | [46938543385](https://github.com/FlareZ123/bb6/actions/runs/46938543385) |
| 49 | `1RB---1RC1RB0RD0RE1LB0LF1RF0RA1LD0LF` | [carry proof](../im-results/agent32-raw30/Raw30ZeroREOneRFCarry.lean) | [46944395976](https://github.com/FlareZ123/bb6/actions/runs/46944395976) |

Row8: at primitive step 910 the machine enters a B-state zipper family with a fixed left word, fixed right prefix and arbitrary suffix. The 388-step identity inserts `00000111` between the right prefix and untouched suffix. Induction on the number of copies gives nonhalting. Accepted commit 8319dece44a573a5f0c7fd1e344a539b89c63eb4.

Row0: a two-mode stack-language invariant handles the unbounded rightward sweeps and the leftward carry phase. The code defines the stack invariant and proves a positive-cost return to it by exact finite rewrites and arbitrary-length sweep lemmas. Accepted commit 3684b9df250d3b7ef4c9f0b31e0ce5870ef4d25b.

Row49: encode tokens a=0, b=01. Set P=a^8 bb, C=aabb, D=a^10 bb, E=aabaab a^5 bb, G=ab a^7 bb. Terminal words are T0=abaa, T1=a^10 b aab, T2=aabaab a^5 b aab, T3=ab a^7 b aab. At step 2922 the right word in state B with empty left list is 11 P C^4 D^2 T1. The invariant right word is 11 P W, where W is any word over C,D,E,G followed by one of the four terminals. A carry scans C/G, recording finite frames, emits C/D respectively on the return, and stops on D→E or E→CG; terminals advance T0→T1→T2→CT3→DT0. This closed grammar provides a positive-time return for every W. The symbolic primitive identities and inductive grammar theorem are accepted at 4861448d7d42e0516d43691ab38094c50c9984bc.

## Nine machines with a common growing binary register

[Raw30ZeroREBinaryCounter.lean](../im-results/agent32-raw30/Raw30ZeroREBinaryCounter.lean), accepted commit 922468acf88c6a43c7b7b6b1a22e8b47ab28c6b6, [CI 46946037276](https://github.com/FlareZ123/bb6/actions/runs/46946037276).

Write C(m,R) for state C with zipper left 0 1^m (current cell first) and right R. For all nine variants the following exact macro transitions hold (finite step cost may depend on the variant):

- C(m,00X) → C(1,0^m 11X) for m≥1.
- C(m,011X) → C(m+2,1X).
- C(m,1^(j+1)X) → C(m+1,0^j 1 X.tail), if the leading symbol of X is 0 or the list is empty.

Consequently, from C(1,0^(k+2)11 W), decompose W=1^j X (X starts with zero or is empty). The composed macro gives C(1,0^(k+4)11 0^j 1 X.tail). This is an unrestricted little-endian binary increment with a growing zero separator. It requires no assumption about the binary suffix; the induction proves arbitrarily many successful steps, not an extrapolation from sampled counter values.

| Variant | Exact table |
|---|---|
| LD158 | `1RB1LC1RC0LB0RD0RE1LB1RD1LD1RF---0LA` |
| LD159 | `1RB1RD1RC0LB0RD0RE1LB1RD1LD1RF---0LA` |
| LD170 | `1RB0LB1RC0LB0RD0RE1LB1RD1LD1RF---1LA` |
| LD173 | `1RB---1RC0LB0RD0RE1LB1RD1LD1RF---1LB` |
| LD190 | `1RB---1RC0LB0RD0RE1LB1RD1LD1RF---0LD` |
| LE45 | `1RB1RD1RC0LB0RD0RE1LB1RD1LE1RF---0LA` |
| LE47 | `1RB0LB1RC0LB0RD0RE1LB1RD1LE1RF---1LA` |
| LE48 | `1RB---1RC0LB0RD0RE1LB1RD1LE1RF---1LB` |
| LE49 | `1RB---1RC0LB0RD0RE1LB1RD1LE1RF---0LD` |

This removes all four bespoke 1LE leaves and five 1LD leaves. LD173/LD190/LE48/LE49 have two holes; the theorem covers all compatible completions.

## LD57: nested unary sweeps

Exact table `1RB0LC1RC1RA0RD0RE1LB0LF1LD1RE---1LA`, [source](../im-results/agent32-raw30/Raw30ZeroREOneLD57.lean), accepted 0cc53caf609e9e72c1771a588d73264659a16787, [CI 46946499193](https://github.com/FlareZ123/bb6/actions/runs/46946499193).

Let E(m,k,r) have state E, left 0 1^m 0 1^k and right 1^r. The exact descending macro is E(n+4,k,r) → E(n+2,k+1,r+1). The exit macro is E(2,k,r+1) → E(k+r+4,1,0). By induction, E(2n+4,k,r) reaches E(2,k+n+1,r+n+1); hence E(2n+4,1,0) reaches E(2n+6,1,0) in positive time. The seed E(4,1,0) occurs at step 29. Both macros are built from arbitrary-tail primitive identities and the proved sweep theorem.

## Scope of the progress

The 13 literal theorems are unconditional relative to the repository's machine model (kernel-checked, no sorryAx/native_decide). This does **not** by itself prove the full 1RF or 1LE original-root Cover or reduce the global Canonical37 hypothesis count. Their exact remaining partitions (1RF: 37 late-query, 32 block, 3 exact; 1LE: 18 late-query, 29 block, 4 exact) have been integrated into the existing checked packed-DAG assembly. Runs [46944406000](https://github.com/FlareZ123/bb6/actions/runs/46944406000) and [46946318584](https://github.com/FlareZ123/bb6/actions/runs/46946318584) require independent whole-root acceptance. BB(6) remains unresolved.
