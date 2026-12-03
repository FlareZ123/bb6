# 0RE/1RD rows 31 and 33: common right-sweep reduction

Both literals (F1 absent) have identical control/configuration return maps on
the following unbounded right-sweep domain, with different exact costs:

- 31: `1RB1LB1RC0LD0RD0RE1LB0LA1RD0RF0LB---`
- 33: `1RB1LB1RC0LD0RD0RE1LB0LA1RD1RF0RD---`

Nearest-first notation Q(L,R) includes scanned cell in R, not L.
Put b=001, w=110, k31=7, k33=5, e31=5, e33=3. Opaque-tail
primitive kernels (checked directly on the literal transitions):

```
A(L,00001 T) -> E(0111 L,1 T)          6
A(L,0011 T)  -> E(011 L,1 T)           3
E(0 L,1001 T)-> E(0110 L,1 T)         k
E(0 L,101 T) -> A(10 L,00 T)          e
E(0 L,11 T)  -> first F1 query        1 defined step
```

Induction on n with the third kernel yields

```
A(L,00001 b^n 01 T) -> A(10 w^n 111 L,00 T)    6+k*n+e
A(L,0011 b^n 01 T)  -> A(10 w^n 11 L,00 T)     3+k*n+e
```

for arbitrary n>=0 and arbitrary tails L,T. The dangerous alternative
for either sweep is b^n 1T after the entry's scanned 1: the two
machines reach their shared missing F1 instruction after n cycles and
one additional step. This reduces an unbounded rightward sweep to
one word rewrite. Source: Raw30ZeroREOneRD3133Sweep.lean; focused
dispatch source 3f32fffb9513fc53b7112c26d93aebe69957f9de. First build failed on list association; fixed at ba8a596c11bb9ca17c52cea0b31cbcaf76dee1cd. [Focused Lean build 47040278966](https://github.com/FlareZ123/bb6/actions/runs/47040278966) succeeded, without sorryAx or native_decide. Artifact: 15687272760 (sha256:ef88bcbd941f8fd0b7af638e1b573d80dd0e6d8c63933b7516f2f29dfc290c16).

## Remaining mathematical problem

This is **not** a nonhalting proof of either literal. The invariant
must exclude the dangerous right suffix at each sweep entry, and
handle right blank-tail and other A-section transitions. The observed
left words have no consecutive zeros, all nonleading one runs of
length at least two except the exceptional word 01. Right words,
encoded by zero-gap lengths before successive ones, end in gap 1
unless blank; gap 0 in the interior is preceded by gap 1, except a
short initial exceptional prefix. These are empirical hints, not
inductive claims. A one-sided primitive pushdown abstraction (finite
left prefix/run automaton, exact right language via forward NFA
saturation) failed to close; do not repeat the same prefix-only search.
The useful next direction is a shared macro-level inductive language
capturing the left/right correlation, rather than greater simulation
depth.

Row 37 has a different return map, but empirical traces suggest
packets with six ones and separators 0 or 0100; right gaps are almost
all 0/1 beyond the initial gap 2 or 3. Row 37 has since been solved by the exact five-phase recurrence documented in ZeroREOneRD37.md and accepted in run 47050612400.
