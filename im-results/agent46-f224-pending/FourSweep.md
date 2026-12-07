# Four-sweep defect transport and recursive arbitrary-time evaluator

This strengthens the pending-three identities in [README](README.md). All statements are exact at the source-accepted F224 run-map level. They are not yet a Lean source theorem, and do not alone prove blank-start nonhalting.

Use A=(3,1), B=(4,1), Z=(0,1), S the ordinary run map, T its pending-three output (add three to its first output run), C the exact primitive cost. T preserves every normal A/B prefix Q and charges 16|Q| per application.

## Outer four-sweep law

For arbitrary m>=0, n>=2, and arbitrary finite run suffix V, the first three S outputs from Z A^m [3] A^n V are

1. A^(m+2) [1] A^(n-1) V, cost 16m+27;
2. Z A^(m+1) [3] A [1] A^(n-2) V, cost 16m+47;
3. A^(m+3) [1,1] A^(n-2) V, cost 16m+43.

Each follows directly from the scanned ordinary span and terminal b=3, which consumes only the first run of the next A tile. The fourth scans the [1,1] pair after the ordinary prefix, emitting a single run 3 and leaving pending 3. Thus
[
S^4(Z A^m [3] A^n V)=Z A^{m+2}[3]A^{n-2}T(V),
]
at clock 64m+16n+145+C(V), iff T(V) is defined. The first three steps are always defined, even when the fourth hits danger in V.

For j>=0 with 2j<=n, if T^j(V) is defined, induction gives
[
S^{4j}(Z A^m [3] A^n V)=Z A^{m+2j}[3]A^{n-2j}T^j(V),
]
with exact clock
[
j(64m+16n+145)+48j(j-1)+\sum_{i<j}C(T^i(V)).
]
This transfers two ordinary A tiles across an isolated 3 while evolving the arbitrary deeper suffix only once per four sweeps.

## Inner four-step law

For the pending-three map itself, the same local terminal outputs with initial pending 3 give

1. T([3] A^n V)=A² [1] A^(n-1) V, cost 19;
2. T²(...)=A² [3] A [1] A^(n-2) V, second cost 47;
3. T³(...)=A⁴ [1,1] A^(n-2) V, third cost 51;
4. T⁴(...)=A⁴ [3] A^(n-2) T(V), fourth cost 16n+44+C(V).

Adding an arbitrary normal prefix Q shifts each individual cost by 16|Q|. The total is 16n+161+C(V). For j repeated blocks, the four newly emitted A tiles per block freeze in the prefix, so
[
T^{4j}([3]A^n V)=A^{4j}[3]A^{n-2j}T^j(V),
]
with clock
[
j(16n+161)+112j(j-1)+\sum_{i<j}C(T^i(V)).
]
Both laws work regardless of deeper defect count, and are compositional because the child uses T again. They are exact arbitrary-counter identities, not inference from sampled trajectories.

For two useful terminal cycles, T([3])=B[3] with cost 17, and T([])=[3,3] with cost13, T([3,3])=AA with cost19. Normal-prefix transport yields closed clocks for any number of repetitions.

## Recursive evaluator

[recursive.py](recursive.py) implements the normal-prefix transport, pending-three terminal cycles, inner and outer four-block laws, and two-sweep head A depletion from README. Recursion decreases the requested T-step count by factor at least four. A direct scan is always available when no law applies. All counts and clocks are arbitrary-precision integers. It returns an exact completed endpoint or signals that a requested chain encountered danger; if a danger occurs inside a skipped segment, its precise query time must be recovered by subdivision. No failure time is invented.

Diagnostics: the four-sweep laws independently matched 18,750 prepared cases each (m=0..5, n=2..6, all four-run suffixes over 0..4), including undefined branches. 5,000 random prepared inputs compared the recursive S/T evaluators with direct compressed iteration, checking full endpoints and exact clocks. From the authentic seed [3] at time9, the recursive evaluator reached 1,000,000 sweeps at time538188234583, with 1,441 compressed chunks; 146 direct outer scans, 13,132 direct T scans, max recursion depth7. This is finite evidence only. Earlier guarded full-skeleton loops are less efficient here because a deeper defect inserts ordinary tile blocks and changes the skeleton while the head defect is transferring.

The new recurrence explains the variable-duration obstruction at the 941->7598 family: a head A counter changes while T recursively rewrites an independent distant defect. A same-skeleton affine proof need not work even when the individual local transfers are exact. The remaining major obstacle is to characterize arbitrary encounters with B tiles and show the recursive suffix domain stays safe on the authentic orbit.
