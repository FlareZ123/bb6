# Raw30/1LB/1RD — complete candidate cut and three source-accepted growth theorems

**Current status:** all three unary-growth nonhalting theorems are source accepted: [46270290594](https://github.com/FlareZ123/bb6/actions/runs/46270290594), artifact 15313829162, SHA-256 `51e5c9a42ff5620114eee176b14785f4a4f60660e3d40374450226f29053dd95`. The independent full candidate census below additionally resolves every open leaf using finite automata, with the whole-child Lean gate now passed: [46273302713](https://github.com/FlareZ123/bb6/actions/runs/46273302713), artifact 15314709857, SHA-256 `2dff68c4b215e88a9f150dc7ee5b2d4be6fc6f6a1e144b8208cf5433e90e9b90`.

The following three literal partial tables have an unassigned A1 slot.
They have exact inductive nonhalting arguments for every completion,
independent of the whole 1LB/1RD Cover. The shared growth
source is [Raw30OneLBOneRDGrowth.lean](Raw30OneLBOneRDGrowth.lean).
Its focused source check is run
[46269998520](https://github.com/FlareZ123/bb6/actions/runs/46269998520);
initially failed on append association and a too-general rightward sweep frame. Corrected source commit 76cbbe13db508f218dac239ecfc9b7196106ac32; corrected run [46270290594](https://github.com/FlareZ123/bb6/actions/runs/46270290594) succeeded.

Use nearest-first, head-inclusive left word L and nearest-first
right word R, implicit zeroes outside the finite words. O_k=1^k,
Z_k=0^k.

## Whole-cylinder candidate classification

The exact root is `1RB---1RC1RD0RD1LB1LB---------------` with six unspecified slots and 25^6 literal completions. Local C++ enumeration with the repository's exact side scanner, horizon 500 and depth 8, gives 107,557 preorder nodes: 4,482 split, 78,763 translated-cycle, 3,352 closed-state, 19,544 final-hole, and 1,416 open nodes. The maximum discovered weighted halting score is 119 (this is a diagnostic, not an accepted upper bound). Asymmetric n-gram saturation for both widths at most 8 and cap 10,000 closes 1,343 open candidates. Symmetric run/block saturation using the existing Raw42 parameter order closes all remaining 73, with at most 156 joint states per certificate. No new hard leaf remains at discovery level; in particular the three growth tables below also admit finite run/block certificates. The exact cut remains untrusted until its source theorem is compiled.

Reproduce using the pinned packed-tool archives and dependencies described in [PackedBulk.md](PackedBulk.md), then execute `bash run_oneLB_oneRD.sh OneLBOneRD`. The existing manual bulk workflow accepts this label and verifies the complete `BB6.Agent32Raw30OneLBOneRD.cover` axiom profile. No new workflow is needed. The script checks the candidate category counts and empty unresolved list before constructing the exact proof DAG. The source checker, rather than the census, must prove correct literal-table identity, branch coverage and every leaf proof.

## Single family

`1RB---1RC1RD0RD1LB1LB0RE1LE0LF0LA0LB`

Blank start reaches A([],00 O_4) after 20 moves. Define
S_n=A([],00 O_(4n+4)). The exact arbitrary-tail macros are

- A([],0011R) -> A(011,00R), 6 moves.
- A(0L,0011R) -> A(011L,00R), 6 moves.
- A(0L,00) -> F(11L,011), 11 moves.
- F(11L,0R) -> F(L,011R), 8 moves.
- F([],0R) -> A([],00R), 1 move.

The first macro and 2n+1 copies of the second give
A(0 O_(4n+4),00). The third gives
F(O_(4n+6),011). The fourth repeated 2n+3 times gives
F([],0 O_(4n+8)), and the last gives S_(n+1).
The total return cost is 28n+48 > 0. The successive return
heads differ by -2. None of these finite trace schemas queries A1.

## Pair family

`1RB---1RC1RD0RD1LB1LB0RE1LF1LC1LE{v}LA`
for v=0 or v=1.

Blank start reaches T_0=A([],v O_5) in 29 moves.
T_n=A([],v O_(4n+5)). Exact finite macros:

- A([],v11R) -> E(1011,R), cost 5 for v=0, 3 for v=1.
- E(10L,1R) -> E(100L,R), cost 3.
- E(10L,[]) -> E(000L,[]), cost 3.
- E(00L,R) -> E(L,11R), cost 2.
- E(11,R) -> E(101,R), cost 6.
- E(01,R) -> A([],v1R), cost 2.

The fixed zero in the two E-right macros is essential, because C must read 0 on the intervening left step. It is preserved at every rightward iteration. The first macro, 4n+3 copies of the rightward macro and the
terminal right turn give E(Z_(4n+6)11,[]).
The leftward macro repeated 2n+3 times gives E(11,O_(4n+6)).
The cost-6 macro gives E(101,O_(4n+6)).
Another 4n+6 rightward macros and the terminal right turn give
E(Z_(4n+9)1,[]). Repeat the leftward macro 2n+4 times to get
E(01,O_(4n+8)), then the last macro gives T_(n+1).

The total return costs are 32n+60 for v=0 and 32n+58 for v=1.
All are positive; induction proves arbitrarily long live traces
and hence nonhalting of every completion. No transition A1 is
used, and no numerical extrapolation is needed.

The finite list macro equations were derived from exact transition
semantics and exercised with arbitrary sample tails; the Lean proof
uses the generic SweepPumping lemmas to quantify over all tails.
These three leaves, together with the five hard leaves of 1LB/0RD,
are not yet a whole-child Cover.

## Independent exact symbolic macro validation

Run `node check_unary_macros.js` from this dossier. The checker applies the literal transition rules to finite nearest-first words with opaque L/R suffix markers; it aborts on any read or removal of an unknown tail. All 44 exact finite macro equations, including authentic blank entries for all seven growth tables, passed in the JavaScript runtime. Because the unknown suffix is never read, the accepted equations hold for every substitution of finite Boolean words. Together with the displayed arithmetic induction this is an independent nonhalting argument. It does not substitute for the repository's Lean source gate or whole-child Cover. Checker commit d43c0d91a104f060020bb48a67ecf8781e0cee23.
