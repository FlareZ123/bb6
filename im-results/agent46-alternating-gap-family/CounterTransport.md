# Copyless ordered counter transport in the alternating-gap family

New exact parametric source-transducer theorem (six standard variants).
For every successful trStep on input gap 3, the reached state has a
gap-3 self-loop emitting exactly [3]. This includes every source control
phase and both initial decoder guesses, not just reachable clean words.
A run of 2+z threes therefore contributes a fixed finite prefix and a
run of 1+z threes at one exact output position; all z>=0 have identical
success/failure and control path. Distinct stretch parameters are
transported once and in order. Adjacent runs can merge, but parameters
cannot split, duplicate, or exchange order.

GapRunTransport.lean proves trStep_three_stable, trRun_three_block,
symbolicRun_exact and symbolicRun_marks. Local Lean 4.36.0-rc2 accepted
these declarations against the exact copied definitions from GapRegular
and GapKernel (only propext and Quot.sound; no sorry). Full source
closure is still to be run. The accepted branch_sound/branch_complete
bridge in GapRegular connects trRun to the counted literal machine.

This enables exact counter correlations rather than arbitrary regular
widening. In a finite path, split each 3-run into lengths 0,1,2+z.
For each fixed capped input, successful symbolic output is affine with
disjoint nonnegative variables, and its finite cap image is exact:
each maximal output 3-run has a constant minimum length, plus the sum
of its distinct transported parameters. If its minimum is 1 and has a
stretch marker, it can have cap 1 or 2; otherwise its cap is fixed.
Leading threes may be dropped by normalization (by the existing leading
transport theorem). All other emitted symbols are exact, not clamped.

Preliminary new computational result: from every clean depth-four word
20 3^a 4 3^b 4 3^c 4 3^d 4 3^e 2 (all a..e arbitrary naturals),
the graph of capped odd successors, with pure nested ray wrappers
20(3*20)^j absorbed, is acyclic. In each of the six standard variants
the longest path to an absorber or non-odd event is 3748. This
is a finite graph over all counter sizes, not a bound on the actual
number of returns without absorption. For 0RA/1RA/0RE/1LB absorb
j<=2; for 0RB/1LA absorb j<=3. Counts:

|variant|nodes|edges|direct halt cap states|absorber depths|
|---|---:|---:|---:|---|
|0RA|1952907|2072551|9181|0,1,2|
|1RA|1954069|2074969|9181|0,1,2|
|0RE|1954176|2075072|9181|0,1,2|
|1LB|1964021|2089837|9181|0,1,2|
|0RB|2066897|2280696|9200|0,1,2,3|
|1LA|1964050|2171386|9222|0,1,2,3|

The first four cases reduce the unbounded clean depth-four first
event to the previously classified single/double wrappers. The last
two need a new triple-wrapper decision. The graph computation used a
local C++ implementation of the exact 14-state scanner; a source-table
driven reproducible certificate is being prepared. No new authentic
blank-root nonhalting or Cover claim is made. Do not equate cap-state
counts with disjoint concrete parameter cells or actual root reaches.
