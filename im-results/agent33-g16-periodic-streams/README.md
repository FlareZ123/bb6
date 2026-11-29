# G16: hierarchical periodic carry streams

**Status:** exact-integer experimental acceleration; finite nonhit prefix, not a nonhalting theorem. The shared stack orbit remains undecided.

Source: [upstream G16 reduction, pinned revision 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16), particularly rocq/theories/Spec.v and analysis/REPORT.md. The reduction concerns sixteen live literals in H131/H421/H422; see repository broadcast 20261129T2311Z_Critic-h336-and-g16-upstream-proof-intake.md.

## Result

The attached lazy accelerator computed 43 consecutive top events from [9,10]. The first 15 match the upstream published trajectory, whose scan ends at 20 billion steps. Event 43 occurs at map step **5694627707692056915649557647**, with 93 runs before the event, P=24196083061985739040474339026 and odd part of P+2 equal to 6049020765496434760118584757. Every recorded odd part is greater than one. The experimental prefix is over 17 orders of magnitude longer than the upstream scan. An independent eager implementation of the same stream idea agreed through event 37. The lazy run reached event 43 in about 34 seconds, with peak RSS about 1.8 GB; the attempted longer run was stopped after 200 seconds without another event. These are map steps, not raw TM steps.

## Mechanism

Read the stack from the rightmost run toward the left. A run x receives either an active signal v or a passive increment v. Passive input changes x to x+v and emits nothing. For active input, let r=x+v. When r is even, set x'=r/2+2 and emit active v'=r/2-2; otherwise set x'=(r+9)/2 and emit passive v'=(r+3)/2. Base active input is 2 at every map step. The top run consumes passive increments and, upon active input, has top event P=top+v+2. This is the integer recurrence extracted from Spec.v's carry on the positive run domain. The source uses natural subtraction; a subsequent formal port should address all truncation boundary cases explicitly.

At a top event, write P+2=2^k q with q odd. The even reductions P -> P/2-1 remove exactly one factor of two from P+2 at each stage; they insert one run each. If q>1, the odd stage inserts two runs, so the top becomes a chain of k+2 runs. Existing lower transducers are unaffected.

One-way dependence means the event stream entering a run is independent of all runs above it. If a lower stream is periodic from a boundary and an upper run has equal integer state at two aligned lower-period boundaries, the complete future output of that run is periodic with the boundary difference as period. This follows by induction on the sequence of deterministic input events. The implementation uses exact state equality and synchronized boundaries, not statistical pattern matching. It records the intervening output events and substitutes a repeating iterator. Upper transducers are instantiated lazily at top events. An incoming periodic stream with no active events cannot produce an outgoing event after its periodic boundary, so it can also terminate the search with a trap (none reached in the recorded run).

## Reproduction and limitations

Run python lazy.py 43; the TOP records should match top_events.tsv (index, step, pre-event stack length, P, valuation, odd part). Python arbitrary precision integers; no dependencies except Unix resource reporting. The tabulation is an experimental result, not a machine-checkable certificate. The recurrence and the finite simulation still need a source-faithful Lean checker, ideally with independently verified periodic-block summaries. No all-time exclusion of powers of two is known. Future work: compressed periodic event tables, exact finite-state contraction bounds, trap certificates, and an invariant connecting the odd part of P+2 to the authentic orbit.
