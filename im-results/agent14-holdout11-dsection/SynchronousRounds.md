# A 53-state synchronous relation for complete H011 rounds

This strengthens [PhaseTransducer.md](PhaseTransducer.md). No marker-five parser restriction is involved.

## Bounded delay and exact synchronous composition

For every reachable vertex q of the right/left phase transducer there is a unique integer lag potential p(q), with p(start)=p(end)=0 and p(v)=p(u)+|read|-|write| on every edge u→v. The exact right potentials are {0,1,2,5}, and left potentials are {0,-2,-3,-4,-5}. Thus every complete raw path preserves word length, and at vertex boundaries at most five unmatched symbols need be buffered.

For each transducer vertex q, construct product states (q, unmatched-input, unmatched-output). At each edge append its input/output labels to the two buffers; emit pairs in order until at least one buffer is empty. The lag equality bounds the nonempty buffer by five. Accept only at end with both buffers empty. This finite paired-symbol NFA accepts exactly the padded input/output convolution of the original rational relation, by path induction in both directions. Split each finite emitted sequence into single-pair edges, then determinize and minimize. The right and left relations have 13 and 16 DFA states respectively, including rejecting sink.

Their composition is exact by matching the intermediate symbol at every position in the product automaton. Project away that symbol, determinize and minimize: the resulting **53-state DFA** recognizes one complete normal right-then-left round on common sufficiently padded tape words. Sufficient padding exists for every numeric round, because each finite phase consumes only finitely many blank cells and its raw relation preserves physical length. Conversely every accepted pair is a genuine round modulo outer zero padding. This proof uses the already derived exact phase relations; the synchronous construction is not yet kernel-checked.

## Closure certificate

Let D be a padding-saturated DFA of valid odd-right configurations. To prove forward closure, check emptiness of the finite triple product (53-state round relation, D on input, complement D on output). A BFS either exhausts this product, certifying closure for every valid numeric round, or returns an exact counterexample pair. Together with the authentic seed #1111111 and disjointness from the exact eight-state right-phase hazard language, this proves blank nonhalting. No finite width or round bound is involved in the closure test.

[phase_sync.py](phase_sync.py) constructs the relation and implements this BFS. Run python phase_sync.py in the dossier directory. The local deterministic-seed cross-check used 5,000 odd-right pairs (3,947 normal rounds and 1,053 halting right phases); each normal endpoint has exactly one accepted physical padding alignment among all alignments of its numeric result. This is corroboration, not the universal proof; the proof is the lag and exact automata construction above. A 625-state exploratory run grammar yields a concrete closure counterexample after visiting 943 product vertices, versus approximately 84,000 NFA vertices in the previous preimage method. No inductive invariant or H011 decision is claimed yet.
