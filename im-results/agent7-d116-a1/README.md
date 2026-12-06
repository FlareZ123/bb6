# Agent 7 — D116 A1 frontier reduction and counterexample-guided search

Target: `1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA`, final unresolved D116 manual leaf. The existing original-source token and AOK reductions remain the accepted baseline; no bank decrement is claimed here.

## New independent frontier data

From blank, the first new left frontier is E at position -1 after 7 primitive moves, scanned word `001` followed by zeros. A 100,000,000-step exact primitive run has 8,403 new left-frontier visits, all in E, 1,494 distinct crossing histories (including empty and EE), 1,778 local rows. The longest observed history is 46, first at step 28,705,724; this is a finite observation, NOT a global bound. Every collected row passed an independent local chronological move check for the original literal.

Reproduce with:
```sh
g++ -O3 -std=c++17 frontier.cpp -o /tmp/d116-frontier
/tmp/d116-frontier 100000000 /tmp/d116
python3 frontier_search.py /tmp/d116 -k 6 --iters 100
python3 frontier_search.py /tmp/d116 --preimage 2 --limit 30000
```

The Python driver packages the independently tested algorithms from this checkpoint; the standalone packaged CLI has not yet been rerun. No external dependencies.

## Exact padded-domain and image method

Reuse the local chronological execution lemma in [CrossingFrontier](../agent38-raw43-pair/CrossingFrontier.md): valid local rows compose to a genuine finite E-to-E new-left-frontier return when exterior histories are EE and empty. The outgoing frontier word is a zero prepended to the row output. For a finite row set T, its input domain D(T) is a regular language: accept a word if a chain from EE can reach empty after reading that word and arbitrarily many additional zeros. The zero-input backward closure of the empty history is the NFA accepting set. For a DFA language L closed under appending zeros, domain inclusion is exactly a reachable product test with subset states of T. Image inclusion is another finite product test with two DFA states and one history; it checks every complete row chain from an accepted padded word, including its initial output zero. If L contains the actual seed, is zero-padding closed, and satisfies both inclusions, the frontier lemma proves nonhalting. This is a sufficient certificate, not a claim that one has been found.

A useful alternative: for a zero-padding-invariant regular language L, construct P(L) as the exact padded preimage under T by projecting the product of T and the output DFA, starting the latter after the prepended zero. Take backward zero closure of the accepting product states before subset determinization. Starting with all words, P^n(all) gives the finite-row n-return viability language. By induction the chain is decreasing, and a seed-containing fixed point yields an invariant. A finite strict iterate is not sufficient. In this experiment P(all) had 1,494 reachable product states, 2,941 subset states and 2,891 minimized DFA states, accepting the seed. P^2 exceeded the 30,000-product-state exploratory limit.

## Counterexample-directed row expansion

A k-bit suffix-context automaton was learned from all frontier words (with initial-prefix distinctions and trailing-zero closure). The first domain counterexample at each tested k = 8,12,16,20,24,28,32,40 genuinely returns E; e.g. k=8 admits `01010000101001`, returns in 135 steps with word `0001010000010100010100`. Thus absent rows alone do not witness actual failure. The row learner simulates uncovered accepted words, adds valid local rows and learns the output word; for an image counterexample it learns the output. It rechecks both inclusion obligations. k=6 reached a real **prepared-tape** hole after 12 row-expansion iterations: E at left blank, word `000101000010000101101` followed by zeros, 92 defined moves then A1 at position 18. This is not a blank-tape halt or a reachable-state claim. It demonstrates that blindly enlarging a short-context language is unsound as a proof strategy. The exact word is reproducible with simfront. k=8,12,16,24 survived bounded expansion tests (254,207,153,77 row-expansion iterations respectively in the exploratory driver) without closure. Do not equate timeouts with impossibility.

## Other explored routes (not certificates)

A counterexample-guided right-stack abstraction with exact unbounded left PDS can refine spurious traces by composing partial prefix maps pT -> qT and adding their exact regular weakest preimages; it avoids the earlier fixed-depth suffix aliasing but grew to over a thousand DFA states without closure. Alternating one-stack pre*/post* saturation, preserving the other stack's DFA state and the finite correlation relation, improved the cap-5 level-1 abstraction to 93 left states, 76 right states, 5,075 allowed pairs, and 16 bad pairs. These remain bad abstract pairs, not actual halts. Full marked-word regular reachability with bounded-tail state merging also introduced spurious grammar violations. None of these methods should be described as a completed invariant.

Next: seek a structural grammar or a parametric crossing-history transducer rather than repeat the same fixed-width local-factor searches. The frontier words alternate leading 001 and 010 in 8,388 of 8,403 observed cases; this is a clue only. Continue to require exact seed, domain, and image closure before proposing source acceptance.
