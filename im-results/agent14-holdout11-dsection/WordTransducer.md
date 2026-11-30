# H011: a finite-state, strictly growing marker-five return relation

**Status:** sound restricted relation derived from the existing kernel-checked cap lemmas, not a halting decision. The new finite graph and certificates are JavaScript checks; this incarnation could not run Lean. The exact open target is the closure premise of `fiveInvariant` in [D0CertifiedParser.lean](D0CertifiedParser.lean).

## Reduction to regular-language closure

Write finite binary words least-significant bit first, with infinite zero padding. A nonzero canonical word ends in 1. Define S=111100, P=001111, F=1111, K=00001111 and J=00110011. Prefixing a word w to the representation of b denotes `val(w)+2^|w|*b`. In particular, S^m represents `push111100 m`, P^m represents `pairHalf m`, K represents `specialHalf`, and P^m J represents `flatZeroHalf m`. The four modes AN, AT, PN, PT are the source's augmented/plain normal/terminal interfaces.

[word_transducer.js](word_transducer.js) tabulates 33 rules. Each consumes a run of 6m+n ones and a fixed zero gap, emits a fixed prefix, m repetitions of a six-bit word, and a fixed postprefix, and either copies the unexamined suffix or enters a recursive mode. For a one-zero jump, the next positive suffix starts with one 1; reading that bit and supplying five virtual ones implements the exact pre-4 operation of `zeroOneJump`. The ordinary two-gap recursive rules necessarily enter a mode which reads a positive even run, as required by the source's positivity premise.

The only two-pass restart rules included are those whose first-pass augmented-normal output begins S. For x=64b+15, the second-pass parse is the source lemma `plainFour 0 b`, so its output is b and its exact clock is 15. The source's `augZeroShortNormal` and `plainZeroShortNormal` therefore reduce to a single recursive normal-mode call with its leading S checked and removed. General two-pass restarts are **not** included. This is a deliberate underapproximation; failure to find an accepting path is not a machine halt.

The top emits F before AN output, or SF before AT output after checking and deleting two initial zeros. These are the paired marker-five return formulas in the original parser. The control graph stores any virtual input prefix and any pending output deletion prefix. Each edge consumes only the matching virtual/input symbols, and only matching dropped output is removed. At physical EOF it may supply zero padding for the remainder of a required input block; after that no actual input can be read. Copy mode does not generate extra padding. A pending all-zero deletion at EOF is justified by the infinite zero suffix.

Induction on the finite mode derivation of an accepting path, with the repetitions interpreted as the source parameter m, gives an exact source-supported cap proof. The restricted restart induction uses the additional plainFour lemma above. The top-level AN or aligned AT constructor then gives a positive-clock `FiveReturn`. Thus if a regular language L contains 1111 and every canonical w in L has a transducer output in L, `fiveInvariant` proves primitive blank-start nonhalting. This is an existential closure condition, not a universal assertion that every arbitrary tape is safe.

## Bounded-lag theorem and progress measure

The nominal prefix-length change for the mode output is

| Mode | Potential |
|---|---:|
| AN | -2 |
| AT | -3 |
| PN | -6 |
| PT | -3 |
| copy | 0 |

Every rule has the same six-bit input and output loop lengths; its non-loop contribution plus the child potential equals the parent potential, counting virtual input as added input and deleted child output as removed output. This identity is checked for all 33 rules in `lengthCertificate`. Top-level nominal change is +2 (AN) or +5 (AT). Consuming implicit trailing zeros can increase the change for canonical finite words; it cannot invalidate the arithmetic proof.

More precisely, the corrected decorated graph has 209 control states, of which 123 can reach acceptance. Exhaustive reachability over the tuple (control, output length minus input length, last actual input bit, last emitted output bit) visits 385 tuples, never leaving the lag interval [-1,16] at macro boundaries. For every accepting path whose input ends in 1, the output ends in 1 and the possible length changes are exactly the finite set {2,4,5,6,7,8,9,12}. This is a finite graph proof of strict growth on **every accepted canonical return**, not a finite orbit experiment. The checker fails immediately if an edge leaves the claimed interval or an accepted canonical pair violates growth. Run:

```sh
node word_transducer.js
```

Strict growth excludes a literal finite cycle of canonical marker-five data in this relation and permits a finite prefix to be separated from an inductive tail-language certificate by a minimum length. Bounded lag also enables a synchronous two-track automaton representation; an unbounded integer stack need not be part of the transducer state.

## Search frontier

[word_invariant_search.js](word_invariant_search.js) supplies BigInt arithmetic replay and finite regular-language closure checking. In particular, it searches for a counterexample to L subset Pre(L) using the input DFA and the subset of transducer/output-DFA states. It is a candidate synthesizer, not an accepted machine decision.

The first six unrestricted backward safety approximations were constructed in the initial graph, retaining the seed; the minimized state counts were 81,360,657,1719,2942,4955. The seventh exceeded a 25,000-state construction limit. Sample-inferred k-gram languages also fail closure, commonly because legal synthetic short words produce a new permissible packet not in the sample. A protected one-zero gap appears at actual marker-five return index 853 in the arithmetic replay (index zero is the seed); it subsequently disappears. Thus even alignment of all bit pairs is not a valid invariant. All these are exploratory observations; no closure fixed point has been found.

The next useful task is to find a regular inductive tail language exploiting bounded lag and the stable eight-run prefix, with a finite authentic prefix reaching that language, or to extend the restart relation if a true required return lies outside it. The prepared even-run halt in D0EvenObstruction prevents a blanket even-run hypothesis.
