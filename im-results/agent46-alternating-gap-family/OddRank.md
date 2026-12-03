# A linear rank for every odd phase (six alternating-gap variants)

**Theorem (exact canonical-map level, not yet a blank-root verdict).** For F0 in {0RA,1RA,0RE,1LB,0RB,1LA}, take any finite natural gap word G in canonical C(G). Strip its maximal leading run of gap 3, obtaining N(G). Every successive odd canonical return strictly decreases the following natural rank, with the single exception N(G)=20:

* Initial gap weight: 3 for gap 1, g+7 for g>=4, and 0 otherwise.
* Weight of each later gap b with preceding gap a: if b=0, use 6 when a=0, otherwise 8. If b>0, use b+8 when a=0, otherwise b+6.
* Final weight: 1 for the empty word, 2 if the last gap is 0, and 0 otherwise.

The rank R is the sum of these weights on N(G). The exception is a genuine nonhalting growth configuration: S(3^n 20)=3^(n+1)20 for every n>=0, at primitive cost 10n+35 (the gap-2/0 exit with an absent next gap). It follows that **every odd phase, from an arbitrary prepared canonical word, has at most R(G) rank-decreasing returns before an even return, an F1 query, or entry to this explicit infinite growth ray**. In particular any infinite sequence with no even return is eventually on the ray. This is a global termination classification of odd phases, not an all-time safety claim for the blank trajectory.

The rank satisfies R(G)<=sum(g in G)+8*length(G)+2. Unlike earlier funded-stack lemmas, there are no restrictions on inner deficits, arbitrary dirty words, word length, or the sizes of individual gap symbols.

## Exact finite proof

The canonical scan and decoder were derived at the literal-machine level in [section.md](section.md). Construct the odd branch of the left-to-right transducer. The four scan phases are ordinary, after 2 (including its 1-run), after 20 (including its 1-run), and F0/F1 gate; each stores the pending reversed-right run length 0,1,2. Initially the pending length is 1. Emitting a run length pairs it with an existing pending length, producing the exact decoder word; an empty register stores the new length. On scan exit only a nonempty pending register is accepted, and the known first right-run length determines the final output. This is exactly the odd parity condition. Copy state and the 1LB increment-next-gap state handle the unconsumed suffix. The finite table is implemented in [odd-rank.js](odd-rank.js), including the end-of-input transitions, every positive F0 gate, and the F1 rejection.

Normalize the input by excluding initial 3; normalize the output by suppressing leading 3 while no output gap has been emitted. This is legitimate by the exact leading-3 transport identity in [nested-odd.md](nested-odd.md): it changes neither parity nor gates, and commutes with the normalized odd-return map.

Take the product with the preceding-symbol classes (start, zero, positive) for the input and normalized output, and a four-state input matcher excluding precisely 20. Each edge has integer weight equal to newly read input rank contributions minus newly emitted output rank contributions. End edges add the difference of the final weights. Thus every accepting path has total weight R(G)-R(S(G)). The finite graph has no need to store numerical counter values.

### Reduction of arbitrary naturals to the alphabet 0..9

Clamp all input gaps >=9 to 9, preserving the other gaps. The scan table distinguishes only 0,1,2,3,>=4, with fixed shifts of a single suffix gap by -4,-3,-2,-1,0,+1 or +3. Every gap >=9 passes through exactly once, either unchanged or with one such shift; no shift puts it below 5. All new decoder gaps lie in 0..4, and all other suffix gaps are copied. The scan phase, parity, initial/final symbol classes, and stripping of leading 3 are unchanged by this clamping. Increasing any such clamped gap by d adds d to the input rank and d to the output rank: both the initial large-gap weight and the noninitial positive-gap weights have slope 1, and all successor weights depend on the preceding gap only through its zero/positive class. Therefore the rank difference is exactly preserved under simultaneous clamping, even if an input 9 produces output 12. The checker deliberately does **not** clip its output alphabet.

Now retain only graph states coaccessible to the accepting end, calculate integer shortest-path potentials d from the initial state, and check on **every** retained edge (u,v,c) that d(v)-d(u)<=c. Initial potential is 0 and accepting potential is at least 1. These inequalities telescope along arbitrary accepting paths. There is no bound on path length. The certificate results are:

| F0 | coaccessible states | edges | minimum rank drop |
|---|---:|---:|---:|
| 0RA | 28 | 214 | 1 |
| 1RA | 28 | 214 | 1 |
| 0RE | 28 | 214 | 1 |
| 1LB | 34 | 243 | 1 |
| 0RB | 30 | 236 | 1 |
| 1LA | 32 | 241 | 1 |

Run `node odd-rank.js` to reproduce the exact integer checks and potentials. No LP solver, floating-point optimization, machine simulation horizon, or guessed cutoff is used by this certificate. A linear-program search suggested the rank; the above integer certificate is the proof. The six cases now have a finite rank for the normalized odd phase and an explicit terminal nonhalting ray. This may be used for bounded-clock/first-even certificates on arbitrary dirty configurations. The other three variants use a different right decoder and are not yet covered by this theorem.

## Remaining objective

The rank is for **odd** phases. Even returns transfer the leading run into the first counter, so R need not decrease across them. An authentic-root invariant controlling those even returns, or an adequate weighted maximality cutoff, remains necessary. The theorem does not prove that the prepared halting cylinders cannot be reached from blank, and it does not discharge any of the 37 global Cover obligations.