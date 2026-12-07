# H117: exact five-phase synchronous odometer reduction

Literal `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`; H117 is a selected Raw8 premise. Upstream pinned source `google-deepmind/cryptids@272ee417001e81d245a497d6b3ceb1e8ecd0a380`, module `BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF.Proof`. Its R partition excludes 11-prefixes which the authentic root reaches. This contribution extends that partition rather than assuming it.

**Accepted source proof:** [H117Extended.lean](H117Extended.lean) through `root_seed`, audited successfully in [47910576215](https://github.com/FlareZ123/bb6/actions/runs/47910576215) at `620a6e27addf1a9aaebdb2fe130bf838683d3237`. All reported axioms are ordinary Lean axioms. The newer conditional nonhalt bridge, shape lemmas and binary-tail lemmas are tracked separately in the later audits; see memory for exact status. No literal verdict, Raw8 decrement, or global bound change is claimed.

## Physical reduction

The upstream right odometer has tokens L0=0001, L1=0101, L2=001, capacity functions 2c+1, 2c, floor(c/2) respectively. Decrement preserves the drain word whenever capacity is positive. Drain starts with 10 and emits A=1010 for L0/L1, B=100 or Z=000 for L2 according to the incoming capacity parity. State E admits the same stack encoding and the new arbitrary-tail rules R(110 w)->E(L2-stack,w), E(1010 w)->E(L1-stack,w), E(000 w)->R(stack,001 w), E(010 w)->R(L2-stack,w), E(1000 w)->R(L1-stack,w).

Use phases H=R(10 w), P=R(0 w), Y=E(10 w), X=E(0 w), N=R(w). Each successful token step consumes one input A/B/Z and appends exactly one emitted drain token. The full fifteen-case table is `aStep`. Let u=capacity+1. D(e) means B for odd e, Z for even e.

| phase | A | B | Z |
|---|---|---|---|
| H | H,2u,A | P,2u,A | H,floor((u-1)/2),D(u-1), u>=3 |
| P | Y,floor(u/2),D(u),u>=2 | X,floor(u/2),D(u),u>=2 | P,floor(u/2),D(u),u>=2 |
| Y | Y,2u-1,A | X,2u-1,A | P,2u-1,A |
| X | H,ceil(u/2),D(u-1) | P,ceil(u/2),D(u-1) | N,2u-2,A,u>=2 |
| N | N,2u,A | N,ceil(u/2),D(u+1) | N,floor(u/2),D(u),u>=2 |

The kernel proof gives an actual positive TM return from H(empty stack, word) whenever the word scan, including three blank Z blocks, ends N at capacity zero: new word is the emitted token sequence plus B. The initial machine reaches the exact seed
```
AAAAAAZAAAAABABABAZZAZBABAZZBBBZZZB
```
after 264 certified extended-hub transitions from upstream step_init. A closed invariant of the partial regular cycle function on this seed would prove nonhalting. A blocked arithmetic step is NOT a halt claim.

## Mathematical shape and tail

Give A weight +1, B/Z weight -1, phase offsets H,Y=0; P,X=2; N=4. Each transition obeys output weight + old offset = input weight + new offset. Therefore after every prefix the output height equals input height plus current offset (when starting H). Successful regular cycles add four tokens, preserve total height, and never decrease any old prefix height. Phase N is absorbing, and BZBZ forces N from every phase.

In phase N on a suffix of d down tokens, write b_i=1 for B, 0 for Z, and W=sum b_i*2^i (little endian). The arithmetic is u'=floor((u+b_i)/2), output bit (u+b_i) mod 2. Thus for u>=2^d all guards hold, final u=floor((u+W)/2^d), and emitted d-bit value is (u+W) mod 2^d. In particular if u<=8*2^d and u+W>=8*2^d, final u=8 (capacity seven). Three additional blank Zs reach u=1 with emitted ZZZ, then drain appends B. This is the exact binary-tail theorem, not an approximate recurrence.

## A sufficient quantitative safety criterion (paper proof)

Let t have end height -1 and last letter B. Let a be the initial A-run length. Choose a cut k after both the first entry into N (determined by the phase-only automaton) and the last A, leaving d>=1 down tokens. Let h_i denote the height before token i (zero-based). Assume h_i>=2 for a<=i<k and
`E = sum_{a<=i<k} 2^(-h_i) <= 1/32`.

For a successful prefix, define q=u/2^(h_i+offset(p)). During the initial A-run q=1. Each of the fifteen table rows gives q_next >= q - 2*2^(-h_i). For example HZ subtracts (1+e)*2^-h, P subtracts e*2^(-h-2), Y subtracts 2^(-h-1), XZ subtracts 2^(-h-2), XA/B adds either zero or 2^(-h-2), and N down adds (input bit-output bit)*2^(-h-4). The A-doublings in H/N preserve q. Hence inductively q>=15/16 up to k. Since h_i>=2 and offsets are nonnegative, u>=4 at each guarded pre-cut step, proving that these steps really exist. Also q<=1 by induction: the only increases are ceiling-halving, which maps u<=2^j (j>=1) to ceil(u/2)<=2^(j-1). At k, h_k=d-1 and offset=4, so
`15*2^(d-1) <= u <= 8*2^d`.
The suffix ends B, hence W>=2^(d-1). The exact N-tail result above implies final u=8 and a regular return. This is a sufficient one-cycle theorem; it does not prove that the criterion is invariant.

Write delta=8*2^d-u, so the emitted down suffix has value W-delta. In particular delta<=16 E*2^d. If W has at least s+1 high repeated ZZZB blocks (with d>=4(s+1)), its lower d-4s bits have value >=2^(d-4s-1). When E<=2^(-4s-5), no borrow crosses into the top s blocks, so those s blocks survive and the appended ZZZB gives s+1 high blocks. This gives a concrete sufficient tail-stability test. A remaining central obstacle is proving that the next first-N/last-A cut stays high enough for the energy bound to propagate. Simple nonnegative proper-prefix height plus final height -1 and reverse valuation 1 is insufficient: AAZZB blocks at the second Z in phase H (u=1), despite meeting those conditions.

## Exploration

`python3 explore.py --cycles 1500` implements exact integer recurrence and checks shape and energy. All 1500 regular returns from the certified seed succeeded, length growing by 4 and leading A-run growing approximately 1 per two cycles. The sufficient energy test fails only during the early transient (last failure cycle index 9). At index 1499: length 6031, leading run 755, cut 3313, cut height 2717, E approx 2.6383e-227. These are finite observations, not evidence that an unproved invariant is universal. The promising next task is a genuinely inductive energy/synchronization bound, not deeper replay or repeated audit.
