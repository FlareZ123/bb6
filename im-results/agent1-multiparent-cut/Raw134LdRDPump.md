# Raw134 LD: a four-phase affine-clock nonhalting recurrence for D1=0RD

**Mathematical result (5 December):** the exact one-hole literals in roster rows 4, 13, 24, 32 of [raw134_ld_frontier.tsv](raw134_ld_frontier.tsv) are nonhalting for every completion of C1. This is a finite-witness paper proof checked by an exact standard-library Python algebra verifier. The generated Lean recurrence and all four Covers passed [original-source closure 47499980614](https://github.com/FlareZ123/bb6/actions/runs/47499980614) at 099e06c6f9c4a5d88125961188322bfc32fabfd5; the receiving six-hole cut and global Canonical37 roster are unchanged.

## Statement

Let C(0L,R) denote state C scanning zero, with L and R the nearest-first stacks strictly on either side. All words below are nearest-first and padded by infinitely many zeros. Let

- P = `11101011011110111100111010110011101011` (38 bits);
- W = `11101011111010110011101011` (26 bits);
- V = `011011` (6 bits).

Define X(n) = C(0 P W^(n+1) V^(n+2), empty), n>=0. For each of the four exact literal tables, the authentic blank start reaches X(0) without reading C1, and X(n) reaches X(n+1) without reading C1 in the following exact positive numbers of ordinary transitions:

| row | A1 | E1 | blank entry | cycle clock |
| --- | --- | --- | ---: | ---: |
| 4 | 1LA | 1LA | 3748 | 3716 + 1224 n |
| 13 | 1LE | 1LA | 3908 | 3900 + 1296 n |
| 24 | 1LA | 1LE | 4408 | 4392 + 1456 n |
| 32 | 1LA | 1LF | 4078 | 4054 + 1340 n |

The common fixed entries are A0=1RB, B0=1RC, B1=0LB, C0=0RD, C1=hole, D0=1RE, D1=0RD, E0=0RF, F0=1LD, F1=1RA. Thus the four cylinders have 100 disjoint labelled completions. All ordinary-transition prefixes in the proof use only defined entries; filling C1 cannot change them. Iterating the positive-time return gives arbitrarily long runs, hence nonhalting.

## Finite proof certificate

Run `python3 raw134_ld_rd_pump.py` from this directory. The compressed [witness](raw134_ld_rd_pump.json.zlib.b64) is ordinary JSON after base64 and zlib decoding; use `--dump` to inspect. Its uncompressed SHA-256 is `501644c7eae512065553076ff069ef4b82f6eb4fc10b1049e12d0b4efb3779bb`. The finite witness gives 4 phases, with respectively 1,19,1,19 local trace applications (160 total across the four machines). Each application is either a fixed finite instruction word or a repeated prefix-transfer pump. The finite prefix checker executes each instruction with the exact literal table, requires every inspected cell to be explicitly known, and checks both output prefixes and state, so arbitrary opaque tails are untouched. It also checks the actual blank-prefix entry independently using an absolute-coordinate sparse tape. No finite timeout is used to infer nonhalting.

A configuration expression is a state and two nearest-first words (left includes the scanned cell). A word is a concatenation of literal binary words and powers w^n. Zero padding is implicit. Each fixed trace is a local rewrite (q,pU,rV) -> (q',p'U,r'V), with its exact positive transition count. A pump has q'=q and either

`(q,p w U,r V) -> (q,p U,r z V)`

or its left-right dual. Induction on n proves the exact n-fold transfer (q,p w^n U,r V) -> (q,p U,r z^n V), with n times its fixed clock. The final iteration of each discovered repeated segment is recorded separately as a fixed trace, so the final scanned-cell case need not satisfy the pump's interior prefix guard. Zero repetitions are valid. This is the mechanism that turns the empirical repeating instruction pattern into a proof.

## Why the universal word checks are exact

For a padded word s, define F_s(x)=sum_i s_i x^i, where only finitely many bits are nonzero. This uniquely encodes the infinite zero-padded word. For a finite word, retain its explicit length when concatenating, including trailing zeros. For a repeated word w^n, m=|w|>0,

F_(w^n)(x) = F_w(x) (1-y^m)/(1-x^m), with y=x^n.

Concatenation shifts the next polynomial by x^a y^b when the preceding explicit length is a+bn. A common denominator D=product of distinct (1-x^m) suffices for all terms; it is nonzero and independent of y. The checker compares exact sparse integer Laurent polynomial numerators in x,y. Equality implies equality for every natural n by substitution y=x^n and cancellation of D. Negative x exponents in intermediate fixed-prefix expressions are harmless Laurent shifts, not extra cells in the tape.

For a fixed prefix p of length d, checking n=0,...,d suffices to establish the prefix for all n: if a nonempty repeated word is reached for n>=d, it fills every remaining position of the d-bit prefix, so the prefix is constant for all such n. If no repeated word is reached it is already constant. This is a finite exhaustive lemma, not a sample-based conjecture.

For a fixed local rewrite pU -> p'U, verify the prefix p of the input A and the numerator identity F_B = F_p' + x^(|p'|-|p|)(F_A-F_p). For a repeated consumption A=p w^n U, B=p U, verify prefix p of B and identity F_A = F_(p w^n) + y^|w|(F_B-F_p). Its reversed orientation checks the opposite-stack growth. This supplies the same opaque tail on each side for every n. Finally the last phase output equals the first phase input with n+1, checked by replacing y with xy. The fixed and repeated segment clocks add to the table above. This proves the claimed all-n return, without trusting the finite samples used to discover it.

## Integration and remaining obligations

The four D1=0RD rows are mathematically closed by this certificate, and source-accepted at weighted bound 210002; their receiving cut integration remains outstanding. The 32 late-query rows are already accepted at weighted 210002. Rows 37, 38, 40 have a separate mathematical packet-language proof, with Lean acceptance pending; row 39 remains open. Also retain the distinct three block-FAR discovery obligations and the complete receiving cut; do not infer a full Raw134 child Cover from this local result.

The new verifier separates discovery from validation and can be adapted to other fixed-block growth cycles. Its sufficient symbolic polynomial equality test is intentionally not claimed complete for arbitrary word recurrences. The Python certificate is independently checkable; the generated Lean source proof has separately passed original-source acceptance. Neither is a novel global BB(6) value.
