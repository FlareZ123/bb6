# Raw134 LD: a residue-typed packet invariant for the RF trio (rows 37, 38, 40)

**Historical complementary paper proof:** the three exact C1-hole descendants with E1=1RF and D1=1LA,1LE,1RA are nonhalting for every completion of C1. The proof is a positive-time inductive language on marker configurations; it does not depend on a conjectural exponential epoch formula or on a finite simulation cutoff. The distinct D1=1LF row 39 is not covered by this argument; a separate alternating-carry theorem is source-accepted in [47364637359](https://github.com/FlareZ123/bb6/actions/runs/47364637359). The RF trio's alternative recursive seven-zero-carry proof is source-accepted in [47363236506](https://github.com/FlareZ123/bb6/actions/runs/47363236506).

The common table is

`1RB 1LA 1RC 0LB 0RD --- 1RE d 0RF 1RF 1LD 1RA`,

where d is respectively 1LA,1LE,1RA. Use nearest-first words, implicit infinite zeros, and C(L,R) for C scanning 0, with L strictly left of the head and R strictly right. Let P=111010, S_b=(0111)^b, and M(a,b,R)=C(P 1^a S_b,R). The authentic blank run reaches M(5,0,empty) after 85,89,87 transitions respectively. The attached finite local-rule checker independently checks these entries.

## Primitive-local rules, valid for arbitrary untouched tails

All the following returns start and finish in C scanning zero; each has positive ordinary transition cost. A letter U or V denotes an arbitrary infinite zero-padded tail, not a sampled word.

For n>=0, the three B-sweep rules are:

| input C(L,R) | output C(L',R') | ticks (rows 37,38,40) |
| --- | --- | --- |
| (1^n 0 U, 11 V) | (1 U, 0^(n+1) 1 V) | n+6, n+10, n+8 |
| (1^n 0 U, 0000 V) | (1 U, 0^(n+1) 111 V) | n+14, n+18, n+16 |
| (1^n 0 U, 00011 V) | (1 U, 0^(n+1) 1111 V) | n+16 for all |

The first fixed entry reaches B with its left list (including scan) equal to 11 followed by the original L; the right lists are respectively 1V,111V,1111V. The entry clocks are (3,7,5), (11,15,13), and (13,13,13). Then execute B1 exactly n+2 times and B0 once. The B1 loop erases ones moving left, and B0 writes 1 and moves right to C. This supplies the all-n rules.

Three fixed rules, each independent of d:

| right prefix | output left | output right | ticks |
| --- | --- | --- | ---: |
| 0011 V | 1 L | 001 V | 11 |
| 00101 V | 110 L | 00 V | 9 |
| 001000 V | P L | V | 6 |

The attached checker executes each finite entry and fixed rule with two opaque tails and refuses to inspect either. Thus these are local identities, not bounded checks of the full orbit. It also checks B1 and B0 in each literal table.

## Marker-return lemma

Suppose a>=3, b>=0. Let R be empty, or R=0^j 1^p T where p>=8 and j=0,3,or >=7. In the nonempty cases assume T is empty or starts with at least three zeros. Define the following pair (v,U):

| R case | v | U |
| --- | ---: | --- |
| empty | 8 | empty |
| j=0 | p+4 | T |
| j=3 | p+7 | T |
| j>=7 | 8 | 0^(j-4) 1^p T |

There is a positive-time return to another marker:

* if a>=5, M(a,b,R) -> M(3,b,0^(a-5) 1^v U);
* if a=3, M(3,b,R) -> M(v,b+1,drop3(U)).

Here drop3 removes the first three zeros of U; for empty U it leaves the blank infinite tail empty. All nonempty U in the cases above have at least three leading zeros. We do not use a=4.

### Proof of the marker lemma

The first two B-sweep rules (left leading runs 3 and 2) turn M into C(1^(a+1) S_b, 000 1^(v-2) U). The first sweep uses 0000, 11, 00011, 0000 respectively in the four R cases; the second always uses 0000. In the empty case, zeros beyond the support are genuine zeros. The third sweep uses 00011 with n=a+1, leaving right 0^(a+2) 1^v U and left 1^4 S_(b-1) if b>0, otherwise 1.

Apply the 0000 rule once for each of the b remaining left packets. Each has n=4 and consumes one packet, with the first output right 0^5 111 0^(a-2) 1^v U and subsequent outputs prepending another 1110 after the five leading zeros. After these b sweeps the left is 1. One final 0000 sweep with n=1 yields

`C(1, 00 (1110)^b 111 0^(a-2) 1^v U)`.

This formula holds also for b=0 by direct use of the same sweep.

Apply 0011 twice to obtain left 111. Reconstruct the b packets: one 00101 and then one 0011 transforms

`C(111 S_k, 0010 111 V) -> C(111 S_(k+1), 001 V)`.

After b such pairs the configuration is C(111 S_b, 001 0^(a-2) 1^v U).

If a>=5, 001000 removes three zeros and prepends P, giving the first claimed marker. If a=3, the next 00101 creates left 11 0 111 S_b and right 00 1^(v-1) U. Apply 0011 exactly v-2 times, obtaining C(1^v S_(b+1), 001 U). Now 001000 is valid because U has at least three leading zeros (including the blank case). It produces the second marker. Every rule above has strictly positive cost and avoids C1.

## Inductive packet language

A right packet (j,p) encodes 0^j 1^p. In every packet p>=8. Use the following three mutually compatible marker types:

* Type A: a=5 mod 7, a>=5, R empty.
* Type B: a=3, R nonempty and well typed.
* Type C: a=1 mod 7, a>=8, R nonempty and well typed.

A nonempty packet list is well typed when it has one of the following forms.

* One final packet: (j mod 7,p mod 7) is (0,1) or (3,5), with j>=0.
* A nonfinal first packet: (j mod 7,p mod 7)=(3,1), with j>=3.
* Every subsequent nonfinal packet: (j mod 7,p mod 7)=(6,1), with j>=6.
* The final packet when not first: (j mod 7,p mod 7)=(3,1) or (6,5), with j>=3.

These conditions refer to actual maximal alternating runs, so noninitial j are positive. All right prefixes satisfy the marker lemma: first j is 0,3,or >=7, and all later gaps are at least 3. The left tail S_b is arbitrary (b>=0).

### Closure (complete cases)

1. Type A, empty R: the a>=5 return gives a'=3, b'=b, a single final packet (a-5,8), type (0,1). This is B.
2. Type C with j=0: the first packet is necessarily the only one, p=1 mod 7. The return gives a'=3 and final packet (a-5,p+4), type (3,5). This is B.
3. Type C with j=3: the return gives a'=3 and leading packet (a-5,p+7), preserving p mod 7 and all later packets. The first j changes from 3 to another value congruent to 3; final/nonfinal types remain correct. This is B.
4. Type C with j>=7: the return gives a'=3, first packet (a-5,8) of type (3,1), followed by the old first packet with j replaced by j-4. If the old packet was nonfinal, it becomes (6,1); if final, its type changes (0,1)->(3,1) or (3,5)->(6,5). Thus B.
5. Type B with j>=7: a'=8, b'=b+1, replace first j by j-7, preserving all packet types. This is C.
6. Type B with j=0: only final packet (0,1) is possible; a'=p+4=5 mod 7, b'=b+1, R empty. This is A.
7. Type B with j=3: if final, its type is (3,5), and a'=p+7=5 mod 7 with R empty, giving A. If nonfinal, p=1 mod 7 and a'=p+7=1 mod 7. Remove first packet and decrease next j by 3. A subsequent nonfinal (6,1) becomes (3,1), while a final (3,1) becomes (0,1) and a final (6,5) becomes (3,5). This gives C.

The authentic entry M(5,0,empty) is type A. Each marker therefore reaches another marker in positive ordinary time, with every transition using one of the eleven defined entries. By induction there are arbitrarily long valid blank prefixes, and any completion at C1 shares all those prefixes. Nonhalting follows. This proves three one-hole cylinders, hence 75 labelled completions. No assumption of the observed exponential b growth is needed.

## Formal gate and remaining work

This document is the complementary paper-level proof with exact finite primitive witnesses. The three leaves' alternative original-source Lean Covers in `Raw134LdRFCovers.lean` passed run 47363236506; row 39's separate `Raw134LdRF39Cover.lean` passed run 47364637359. The RD quartet passed run 47499980614. All forty hard LD leaves are source accepted; the exact receiving Cut and parent composition remain necessary. See [the maintained LD dossier](Raw134-0RF-1LD.md).
