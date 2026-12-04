# H041: exact digit-stack return reduction

**Open, not a Cover.** This reduces the live singleton H041,
`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`, to a finite-word rewriting
problem with explicit end conditions. The blank orbit enters the root
`D([], [3])` after 8 defined transitions. The new contribution is the
closed return formula, not a finite simulation or a new stack encoding.
The underlying stack modes were introduced by the pinned upstream
[StackReduction module](https://github.com/google-deepmind/cryptids/blob/0190be4d8e6361128fa18c4d279021cdf5df16f3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean).

## Exact local rules

A digit d encodes 1^(d+1) followed by a zero, with each stack listed
inside out. A through E scan the separator zero between stacks;
BR is B scanning the first one of the right stack (or B0 if empty).
Write b(S,k) for adding k to the first digit, with b([],k)=[k-1]
for k>0. All displayed clocks count defined primitive transitions.
A missing transition is not counted.

* A(L,R) -> BR(b(L,1),R) if R nonempty, otherwise B(b(L,1),[]), cost 1.
* B or D with R=[] -> C(b(L,1),[]), cost 1.
* B or D with R=0::S -> BR(0::b(L,1),S), cost 3.
* B or D with R=d::S, d>0 -> D(b(L,d),0::S), cost 3d.
* BR with R=[] -> C(b(L,1),[]), cost 1.
* BR with R=(3k+r)::S: first add 3k to L (identity if k=0).
  For r=0, enter E(b(L,1),S) at extra cost 1; for r=1, reach
  the missing F0 transition after extra cost 2; for r=2 enter
  B(b(L,3),S) at extra cost 3. Add 3k to these costs.
* C([],R) -> A([],b(R,1)), cost 1.
* C(0::S,R) -> D(S,b(R,2)), cost 2.
* C(1::S,R) -> C(b(S,1),b(R,2)), cost 4.
* C((a+2)::S,R) -> E(a::S,b(R,2)), cost 4.
* E([],R) -> B([0],R), cost 2.
* E((2k)::S,R) -> D(S,0^(k+1)++R), cost 4k+2.
* E((2k+1)::S,R) -> C(b(S,1),0^(k+1)++R), cost 4k+4.

These follow by the elementary primitive rules (sweep repetitions in B/D,
BR and E); a separate direct tape interpreter compared 10,000 random
prepared stack transitions, including halts. C1 must bump the right digit
twice: the raw four-step sequence is C0,A1,D1,B0. Do not copy the apparent
three-bump statement in the pinned text without checking its actual source
and proof.

## Closed return formula

For even d define
`K(d)=0^(1+d/2) ++ [2]`,
and `J(0)=[4], J(d)=[2] ++ 0^(d/2-1) ++ [2]` for positive even d.
Concatenation below is literal word concatenation. Let the input root word
be nonempty, with first digit in {0,2,4}, subsequent digits in {0,2},
except that its last digit may be 3. The singleton [3] is also allowed.
Scan pairs (d,2) from the left until the first pair whose second digit
is not 2, or EOF. The following cases partition the domain:

1. First zero-stop: input
   `[d0,2,...,d(j-1),2,dj,0] ++ S`.
   Return `J(d0) ++ K(d1) ++ ... ++ K(dj) ++ S`.
2. Terminal-three even position: input
   `[d0,2,...,d(j-1),2,dj,3]`.
   Return `K(d0) ++ ... ++ K(dj) ++ [0]`.
3. Terminal-three odd position: input
   `[d0,2,...,d(j-1),2,3]`.
   Return `K(d0) ++ ... ++ K(d(j-1)) ++ [0,0,3]`.
4. Odd length, even last digit: input
   `[d0,2,...,d(j-1),2,dj]` with j>=1.
   Return `J(d0) ++ K(d1) ++ ... ++ K(d(j-1)) ++ 0^(1+dj/2) ++ [3]`.
   For singleton [0], return [5]; singleton [d] with d>0 even
   returns [2] ++ 0^(d/2-1) ++ [3].
5. Even length, all-pass: input `[d0,2,...,dj,2]`.
   Return `K(d0) ++ ... ++ K(dj) ++ [1]`.

Every indicated return is to D with empty left stack, after a positive
finite run, without reading F0. Cases 4 singleton-zero and 5 leave the
restricted alphabet; these are **escape conditions, not halts**.

### Proof of the formulas

After scanning the pairs through digit dj, just before its second
member, the mode is BR with left stack
`[0,dj+4,...,d1+4,d0]` (omit the +4 terms if j=0).
This follows inductively: BR2 bumps the leading digit by 3, then B/D
consumes the next digit and puts a zero on the left. The right remainder
is precisely the unscanned suffix.

For zero-stop, BR0, E1 place the machine in C with the first stored
digit bumped once and a leading zero on the right. For each stored
a=d_i+4 (i>=1), C(a+1) -> E(a-1) -> C(b(tail,1))
replaces a right word 0::T by `0 ++ K(d_i) ++ T`.
The last digit d0+1 then replaces 0::T by J(d0)++T (for d0=0,
two C transitions; for positive d0, C,E,C). This proves case 1
by unwinding the reversed stored stack.

The even unwind identity is
`D(a::L,0::0::T) -> D(L,0^(a/2+1) ++ [2] ++ T)`
for even a. Its sequence of macro modes is D,BR,E,C,E,D:
the first three transitions bump a twice, C subtracts two
and bumps the right head to 2, then E drains a in pairs.
All intermediate steps are defined. For BR3, reduction by 3
and BR0 produce E(4::S,[]), which enters D(S,[0,0,0]).
For the even all-pass end BR2 followed by B-empty, C(4::S,[])
enters D(S,[0,0,1]). Repeated even unwinding yields cases 2 and 5:
stored a=d_i+4 gives at least three leading zeros, two of which
are consumed by the next unwind, and the final a=d0 supplies K(d0).

For odd-length ends BR-empty -> C(1::S,[]) -> C(b(S,1),[1]).
When the last digit is 3, the bumped top is even; C then E
produce D with remaining stored stack and 4 zeros followed by 3
(or 2 zeros followed by 3 when singleton). The same even
unwind proves case 3. When the last digit is even and not singleton,
the stored top a>=4 is even, so the C(a+1), E(a-1) sequence
produces C(b(tail,1),0^(a/2)++[3]).
The odd unwinding identity of case 1 now applies to the remaining
stored stack, proving case 4. Singleton cases follow immediately
from the local rules.

## Scope / next mathematical target

The formula was compared to the stack interpreter over every word in
the restricted domain through length 10, independently of the actual
orbit. The first 1,225 authentic root returns stay within the domain.
This does not prove that the two escape classes are unreachable.
In particular, an even-length all-pass return is not itself a halting
event, and treating it as such would be unsound. A sufficient condition
for nonhalting is an inductive language excluding both escape classes;
the stronger target is an extension of the return map to the odd
terminal 1 or 5 and a proof about actual F0 reachability. This is a
precise remaining word-dynamics problem, not an accepted decision.

The proof above is mathematical (not yet a locally checked Lean
source bridge). No canonical Cover or global residual decrement is
claimed.
