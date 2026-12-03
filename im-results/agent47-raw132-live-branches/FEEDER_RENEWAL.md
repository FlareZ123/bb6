# H081: arbitrary-depth renewal and an exact pump feeder

Machine: `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF` (H081 literal 2 only).

## Exact prepared-state basin

In the section notation of H081Section, for every finite left digit suffix W,
```
(00 W, 1, [24,6]) -- 22 wholeStep macros / 404 primitive steps --> (W,1,[6,24,6]).
```
The 22 steps read only the explicit prefix, never W. Their primitive costs are
71,17,8,15,13,20,13,43,14,25,16,10,5,11,10,12,15,13,20,14,25,14.
The corresponding input-prefix lengths are
2,15,19,17,17,15,15,13,16,14,14,12,10,10,8,8,6,6,4,4,2,2.
If W starts in 1, the existing 421-step pump theorem applies indefinitely. This is
a prepared-state implication, not a blank-start solution.

More generally, for any nonempty finite sequence of positive integers h_i,
the blank-left phase-one right stack
[2h_1,...,2h_e,24,6] reaches the pump in exactly
404 + sum_i (6h_i-1) primitive steps. Indeed the e even sweeps produce
00 1^{h_e} 0 1^{h_{e-1}} ... 0 1^{h_1}; each subsequent even sweep
prepends a positive unary block followed by a zero to the preceding suffix.
The 404-step feeder removes the initial 00 and leaves a suffix starting in 1.
H081Feeder.lean contains the source-level exact statement and inductive
composition. Source closure accepted: GitHub Actions run 47012624815 at commit 09931df0aa807942488ba3c80d9ac08f04f5d60c, including conditional NeverHalts and the protected-closure counterexample.

## Protected renewal is not closed

The synthetic blank-left seed ([],1,[8,39]) satisfies the prior right-run
protection conditions but its first blank-left renewal is
([],1,[2,8,36,18]) after exactly 87 macros and 2264 primitive steps.
Here 8 is a nonbottom second run following an even first run, violating
RightProtected. The intermediate phase-one spacing threat first occurs at
macro 24, (1^4,1,[10,32,3]). After 284 macros / 9775 primitive steps the
seed reaches ([],4,[2,27,57]); the generalized separator interpreter
continues to ([],1,[3,5,27,57]) at macro 287 / 9809 primitive steps.
Thus restricting the earlier blank-left return analysis to initially
protected right stacks alone does not establish an inductive renewal class.
A fourth gap itself is not fatal. The seed is not claimed authentic.
The 87-macro counterexample is stated in H081Feeder.lean.

## Direct safe renewal for arbitrary depth

Start with empty left stack, phase one, and right stack
[2h_1,...,2h_e,2k+1,m] ++ S, with e>=1, h_i>=1, m>=3.
Suppose k is even and h_i is odd for i=2,...,e; h_1 is unrestricted.
After the e even sweeps and the odd inner sweep, the state is a reset
with right stack S and left digits
(m-1) 1^{k+1} 0 1^{h_e} 0 ... 0 1^{h_1}.
For a positive head A and block 1^b followed by a zero, q=floor(b/2)
paired reset/transfers add q to A and 3q to the right head, costing
3q^2+6(A+1)q. If b is odd, one additional pair consumes the zero without
increasing A, boosts the right head by 3, and costs 9+6(A+q).
If b is even and the zero is internal, the next reset instead exposes
the remaining suffix in phase one. At the final unary block implicit
padding provides the zero when b is odd. The stated parity conditions
therefore erase all internal separators without any phase-one exposure.

Put b_0=k+1, b_j=h_{e+1-j} for 1<=j<=e,
P=sum_j ceil(b_j/2), A=m-1+sum_j floor(b_j/2), and r=head(S) or 0
for empty S. The final reset returns to blank-left phase one with
[A,r+3(P+1)] ++ tail(S).
The exact primitive cost is
sum_i(6h_i-1) + 6k+6+5(m-1) + sum_j C(A_j,b_j) + 8+A,
where A_j=m-1+sum_{v<j} floor(b_v/2) and
C(a,b)=3q^2+6(a+1)q+(b mod 2)(9+6(a+q)), q=floor(b/2).
All intermediate operations are safe by the existing arbitrary-tail
macro identities. This direct renewal decreases right depth by e+1 when
S is nonempty, and returns depth two when S is empty.
This is a symbolic partial result, not a proof of closure on the authentic
orbit. Mixed parity with an internal even block remains a principal obstacle.

## Scope

Neither the prepared pump basin nor the synthetic counterexample decides
the authentic root. No Cover or Canonical37 decrement is claimed.
