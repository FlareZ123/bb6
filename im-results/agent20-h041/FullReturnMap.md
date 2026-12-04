# Complete H041 return system and exact clocks

Extends [ReturnMap.md](ReturnMap.md) from a restricted safe alphabet
to a **closed exact decision model**. It is not a verdict on the blank
orbit. The extended root domain consists of nonempty words whose
first digit is 0,2,4, whose later digits are 0,2 except that the last
may be 1 or 3, together with singleton [1], [3], [5].

In the five cases of ReturnMap.md, allow terminal 1 as well as 3.
If it is the second member of a pair after all earlier pairs pass,
BR reaches the missing F0 transition. If terminal m in {1,3} is
the first member (an odd-length end), the output is
K(d0)...K(d(j-1)) ++ 0^((m+1)/2) ++ [3].
This also covers singleton [1], [3], and [5], with no preceding K
terms. All other rules are unchanged. Hence every nonhalting return
stays in the extended domain; there is exactly one halting case.

Proof: at an odd-terminal EOF, the stored digit is a=m+4 (or m for
a singleton). BR-empty and C1 reach C(a+1::S,[1]); C subtracts
two, then E drains the even a-1. Thus the right stack is
0^((a+1)/2) ++ [3]. When a=m+4 there are two extra zeros to
start the even unwind, exactly as in case 3 of ReturnMap.md.
If terminal 1 is the second member, the BR rule reaches F0 in
two defined transitions. The domain closure is immediate from
the explicit formulas. This is an exact equivalence: an infinite
return orbit executes infinitely many defined primitive steps;
a terminal-1 second-member event has an explicit finite path to F0.

## Exact defined-transition counts

Let d0,...,dj be the first members of the scanned pairs, including
the final scanned digit even when the last pair is incomplete;
s=sum(d_i), j>=0. Every return/halting segment has the following
exact cost:

| Segment | Defined transitions |
|---|---:|
| first zero-stop | 14+18j+5s |
| even-length terminal 3 | 31+28j+5s |
| odd-length terminal 1 or 3 (also singleton 5) | 12+28j+5s |
| odd-length even terminal | 14+18j+5s |
| even-length all-pass | 31+28j+5s |
| terminal 1 as second pair member (halt) | 5+6j+3s |

The initial D scan costs 3+3d0, then 6+3d_i for every further
first member. The zero-stop entry costs 5; odd unwind of stored
a=d_i+4 costs 4+2a=12+2d_i; final odd unwind of d0 costs
6+2d0 (including d0=0). This gives row 1. BR3 and all-pass EOF
both enter the even unwind after 14 further steps. Each even
unwind of stored a costs 3+1+4+4+(2a+2)=14+2a, giving rows
2 and 5. Odd EOF enters C(bump(stored),[1]) after 5 further
steps; the first drain of stored a costs 4+2a, then remaining
even or odd unwinds as above. This gives rows 3 and 4, including
the singleton rules. Terminal-1 second member is BR1 with
cost 2. Add the initial eight defined transitions from blank,
and one final undefined query if the receiving score convention
counts that query.

The full return map and clocks were checked against the separate
stack interpreter on 36,852 prepared words (first digit 0,2,4,
all subsequent 0/2 with optional final 1 or 3, through length 12,
plus odd singleton cases). This finite regression is not the
proof; the scan/unwind identities establish the unbounded formulas.

## Zero-stop phases terminate (mathematical proof)

After a return with first pair 22, that pair persists in every
subsequent zero-stop return. Each later leading pair 02 also
persists; call these the stable prefix. For the remaining word
W, each zero-stop return transforms all scanned pairs through
the first second-member 0 into K(d)=0^(1+d/2)2, leaving the
remaining suffix untouched. (If the first pair is not 22 yet,
at most three zero-stops establish 22: first digit 0 becomes 4,
then first digit 4 becomes 2, and first digit 2 becomes 22.)

Strip all stable 02 pairs from W after each step. If a zero-stop
exists and W begins with 00, its first pair becomes 02, so strip
it; the number of 2s in W is unchanged and length falls by two.
If W begins with 20, its first zero-stop gives 002 followed by
the untouched tail; the next zero-stop replaces leading 00 by
02 and strips it. The resulting W is 2 followed by the old
tail: number of 2s unchanged, length falls by one.
If W begins with 22 and has a later zero-stop, the first
zero-stop replaces all scanned pairs by K. The next zero-stop
again replaces its leading 00 by 02 and strips it. Let p>=1 be
the number of scanned pass pairs 22, and let d in {0,2} be the
first member of the zero-stop pair. Before the stripping, the
K rewrite changes the number of 2s by -p+[d=0]. The second
return's added 2 is stripped, so that same change holds for W.
If p>1 or d=2, the number of 2s strictly falls. Otherwise
p=1,d=0 and the length changes by +1-2=-1, again a strict fall.
Additional stable-pair stripping only decreases these quantities.
Thus the lexicographic natural measure (#2 in W, length W)
strictly decreases every one or two zero-stop returns. A
terminal event occurs after finitely many zero-stops, including
for arbitrary finite extended-domain input. No all-time
assumption about the authentic orbit is needed.

This justifies coalescing each phase into a single terminal
event map and opens the way to exact compressed evaluation.
It does not establish that the sequence of terminal events
avoids the terminal-1 halt. No Cover or residual decrement.
