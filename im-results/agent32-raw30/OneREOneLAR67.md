# OneRE / 1LA row 67: a parity-of-runs counter invariant

## Statement and status

Frozen discovery row 67 is the exact one-hole table
`1RB0LF1RC0LC0RD1RE1LB1LD1LA0RB---1LD`.
Only F0 is unassigned. The following all-time paper proof excludes every
completion's halting path by showing arbitrarily long runs avoiding F0.
The counted macro is exact; a Lean source candidate is supplied separately
and must pass the original-source gate before being counted as an accepted leaf.

## Exact return map

Use nearest-first words on the two sides of the head, with the current
symbol at the start of the right word. Write `F(a,L,R)` for state F with
left word `1^a L` and right word `10 R`. The unmentioned tape is zero.
Write `E(L,R)` for state E, left word L, right word R including its
current symbol (empty denotes an implicit zero). Let

* `pack(P,R)` concatenate each `1^n 0` for n in the list P, then R;
* `word(xs)=pack(xs,1)`;
* `root(xs)=F(2,empty,word(xs))`.

Eight primitive transitions from the blank tape reach root([]).
The invariant is that all entries of xs are at least 3 and sum(xs) is
even. In particular the full run list xs ++ [1] has odd total parity.

Select the first odd run m in xs ++ [1]. Write the full run list as
P ++ [m] ++ S, with all entries of P even. Each entry of P is therefore
at least 4. If m=1, it is the sentinel, so S is empty; otherwise
m>=3 and S contains at least one interior run before the sentinel.
The latter fact follows because an even sum of interior run lengths
cannot have precisely one odd interior run.

For a nonempty list Y, let bump(Y) increment its first entry.
The next interior list is

* bump(P ++ [3]) if m is the sentinel;
* bump(P ++ [m+2]) ++ bump(S without its final sentinel) otherwise.

The primitive return clock is **32 + 4*(sum(P)+m)**. The root is
restored with the left word 11, and no F0 occurs.

## Derivation from the literal transitions

The following finite kernels are valid with arbitrary untouched tails.
Every displayed return has its indicated positive primitive clock.

1. F(2,empty,R) -> E(11,1110R) in 6 steps.
2. E(L,11R) -> E(11L,R) in 6 steps, and
   E(L,101R) -> E(110L,R) in 3 steps.
3. E(11L,0R) -> F with left L and right 101R in 2 steps.
   The same rule at implicit blank R gives right 101.
4. F(a,0 1^(b+3) L,R) -> F(b,L,1^(a+3)0R) in a+6 steps:
   F1 enters D, D1 sweeps exactly a ones, then the five-step
   D0,B1,C1,E0,A1 sequence returns to F on a one.
5. F(1,empty,R) -> F(2,empty,1R) in 13 steps.

For the root, kernels 1 and 2 give E with left 11 0 1111 after
15 steps, having consumed the first one of the first run in word(xs).
For each even run n in P, E has n-1 ones left before its separator.
The pair kernel repeats (n-2)/2 times, then the 101 kernel crosses the
separator and consumes the first one of the next run. This buries an
even run of length n behind the leading two ones, at cost 3n-3.
For the first odd run m, E has m-1 remaining ones; the pair kernel
repeats (m-1)/2 times, then kernel 3 returns to F, at cost 3m-1.

At this F section the left consists of m-1 leading ones, the buried
even runs in reverse order, and a final buried run of length 4.
The right begins 10 followed by a one and the unconsumed suffix
(after the stopped run's zero separator, or blank for the sentinel).
Apply kernel 4 successively to every buried run, including the 4.
All these runs are at least 4. Each application pushes the preceding
leading length plus 3 to the right, and leaves the new leading length
equal to the buried length minus 3. Consequently the right becomes
10 pack(P ++ [m+2], 1 followed by unconsumed suffix), while the left
becomes a single one. Kernel 5 increments the first right run and
restores root form.

The total clock is
15 + sum(3n-3 for n in P) + (3m-1)
+ (m+5) + sum(n+3 for n in P) + 13
= 32 + 4*(sum(P)+m).

## Closure and conclusion

When the sentinel is consumed, the new interior list is nonempty,
has entries >=3, and its sum increases by 4 (append 3, bump once).
When an interior odd run is consumed, the nonempty remaining interior
suffix is bumped once, the stopped run grows by 2, and the leading
processed run is bumped once. Again the sum increases by 4, every
entry remains >=3, and the sentinel remains exactly 1. Thus the
initial empty interior list is in a forward-invariant domain, all
returns have positive clock, and the defined partial machine has
unbounded live prefixes. Any completion agrees with those prefixes.

In particular the section after k macro returns has interior mass
4k, without needing any conjecture about its run-count growth.
This is a nonhalting proof, not an eventual-repetition heuristic.
The finite replay script checks the exact kernels and clock on a
varied set of valid lists; the proof uses the unbounded induction
above, not those test cases.
