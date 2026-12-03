# H023: two frontier potentials and strict growth of distinguished returns

**Theorem (all-time paper proof).** Suppose the exact H023 computation is at C(J)=D((10)^J1,0,U(1,5)). Follow the guaranteed successful counter drain to its blank-left D0 root. If the computation subsequently reaches C(J') at any later D-section endpoint, then J'>J. This holds for every prepared J and any successful intervening path, not just sampled gates or the genuine orbit. In particular an infinite sequence of distinguished scalar returns has unbounded indices and cannot cycle. The result does not prove that every E gate returns or that the blank machine is nonhalting. Proof uses the exact local source rules in [H023.lean](H023.lean), but this new invariant has not been kernel-checked.

## Set-up: virtual right frontier

Measure head coordinate x in the reflected orientation (the coordinate increases when a cell is pushed onto the left stack). For a finite-support ray R let length(R) be the index of its last 1 plus one, or zero when it is all blank. Ignore all explicit trailing zero padding.

At D(L,a,R), define

W = x + length(R) + 1_{a=1 and R blank}.

This quantity is nondecreasing across **every successful unbatched D-section transition** (the exact next from H023.lean). The bonus for D1 with blank right ray is essential; omitting it allows a transient decrease in d10. Here is a complete proof.

- d01: x increases by two; removing the first two right cells reduces length(R) by at most two. The new bonus is nonnegative, the old one is zero.
- d11: x decreases by two; the right ray from 1R becomes (!b)01R. Its length increases exactly two, even when R is blank. Both bonuses vanish.
- d10: x increases by one, right 0bR becomes (!b)R. When R is nonblank the length decreases exactly one and both bonuses vanish. When R is blank and b=0, the old right ray is blank with bonus one, the new ray has length one and no bonus, so W increases one. When R is blank and b=1, old length two becomes length zero with bonus one; the head increment compensates the difference exactly.
- d00: in three moves D0 with right 0R enters E with head x-1 and right 11R. At E use W_E=x_E+length(R_E), with no bonus. If R is nonblank, the change in W is zero; if blank, W increases one. Every e01 moves two cells left and prepends 11, preserving W_E. The final e1 moves one cell right and removes one right cell, leaving a nonblank right ray (at least two leading ones were available before e1). The final e000 moves four cells left and prepends four right cells, again preserving W. The failed e001 has no successful output and is not included in the monotonicity statement.

The source next combines exactly these transitions and the finite E sweep. The local primitive control paths contain no intervening D states, so all actual D-section boundaries are covered.

## Left barrier from any blank-left D0 start

Start at an arbitrary D(blank,0,R) at head coordinate b. At every later successful D-section endpoint the following four-clause invariant holds:

1. If L is nonblank, x-length(L)<=b.
2. If L is blank and a=0, x<=b.
3. If L is blank, a=1 and R starts 0, x<=b and the second right bit is also 0.
4. If L is blank, a=1 and R starts 1, x<=b+1.

This is a left-frontier statement about the **actual support**, not the entire visited interval. It does not presume that a D1 state can never have blank left ray. In particular the fourth clause handles the one-cell right excursion immediately after an E1 exit.

The clauses hold initially. Check the exact next cases:

- D0, right 1 (d01): prepend 01 to L and move right two. If L was nonblank its farthest-left 1 stays fixed. If blank, the new farthest-left 1 is at the old head x<=b. The resulting L is nonblank.
- D1, right 0 (d10): prepend 0 to L and move right one. If L was nonblank, its farthest-left 1 stays fixed. If blank, clause 3 gives second right bit 0, hence new right first bit 1 and x'<=b+1; clause 4 applies.
- D1, right 1 (d11): consume two left cells and move left two. If left support survives, its farthest-left coordinate is unchanged. If it disappears and was nonempty, x' is at or left of the old farthest-left 1 and hence <=b. If L was already blank, clause 4 gives x'<=b-1. In either case where new L is blank, a'=0 gives clause 2; a'=1 and right 0 has second bit 0 from the explicit prefix (!b_bit)01; a'=1 and right 1 gives clause 4.
- D0, right 0 (d00 and E): the E sweeps remove left pairs while moving left. If the final e1 leaves a nonblank left ray, its farthest-left 1 remains fixed. If e1 erases the last 1, the new D head is exactly one cell right of that 1, so x'<=b+1, with scanned 1 and right first bit 1 because E's right word begins with at least two ones. This is clause 4. The final e000 consumes five left cells after the pair sweep (net D-to-D displacement is minus five minus twice the sweep count). If support survives, its farthest-left 1 remains fixed. If it disappears, the head is at or left of its old farthest-left 1; if the initial L was blank, the head moves strictly left from x<=b. The new right prefix (!b_bit)011 again gives second bit 0 whenever the first bit is 0. Thus the relevant blank-left clause holds. e001 is a halt, not an invariant successor.

This exhausts the local rules and proves the invariant by induction on successful D-section transitions. In particular successive blank-left D0 roots can never move right of a previous blank-left D0 root. The proof does not assume the Good form of the right ray or any modular restriction.

## Strict growth across the distinguished counter return

In C(J) the right ray U(1,5) has length 7, and the left ray has length 2J+1. Let its head coordinate be x. The exact odd counter drain in [CounterReturn.md](CounterReturn.md) removes the entire prefix (10)^J1 and one following blank cell before exiting to a blank-left D0 root. Its displacement is -(2J+2): each ordinary counter round consumes four left cells, each reset consumes two, and the low boundaries consume two or four exactly according to their remaining j. Hence that root has coordinate b=x-2J-2.

If a later successful D-section endpoint is C(J') with head coordinate x', right monotonicity gives x'+7>=x+7, so x'>=x. The left barrier from the intervening root gives x'-(2J'+1)<=x-2J-2. Combine:

2J'+1 >= 2J+2+(x'-x) >= 2J+2.

Thus J'>=J+1. This argument works even if the E gate passes through complicated intermediate left stacks, multiple Good roots, or additional E gates. It does not use a bounded simulation.

## Impact

The [dense prepared-halting family](../../results/2026-12-03-h023-periodic-safety-obstruction.md) rules out any infinite ultimately periodic set of safe C indices. By strict growth, an infinite distinguished-return trajectory must visit infinitely many distinct C indices. Therefore a regular inductive safety region containing such a trajectory is impossible. A finite repeated distinguished-state cycle cannot prove nonhalting. An all-time solution must instead either reach a real halt, certify a nonreturning E/other section, or establish a genuinely nonperiodic inductive arithmetic invariant of the increasing counter sequence.

The virtual right potential is also a useful clock/coordinate consistency check for future acceleration or frontier certificates; it is not itself a halting-time bound. No common-source Cover or global roster reduction is claimed.
