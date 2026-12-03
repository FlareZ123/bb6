# Raw30 / ZeroRE / 1RD row 17: all-time parity and gap invariant

Literal `1RB0LF1RC1LA0RD0RE1LB0RF1RD---1LD0LA`; only E1 is missing. **Theorem (paper proof): every completion is nonhalting.** Unlike a bounded orbit trace, the following invariant permits unbounded left words and arbitrarily many right gaps.

Use ordinary nearest-first zipper A(L,R), where R includes the scanned square, and omitted exterior cells are blank. Let a right block be 0^(2j+1)11 (j>=0), and W any concatenation of such blocks. Empty W means an infinite blank tail. Call L admissible if it is empty or ends in 1, has no consecutive zeros, and, if it contains a zero, its terminal run of ones (farthest from the head) has odd length. Write #1(L) for the number of ones. Solid means L consists only of ones, including the empty word.

## Invariant

Every section is in one of these three classes:

* **Other:** A(L,R), where R is blank or 0^(2j+1)11 W with j>=1. L is admissible and #1(L) is even. If L is solid, R must not begin 00011 (i.e. j!=1).
* **One:** A(L,011 W), L admissible, begins 111, and #1(L) is odd.
* **Sweep:** A(L,1(00)^k11 W), k>=0, L admissible, #1(L) odd, and if k=0 then L begins 111.

Blank is an Other section. The following primitive kernels, whose arbitrary tails are untouched, suffice:
```
A(L,011 W)       -> A(L,111 W)       2
A(L,00011 W)     -> A(011 L,00 W)    5
A(L,0000011 W)   -> A(10111 L,00 W)  9
A(L,000000 T)    -> A(111 L,011 T)   9
A(11 L,1 T)      -> A(L,1 00 T)      2
A(10 L,1 T)      -> A(L,0 00 T)      2
A(1,1 T)         -> A(blank,0 00 T)  2
A(01 L,1 T)      -> A(L,0 00 T)      4
```
The seventh row uses the implicit left blank, and is the boundary case of the same two-step left movement. Right blank padding is also implicit: e.g. 00 W is blank when W is empty. The companion [kernel checker](ZeroREOneRD17.js) checks the finite identities with opaque tails, including the blank boundary.

## Closure

**Other:** If the leading gap has length three, L is not solid by hypothesis. Prepending 011 preserves the odd terminal run, avoids consecutive zeros and adds two ones. The new right is 00 W, hence is blank or begins an odd gap of length at least three, and the new L is not solid. If the leading gap has length five, prepend 10111, adding four ones and a delimiter. For solid L of even length, the new terminal run has odd length 3+#1(L); for nonsolid L, the existing odd terminal run is unchanged. The new L is nonsolid and the new right is again Other. If the leading gap is at least seven, or the right is blank, the six-zero kernel prepends 111 and creates 011 T with T a concatenation of right blocks. It adds three ones, producing One. The left-shape condition is unchanged (or the word becomes solid).

**One:** The first kernel produces Sweep with k=0 and the same L.

**Sweep:** Odd #1(L) excludes empty L, and admissibility excludes a leading 00 or a lone zero. Thus L has one of the four forms 11 L', 10 L', the singleton 1, or 01 L'. In the first form, remove two ones by the two-step kernel and increase k by one; the left remains admissible and odd. In the 10 L' form, remove one one and the zero, producing Other with gap 2k+3 and an even number of ones. If L' were solid, its terminal run would be odd by admissibility of the old nonsolid L, contradicting even #1(L'). Thus the potentially exceptional length-three gap cannot violate the invariant. For the singleton 1, k>0 (the k=0 prefix requires three ones); the boundary kernel yields solid empty L and gap at least five. In the 01 L' case, k>0 for the same reason. Remove the zero and one, producing admissible L' with even #1(L') and a gap of at least five. If L' still contains a zero the terminal run is unchanged, and if solid it has no terminal-run condition.

All kernels have positive cost and contain no undefined E1 transition. From blank the invariant therefore gives arbitrarily long defined prefixes. No compatible completion can halt.

## Scope

This proves one exact literal, not the parent Cover. The distinction between total left parity and parity of its terminal run is essential; neither property alone is inductive. The exceptional solid-left/gap-three combination is excluded by the coupled invariant. Formal Lean replay and integration remain separate tasks.
