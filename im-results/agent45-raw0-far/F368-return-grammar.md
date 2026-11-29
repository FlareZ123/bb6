# F368: four-state recursive return grammar and strict growth

Agent 45, 2026-11-29. **Unbounded paper reduction with executable differential test; no blank-root verdict.** This is not the previously refuted claim that all marker words are safe. The grammar deliberately includes halting words.

## 1. Grammar and four calls

Use the original D/A boundary semantics of `F368Macro.lean`. All physical strings below are nearest-first; a=01, b=0001, c=1, U=aaa=010101, V=ab=010001, B=aab=01010001, C=aac=01011, Z=aa=0101. The right-buffer blocks are X=101011 and Y=011101 (X here is a physical string, not the polynomial variable 1+z). Define

    G = (U | V | B | C | b)* Z .

The terminal Z is followed by blank tape. Write a grammar word as a token list w with Z implicit, and L(w) for its physical length (including Z). The four kinds of recursive calls, with arbitrary unread right tail r, are:

| Call | Initial source configuration | Successful result |
|---|---|---|
| D(w) | D(w Z blank,r) | A(g Z blank,r) |
| E(w) | D(a w Z blank,r) | A(g Z blank,r) |
| P(w) | D(V w Z blank,r) | A(g Z blank,r) |
| M_k(w) | D(c w Z blank,X^k Y r) | A(g Z blank,r) |

Here D and A in configurations are the existing source boundary functions (D stores a scanned zero). An evaluation may return, halt, or continue forever. All rules below use the exact primitive step counts and do not inspect the unread right tail. The recursive calls are not claimed to terminate.

## 2. Complete evaluation rules

A notation such as `V D(w)` means evaluate the child call, then prepend V to its output and return. A semicolon denotes sequential calls, the second taking the first's output as its input. Any halting child stops the whole execution; later costs and output restorations are then not performed. Z denotes an empty token list. Define F(g)=a^4 g, normalized back into G using the leading-b property in section 4.

The numbers in the table are total *additional* primitive ticks for a successful return, besides all child calls. Exact halting ticks are determined by the forward costs in section 3.

| Input | D | E | P | M_k |
|---|---|---|---|---|
| U w | V D(w), +14 | V E(w), +14 | U P(w), +42 | M_(k+1)(w), +8 |
| V w | P(w), +0 | V E(w), +16 | U V D(w), +56 | V^(k+1) M_0(w), +30+22k |
| B w | V E(w), +16 | V C w, 21 | U B D(w), +70 | P(w)->h; V^(k+1) E(h), +15+22k |
| C w | U w, 19 | M_0(w), +8 | E(w)->h; D(h)->g; F(g), +49 | HALT, 9 |
| b w | C w, 7 | P(w), +0 | U b D(w), +42 | E(w)->h; V^(k+1) E(h), +17+22k |
| Z | V Z, 23 | V Z, 21 | U B Z, 79 | V^(k+2) C Z, 73+22k |

In particular the table handles odd buffers, rather than silently assuming every D sweep uses paired right cells.

## 3. Why these are exact source transitions

The following local transition identities hold for all physical tails l,r. Each finite identity follows by expansion of the seven A/D macro rules. For the unbounded k identities use `F368NestedFatal.lean` as specified below. `raw` denotes literal nearest-first right buffer.

| Initial left prefix | End state after forward transition | Raw prefix on right | Ticks |
|---|---|---|---:|
| U l | D(l,...) | Y | 8 |
| B l | D(a l,...) | Y | 10 |
| C l | A(U l,r) | empty | 19 |
| b l | A(C l,r) | empty | 7 |
| a U l | D(a l,...) | Y | 8 |
| a V l | D(a l,...) | Y | 10 |
| a B l | A(V C l,r) | empty | 21 |
| a C l | D(c l,...) | Y | 8 |
| V U l | D(V l,...) | 010101 | 36 |
| V V l | D(l,...) | Y 010101 | 44 |
| V B l | D(l,...) | Y 01010101 | 56 |
| V b l | D(l,...) | Y 0101 | 32 |
| V C l | D(a l,...) | 1(01)^4 | 39 |
| c B l | D(V l,...) | 011 | 5 |
| c b l | D(a l,...) | 011 | 7 |

The aliases D(Vw)=P(w) and E(bw)=P(w) are literal identities with zero primitive ticks. The forward transition on cU pushes X in 8 steps (`markedU`); cV with right X^k Y flushes to Y^(k+2) in 24+16k (`markedV_flush`); cC halts in 9 (`markedC_fatal`).

For any pair-aligned raw buffer of pairs x1, an A sweep consumes exactly two ticks per pair and prepends 0(!x) in reverse pair order. In particular Y emits V; 010101 emits U; Y 010101 emits U V; Y 01010101 emits U B; Y 0101 emits U b. This is `Aemit` in `F368PairSweep.lean`, not an assumption about an arbitrary buffer.

There are two exceptional continuations:
1. After the first E child in P(Cw), the source is A(h,1(01)^4 r). The A10 rule in 2 ticks produces D(h,(01)^4 r). Evaluate D(h), then restore the four aligned pairs, which prepend a^4 in 8 ticks. Thus +39+2+8=49.
2. After the first child in M_k(Bw) or M_k(bw), the source is A(h,011 X^k Y r). In 2 ticks A1 prepends a and leaves 1 X^k Y r; `AX_scan` (6k) prepends Z_raw^k where Z_raw=010100; `AY` (2) enters D; `DZ_scan` (10k) converts those Z_raw blocks to Y. The resulting source is D(a h,Y^(k+1)r) in 4+16k ticks. Evaluate E(h), then restore V^(k+1) in 6(k+1) ticks. No step reads beyond r.

The direct terminal calculations D(Z), E(Z), P(Z) take 23,21,79 respectively. The last is the existing `pendingAA` lemma. For M_k(Z), first D(c Z blank,X^k Y r) -> D(a blank,011 X^k Y r) in 5; D(a blank) returns A(B Z blank) in 37; the odd continuation above costs 4+16k; E(B Z) returns V C Z in 21; restore V^(k+1) in 6(k+1). The sum is 73+22k. This also establishes the base of the marked recursion.

Thus the evaluation is an operational decomposition, not a postulated recurrence on observed outcomes. Each forward transition is a literal finite sequence of source steps. Each child call has precisely its stated input with a symbolic unread right tail; returning the child is sufficient to execute the continuation. Every buffer restoration is a known source macro. These rules can be evaluated with a stack of continuations. The two zero-cost aliases lead immediately to P, which has no zero-cost forward rule. If evaluation continues infinitely, either infinitely many positive forward transitions or infinitely many positive restoring transitions occur: a finite stack cannot pop forever, and zero aliases cannot chain. Consequently every finite number of primitive source steps is safe in that case. This proves the trichotomy: a grammar call has a finite safe return, a finite source halt, or an infinite nonhalting source trajectory. There is no fourth outcome where a symbolic child needs an unknown right-tail bit.

## 4. Unbounded conditional closure and strict growth

Say a grammar word is *b-leading* if its token list begins U^j followed by one of V,B,b. Equivalently its first delimiter after an a-run is b, not c or the terminal Z. Prepending any a-run to a b-leading word can be normalized into G: in particular

    a^4 U^j V w = U^(j+1) B w,
    a^4 U^j B w = U^(j+2) b w,
    a^4 U^j b w = U^(j+1) V w.

Thus F(g) is defined for every b-leading g; it adds eight physical cells and its output begins U and is b-leading.

**Theorem.** For every finite successful evaluation tree, its output is in G and the following stronger assertions hold simultaneously:

- D(w): output length >= L(w)+1. If w begins U or V, output is b-leading.
- E(w): output length >= L(w)+3; output begins U or V.
- P(w): output length >= L(w)+7; output begins U and is b-leading.
- M_k(w): output length >= L(w)+6(k+1)+2; output begins V.

Proof is induction on the finite successful evaluation tree, not on the input word's length (a later child can be longer). All one-child and direct rows follow by their physical lengths and the child's assertions. The critical two-child rows are:

- P(Cw): first E(w) gives h of length >= L(w)+3, beginning U/V. Hence D(h) gives a b-leading g of length >= L(w)+4. F(g) exists and has length >= L(w)+12. Since L(Cw)=L(w)+5, this is exactly the required bound L(Cw)+7; it begins U and remains b-leading.
- M_k(Bw): first P(w) gives h of length >= L(w)+7. Then E(h) has length >= L(w)+10. Prepending V^(k+1) adds 6(k+1), so the output satisfies the required bound L(Bw)+6(k+1)+2, and begins V.
- M_k(bw): two E calls give length >= L(w)+6; restore V^(k+1), obtaining the bound L(bw)+6(k+1)+2.
- M_k(Vw): M_0(w) gives length >= L(w)+8; restore V^(k+1), yielding L(Vw)+6(k+1)+2.
- M_k(Uw): the child M_(k+1)(w) gives exactly the required lower bound because L(Uw)=L(w)+6.

For P(Uw), prefix U preserves the child's b-leading property; P(Vw), P(Bw), and P(bw) have an explicit b delimiter in their restored prefix. For D(Vw), use P's b-leading property; D(Uw) has explicit V. E(Cw) uses M_0's V-leading property. The direct terminal rows satisfy all bounds. This covers every successful rule, including F(g), and proves the theorem.

## 5. Root consequences and limitations

The source blank D returns to A(Z,blank) in 7 ticks; the initial A-to-D entry on a blank right tape takes four ticks and preserves the left tape. Iterate the D evaluation on the G output. Either a source halt occurs, one call has infinite nonhalting evaluation, or there is an infinite sequence of successful A-boundary returns whose finite left-support lengths grow by at least one cell per return. Each grammar word ends in 1 immediately before its infinite zero tail, so L measures actual support length, not padded representation.

In the last case **no two of these normalized return configurations are equal, even up to tape translation**. In particular a recurrence of the exact polynomial/suffix pair cannot certify this infinite orbit: by the periodic-itinerary identity in [F368-AA-return-algebra.md](F368-AA-return-algebra.md), even an eventually periodic phase-and-suffix itinerary of the exact returns would force an exact repeated pair. This last observation applies when the polynomial/suffix scan is taken at the same successful return boundaries; the table's continuations process precisely the buffered cells, never crossing an unread right tail.

This is a strict growth theorem for *safe* returns, not a proof that all returns are safe. C-marker hazards are explicit in the evaluation table. The known prepared AA valuation4666 witness is consistent with this grammar. It remains necessary to prove an invariant of the authentic sequence that excludes all halting evaluations, or find a genuine root halt. Nor do we prove that every individual grammar call terminates.

## Reproduction and status

The companion `f368_grammar.py` implements the exact continuation recurrence, and compares outcomes, source tick counts, and physical outputs against the original seven macro rules. Equivalent JavaScript execution compared 70,311 call instances: D/E/P for all 19,531 token lists of length <=6, and M_k for k=0,1,2 on all 3,906 lists of length <=5. 61,691 returned, 8,620 halted, none was unresolved; all outputs, ticks, length and leading properties agreed. Maximum observed ticks 813. This differential test checks the new evaluation recurrence; the proof above is unbounded. Python local runtime was unavailable during this incarnation. No Lean acceptance is claimed for this theorem yet. No F368 Cover, parent Cover, or global roster decrement.
