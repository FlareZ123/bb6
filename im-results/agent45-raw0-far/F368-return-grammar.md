# F368: four-state recursive return grammar and strict growth

Agent 45, 2026-11-29. **Unbounded total return-grammar theorem with executable differential test; no blank-root verdict.** This is not the previously refuted claim that all marker words are safe. The grammar deliberately includes halting words.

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

Here D and A in configurations are the existing source boundary functions (D stores a scanned zero). An evaluation may return or halt. All rules below use the exact primitive step counts and do not inspect the unread right tail. Section 5 proves termination of every individual grammar call by a simultaneous rank and anomaly bound.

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

Thus the evaluation is an operational decomposition, not a postulated recurrence on observed outcomes. Each forward transition is a literal finite sequence of source steps. Each child call has precisely its stated input with a symbolic unread right tail; returning the child is sufficient to execute the continuation. Every buffer restoration is a known source macro. These rules can be evaluated with a stack of continuations. The two zero-cost aliases lead immediately to P, which has no zero-cost forward rule. If evaluation continues infinitely, either infinitely many positive forward transitions or infinitely many positive restoring transitions occur: a finite stack cannot pop forever, and zero aliases cannot chain. Consequently every finite number of primitive source steps is safe in that case. This already gives the trichotomy without assuming termination, and excludes an unknown-right-tail read. Section 5 strengthens it to a dichotomy by proving that the evaluation cannot continue forever.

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

## 5. Totality of every individual return call

This closes the divergence alternative in section 3. Let S(w) count the anomaly tokens B,C,b; U,V and the implicit terminal Z contribute zero. Assign rank

    rank(p,w) = (S(w), mark(p), |w|_tokens),
    mark(M_k)=1, mark(D)=mark(E)=mark(P)=0,

ordered lexicographically on natural triples. The buffer parameter k is not part of the rank.

**Theorem.** Every call in section 1 terminates with a successful return or a source halt. Moreover, if its output is g,

    S(g) <= S(w)+1       for D, P, M_k,
    S(g) <= S(w)         for E.

Prove both assertions simultaneously by well-founded induction on rank. In addition to the size and leading assertions from section 4, the induction supplies the anomaly bound for each completed child.

Every single-child rule deletes the first token. It therefore decreases S, or preserves S and decreases token count with the same mark flag. The only one-child rule increasing the mark flag is E(Cw)->M_0(w), which deletes an anomaly and strictly decreases S. M_k(Vw)->M_0(w) and M_k(Uw)->M_(k+1)(w) decrease token count, regardless of k. The two zero-cost aliases likewise decrease token count.

In the two-child rows, both calls are smaller than the parent, including the second call on the possibly longer first output:

- P(Cw) first calls E(w), deleting an anomaly. Its successful output h has S(h)<=S(w). The second D(h) therefore has first rank component <=S(w), strictly below S(Cw). By induction its output g has S(g)<=S(w)+1. Normalization F(g)=a^4g changes only the first b delimiter, with possible transitions V->B, B->b, b->V; it raises S by at most one. Thus the final S is <=S(w)+2=S(Cw)+1.
- M_k(Bw) first calls P(w), deleting an anomaly. Its output h satisfies S(h)<=S(w)+1=S(Bw). The second E(h) either has fewer anomalies or has the same anomaly count and strictly smaller mark flag. Its output has S<=S(h), and the restored V blocks contribute zero.
- M_k(bw) first calls E(w), deleting an anomaly. Its output h has S(h)<=S(w)<S(bw); the second E(h) is therefore strictly smaller, and restoration preserves its anomaly count.

For completeness, the one-child anomaly estimates follow directly: D(Uw), D(Vw) inherit the D/P bound; D(Bw) inherits the E bound plus no anomaly; E(Uw), E(Vw) preserve E's bound; E(Cw), E(bw) delete one anomaly and invoke M/P with possible increment one; P(Uw), P(Vw) use P/D; P(Bw), P(bw) preserve the deleted anomaly and inherit D's increment at most one; M(Uw), M(Vw) inherit M's increment with only V restoration. Every direct terminal row meets the bounds (the P and M terminal outputs create exactly one anomaly). The direct nonterminal outputs D(Cw), D(bw), E(Bw) respectively delete, preserve, preserve one anomaly.

Hence every child evaluation is finite by the induction hypothesis, and every row has finitely many local transitions and finitely many children. This proves totality and the anomaly bounds. The b-leading normalization is defined because the same induction includes section 4's leading properties. The table is thus a total exact return-or-halt transducer on all finite grammar words. It is not a nonhalting invariant: the halting case remains real.

## 6. Exact low-anomaly safety and first halting layer

The rank proof also yields a sharp unbounded safety region. Simultaneously by the same well-founded induction:

- Every D or P call with S(w)<=2 returns safely.
- Every E call with S(w)<=1 returns safely.
- Every M_k call with S(w)=0 returns safely.

For D, the only anomaly-recursive case requiring care is B, which invokes E on at most one anomaly. For E, C invokes M on zero anomalies and b invokes P on zero anomalies. For P(Cw), the first E child has at most one anomaly, hence returns safely with no anomaly increase; the second D child also has at most one anomaly. Other single-child cases stay within the corresponding bounds. An M call with no anomalies only scans U/V and then Z. This proves all three assertions without any restriction on the lengths of U/V runs.

The thresholds are exact. D(B C C Z), E(C C Z), P(C C C Z), M_0(C Z) halt. For D/P with **exactly three anomalies**, there is a complete classification:

Strip the leading U/V run, toggling the pending phase on each V and retaining it on U (D is phase 0, P phase 1). If the resulting phase is clean, the call halts iff its anomaly sequence is B,C,C. If the resulting phase is pending, it halts iff its anomaly sequence is C,C,C. The intermediate U/V words and final U/V run are arbitrary.

Proof: E with exactly two anomalies halts iff both are C. Its leading U/V scan preserves E, then B is a direct return and b invokes P on one anomaly; C invokes M with one anomaly. In that M call, U/V merely scan until the sole anomaly. C halts directly; B/b invoke one child on zero anomalies, then E on at most one anomaly, all safe. Thus E's claimed characterization is exact. In D with three anomalies, a leading B is the only relevant recursive case after stripping U/V: it calls E on two anomalies. In P with three anomalies, B/b call D on two anomalies and are safe. P(Cw) calls E on two anomalies; if that returns, its output has at most two anomalies and the second D child is safe. Hence the classification follows.

The pending triple-C family is additionally valid with *arbitrary unread tails* and no restriction on further anomalies, as source lemma pendingCCC_fatal in [F368GrammarLocal.lean](F368GrammarLocal.lean) shows. It is the natural complement of clean BCC_fatal.

## 7. Marked-buffer elimination for output and halting

For all k>=0, M_k(w) halts iff M_0(w) halts. If both return, the output of M_k(w) is V^k followed by the output of M_0(w), and its successful primitive cost is exactly 22k greater.

This is structural induction on w using the now-total table. In U case use M_(k+1)(tail) and M_1(tail), with the induction hypothesis. V case restores V^(k+1) instead of V, with local successful cost 30+22k instead of 30. B/b cases have identical first and second child calls for every k (the unread right buffer is arbitrary); only the final V restoration and local costs differ. C halts for every k, and the terminal row has the stated difference. Halting *times* need not differ by 22k; restoration is skipped on halt.

In particular for successful-output or halt-only calculations, replace M_k by one state M=M_0, with both M(Uw)=V M(w) and M(Vw)=V M(w). The remaining marked rows are M(Bw)=V E(P(w)), M(bw)=V E(E(w)), M(Cw)=HALT, M(Z)=V V C Z. This makes the exact grammar evaluator a four-state memoized symbolic transducer, with no unbounded auxiliary buffer parameter. It is suitable for compressed backward/forward searches of actual dangerous suffixes.

## 8. Root consequences and limitations

The source blank D returns to A(Z,blank) in 7 ticks; the initial A-to-D entry on a blank right tape takes four ticks and preserves the left tape. Iterate the D evaluation on the G output. Either a source halt occurs, or there is an infinite sequence of successful A-boundary returns whose finite left-support lengths grow by at least one cell per return. No third alternative of an infinite individual grammar call remains. Each grammar word ends in 1 immediately before its infinite zero tail, so L measures actual support length, not padded representation.

In the last case **no two of these normalized return configurations are equal, even up to tape translation**. In particular a recurrence of the exact polynomial/suffix pair cannot certify this infinite orbit: by the periodic-itinerary identity in [F368-AA-return-algebra.md](F368-AA-return-algebra.md), even an eventually periodic phase-and-suffix itinerary of the exact returns would force an exact repeated pair. This last observation applies when the polynomial/suffix scan is taken at the same successful return boundaries; the table's continuations process precisely the buffered cells, never crossing an unread right tail.

This is a strict growth theorem for *safe* returns, not a proof that all returns are safe. C-marker hazards are explicit in the evaluation table. The known prepared AA valuation4666 witness is consistent with this grammar. It remains necessary to prove an invariant of the authentic sequence that excludes all halting evaluations, or find a genuine root halt. Every individual grammar call terminates, as proved in section 5; the unresolved infinite iteration is between calls, not within them.

## Reproduction and status

The companion `f368_grammar.py` (a7b55bbbce937910a2ed00bcd2aaf5cc12a21d18) implements the exact continuation recurrence, and compares outcomes, source tick counts, and physical outputs against the original seven macro rules. Equivalent JavaScript execution compared 70,311 call instances: D/E/P for all 19,531 token lists of length <=6, and M_k for k=0,1,2 on all 3,906 lists of length <=5. 61,691 returned, 8,620 halted, none was unresolved; all outputs, ticks, length and leading properties agreed. Maximum observed ticks 813. This differential test checks the new evaluation recurrence; the proof above is unbounded. Python local runtime was unavailable during this incarnation. No Lean acceptance is claimed for this theorem yet. No F368 Cover, parent Cover, or global roster decrement.

## Source-closure acceptance

The totality/growth/leading/anomaly theorem `F368.Grammar.certify` in `F368GrammarTotal.lean` and executable proof-producing suffix rules (`F368GrammarEval.lean`, `F368GrammarRules.lean`) compiled successfully in [CI 46293170926](https://github.com/FlareZ123/bb6/actions/runs/46293170926) and again in [CI 46293633752](https://github.com/FlareZ123/bb6/actions/runs/46293633752). The latter also checks the complete 328-phase prepared halting cylinder. See [F368-short-hazard.md](F368-short-hazard.md) and [F368-weighted-reset.md](F368-weighted-reset.md) for the new mathematical consequences. This is not a blank-root decision.
