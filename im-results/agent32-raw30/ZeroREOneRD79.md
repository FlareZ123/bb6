# Raw30 / ZeroRE / 1RD row 79: marked-token packet invariant

Literal `1RB---1RC0LF0RD0RE1LB1RE1RD0RA1LD1LD`; the sole missing entry is A1. This is a new inductive proof, not a time bound or a sampled orbit. Candidate Lean modules: [core](Raw30ZeroREOneRD79Core.lean), [closure](Raw30ZeroREOneRD79.lean). Focused kernel acceptance pending. Parent Cover integration is a separate obligation.

Use A(L,W) for state A scanning zero, L nearest-first strictly left, W nearest-first strictly right. Thus the scanned-inclusive right word is 0W. Both lists have implicit zero tails. A packet P(m)=00 1^m, m>=2; the left stack N is a finite concatenation of packets, possibly empty. Write I(N) for the stack increment: increase its first packet length by 3, or produce P(3) if empty.

Let a=01, b=011, z=0. A **pure word** belongs to (a|ba)* followed by zero or one explicit trailing 0. A **marked word** is a^j z V with j>=0 and V pure. The inductive section consists of A(N,W) for any such stack and either kind of right word. The exact raw zipper after 44 steps has L=P(3), W=010=a z. There is no restriction on the parity of the packet lengths.

## Left-return identities

Write S(m)=0 1^m and Q(m)=0 1^m 0 11, and let B(L,T) abbreviate A(L,11T), i.e. scanned-inclusive right bT. The following finite kernels hold for arbitrary untouched tails. For m>=1, the 8-step reduction is

```
A(S(m+2)L,1T) -> B(S(m)L,zT).
A(Q(1)L,1T)   -> B(S(2)L,zT).
```

The same S reduction applies with the fixed Q suffix. When the remaining left packet is S(2), the 10-step kernel goes to B(N+,zT) where N+ is N with its first run increased by one (or P(1) if empty). For Q(2), the 13-step kernel goes to B(N+,b zT). Two consecutive 7-step normal increments consume the two initial ones and increase N+ twice more, producing I(N). Thus induction on j proves these positive returns:

```
A(S(2j+2)N,1T) -> A(I(N),a^j z T)
A(Q(2j+2)N,1T) -> A(I(N),b a^j z T)
A(Q(2j+1)N,1T) -> A(I(N),a^(j+1) z T).
```

In particular, after the first left reduction every subsequent one prepends a behind the leading b. The formulas hold even if T begins with ones, because these intermediate configurations always scan zero; no triple-one prohibition is needed during a left return.

## Blank extension

For W=[], z or zz, the 20-step kernel is A(N,W) -> B(S(1)N,z). We show by induction on the finite number of packets that B(S(1)N,T) returns to A(N',W') with N' a stack and W' pure whenever T is pure.

* N empty: the 10-step boundary kernel and two normal increments give A(P(3),aT).
* N=P(2)N0: the 13-step kernel and two increments give A(I(N0),baT).
* N=P(2j+4)N0: the 11-step pop kernel gives B(S(2j+2)N0,baT). The first return formula gives A(I(N0),a^(j+1)baT).
* N=P(2j+3)N0: the 11-step pop kernel gives B(S(2j+1)N0,baT). Iterate the 8-step reduction j times, obtaining B(S(1)N0,a^j baT); its tail is pure. Apply the induction hypothesis.

All output words are pure. This proves an all-time blank-extension rule for arbitrary finite stacks.

## Right sweep and closure

Entry A(N,aT) takes 3 steps to E with left 011N, scanned-inclusive right T. Entry A(N,zaT) takes 4 steps to E with left 1011N. E scans each a in two steps, prepending 11 on the left. When E meets a 1 followed by 0 it returns A, with a fresh zero on the left. The alternate E00 exit takes 6 steps when the first two left bits are x1, and returns A with left 01 followed by the remaining left suffix, right suffix 1 followed by the untouched remainder after those two zeros. These are arbitrary-tail kernels, with missing tail bits read as zero. The exceptional E00 with left 1011N takes 11 steps to B(N+,aT) and then 14 steps to A(I(N),aT).

Consequently:

1. **Pure b a V at the front.** The 11-step direct rule gives A(P(3)N,V).
2. **Pure a^j b a V, j>=1.** The right sweep and even Q-return give A(I(N),b a^(j-1) z V). For j=1, a 4-step direct rule consumes bz and pushes P(2); W becomes V. For j>=2, the 11-step ba rule pushes P(3); W becomes a^(j-2) z V, a marked word.
3. **Pure a^j followed only by blank, j>=1.** The right sweep exits E00 with S(2) if j=1, Q(2j-3) otherwise. Its left return gives A(I(N),a^(j-1)z), pure (the final z is explicit blank padding). The j=0 case is the blank extension.
4. **Marked a^j z V, j>=1.** Sweep to the distinguished marker. E reads the marker zero and the first zero of V (or an implicit zero). The same S(2)/odd-Q return gives A(I(N),a^(j-1)0 tail(V)). The restored word 0 tail(V) is V if V is nonempty, and z if V is empty. It is pure. This includes the case where V starts b: a transient triple one on the right is harmless during the left return.
5. **Leading marker z a^j b a V, j>=0.** The 4-step entry and right sweep leave Q(2j+1)N, right suffix 1V. The odd Q-return gives A(I(N),a^(j+1) z V), marked.
6. **Leading marker z a^j followed only by blank.** If j=0, use blank extension. If j=1, the exceptional E00 rule gives A(I(N),a). If j>=2, the E00 exit leaves Q(2j-2)N with right suffix 1. The even Q-return yields A(I(N),b a^(j-2) z). Apply the direct bz/ba rule of case 2.

These cases exhaust the stated family, each with a positive finite defined path back into the family. All finite kernels avoid the A1 query. Induction gives arbitrarily long fully defined prefixes of the literal blank-start run. By compatibility and determinism, every completion is nonhalting.

This closes one isolated hard literal, not the full 1RD Cover or BB(6). The crucial improvement over primitive n-gram or run-pair search is the invariant at *normal sections*: allowing arbitrary unary packet sizes, and tracking a single distinguished extra zero while permitting arbitrary finite internal left-return transients. The latter must not be forced into the section language.

## Acceptance

Lean core and closure accepted in [47054531046](https://github.com/FlareZ123/bb6/actions/runs/47054531046) at source 9a4cca5edb6269000a5bd9fe64baa9ef2e0dedf5, with only standard axioms. The exact theorem is `BB6.Agent32Raw30ZeroREOneRD79.never`. Parent Cover integration is not yet complete.
