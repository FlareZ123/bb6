# Certified recursive finite-path amplification for Raw55 leaf 1396

**Theorem.** Every completion of the one-hole table
`1RB1LE_1RC0RB_0RD1RF_1LD0RE_0LA0LE_0RA---`
is nonhalting on the blank tape.

[Lean source](../im-results/agent9-raw55-re/Raw55X0LE0LA1396.lean), [accepted original-source run 47868521625](https://github.com/FlareZ123/bb6/actions/runs/47868521625), source commit 182d89f70bcdf813a7d3764b2102c3585a60c317. In Lean 4.36.0-rc2 the theorem `BB6.Agent9Raw55X0LE0LA1396.weighted_codes` has type `Cover (WeightedBound 0) table`, with only standard axioms. The proof does not depend on a conjectural regular language, simulation cutoff, or assumption about the missing transition.

## Exact proof

Write `R(x,y)` for a positive counted return from A with left list `0::L` and right list `0::x` to E with left list L and right list y, universally in the untouched L. The existing Section theorem turns each such return into a genuine A-left-boundary return by one E0 move. Write p(x)=010x. The five-step entry and three-step exit prove `R(x,y) ⇒ R(p(x),p(y))` with primitive core cost k+8.

Define four frames by concatenating the following prefixes with an arbitrary inner x:

| Frame | Prefix |
| --- | --- |
| W0 | 001000101001100 |
| W1 | 10011000101001100 |
| W2 | 0010100010011001100 |
| W3 | 100110100010011001100 |

The first three returns W0→W1→W2→W3 have fixed core costs 9,37,9. The fourth executes a 43-step prefix reaching an inner R(x,y) call with untouched left frame 011011101110110010111; after that call, a 37-step suffix yields W0(p(p(y))). Every finite chunk is checked by reduction of the original-style zipper transition function with arbitrary symbolic L, x and y. Thus an n-return inner path yields a 4n-return outer path, by induction and prefix preservation.

The authentic blank seed after ten primitive moves is frame(s0), where s0=1001 (the physical right word is 01001, including the frame's extra zero). Five exact paths are:

| Seed | Word | Number of R edges | Endpoint |
| --- | --- | ---: | --- |
| s0 | 1001 | 5 | W0(s1) |
| s1 | 00101001 | 6 | W0(p(s2)) |
| s2 | 00100101 | 10 | W0(s3) |
| s3 | 001000101010001000101001 | 4 | W0(p(s4)) |
| s4 | 10011000101001 | 3 | W0(s1) |

All entry paths are explicit finite source-reduction proofs. Simultaneous induction on n proves each seed has at least n returns: the induction hypothesis at n gives 4n returns at the corresponding endpoint, and the positive entry path gives at least n+1. This is a well-founded induction, not circular reasoning or finite sampling. In particular every requested finite primitive horizon has a live blank-start prefix, and no completion can halt or query the F1 hole.

## General mechanism

A family of finite seed paths ending in embedded copies of one another is sufficient for nonhalting when each embedded inner return yields at least one full outer return and all entry paths are positive. Induction on the requested return count proves safety for all seed words simultaneously, regardless of the growth rate or whether the orbit ever repeats. In this example the multiplier is four; the exact arbitrary-tail chunks, not a heuristic self-similarity observation, justify the amplification.

## Coverage significance

This is leaf 1396 of the frozen exact X0LE_8_0LA bank (discovery 47760452675, artifact 16033692834), whose four missing leaves were 1316, 1325, 1333 and 1396. The literal is consumed by the proposed [Raw55XBatchK](../im-results/agent9-raw55-re/Raw55XBatchK.lean). Neither this one-hole result nor the unaccepted parent proposal alone decreases the global canonical frontier. No exact BB(6) value or universal upper bound is claimed.
