# Raw10 rectangle 33, D18V3: six hard leaves and exact even-zero word invariant

**One new original-source nonhalting theorem is accepted.** The exact Box17 table
`[8,4,11,22,1,13,18,9,3,0,19,14]` (literal `1RB1RA_1LC0RF_0LA0LD_0RE0LC_1LA---_1LE0RD`)
is proved nonhalting in [Box33D18V3M2.lean](Box33D18V3M2.lean), source commit
[fe9ef07](https://github.com/FlareZ123/bb6/commit/fe9ef07a965102a696bd9b573e2dead72905476d),
shared source-closure [47643487415](https://github.com/FlareZ123/bb6/actions/runs/47643487415).
The local model used the exact C9Pair stream definitions, Lean 4.36.0-rc2, and
`never_blank` had only propext and Quot.sound. The shared run separately accepted
`BB6.Agent13.Box33D18V3M2.compatible_never` against the original-machine semantics.

## Inductive word language (not a bounded simulation)

Write B(a,b;w) for state B, nearest-first left tape 1^a(001)^b followed by
blanks, and full right stream w (including scanned cell). Let U be a finite
concatenation of tokens 00 and 1 followed by an infinite zero tail. The
following three forms suffice, with b≥1:

- large: a≥6, right stream 0U;
- base-zero: a∈{4,5}, right stream 00U;
- base-one: a∈{4,5}, right stream 10U.

The exact arbitrary-tail B0 macros, for k≥0, b≥1, and any right tail r, are:

| Initial configuration | Final configuration | Primitive nonhalting moves |
|---|---|---:|
| B(2k+4,b;0r) | B(4,b+1;0^(2k)1r) | 2k+24+10b |
| B(2k+5,b;0r) | B(5,b+1;0^(2k)1r) | 2k+42+10b |

These follow from alternating C/D erasure, a five-step left packet walk,
a five-step right packet walk, and finite entry/exit identities on arbitrary
tails. The proof explicitly composes the time counts. For k≥1 the final
right stream is in base-zero; for k=0, starting in base-zero yields base-one.
From base-one, six moves reach A with a+2 left ones and full right U. Scan j
leading 1 tokens, then consume the first zero of a 00 token (or the blank
tail). After j+1 further moves, the new B has a+3+j≥7 left ones and full
right 0U' for an allowed suffix U'. This is a positive finite return for
every finite token list, even if it is empty. The unique halt row E1 is
never queried in these macros. The authentic blank enters base-zero with
a=4,b=1 after 18 moves. Strong induction on a hypothetical halt time proves
never_blank. The exact table projection and compatible_never lift this to
the repository's original semantics.

## Receiving cylinder

The six exact hard leaves in the earlier D18V3 census are now covered by
two accepted handwritten source theorems and four generated proof
candidates. The latter are recovered from the pinned
[v3-extended-search artifact 15344874893](https://github.com/FlareZ123/bb6/actions/runs/46349142507/artifacts/15344874893)
rather than rerunning the expensive candidate search.

| Leaf | Box17 table | Status |
|---|---|---|
| m0 | [8,1,11,24,1,13,18,0,3,18,20,23] | source accepted, [46349582630](https://github.com/FlareZ123/bb6/actions/runs/46349582630) |
| m1 | [8,11,11,22,1,13,18,1,3,14,0,20] | 9970-tuple candidate |
| m2 | [8,4,11,22,1,13,18,9,3,0,19,14] | source accepted, 47643487415 |
| m3 | [8,22,11,22,1,13,18,9,3,0,4,14] | 1571-tuple candidate |
| m4 | [8,5,11,22,1,13,18,9,3,0,4,14] | 221-tuple candidate |
| m5 | [8,14,11,4,1,13,18,21,3,0,2,9] | 2235-tuple candidate |

`replay_direct.py` imports the exact m2 theorem. With
`BOX33_SAVED_AUTO_DIR` set it verifies the complete pinned artifact file
set, SHA-256 digests, and exact equality of the four saved tables to the
fresh unresolved roster; the two previously missing tables must have
known source proofs. The existing manual D18V3 workflow downloads this
artifact and runs the normal full source audit; the underlying search
remains available with the environment variable unset. This is not a
trusted decision shortcut: the four generated witnesses, table
compatibility, exhaustive branches, and weighted time bounds still require
kernel acceptance. A whole D18V3 sourceBound (25^6 completions) and the
Raw10 parent composition are the next mathematical obligations. No global
Canonical37 decrement is claimed.

**Correction (2026-12-06):** the six tables above were the residual after the first default run-summary search, not the entire RLE-hard roster. The first combined replay (47643996869) correctly refused to proceed: it recovered 29 exact tables, of which 23 had previously been found by the default search. The earlier failed replay's diagnostic artifact 15345203737 (run 46348575915) retains all 23 additional candidate certificates. The next replay consumes both banks (23+4 candidates), checks their aggregate file digests and their exact table partition against the regenerated 29-table roster, and discharges the remaining two using the accepted source proofs. Extended modules receive fresh names to avoid collisions. No cylinder-wide theorem is claimed until the full sourceBound audit passes.
