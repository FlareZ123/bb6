# Two-sided growth via crossing-history transducers: Raw44 leaves 76 and 163

**Status:** complete mathematical nonhalting argument with independently executable finite certificate checks; original-source Lean formalization and parent integration pending. Each exact one-hole table is proved never to query its undefined E0 row, hence every compatible completion is nonhalting. These are two distinct frozen hard-roster leaves, not a parent Cover or an accepted global roster decrement.

| Frozen leaf | Literal |
|---|---|
| 76 | `1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_1RC0RB` |
| 163 | `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1LF_0RA1RA` |

The hard roster is the 723-leaf canonical bank with SHA256 `c8db419a227c2d472a303998c440187d39b95d6a8585467956b7db19365aee41`; IDs/literals were independently supplied in Agent35's mailbox handoff. The following theorem is general and does not assume bounded crossing in the actual infinite run. The certificate establishes bounded crossing for each return directly.

## General crossing-history execution lemma

Use states 0–5 for A–F. A frontier configuration is state B scanning the first cell of a finite word w, with all cells strictly left of it and after w blank. A word may be right-padded by arbitrary zeroes. Boundary histories are lists of states **entered after crossing**, in chronological order. At each internal boundary, even-indexed entries are rightward and odd-indexed entries leftward. Each history has even length. The exterior left boundary has the artificial initial entry B and the final exit B, history [B,B]; the exterior right boundary has empty history.

A local row (l,x,y,r) labels one cell with initial bit x, final bit y, left history l and right history r. If l is empty, require r empty and x=y. Otherwise its first visit enters from the left in l[0]. The local table move writes a bit and departs either side, consuming the next exit state in the corresponding history. If it departs right, a right-side return is required and supplies the next local visit state. If it departs left, the next left entry supplies its next visit unless this is the last left exit. At the last left exit, both histories must be exhausted and the written bit equal y. No move may use an undefined transition. All these are finite, exact transition-table checks.

**Lemma.** Given a nonempty chain of valid local rows whose adjacent histories coincide, with exterior histories [B,B] and [], the real machine from the corresponding frontier configuration executes a finite positive number of defined primitive moves, exits at the immediately preceding blank cell in B, and leaves the final word equal to the row output bits.

**Proof.** Maintain for each cell its local visit cursor, its current bit and its not-yet-consumed crossing history. Initially all cursors are at their first entries except the active first cell whose artificial entry has been supplied. At any point the actual head is on the cell whose next visit has been supplied. Its state and bit agree with the checked local visit. Its departure therefore executes the specified defined machine instruction. For an internal boundary, the departing and entering states are the same next item of the shared history. The next visit of the destination is waiting on that boundary: a cell not yet entered can only first be reached from the left, and a cell previously left must be reentered on the same side as its most recent exit before the head can reach its other side (the one-dimensional nearest-neighbor path property). Thus the entry is enabled and advances the destination cursor. The right exterior cannot be crossed because its history is empty. Every primitive move consumes one of finitely many checked visits, and until the final exterior left departure there is always another enabled visit, so the run reaches that departure after positive finite time. Its state is B and the newly scanned cell is unchanged blank. The first cell has then exhausted its left and right histories by its final-local-exit condition. Induct rightward: once a cell's right history is exhausted, the next cell's left history is exhausted, hence either that next cell was unvisited or it has completed its last local exit and exhausted its right history. All cells therefore have their designated final bits. No outside cell has changed. This proves the lemma. ∎

## Three-phase induction

For each phase i modulo 3, the certificate contains a finite DFA L_i, a finite transducer whose states are boundary histories, and the locally checked rows as edges labeled x/y. Its start history is [B,B], and accepting history is []. The root is exactly 7 primitive moves from blank: state B at position -1 with word 00111 and all other cells blank.

The independent checker proves the following finite obligations, for every phase:
1. L_i is closed under appending zeroes (every accepting state has an accepting 0-successor).
2. L_i is included in the transducer input-domain allowing zero padding. Compute the states reaching [] through zero-input edges and use these as domain NFA final states. Explore every reachable (DFA state, subset of NFA states) pair; an accepting DFA state must have a subset intersecting that final set.
3. The image of L_i under the transducer, preceded by one new blank zero, is included in L_(i+1). Explore every reachable (input DFA state, output DFA state, boundary history) triple, initialized with the output DFA having consumed 0. Every accepting input state with empty history must have an accepting output state. A sink state is retained on the output side so undefined output edges cannot be ignored.

Given any frontier word accepted by L_i, (2) supplies a finite padding and a valid chain; (1) guarantees the padded word is still in L_i. The execution lemma gives a positive defined return and (3) establishes membership of the next word in L_(i+1). The exact blank entry belongs to L_0. Induction gives arbitrarily many primitive steps from blank without E0, proving nonhalting under all compatible completions. There is no simulation-time assumption in this conclusion.

## Independent finite check

Run from this directory:

`python3 check_crossing.py cross-76.json.gz.b64 cross-163.json.gz.b64`

The gzip/base64 only packages JSON; decompress to inspect. JSON contains literal, root, phase DFAs (transition rows indexed from 0, -1 is rejection, plus accepting indices), and rows [left-history,input,output,right-history]. The exact decompressed SHA256 values are:
- 76: fd345ed9064f8f0acd82561b29e24606a60b84361f5a43ec76024b809fe97675
- 163: 0525244a2f12741ddc13b885c783529df36360dfc1eda2e34b567472a538cfc5

Independent checker output:
| Leaf / phase | DFA states | Local rows | Local visits | Domain product | Image product |
|---|---:|---:|---:|---:|---:|
| 76 / 0 | 129 | 40 | 169 | 187 | 323 |
| 76 / 1 | 134 | 5 | 5 | 134 | 134 |
| 76 / 2 | 130 | 40 | 169 | 192 | 340 |
| 163 / 0 | 193 | 49 | 229 | 358 | 478 |
| 163 / 1 | 191 | 5 | 5 | 191 | 195 |
| 163 / 2 | 193 | 49 | 229 | 359 | 480 |

Discovery used a one-million-step trajectory to collect candidate local rows at consecutive new left minima, phase count modulo 3, and learned a padded local-suffix DFA. Exact product counterexamples were used to enlarge DFA transitions, with a 24-bit context for 76 (two enlargement rounds) and 31-bit context for 163 (no enlargement). Ordinary DFA minimization then reduced the certificate; the independent checker rechecked the minimized languages. Discovery data is not required to trust the certificate.

## Integration and open work

The six-state original literal and physical step semantics are explicit; the remaining formal obligation is to implement the crossing-history execution lemma and the finite-language inclusion checks in the repository's Lean source model, then expose each leaf's NeverHalts theorem and add exact registry rows. Do not change the accepted parent/global roster based solely on this paper proof plus Python finite checks. The method handles arbitrary rightward growth because each return can pad by fresh blank cells; it does not assume a fixed right suffix. This is the key distinction from prior single-direction scanner failures.

Leaves 73 and 194 are still open. Their observed frontier crossings can be more numerous, and the same initial local-suffix learning has not produced closed languages. The discovery algorithm can be improved by learning run/token context or regular preimage refinement rather than repeatedly sampling unchanged proofs.
