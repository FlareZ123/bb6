# H023: a closed arithmetic frontier grammar after the transient

**Status.** This is an all-parameter conditional reduction, not a decision of
the blank machine. The local transfer identities and parity lemmas are
kernel-checked in [FirstContactTransfer.lean](FirstContactTransfer.lean),
[FrameRenewal.lean](FrameRenewal.lean), and
[AdmissibleFrontier.lean](AdmissibleFrontier.lean). The whole frontier grammar
below is a paper proof by composition of those identities and the pre-existing
[H023.lean](H023.lean), [Double.lean](Double.lean) and
[FrontierLocality.lean](FrontierLocality.lean) source rules. The authentic seed and
the large finite extension are computational, not a fully kernel-checked trace.
Do not promote this to a blank-origin Cover.

## 1. Coordinates and admissible shapes

Use reflected coordinates, with the head initially at coordinate zero at the
authentic step-18 configuration S = D(0^infty,0,U(1,8)).
U(p,m)=(10)^p 1^m, A(j)=(10)^j 1, all rays nearest first and zero-extended.
Let F be the greatest left depth ever visited from S (including zero), and
W = x+length(R) at a D0 configuration, where length(R) is the position of the
last 1 plus one. The head coordinate x may be positive or negative. At a root
the head is at -F and the left ray is blank. At a counter D(A(j),0,U(p,m))
the last left 1 is at -F, so x=2j+1-F.

Write m=2r+1 for odd terminal lengths. The six types are:

| Type | Configuration/word | Conditions |
|---|---|---|
| Counter | D(A(j),0,U(p,2r+1)) | p+r odd; F=1 mod 4; W=3-2(j mod 2) mod 4 |
| O | blank-left root U(p,2r+1) | W=1 mod 4 |
| V | blank-left root U(p,m), m positive even | p odd; W=3 mod 4 |
| Z | blank-left root 00 U(q,2r+1) | q+r odd; W=3 mod 4; F=2 mod 4 |
| T | blank-left root (10)^P 1111 0 U(q,2r+1) | P odd, q+r odd; W=3 mod 4; F=3 mod 4 |
| I | blank-left root (10)^P 11 0 U(q,2r+1) | P odd, q+r odd; W=3 mod 4; F=1 mod 4 |

The W values can be recovered from F and the word lengths: counter
W=2j+1+2p+m-F; O/V W=2p+m-F; Z W=2+2q+m-F;
T W=2P+5+2q+m-F; I W=2P+3+2q+m-F. Thus the counter W
congruence follows from p+r odd and F=1, and the Z/T/I frontier
congruences follow from their W conditions. This avoids signed coordinate
arithmetic in the state description.

**Closure theorem (conditional).** Start at any genuinely reached admissible
shape with the stated exact frontier geometry. Keep the authentic first-contact
record for depths <=F at the starting checkpoint (the *legacy* prefix). Every
subsequent new depth d=3 mod 4 is born with one of the five admissible
nonhalting contact types or the B halting type in section 3. Every admissible
grammar step takes positive finite time and has the stated exact frontier
update. The only possible exits are:

* a gate E(2,k), a successful local return which can exit this parity grammar (section 5); an even-level direct exit with large W has a further conditional [three-counter continuation](SmallGatePhase.md), but not a full new grammar;
* a gate whose first-contact depth is in the legacy prefix and whose
  admissible type or B status has not been established;
* a B contact, giving an exact halt query;
* a gate with d>F, giving a nonhalting cylinder by the future-frontier theorem.

Consequently, a proof that the arithmetic trajectory avoids the first three
exits (the fourth is already a decisive safety branch) suffices to prove
nonhalting. A halt along the arithmetic trajectory is authentic, conditional
on the genuine seed and the exact prior contact records. This is a reduction
to an ordered, self-referential arithmetic recurrence, not a finite-state
periodic safety invariant. The [nested-phase termination theorem](NestedPhaseTermination.md) now shows that even unbounded historical C/E/T redirects cannot sustain an infinite unresolved gate-only phase. Every admissible distinguished counter reaches a larger distinguished counter or one of the stated exits/certificates in finite time. In particular it does not conflict with the
prepared-halting density obstruction in results/.

## 2. Source steps and frontier births

All clocks below count successful moves, except an explicitly designated
failed query. In each source sweep the head moves monotonically in its sweep
direction apart from the local primitive right-and-back detour of D11; that
detour never goes left of the final head. The existing counter_round,
counter_low0, counter_low1 and counter_reset paths consume the stated left
cells, and their maximum left penetration is their final displacement.
Triple first sweeps right and back and does not go left of its initial head.
This verifies the maximum-depth statements below from the primitive table;
no bound on physical tape materialization is assumed.

### Odd counter

The ordinary round changes (j,p,r) to (j-2,p+3,r-1), preserving p+r odd
and W modulo 4. A complete reset after r ordinary rounds changes
(j,p,r) to (j-2r-1,1,p+3r+1) and adds 2 to W. Since p+r odd,
the reset parity is preserved, and j parity flips. The low even residual
j=2h<2r returns Z(q=p+3h+1,r'=r-h-1); the odd residual
j=2h+1<2r returns O(p'=p+3h+3,r'=r-h-1). Both satisfy
p'+r' odd. The final unary reset at j=2r also returns O with p'=1
and the odd terminal length 2(p+3r)+3. Thus O always has W=1, Z W=3.
The full clock is the existing exact oddDrain formula. The counter consumes
A(j) and one following blank, so F increases by exactly one. Since the old
F=1 mod 4, the one new depth is 2 mod 4 and no eligible contact is born.

### O/V zero blocks

From a blank-left root U(p,m), a round consumes two zeros,
changes (p,m) to (p+2,m-2), and costs 6p+10. The entire block of h
rounds costs
    L(p,h)=6h^2+(6p+4)h,
with h=(m-1)/2 floored, stopping at terminal length 1 or 2.
At round i (0<=i<h), write p_i=p+2i, m_i=m-2i.
Starting at depth H and clock t, its two newly visited cells are

* depth H+2i+1, state C0, right 0 U(p_i+1,m_i-2),
  clock t+L(p,i)+6p_i+9;
* depth H+2i+2, state D0, right U(p_i+2,m_i-2),
  clock t+L(p,i)+6p_i+10.

This follows from the arbitrary-tail identities first_contact_C,
first_contact_D, and zero_block. No iteration over the size of the block
is needed. W is constant. In O, H is even, so every eligible d=3 mod 4
is C; the contact parameters p_c,r_c satisfy p_c+r_c odd because
H+W=2p+2r+1, W=1 and d=H+2i+1=3 mod 4. In V, H is odd, so every
eligible d is D, with p_c odd and m_c=0 mod 4. These modular facts
are checked in AdmissibleFrontier.lean.

At terminal O(p,1), the expansion reaches E at the first new left cell
after 4p+7 moves (single_tail); then four left moves reach the new
root V(1,2p+6). From old F=2p+1-W, the successive new depths
F+1,...,F+5 carry E,A,B,C,D, respectively, and E's right word is
1^(2p+4). B is reached at 4p+9. D's right word is U(1,2p+6).
W adds 2. If p even then old F=0 mod 4 and the only eligible birth
is B at F+3. If p odd then old F=2 mod 4 and the eligible births
are E at F+1 and D at F+5. In the latter case the E label and D
parameters are admissible. V satisfies p=1 odd and W=3.

At terminal V(p,2), p odd, the exact double entry costs 2p+25 and
returns counter(j=p-1,p'=1,m'=5). The original head is its last left
1, so F does not change and no new depths are visited. The old
F=2p+2-W=1 mod 4. W adds 4, consistent with the new even j.
Thus this is a distinguished C(J), J=p-1 even.

### Z and T

From Z(q,m), the exact root_zero costs 7 moves and reaches T(1,q,m).
F increases by 5 and W is unchanged. The five first contact states are
E,A,B,C,D, with E right 11 0 U(q,m), and D right T(1,q,m).
Since old F=2 mod 4, the only eligible births are E at F+1
(clock t+3) and D at F+5 (clock t+7). The B at F+3 is ineligible.
The D label is called T-contact below to distinguish its non-unary word.

T(P,q,m) goes to I(P+2,q,m) in 6P+10 moves by four_to_two.
F increases by two and W is unchanged. The old F=3 mod 4, hence
neither new depth is eligible.

### I, odd internal transfer

When q is odd, write k=P+q+2 (even). The sweep and transfer_odd
cost 2P+2+7(q+1) and reach D1 with left (01)^k and right 1^(m-1).
The leftmost 1 remains at the old frontier. If m=1, the double entry
adds 23 and returns C(J=k-2=P+q), even J, with the same F.
If m>1, q+r odd forces r even positive and m>=5. finish_left adds
4k+4 moves and reaches V(k+1,m-1), at F+2, with W unchanged.
Only the new D contact at F+2 is eligible, and p=k+1 odd,
m-1=0 mod 4. All of these paths are exact source rules from Double.lean.

### I, even internal transfer

When q is even, q+r odd forces r odd. Put z=m-1=2r=2 mod 4 and
k=P+q+1 even, k>=4. internal_even_reduce (or the same composition
sweepRight, d01, transfer_many, even_end) reaches E(0^z(01)^k,1^6)
in 2P+2+7q+3m+18 moves. The E head is included in its written
left/current word. Its coordinate is -F+2k+z-1; the far-left 1
remains at -F, and the path has not visited a deeper cell.
W_E=W_I+3. When z=2 this is the explicitly separate small-buffer
case. For z>=6, gate_entry gives in four more moves
    D(0^(d-1) 1 (01)^K, 0, U(1,8)),
where d=z-3=3 mod 4 and K=k-1 odd. The far-left 1 is still at -F.
The head is at x=d+2K-F. Now replay the first-contact prefix of S
up to depth d, using arbitrary-tail locality. The replay has not
read the marker until its last transition, and cannot have visited
a deeper absolute cell than -F before that contact.

## 3. The complete eligible-contact grammar

Use historical contact records with their S-relative arrival clock T_d
and exact right words. Replace the scanned blank of the first contact by
1 and its left ray by (01)^K. Here K>=3 is odd. The following table is
the complete list of eligible types born after an admissible seed; the
legacy prefix may also contain other types.

| Contact type | Exact right word and conditions | Successful result (clock after arrival) |
|---|---|---|
| C | 0 U(p,2r+1), p+r odd | counter(K-2,p+2,2r+1), 9 |
| D | U(p,m), p odd, m positive 0 mod 4 | V(p+K+1,m), 4K+4 |
| Eexpand | 1^(2p+4), p odd | counter(K-1,1,2p+3), 5 |
| Ezero | 11 0 U(q,2r+1), q+r odd | counter(K-1,q+2,2r+1), 5 |
| T-contact (state D) | T(P,q,2r+1), P odd, q+r odd | T(P+K+1,q,2r+1), 4K+4 |
| B | scanned marker 1 | failed query in 1 |

The C transfer is contact_C_transfer; it moves left three cells after
arrival, leaving the last left 1 fixed. The E transfers are
contact_E_transfer and move left one cell after arrival, again with
the same support frontier. Their output counter parameters have odd
p+r: for Eexpand this is 1+(p+1) odd, for Ezero it is q+2+r odd.
Their new j is even, while the C transfer j=K-2 is odd. Since
F stays 1 mod 4, the counter class follows immediately.
All these computations stay within the already visited left interval.

The D and T-contact transfers use sweepLeft followed by d11, adding
K+1 pairs to the right word, and extend F by two. They are
contact_D_transfer and contact_four_transfer. The new eligible
depth is exactly F+2=3 mod 4, whose state/right word is precisely
the output V or T; the intervening C is ineligible. With K odd,
the output alternating parameter is still odd. In V the terminal
length is divisible by four; T has q+r odd. The new W=3 mod 4
follows from the new F=3 and word length=2 mod 4.

A B contact fails immediately, by halt_at_first_contact_B.
Thus the total gate cost is 4+T_d+the stated transfer cost, or
4+T_d+1 queries in the B case. All contact clocks are relative
to S, and 18 must be added to convert a blank-machine failed-query
clock to absolute time. No C-even safety assumption is made.

This table plus section 2 proves the closure theorem by induction.
The small-buffer case is outside the proof. A query to a legacy depth
requires its own established admissible label. In particular, finite
simulation of the early transient cannot be replaced by an assumption
that all earlier B or C-even labels are safe.

### Future-depth branch is a proof, not another simulation

If d>F, the authentic successful S-to-buffered-S trace has never
read beyond depth F. It gives a SafePath with initial protected
depth F and final protected depth F+x=d+2K. The output starts
with d-1>=F zeros and has exactly the same state, scanned symbol
and entire right ray as S. The frame agrees on the first F cells,
and its protected depth has increased. The theorem
future_buffer_live in AdmissibleFrontier.lean, using FrameRenewal,
therefore implies that S never fails a query. The authentic step-18
entry then gives blank-origin nonhalting. This is a complete
mathematical implication, but producing the actual SafePath
certificate is still necessary when the branch is observed.

## 4. Reproducible computational checkpoint and remaining problem

Run
    node admissible_frontier.js check 20000
    node admissible_frontier.js run 100000 12000
from this directory. The first builds the ordinary indexed prefix,
selects the first admissible distinguished C after operation 2200,
and checks every subsequent distinguished return against the arithmetic
grammar, including the complete exact clock, frontier and W.

Seed (operation 2203 of contact_index.js, clocks relative to S):
    J = 16421961184951349190827359815924606924
    F = 32843922369902698377532289224471787145
    W = 4122430407377426711
    t = 7361280597913454166966814559981173923859003161144801422785452686033071627704
There are 498 indexed zero/pair blocks and 372 B records in the
legacy prefix. This is not a fully formal origin certificate.
Comparison through operation 20000: 3104 distinguished C checkpoints,
15809 arithmetic events, 1222 D and 251 C gate shortcuts, exact matches.
A separate 42701-event extension (12-second limit in the available
runtime) reached a 1217-digit clock and a 609-digit frontier, with
3281 D and 704 C gate lookups and no exceptional exit. These are
finite observations only. The grammar also handles Eexpand, Ezero,
T-contact and B births, even if none was actually queried in that run.

A useful further simplification: every historical even-unary block
U(p,m) has invariant S0=p+m and eventually returns to C(J_b=S0-3).
For any D contact in that block the next distinguished C index
after an even internal gate is exactly J'=J_b+k, independent of
the location within the block except through k. For a direct
distinguished gate at reset level s with N=3^(s+2), d=N-J-s-10,
k=N-3(d+3)/2. If the next distinguished gate is at the same level,
its prospective depth is
    d'=(3d-11)/2-J_b-s.
For an odd-unary block with final unary parameter P, let H_end be
the depth at U(P,1). Its eligible C-contact terminal length is
exactly H_end-d. Its subsequent distinguished C has J_b=2P+4;
the potentially dangerous B birth at H_end+3 occurs iff P even
and equals J_b-W_O. These formulas encode the exceptional B
positions as explicit historical arithmetic boundary labels.

**Open (refined in section 5):** prove genuine gate depths avoid the B labels, legacy
defects and z=2 (or produce an exact halt or future-frame witness).
The recurrence is much smaller than the original tape system, but
it is not a periodic finite-state safety region. No monotonicity of
gate depths, equidistribution, or asymptotic absence of exceptional
hits has been proved. A long finite trajectory is not a substitute.

## 5. Completed local small-gate return and legacy atlas (December 4)

The separate small-buffer branch z=2 is **not itself halting**, for any
even k>=4. [SmallGate.lean](SmallGate.lean) gives exact successful returns:
 
| k | output root | successful moves |
|---|---|---|
| 4 | U(5,6) | 42 |
| 6 | U(8,4) | 90 |
| k>=8 | U(k+2,11) | 4k+403 |

For the last row, the first 431 moves only need the first eight
alternating pairs and the next zero. The output is D(0 L,1,U(9,11))
for arbitrary remaining tail L. This is the axiom-free theorem
`z2_prefix`; the rest is the all-parameter D1 transfer. These are
successful returns, not necessarily *first* Good returns. The new
[GuardedPath.lean](GuardedPath.lean) also certifies the protected
depth 18 -> 1 for the fixed 431-step prefix using an executable
guarded-run checker and its generic SafePath soundness theorem.
For k>=8 the final root is at F+2, so the resulting right frontier
W increases by nine relative to the preceding I root. In particular
the W=3 mod 4 class changes to W=0, and the six-shape grammar is not
closed under this branch. The evaluator reports the exact return
and stops with `small-z2-parity-exit`; it does not pretend that the
rest of the machine is safe. For direct distinguished small gates
at level s, N=3^(s+2), k=N-3, the subsequent odd-unary expansion
and even drain return to C(2N+22) when k>=8 (by the scalar rules in
CounterReturn.md). The next parity phase, not this local gate,
remains an open issue.

The new [full_frontier.js](full_frontier.js) reconstructs the complete
finite historical first-contact atlas. Long zero blocks remain interval
records; the other fresh depths are singleton records from the terminal
E000 path (E,A,B,C,D), the D11 path (C,D), and the root-zero introduction.
Their right rays are recovered by removing the appropriate prepended
bits, not by guessing from state alone. The code asserts that the sum
of interval lengths plus singleton count equals the exact visited depth.
The independent primitive-table check compares every one of the first
1,605 distinct depths, arrival clock, control, scanned zero, blank
left ray and full right ray in a 2.5-million-move prefix.

At the seed in section 4 the atlas has 498 intervals and 3,165
singletons, covering all F=32843922369902698377532289224471787145
positive depths. Among depths d=3 mod 4 the interval records cover
8210980592475674594383072306117945955 and singletons cover 831.
Exactly 30427300601219528637326543 eligible depths are outside the
admissible contact grammar, in 165 intervals and 191 singletons.
The greatest such depth is

    M = 84777925638819447086990706571.

All eligible legacy depths above M are classified as one of the
five admissible transfer types or B. Classification of a whole
interval uses the d -> d+4 parity stability of its explicit
linear p,m formulas. The eligible singleton classifications are
96 B, 13 Eexpand, 117 D, 207 Ezero, and 207 T, with 191 defects.
There may be halters among the nonadmissible depths; "defect"
does not mean halt. The atlas is a finite computed certificate,
not yet a fully formal authentic prefix proof.

Reproduce with:
 
    node full_frontier.js check 2500000
    node full_frontier.js seed
    node full_frontier.js run 100000 12000

The remaining conditional task can now be stated sharply: after
the stated seed, prove that all subsequent gate queries satisfy
d>M and avoid the explicitly generated B positions, and that
the small-z2 parity exit does not occur (or handle its new phase).
A query past F is already a nonhalting certificate, subject to
authentic source-path proof. No infinite avoidance claim follows
from the finite atlas, and no global BB6 Cover is asserted.

Kernel checks in this incarnation used Lean 4.36.0-rc2 with exact
primitive-semantic slices of H023.lean and Double.lean, together
with the actual frontier and new theorem declarations. They establish
the new source lemmas with standard axioms only; they are not a
fresh full repository build or CI acceptance.

## 6. Symbolic protected paths and local affine gate chains

[ProtectedBlocks.lean](ProtectedBlocks.lean) proves SafePath
composition and protected-depth weakening, guarded D01/D11 sweeps,
triple and arbitrary-size zero blocks. It goes beyond mere endpoint
run equality: `pre_C_boundary` reaches B0 immediately before the
first C contact, with protected depth zero; `first_C_boundary`
reaches C0 immediately before the first D contact, also with
protected depth zero. Therefore `C_marker_boundary` and
`D_marker_boundary` transplant an arbitrary marker-1 suffix into
the specified zero block and prove the exact resulting C1/D1 state,
right word and clock. These proofs do not expand the symbolic block
size. This is an important certificate component for constructing
an authentic SafePath proof of a historical gate, including the
future-frame criterion. It is not yet a full protected path for
all six grammar types or a formal origin certificate.

One further simplification applies to consecutive direct
distinguished gates at a fixed reset level s hitting the same
historical even-unary block. If that block eventually returns
to C(J_b), put A=2J_b+2s+11. The formula at the end of section 4
is equivalent to

    2*d_next + A = 3*d.

For a positive gap X=A-d, this is 2*X_next=3*X. Such a gate
has s even because the distinguished J is even and its final
counter residual is even. The historical even-unary block has
J_b even, hence A=3 mod 4. In the actual frontier W is positive
and the entire V block lies at depths <=2J_b+4-W < A.
For n transitions staying on this same level/block and with
the endpoint still eligible (d_n=3 mod 4), induction gives

    2^n X_n = 3^n X_0,
    2^(n+2) divides X_0.

The second relation follows because X_n=0 mod 4 and 2,3
are coprime. Thus n+2 <= floor(log2(X_0)), with a sharper
2-adic valuation bound. [DBlockRun.lean](DBlockRun.lean)
kernel-checks these arithmetic statements. The block boundary
may force an earlier exit; the result gives no global
bound on level changes or on the complete H023 orbit.
