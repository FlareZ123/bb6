# F421: two-sweep barrier-sandwich recurrence

**Status:** exact conditional word/clock derivation and executable BigInt recurrence for the next original-secondary-tail decrement after the ninth-cycle exception. The two middle sweeps have an autonomous near-list evolution and an affine far endpoint. Eight constructed cases complete; four other constructed cases hit a genuine even-terminal obstruction to the ordinary drain. The astronomical authentic near list and its new guards are not evaluated. This is not a Lean-accepted theorem or a machine decision.

## 1. State and ordinary drain

Use P=10, Q=01, Z=00, E=011. All lists are far-to-near. A row (p,q,e) means P^p Z^e Q^q. The sandwich at the end of [NinthObstructionRecovery.md](NinthObstructionRecovery.md) has the form

    P^a Q^b M(N) Z Q^h M(F) P^Y stail(X,U).

N is the marked near list, F the marked middle list, with q_0(F)=0; h is the barrier length. Write M/C for marked/clear lists. Let f=|F|, M_f=2^f, K=M_f-1, s_i=2^i. The following complete two-sweep theorem requires f>=1, h>=2K+4, Y>=2, p_i(F)>=2s_i+1, and q_i(F)>=2 for i>0. The near list must satisfy the explicitly specified drain/cross guards at each operation. The original-tail guards are z,r>=2 and at least one mark. These are sufficient, not necessary.

Define a marked drain D(a,b,N) by H=0 and zero ghost credit, then scan far to near:

    v=min(p,2H+1), t=(v+1)/2, H+=t
    p_res=p-v, q_res=q+t.

A terminal deletion (p=v) must have odd p, a positive residual must remain positive. Accumulate q_res of deleted rows into the next nearer Q or leading b. The result is clear C, leaders A=a+2H, D=b+H+trailingGhost. Every initial Q must be >=1 except the farthest Q=0 is allowed: a marked row is hit before its first borrow; the farthest receives at most one terminal hit and is never borrowed through. This is the general terminal-deletion carry plan, using [GeneralDrain.md](GeneralDrain.md) and [event_carry.js](event_carry.js). Each carry is two even principal returns. The implementation uses the existing exact saturated clock formula and checks the normalized endpoint. Every subsequent crossing of a clear near list here requires positive p>=2,q>=2 unless explicitly relaxed in the short-Q case.

## 2. Zero-barrier restoration

For clear C of length m with leaders A,D, let L=2^m and u_i=2^i. Suppose the next word is Z Q^h V. Odd D across C gives leaders (1,A+1), marked rows J, terminal P^x E Q^(h-1)V, where

    x = q_0(C) (or D if C empty)
    J_i=(q_(i+1)(C),p_i(C)-1)  for i<m-1
    J_(m-1)=(D,p_(m-1)(C)-1).

Require J_i.p>=2u_i and J_i.q>=1. Its full L-1 carry drain is strict; every J row survives. The next odd E crosses this clear list and P^x E. The resulting near list and leaders are exactly

    N'_i=(p_i(C)+u_i-1,q_i(C)-u_i)  for i<m,
    N'_m=(A+L,D-L),
    a'=1,b'=2L.

The suffix is P Q^(h-1)V. This proves an exact restore operation R independent of the far word. It uses two odd principal returns and the strict middle drain. It works with arbitrary finite m, including m=0. The clocks use the existing odd E/D segment formulas.

## 3. First sweep: two near drains per middle carry

Start by draining N and applying R to the original barrier. The frame now has leaders (1,2^|N|), a marked near list, a unit clear separator P Q^(h-1), and the unchanged middle F. If there is a middle mark, drain the near list, giving C. Execute one ordinary carry through C, the unit P separator and the clear nearer middle rows, terminating at the nearest middle mark. It marks dec(C), makes the unit separator a zero-P marked barrier, and performs exactly one ordinary carry on F. Drain dec(C); then apply R. The separator Q falls by one and the near list again has leaders (1,2^|N|).

This is a new autonomous near recurrence. If D_1=(A_1,D_1,C_1)=drain(1,b,N), D_2=(A_2,D_2,C_2)=drain(A_1+2,D_1+1,dec(C_1)), the new N is the formula in section 2 with C_2,A_2,D_2. No middle P/Q appears in it.

The full first sweep consists of K carries, because the middle mark vector is an ordinary binary counter, and the full P budget is p_i>=2s_i+1. Every middle Q that is traversed is >=2 (the farthest starts at zero but is visited only as the final terminal). At the end

    F^A_i=(p_i-2s_i+1,q_i+s_i,0),   H=h-1-K=h-M_f.

The farthest Q is now exactly one.

### Sufficient near guard for a whole first sweep

Here is a simple useful sufficient condition for the first-sweep near recurrence, independent of all intervening deletion events. Protect the farthest row and every initially even-P row. For k remaining rounds require each protected row at scale s to have p >= (3k+2)s; for unprotected rows require odd positive p. Require q_i>=s_i+1 everywhere. The protected farthest row survives, so all unprotected rows remain at nonzero rank.

In the first all-marked drain, each row has at most 2s-1 visits, regardless of earlier terminal deletions. An odd-P row either deletes at an odd terminal, or leaves an even residual >=2. In the second drain, after decrementing each survivor once, it is odd again and has the same alternative. At its final scale u>=2, the restoration shift adds u-1, making every retained unprotected P odd. The new birth P=A+u_birth is odd since A is odd and u_birth>=2. A protected row with first compressed scale t and final scale u (u<=t<=s) loses at most 2s+2t-u in a whole round, and its budget gives both residuals >=2. Consequently p' >= (3k+2)s-4s+u >= (3(k-1)+2)u; this last difference is (3k-2)(s-u). The Q guard survives: each drain contributes at least the compressed positional scale to a survivor, then R removes its final scale; inherited Q and ghost credit are nonnegative. For the new nearest row of scale L, D_2-L >= 2L-1 >= L+1 because the farthest is protected, L>=2, initial b>=L, and both drain carry counts >=L-1. Thus both clear lists have the required Q and P, the swapped R drain is strict, and the same invariant holds for k-1. This condition is not established for the authentic sandwich, and does not cover every synthetic case.

## 4. Turn and second sweep: shifted alignment

At the end of the first sweep, drain the near list. The next odd E crosses C, the unit separator and the entire clear middle, turning at its farthest Q=1 followed by P^Y. The crossed middle F^R is marked, with

    p^R_i=q^A_(i+1) (i<f-1), p^R_(f-1)=H,
    q^R_i=p^A_i-1.

Its suffix is P 0 P^(Y-1) stail(X,U). The crossed near list J, using the clear leaders A,D, is

    J_0=(q_0(C),0),
    J_i=(q_i(C),p_(i-1)(C)-1) (0<i<m),
    J_m=(D,p_(m-1)(C)-1)

(with J=[(D,0)] if C is empty). This is cross(D,C,1). Its farthest Q is zero. Drain J using the general odd-terminal plan (not necessarily full positional visits). Require J_0.p>=3, all other initial J Q>=1. The farthest survives with Q=1 and P>=2, while all other clear Q>=2. The next odd E through this short Q and the first bit of the next middle P gives a new marked near list. The resulting middle word is in the **twisted** alignment: replace the leading P^p of F^R by P Q^(p-1) 0, equivalently P 0 P^(p-1). The rest of F^R is unaltered.

For the second sweep, drain the near list to C. Its next odd D across C and terminal P, the bridge Q^(p_near-1)0, and the regular middle segments up to the nearest marked target has the odd/even alignment of principalOddD. It emits precisely the crossed near J above, and one ordinary carry on the middle in the ordinary alignment. Drain J and execute the short-Q odd E, restoring the twisted alignment with the new nearest middle P. This is the second autonomous near recurrence: two drains and two odd crossings. It uses the same general parity guard on J; imposing a full strict positional drain would wrongly exclude cases with safe partial odd terminal deletion.

The rotated middle has a full budget: p^R_i>=2s_i+2 for i<f-1, p^R_(f-1)=h-M_f>=M_f+2, q^R_i>=1. The first marked hit increments Q before any borrow, including the case of initial Q=1. The K middle carries therefore end all clear, with all P,Q>=2 and

    F^B_i=(p^R_i-2s_i+1,q^R_i+s_i,0).

The near guards are still necessary for every round. The two-sweep separator bound ensures that the nearest middle P is always >=2 even for the short-Q restoration.

## 5. Finish: second original-tail decrement and exact affine endpoint

After the second sweep, drain the near list to C. The next return has two bridges: the leading twisted middle bridge Q^(p^B_near-1)0, then Q^(Y-1)0 (from 0 P^(Y-1)), followed by the regular original-tail segments terminating at the nearest marked X row. Apply the exact two-bridge identity of NinthObstructionRecovery section 6 plus its six-step even bounce. It returns to the **same sandwich shape**, with near dec(C), leaders A+2,D+1, new barrier h'=p^B_near-1, and the middle from the odd outputs of the second regular segment list. Its farthest Q is again zero. The original tail undergoes one ordinary sDecrement and Y'=Y-1.

Substitution into the two sweep endpoints gives the particularly simple exact result

    h'=h-2*M_f,
    p_i(F')=p_i(F)-s_i, q_i(F')=q_i(F),
    Y'=Y-1.

Indeed p_i(F')=q^B_i=p_i(F)-s_i. For i>0, q_i(F')=p^B_(i-1)-1=q^A_i-2s_(i-1)=q_i(F); q_0'=0. The middle width is unchanged. The entire near map is autonomous once f is fixed: initial restore, K first rounds, turn, K second rounds, final drain and decrement. Hence L repeated sandwich decrements have a symbolic exact middle/leader-suffix endpoint if the near guards hold, h>=2 L M_f+2, p_i>= (L+1)s_i+1, Y>=L+1, and the original-tail counter/budgets permit L decrements. The far affine budget is now separated from the hard near recurrence; it does not assert those near guards.

## 6. Reproduction and obstruction

Run `node sandwich_recurrence.js 13` in this directory. The synthetic input construction is unchanged from ninth_obstruction_cross.js. Independent compressed frontier checking validates each odd crossing and each two-even-return boundary for n<=8; the potentially astronomical drains use the exact carry clock and normalize formula (not an expanded primitive replay). Through n=13:

- Successful full second-tail decrements at n=2,3,4,5,6,7,11,12. K=7,7,15,31,31,63,511,511. The second decrement changes X from [(7,4,true),(4,6,false),(8,9,true)] to [(8,4,false),(4,6,false),(8,9,true)].
- n=8,9: second sweep round 18 (zero-based), even terminal P=288230376151711742 vs threshold 288230376151711743 at row 57.
- n=10: first sweep round 168, even terminal P=590295810358705651710 vs threshold 590295810358705651711 at row 68.
- n=13: first sweep round 5, even terminal P at row 262; the guard reports the exact integers.
- 1,222 boundary word/clock checks, no direct expanded drain checks at these huge scales. The full n=11/12 sweep has 511 rounds in each middle phase, using symbolic carry clocks. The affine middle endpoint assertion is included in the executable.

These failures are failures of this recurrence's ordinary drain guard, **not F1 queries or machine halts**. They demonstrate that two-sweep recurrence alone is not an all-time invariant, even on the constructed family. The next missing proof is nested even-terminal barrier recovery in the near list (in either sweep), together with a general near safety argument or authentic symbolic event schedule. No claim is made that an arbitrary guard failure has the same source behaviour as the original ninth-cycle obstruction.
