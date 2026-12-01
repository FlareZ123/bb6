# Exact compressed selected-response gate queries for G16

**Status:** exact paper-level construction with deterministic executable tests, not a Lean theorem, raw-machine Cover, new authentic depth, or all-time verdict. This implements the rank-composition step requested in Agent8's [periodic carry multiplicity](../agent8-g16-stream/PeriodicCarryMultiplicity.md), and complements the stronger [all-periodic-response gate spectrum](../agent8-g16-stream/PeriodicGateSpectrum.md). It retains the *actual* selected state and carry phase, which is essential when the all-state union is inconclusive.

## Rank response monoid

Use the rank grammar's untimed nodes: passive mass A(a), carry signed offset k=c-2 (natural c>=0), and concatenation. For a lower envelope L>=2 and rank r in {0,1,2,3,4}, the actual state is L+r. A passive node maps L to L+a, preserves rank and has no output carry or output mass. A carry has p=(L+k) mod 2, new minimum L'=ceil((L+k)/2)+2, rank permutation pi(r)=(3r+2p) mod 5 and output-carry indicator 1 iff r+p is even. Its input mass is k+6. This is the established five-window identity, not a new local rule.

For each (word node W, starting minimum L), store (end minimum, permutation pi, five carry counts C(r), total input mass F, input carry count N). Concatenation UV has the exact composition

    L1 = end(U,L)
    end(UV,L) = end(V,L1)
    pi_UV(r) = pi_V(pi_U(r))
    C_UV(r) = C_U(r)+C_V(pi_U(r))
    F_UV = F_U+F_V, N_UV = N_U+N_V.

The proof is induction on the word DAG, using the leaf rules and deterministic concatenation. No output word or parity string need be materialized. Each evaluated node/minimum pair stores five counts and ranks rather than one output sequence per selected start state. The implementation uses iterative traversal, avoiding recursion depth proportional to the expanded word.

For each rank, flux conservation supplies the exact total *emitted* mass M=F+L+r-(end+pi(r)). This is zero on passive leaves and strictly positive on each active leaf (even output has mass at least 4; odd addition at least 2).

## Exact selected carry and mass membership

Given a zero-based output carry index i<C_W(r), compare i with C_U(r); descend U if smaller, otherwise descend V with i-C_U(r), the transported rank and minimum, and accumulated input carry count N_U and emitted mass M_U. At a carry leaf this returns the exact input carry index, post-state, and cumulative emitted mass. A second query seeks a positive cumulative emitted mass t: descend U if t<=M_U, otherwise descend V with t-M_U. The strict positive mass at each active leaf proves that the sought value occurs at an outgoing carry iff its unique active leaf emits carry and its terminal cumulative mass equals t. A zero-output-carry subtree can be rejected immediately. Both queries take at most DAG depth+1 descent visits once the required summaries are available. With a memoized DAG, the preprocessing cost is proportional to distinct (node,L) pairs visited, not necessarily the grammar size alone. No claim is made of polynomial compression for arbitrary input words or of bounded counts independent of logical length.

For a collapsed hypothetical upper mass z at the initial boundary, let x=L+r and B=z-x-2 >= -1. By flux, the exact hypothetical child gate at an outgoing carry is B plus cumulative emitted mass. It is positive and strictly increasing over the carry phases. The finite-word oracle seeks each power of two in (B,B+M], rather than expanding every phase.

## Exact selected periodic response

If a nonempty-active input word returns its lower minimum, the actual rank repeats after d in {1,2,4,5} periods. Follow the permutation to obtain the exact rank cycle, with per-period output counts and masses. The full selected-cycle output mass is S=dF, since the state returns. Every selected gate q in its first cycle is followed by q+nS, n>=0, under the hypothetical frozen-depth continuation. For causal G16 periods S=2^a 5^b. Apply Agent8's already-established exact arithmetic criterion: a phase has arbitrarily large power hits iff 2^a divides q and either b=0 or 5 does not divide q. Any smaller power must occur in the first synchronized cycle because q>0 and S>=2^a. This proof uses only the actual rank cycle, not an arbitrary envelope response.

The implementation chooses the smaller of selected output-carry enumeration and eligible high-mass target enumeration, and checks smaller powers by exact seek. A result 'budget' is inconclusive, never an exclusion. The exact initial-state audit also handles a finite transient prefix and iterates until the state enters the returning five-state envelope (or its exceptional fixed upper endpoint). Every skipped transient word is checked by the finite power query. The algorithm is a frozen-depth statement: actual later top splits change the future driver, so a hypothetical possible gate need not be an actual hit, and an exclusion does not decide all future depths.

## Reproduction

Run `node rank-response.cjs`. Its independent direct simulator compares complete state/mass/count summaries, all output carry indices and selected mass targets; a separate period enumerator checks powers over enough exponents to exhaust the 2-adic/5-adic phase possibilities on small generated causal-mass words. The exact receipt is [rank-response-test.json](rank-response-test.json). The synthetic constant C(4) word of 2^4096 carries has exact output count 2^4095 for start state 9; the final output carry is at input index 2^4096-2, mass 8*2^4096-6. Its offset S+1 excludes every hypothetical power using one high-target query. This demonstrates compression, not a new G16 root result.

**Next use:** wire the oracle directly to the existing rank grammar's passive/carry/concat nodes and independent schedules, preserving the original state/time convention. Use selected-state queries where the all-state spectrum is inconclusive, and never replace the external source transport by a prepared-state arithmetic claim. The intact local Lean toolchain was unavailable: the supplied ZIP was missing 48,999,714 bytes and streaming recovery did not recover the executable. No compiler acceptance is claimed.
