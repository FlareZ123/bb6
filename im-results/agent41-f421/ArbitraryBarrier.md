# F421: exact saturated carry clock and arbitrary zero-barrier crossing

**Status:** new paper derivations from the source-checked even/odd return identities and saturated plan, corroborated by 1,200 deterministic literal-machine tests. No new kernel-accepted proof, authentic F421 next-epoch endpoint, F1 verdict, or global Cover. See [SaturatedCarry.md](SaturatedCarry.md) for the inherited original-source proofs.

## Exact primitive clock

For near-to-far rows (p_i,q_i,e_i), marker e_i in {0,1}, and leading runs P^a Q^b, b>=2, take a safe saturated plan with k incoming principal carries. Set k_0=k, v_i=min(k_i,p_i), h_i=floor((v_i+e_i)/2), B_i=v_i-h_i, k_{i+1}=k_i-h_i. The final outgoing count is zero. Define T(x)=x(x-1)/2. The exact primitive cost is

    C = k(8a+8b+16)+12k(k-1)
        + sum_i [4(v_i p_i-T(v_i))
          + 8(k_{i+1} q_i+T(B_i)+e_i B_i+(k_i-v_i)h_i)].

The endpoint is the existing saturated finish: row (p_i-v_i,q_i+h_i,(v_i+e_i) mod 2), leading a+2k,b+k. This formula includes arbitrary safe exhaustion and transparent Q ghosts.

**Proof.** In one carry, let j be the first positive marked row. The two even returns in weakCarryGhosts cost 8a+16 plus segment costs, i.e. 8a+8b+16+4 sum_{i<=j}p_i+8 sum_{i<j}q_i. Ghosts merge with the preceding Q run, so they contribute their Q lengths exactly when the carry passes them; the terminal Q_j is untouched. The leading term increases by 24 per principal carry. Row i sees v_i positive visits, with P lengths p_i,p_i-1,...,p_i-v_i+1. Its h_i hits and B_i positive outgoing borrows alternate, starting with a hit if e_i=1; before the j-th positive borrow there have been j-1+e_i hits. After exhaustion the safe guard forces a clear marker; every remaining k_i-v_i visit is a transparent borrow with Q=q_i+h_i. Summing P and Q charges gives the formula. The existing saturated source theorem ensures each carry is legal and no borrow passes the represented suffix. Thus there is no induction or replay up to k needed to compute the clock. O(m) arbitrary-precision operations for m rows (not a bit-complexity claim).

## Crossing a zero-marked row with arbitrary clear prefix

Let all prefix rows be unmarked with q_i>=2, p_i>=0, followed by (0,r,true), r>=1, and opaque suffix U. With b>=2, start q=b. Scan prefix near to far: if p_i=0, set q=q+q_i; otherwise append segment (q-2,p_i-1), then set q=q_i. Call the segments ss and final Q length q*. Induction on the prefix gives the input word rep Q b ++ nearWord prefix = inputs ss ++ Q^q*. The exact endpoint after the odd principal return is

    P Q^(a+1) oddOutputs(ss) P^q* E Q^(r-1) U

where P=10, Q=01, Z=00, E=011, and odd segment (x,y) emits P^(x+2) Z Q^y. The primitive clock is

    8a + 4(b+sum_i q_i) + sum_{i:p_i>0}(8p_i-4) + 13.

**Proof.** Apply the existing original-source principalOddD with segments ss, bridge q*-1, empty twisted tail, suffix 1 Q^(r-1) U. The bit identities 0 Z 1=Z Q and Q 1=E supply the displayed endpoint. Its cost is 8a+oddCosts(ss)+4q*+13. Each positive row contributes one segment cost 4q+8p_i-4; q* is the final unused Q mass. This generalizes the fixed two- and three-row crossing, including zero-length P ghosts and an empty prefix.

## Crossing when positive marks precede the first zero barrier

Assume at least one zero-marked row exists, all rows before the first such row have q>=2, the barrier itself has q>=2 and b>=2. Let j be the index of the first zero-marked row. Apply the inherited maxSafe fold to its j preceding rows, which are well formed, leaving the old barrier and the entire suffix untouched. Execute that saturated block and compute its exact clock.

If the resulting prefix is clear, use the preceding odd crossing. Otherwise inherited maximal_endpoint and obstruction guarantee a further weak carry through unmarked rows including a unit P-run, ending at the nearest positive marked row. Apply weakCarryGhosts. This produces a new zero-marked row strictly inside the old prefix, with unchanged Q length. All Q lengths remain >=2. Repeat, using the first new zero marker. Its index is a strict natural descent, so at most j_initial+1 saturated folds, j_initial exceptional carries and one odd crossing suffice. This is an exact finite procedure using at most O(m²) arbitrary-precision operations, independent of the potentially enormous principal-carry count. The suffix after the crossed barrier is preserved verbatim.

The newly produced odd frame can have Q runs of length 0 or 1. It is a legal word but may fail subsequent strict-drain guards. This is the next missing recovery lemma, not an automatic continuation of the flexible epoch.

## Reproduction and evidence boundary

The deterministic JavaScript experiment (seed 123456789) executed 600 safe-block tests (263 with positive count) and 600 barrier-crossing tests (55 required a newly created earlier barrier), maximum 3 folds, maximum 5,521 primitive transitions. It used BigInt for exact symbolic arithmetic and an independent literal-table simulator comparing state and the entire nonblank tape at the predicted clock. A nontrivial untouched suffix ending in 1 checks suffix preservation. Local shell returned ClientError and Python TooManyActiveSessionsError, so these tests ran in the available JavaScript runtime; no new Lean compilation is claimed. The runnable implementation is saturated_barrier.js.

Next formalize the arbitrary prefix parse and odd crossing using principalOddD; then formalize the clock summation and the strict-index descent. More importantly, recover a frame from the newly generated word and connect the authentic next-secondary seed to the actual barrier event. Do not repeat the small M=128 parity witness or 197 far-row budget. This belongs in im-results until its root significance and formal proof are established.
