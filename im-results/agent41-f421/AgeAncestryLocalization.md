# Age–ancestry credit and finite-horizon secondary localization

**Status:** exact arithmetic derivation from the source-projected paired recurrence and its positional normalization. Reproducible BigInt checks; the new derivation itself is not yet a Lean theorem. It does not settle F421, certify a new root bound in Lean, or determine BB(6).

## 1. New invariant retaining birth age

Give every row a birth ID: initial row 0, newly appended row at positive time t has ID t, and a survivor keeps its ID. By the merge rule, the ID is the greatest birth ID in its contiguous ancestry interval. At positive time t, write age = t - id. For every row,

    v >= 14(c-1) + 4 + 2 age.                         (1)

At the final zero crossing, (1) still holds for the surviving old rows, with age measured at the preceding positive time t. The newly appended zero birth instead has c=1 and v>=2.

**Proof.** Use the exact normalized scan in [TertiaryNormalized.md](TertiaryNormalized.md). Its combined factor F=f*g starts at 1 and doubles once per deleted original input row. The total pending adjusted credit is R=g*R_A+R_B. An A deletion increases R by F(v+2), and a B deletion increases R by F(v+2)+g*W_A. A surviving row emits credit F(v+2)+R+g+j-2, with g+j-2>=0, then clears both carries. Its ancestry is the sum of all the original rows in this merge group. The final zero crossing uses F=f, R=R_A, and emits F(v+2)+R-2. No final pending carry exists because the preceding birth has w>=5 and survives both positive drains and the zero drain (see the normalized derivation).

Consider a group of m input rows, indexed from zero, ending at the survivor. For all rows in the group let a be the age of that last row. Their ages are at least a, and if m>=2 the first has age at least a+1, since IDs are strictly increasing. Each earlier deleted row doubles F; consequently their contribution to the output credit, before the final shift, is at least

    14 sum(c_i-1) + (6+2a)(2^m-1) + 2*[m>=2].

Indeed each input credit v_i+2 is weighted by at least 2^i, and the first row's additional age contributes at least 2. For m=1 the desired bound is immediate. For m>=2,

    (6+2a)(2^m-2)+2 >= 14(m-1).

At m=2 this is 12+4a+2>=14; each further increment in m increases the left side by at least 24, the right side by 14. Thus the group credit is at least 14(C-1)+6+2a, where C=sum c_i. A positive output has age a+1 and no negative correction, giving (1). A zero output has age a and loses 2, also giving (1). The positive birth satisfies v>=4 and c=1, age=0, closing induction from (5,4,1).

## 2. Uniform first eight flexible secondary cycles

The next-secondary P runs after the zero crossing are the two fixed far runs and P_i = B_i v_i + 1 - c_i with B_i=4*2^i. The fixed runs are 78S+74 and 44S+36 when M=2(S+1), with secondary countdown 2S+1.

Use threshold H=2(h+1) for the marked A-drain on P-1. Thus the exact P-only recurrence is:

* P<=H: terminal deletion is legal iff P is even; update H <- H+P.
* P>H: surviving P' = P-H must be >=3; update H <- 2H.
* Append P_new=2*2^oldLength+H_end, starting the next cycle at H=2.

At each row the threshold is at most 2 times its positional scale, since either update is at most 2H. A surviving row never moves to a larger scale (rows can only be deleted before it, and new births are appended). Therefore an original row with P>=2B*K+3 is protected throughout the first K cycles, irrespective of all other legal deletions.

For c>=2, (1) implies P>=18B-1 at c=2, with further c increasing the bound by 14B-1. In particular P>=16B+3 for B>=4. All original merged rows are protected for eight cycles. The two fixed far rows are also protected for K=min(8,2S+1). Every remaining original row has c=1 and hence P is divisible by 4, including the zero birth. After the two fixed far rows the drain threshold H is 8. Every deletion of an unprotected row adds a multiple of 4 to H, and every survivor doubles H, so 4 divides H throughout the suffix. A nonprotected survivor remains a positive multiple of 4, hence >=4. Terminal deletion of such a row is always legal. The new birth is also divisible by 4, because oldLength>=2 and 4 divides H_end. Induction proves every one of the first K cycles is safe, with the original merged rows still protected. This is a general mixed protected / 4-divisible invariant, weaker in divisibility than the earlier full-lifetime guard.

The uniform eight bound is sharp for this class of parameterized source endpoints: S=511, M=1024, whose actual secondary countdown is 1023, reaches an odd terminal obstruction at zero-based cycle 8, row 68, with P=H-1 and H=2^69. This is a small-width recurrence witness, not a claim about the authentic exponent 8214. The actual authentic seed therefore has at least eight safe flexible secondary decrements by the arithmetic argument (subject to the source normalization transport). This extends safety beyond the previously symbolic next-secondary seed; the rest of the epoch remains open.

## 3. Localize a K-cycle decision to at most K recent rows

For any K<=2S+1, (1) shows that every old row with age>=K-1 has

    P >= 2B*K + 2B + (14B-1)(c-1) >= 2B*K+3.

Its entire K-cycle budget is protected. The old rows form a contiguous far prefix because birth IDs are strictly increasing. All except at most K-1 of the positive-time IDs are older than this cutoff; adding the zero birth leaves **at most K rows** outside the protected prefix. This is an exact reduction, not a statistical claim about the endpoint length. The two fixed far rows satisfy their K-cycle budgets for all K<=2S+1.

Let B=2^L where L is the length of the protected prefix including the two fixed rows. Every prefix row survives, so the first suffix threshold in every cycle is 2B. The local tail row j has P=B*2^j*v_j+1-c_j. Its exact value can be stored as an affine pair (A,R) denoting A*B+R; the threshold starts (2,0), and all updates are addition, subtraction and doubling of these pairs. The newly appended P is (2*2^tailLength,0)+H_end. Parity is determined by R because B is even. For all B>=B_min, a comparison is certified if the sign of (A1-A2)*B+(R1-R2) at B_min has the same sign as the nonzero slope, or if the slope is zero. Otherwise the checker reports ambiguity rather than inventing the prefix length. Exact-base mode evaluates any given B.

Therefore **a recent-tail certificate for the authentic endpoint need not enumerate the astronomical old prefix or materialize 2^L**. It needs only the survivors of the last K-1 positive births, the zero birth, and a lower bound on B sufficient to settle comparisons. A recent survivor with enormous ancestry may be declared protected if its budget is known; this can reduce the suffix further.

The remaining input is the recent tertiary deletion trace. During the last K-1 positive transitions, the old prefix affects the new suffix only through the five normalized counters f,g,j,R_A,R_B and ancestry carries C_A,C_B. Before the first recent birth the suffix is empty. Thus K-1 such compressed prefix summaries and the final A-drain summary suffice to recover the exact relevant suffix. This does **not** make those summaries available at time 2^8214-1; it isolates a much smaller certificate interface. A solution must determine or rigorously bound those late summaries, or handle all relevant finite local outcomes.

## Reproduction and limits

Run `node secondary_localization.js 2048`. It checks (1) at 2,049 positive endpoints and their zero crossings; compares complete numeric P-only iteration to the localized affine checker at a varying horizon of 1–32 cycles; also tests symbolic B>=4, without supplying the true protected length. All 2,049 comparisons matched, with 493 first-obstruction cases and no symbolic ambiguities. The script checks the sharp S=511 instance. These tests are corroboration, not a proof of (1). The proof is the exact weighted credit argument above.

The source-linked theorem `blankNextSecondaryPaired` already supplies `epochPRuns` and the frame conditions. Transport of (1) through the normalized recurrence and formal mixed-guard iteration are the remaining proof-engineering work. Do not treat the eight decrements as an all-time safety argument.
