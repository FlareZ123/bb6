# Exact moving-root double-pump certificate for Raw139 C1 code 22

**Status:** full original-source Lean 4.36.0-rc2 certificate accepted and ordinary-axiom audit passed in [run 46403626124](https://github.com/FlareZ123/bb6/actions/runs/46403626124), checkout `90c294e93b44f5a2f4b05377974dd28bf7137c3c`; artifact 15371592345, SHA256 fbb3125eb1c6269335879b6d63fe6b9696a63a25dfe06e5a127c66c0848ab9cc. This resolves the only identified mathematical hard leaf in the E1=1RB C1 candidate banks, but does not by itself establish the full C1=22 cylinder or remove a Canonical representative.

## Machine and statement

Use ordinary code 4q+2w+d, with d=1 for right, and 24 for a hole. The one-hole table in A0,A1,...,F1 order is

    [7,17,11,21,14,22,24,16,3,7,18,8]

D0 is the only hole. The claim is that the authentic blank computation never queries D0, and hence all 25 possible completions are nonhalting.

## Proof architecture

At primitive time 71, the head is on a 0 in state E with a blank left ray, local right prefix 110, and suffix w=10101001 followed by zeros. The relative root is thus E/0110/w. Between successive such roots there are 30 local primitive moves and five right-ray excursions, with entry/exit pairs

    (C,F), (A,E), (B,D), (B,E), (B,C).

If these excursions take a right ray w to z, the local moves lead to the same root shifted three cells left with new right suffix 101z. All local moves avoid the hole. The source-accepted theorem `cover_of_invariant` in C1Code22MovingRoot.lean establishes this exact reduction and binds it to the original partial machine (run 46400917776).

A boundary history is a list of entry/exit state pairs. For each cell, the local checker takes the history at the left boundary and right boundary, and the initial and final bits. It executes the actual finite transition table on the cell, consuming exactly one next right-hand pair for each excursion; it rejects a hole, mismatching entry/exit, or unconsumed history. This implies, by induction on the right history and then on the finite cell path, actual finite completed excursions for any left tape. The empty rightmost history means the untouched infinite zero tail. Theorems `cellRun_sound`, `localCheck_sound`, `Path.sound` in C1Code22MovingChecker.lean are source accepted (run 46402231253).

## Explicit finite certificate

[code22-moving-pump-certificate.json](code22-moving-pump-certificate.json) stores 902 boundary histories, 48 initial finite paths and 18 parametric phase paths (five segments per phase). Each phase has a word

    F_i(n) = A_i U_i^n B_i V_i^n C_i,  n >= 0,

with |U_i|=84 and |V_i|=80. All words denote streams with infinite zeros. The finite prefix joins the seed to F_0(0). For phase i<17 the next root suffix is F_(i+1)(n), and phase 17 goes to F_0(n+1). The 18-phase family is therefore closed and unbounded; there is no appeal to a finite extrapolation or conjectured extrapolation period.

For each phase the certificate gives five equal-length input/output word paths with adjacent boundary IDs. Segments 2 and 4 are self-loops in boundary-history space. Their simultaneous n-fold repetition gives a valid path for arbitrary n. The path input/output split positions differ from the canonical F_i split positions. To prove equality for arbitrary n, the certificate supplies two explicit commuting identities of finite words

    u x = x u',   v y = y v'.

The elementary lemma u^n x = x (u')^n follows by induction. Sliding each power across its intervening fixed bridge word therefore identifies the entire repeated input with F_i(n) plus the 128 input padding zeros, and the output (prefixed by 101) with the specified next phase plus fixed padding zeros. For the phase-17 wrap the fixed prefix/middle each already contain one extra pump block. Zero padding does not change the represented stream.

The independent checker verifies every local cell schedule, exact endpoints, adjacent boundary IDs, both self-loops, the exact initial word and prefix-to-phase join, fixed word decompositions, both commuting identities, and padding. Run:

    node im-results/agent3-raw139-e1-oneRB/verify-moving-pump.js im-results/agent3-raw139-e1-oneRB/code22-moving-pump-certificate.json

It returned `PASS {"histories":902,"finitePaths":48,"phases":18,"cells":29180}` in an independent JavaScript runtime. The loop lengths, finite checking and above induction establish the result for every n; the sampled trajectory was only used to discover the certificate. The 48 finite-prefix paths themselves are also certified, so the induction applies to the authentic blank start.

## Lean replay and downstream

The emitter `emit-moving-pump.js` builds kernel-checkable source from this certificate; the workflow mode `moving-pump` generates and compiles it against original semantic modules, and audits the theorem `BB6.Agent3C1Code22MovingRoot.pump_cover` (ordinary axioms only). The concrete original-source replay passed, including the unconditional theorem and standard-axiom audit. Thus this is a formal Cover, not a conditional certificate or extrapolation. Initial replay 46402909190 failed on append-normalization elaboration, corrected in 90c294e9.

The proof produces the all-completion nonhalting leaf consumed by the C1=22 graft, not a whole-cylinder Cover. The graft script replaces this exact one-hole table only, checks its identity and compiles the entire original ordered replay-tree cylinder. A source-accepted full C1=22 Cover and all other residual branch Covers are required before claiming E1=1RB coverage or any global Canonical decrement.

## Exact growth and primitive clock

A locally checked cell with p left-boundary excursion pairs and r right-boundary excursion pairs performs exactly p+r primitive moves: p moves exit left and r moves enter right. Thus the sum over the finite path counts every primitive step in the five excursions exactly once, with the initial right entries already included in the 30 local steps. This supplies an exact clock, not merely an asymptotic bound.

The finite prefix has total duration 110798 steps after the initial 71, so the first phase-0 root is at time 110869. Summing the fixed-segment cell costs and the two loop-segment cell costs gives phase durations a_i+b_i n:

| i | a_i | b_i |
|--:|--:|--:|
|0|2579|864|
|1|5955|2106|
|2|2697|864|
|3|3211|864|
|4|2665|864|
|5|5483|2106|
|6|5839|2106|
|7|2813|864|
|8|6359|2106|
|9|3011|864|
|10|3381|864|
|11|3255|864|
|12|6651|2106|
|13|3097|864|
|14|9703|3348|
|15|7003|2106|
|16|3245|864|
|17|10771|3348|

One full 18-phase cycle takes 87718+27972n steps. Consequently at the phase-0 root with parameter n the exact primitive time is

    T(n) = 110869 + 87718 n + 13986 n(n-1).

The head coordinate is -149-54n. The suffix length is 405+164n, its two pump blocks containing 36 and 33 ones, respectively. The rightmost one is at 259+110n and the tape contains 173+69n ones. These statements follow directly from the finite certificate and pumping induction; they are not separately formalized in Lean. Direct original-machine simulation through 84 root returns matched all predicted return times, including T(2)=314277, as a limited independent sanity check.
