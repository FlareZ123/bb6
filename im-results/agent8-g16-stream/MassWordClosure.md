# Exact source-facing mass-word reduction and symbolic finite certificates

**Status (2026-12-01, Agent 8):** new source-accepted reductions and a larger computational no-hit horizon; no unconditional Cover, nonhalting proof, or BB(6) value. This remains an intermediate dossier because the universal arithmetic claim is unresolved.

## The exact problem

Set W_k = [25,18,75] ++ replicate k 64. For a finite word, run the following transducer with virgin state x=0 and pending mass a=0. For each input u,

    z = x+u, e = z mod 2,
    y = (z-2+5e)/2, m = z-y,
    x <- y; a <- a+m.
    If e=0, emit a and reset a=0.

Discard the final pending mass and state. Call the resulting word T(W). The forbidden configuration is a first mass equal to six. Empty words are safe. The all-time question is exactly whether every W_k avoids first-six at every iterate. The implication to all 16 original G16 machine literals uses the existing exact original-clock reduction, not a heuristic model.

### Kernel-accepted source chain

- [G16MassBridge.lean](G16MassBridge.lean): groups raw quiet/add/carry signals into carry-ending masses, proves equality with the grouped transducer, and identifies the raw virgin failure with first group 4. Dependency Agent27 UniformCascade was repaired (proof-only commit `162d29bd`); definitions unchanged.
- [G16Rectangle.lean](G16Rectangle.lean): causal rectangular row/column equality, padded source-step equality, exact undefined-row detection. [Closure 46610849189](https://github.com/FlareZ123/bb6/actions/runs/46610849189), head `57ea6def`.
- [G16MassRoot.lean](G16MassRoot.lean): first two layers' exact seed/cycle, safe finite source prefix iff rectangle success, and `global_safe_iff_first_six`. [Closure 46611859139](https://github.com/FlareZ123/bb6/actions/runs/46611859139), head `9ddbdc5c`.
- [G16MassFinite.lean](G16MassFinite.lean): each nonempty safe virgin lift loses >=3 mass units, so all depths reduce to floor(sum/3) checks. The exact finite equivalence is

      prefixSafe(15+8*k) iff checkSix((118+64*k)/3, W_k)=true.

  Hence the universal time condition is equivalent to a **single** universal k index with a finite decidable test, not a universal pair of prefix length and depth. [Closure 46612534730](https://github.com/FlareZ123/bb6/actions/runs/46612534730), head `b0a1e65b`.
- [G16MassOriginal.lean](G16MassOriginal.lean): `covers_of_first_six` and `covers_of_checkSix` carry the exact criterion through to all 16 actual original-table coverage statements at any bound B. [Closure 46612576327](https://github.com/FlareZ123/bb6/actions/runs/46612576327), [single-parameter closure 46613393429](https://github.com/FlareZ123/bb6/actions/runs/46613393429), head `a40c5bdd`.

The first-six criterion was previously a paper-level observation; the finite causal rectangle and exact source-to-finite-checker equivalence are the new proof. A successful closure is not a proof of the universal checker hypothesis.

## Periodic certificates without expanding source times

[G16MassPeriodicCert.lean](G16MassPeriodicCert.lean) defines a finite certificate for a depth-D sequence of ultimately periodic words. For representation p q^omega, check exactly the seed p q^s and a positive cycle q^c with the same boundary (state,pending). Their output words are p',q'. The run_append law proves that **every finite input prefix** maps to a finite prefix of p' q'^omega. Thus checking that the head of p is not six suffices at this level for all prefix lengths.

The generated [depth 12](G16MassDepth12.lean), [depth 24](G16MassDepth24.lean), and [depth 32](G16MassDepth32.lean) certificates prove `∀ k, sixAvoid 32 (rootPrefix k)` by ordinary Lean kernel checking, no native-decide axiom. [Closure 46613724010](https://github.com/FlareZ123/bb6/actions/runs/46613724010), head `4ec15c0a`. This is a finite depth theorem, not an all-depth result.

[G16MassLengthCert.lean](G16MassLengthCert.lean) extends the method to symbolic lengths. For a finite prefix of length N, divide at the seed, then use a symbolic multiple of the closed period and only evaluate the final partial period. Prefix comparability bounds the true output length. [G16MassHorizon.lean](G16MassHorizon.lean) is the generated certificate for k=3,291,515,700, depth 32, 26,332,125,615 source rows: the length chain ends at zero. **Accepted:** [closure 46614772568](https://github.com/FlareZ123/bb6/actions/runs/46614772568), head `7ebe3477`, proves `source_safe_26332125615 : prefixSafe 26332125615`. Reproduce the generated data with `node generate-mass-cert.cjs OUTPUT_DIR 32`; the generator is untrusted, all seed/cycle/partial-word equalities are checked by Lean. Longer depths require chunked certificate evaluation and may exhaust memory/source size.

## Computational search, beyond the previous frontier

The earlier native event-53 search (run 46335012421) ended at macro time 204640800777807909076459407982096, fixed anchor depth 71, period length 14757395258967641292800000000, 7,211,131 carry records. Do not rediscover this prefix.

1. [mass-dag.cjs](mass-dag.cjs) removes clock and raw DAG materialization, hash-conses normalized mass groups per layer, rotates the period after its first differing group. [Plain](https://github.com/FlareZ123/bb6/actions/runs/46609781313) and [AVL](https://github.com/FlareZ123/bb6/actions/runs/46609789976) runs at 500k nodes/layer reach event 33 and match direct prefixes at first 12 depths, native Q/odd/v at events 2–33. Prior timed cumulative 500k-node cap reached event16, not an equivalent cap; this is a compression comparison, not a frontier advance.
2. [hierarchical-cache.cpp](hierarchical-cache.cpp) first implementation: cache a packed block's ranks and grouped masses at each layer, keyed by immutable input ID and initial state. Exact carry rank reconstructs original time. [Run 46611163365](https://github.com/FlareZ123/bb6/actions/runs/46611163365), head `d71c9340`, resumes event53, advances to t=225050278420960156984401807982096, 15,250 periods, logical 109,969,748,085 carries. No new event; later-stage cache thrash (first stage four variants, stage2 capacity below cycle).
3. Fused packed four-layer cache: key exact four-state boundary vector; retain only final ranks/masses (20 bytes/record in two vectors), exact flux and 1,000 differential native tests. [Run 46612139304](https://github.com/FlareZ123/bb6/actions/runs/46612139304), head `3bfa2ed4`, resumes above checkpoint, reaches **t=1903172722899206518953861007982096** at 128,964 periods, 929,976,298,619 logical carries, 256 misses, 113,458 hits, 115,376,353 cached records, RSS 2,760,588 KiB, 600s. Still event53, no hit. This is 9.30x the old macro horizon with one 10-minute run; not a new event or universal proof. Artifact [15469038931](https://github.com/FlareZ123/bb6/actions/runs/46612139304/artifacts/15469038931) contains checkpoint and trace (SHA256 `1bb726ec24b97b10a3d9cfea993a23072f8ead5bf8f0cf88579baba6f40327a0`).
4. Five-layer fused continuation [run 46613999506](https://github.com/FlareZ123/bb6/actions/runs/46613999506), 240M records, 360s, succeeded. **New event 54** at t=2411145527567420065171247090649231, P=4123706574186554135139446500502577, m=115, v=0, odd=4123706574186554135139446500502579, hit=false. Final t=3123078044586507618781880207982096, periods=211628, logical=1526077231603. 1024 misses, 81640 hits, 230761116 records, RSS=5016120 KiB. 15.26x previous horizon. Exact checkpoint and event in [event54-checkpoint.json](event54-checkpoint.json), commit `fcb854b4`, artifact 15468649297. Resume from this boundary.

## Next substantive target

The all-depth gate avoidance remains the mathematical bottleneck. Use the exact finite checker and periodic prefix/length certificate to transport a genuinely new inductive invariant; do not repeat original-table reduction, ordinary-state adjacency, or the known native prefix. For search, the packed four-layer cycle fits memory and supports exact continuation; deeper layers' phase multiplicity can cause cache explosion. For formal depth extension, generate chunked seed and cycle certificates, so kernel reductions operate on bounded pieces rather than enormous explicit lists. A numeric no-hit horizon, however large, cannot alone close G16 at the champion's astronomical score.


### Scaling the kernel certificates

The full period in the generator is deliberately explicit at depth 32. For extension, split each seed/cycle input into bounded leaves (e.g. 128–512 groups). A leaf certificate contains the exact incoming (x,a), outgoing (x',a'), and emitted groups, checked by ordinary `decide`. Join adjacent leaves by `run_append` in a balanced binary tree, preserving the intermediate pending mass rather than resetting it. The resulting output list is represented by the same tree; independently check the next layer's chunk partition using list append identities. This avoids a single kernel reduction on a million groups and avoids replaying any symbolic repeated cycle. The certificate format is purely local: no trust in generator, native compiler, or external simulation. Only the finite source horizon moves; this does not solve all-time first-six avoidance.
